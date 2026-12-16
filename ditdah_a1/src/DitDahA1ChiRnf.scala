// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.*
import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}
import upickle.default.ReadWriter

/** Configuration for the AMBA 5 CHI Issue E RN-F cluster coherence endpoint. */
case class DitDahA1ChiRnfParameter(
  chi: ChiEParameter = ChiEParameter(),
  mshrCount: Int = 4,
  nodeId: Int = 1,
  defaultHomeNodeId: Int = 2,
  linkPhysicalAddressBits: Int = 56,
  linkTxnIdBits: Int = 6,
  linkNodeIdBits: Int = 4,
  axiNonSecure: Boolean = true,
  enableFormalLayers: Boolean = false,
  moduleNameOverride: String = ""
) extends Parameter derives ReadWriter:
  chi.validate()
  require(mshrCount >= 2 && mshrCount <= 8, s"CHI RN-F mshrCount must be in [2, 8], got $mshrCount")
  require(nodeId >= 0 && nodeId < (1 << chi.nodeIdBits), s"CHI RN-F nodeId $nodeId out of range")
  require(
    defaultHomeNodeId >= 0 && defaultHomeNodeId < (1 << chi.nodeIdBits) && defaultHomeNodeId != nodeId,
    s"CHI RN-F defaultHomeNodeId $defaultHomeNodeId invalid for nodeId $nodeId"
  )

  def linkParameter: CoherentLinkParameter = CoherentLinkParameter(
    physicalAddressBits = linkPhysicalAddressBits,
    dataBits = chi.dataBits,
    txnIdBits = linkTxnIdBits,
    nodeIdBits = linkNodeIdBits
  )

  def formalEnabled: Boolean = enableFormalLayers || chi.enableFormalLayers
  def mshrIdxBits: Int = if mshrCount <= 2 then 1 else if mshrCount <= 4 then 2 else 3
  def lineBeats: Int = 64 / (chi.dataBits / 8)
  def beatBits: Int = math.max(1, Integer.numberOfTrailingZeros(lineBeats))

class DitDahA1ChiRnfLayers(parameter: DitDahA1ChiRnfParameter) extends LayerInterface(parameter):
  def layers = if parameter.formalEnabled then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiRnfProbe(parameter: DitDahA1ChiRnfParameter)
    extends DVBundle[DitDahA1ChiRnfParameter, DitDahA1ChiRnfLayers](parameter)

class DitDahA1ChiRnfIO(parameter: DitDahA1ChiRnfParameter) extends HWBundle(parameter):
  val clock        = Flipped(new ClockBundle)
  val reset        = Flipped(new ResetBundle)
  val linkEnable   = Flipped(Bool())
  val syscoReqIn   = Option.when(parameter.chi.enableSysco)(Flipped(Bool()))
  val syscoAckOut  = Option.when(parameter.chi.enableSysco)(Aligned(Bool()))
  val cluster      = Flipped(new CoherentLinkPort(parameter.linkParameter))
  val chi          = Aligned(new ChiELinkPort(parameter.chi, hasSnp = true))
  val activeMshrs  = Aligned(UInt(4))
  val idle         = Aligned(Bool())
  val txLinkState  = Aligned(UInt(2))
  val rxLinkState  = Aligned(UInt(2))
  val rxLinkActive = Aligned(Bool())
  val diagParity   = Aligned(Bool())

/** AMBA 5 CHI Issue E RN-F endpoint bridging a CoherentLinkPort cluster to a CHI-E link. */
@generator
object DitDahA1ChiRnf
    extends Generator[DitDahA1ChiRnfParameter, DitDahA1ChiRnfLayers, DitDahA1ChiRnfIO, DitDahA1ChiRnfProbe]:
  override def moduleName(parameter: DitDahA1ChiRnfParameter): String =
    if parameter.moduleNameOverride.nonEmpty then parameter.moduleNameOverride else "DitDahA1ChiRnf"

  private val MIdle: Int     = 0
  private val MSendReq: Int  = 1
  private val MWaitPCrd: Int = 2
  private val MActive: Int   = 3

  private val SIdle: Int         = 0
  private val SProbeCluster: Int = 1
  private val SWaitCluster: Int  = 2
  private val SSendFwd: Int      = 3
  private val SSendDat: Int      = 4
  private val SSendRsp: Int      = 5

  // CHI-E MemAttr encodings: [3]=Allocate, [2]=Cacheable, [1]=Device, [0]=EWA
  private val MemAttrNormalNcNoEwa: Int   = 0x0
  private val MemAttrNormalNcEwa: Int     = 0x1
  private val MemAttrNormalWbNoAlloc: Int = 0x5
  private val MemAttrNormalWbAlloc: Int   = 0xd

  private def addW(w: Int, a: Referable[UInt], b: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (a + b).asBits.bits(w - 1, 0).asUInt

  private def subW(w: Int, a: Referable[UInt], b: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (a - b).asBits.bits(w - 1, 0).asUInt

  private def incWrap(w: Int, depth: Int, ptr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if depth <= 1 then 0.U(w)
    else (ptr === (depth - 1).U(w)).?(0.U(w), addW(w, ptr, 1.U(w)))

  private def ptrWidth(depth: Int): Int =
    if depth <= 1 then 1 else 32 - Integer.numberOfLeadingZeros(depth - 1)

  private def boolToU5(b: Referable[Bool])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    b.?(1.U(5), 0.U(5))

  private def beatToDataId(dataBits: Int, beat: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    dataBits match
      case 512 => 0.U(2)
      case 256 => (beat.asBits.bit(0).asBits ## 0.B(1)).asUInt
      case 128 => beat.asBits.bits(1, 0).asUInt
      case _   => 0.U(2)

  private def dataIdToBeat(dataBits: Int, beatBits: Int, dataId: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    dataBits match
      case 512 => 0.U(beatBits)
      case 256 => dataId.asBits.bit(1).asBits.asUInt
      case 128 => dataId.asBits.bits(1, 0).asUInt
      case _   => 0.U(beatBits)

  private def subLineDataId(dataBits: Int, addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    dataBits match
      case 512 => 0.U(2)
      case 256 => (addr.asBits.bit(5).asBits ## 0.B(1)).asUInt
      case 128 => addr.asBits.bits(5, 4).asUInt
      case _   => 0.U(2)

  private def placeWordInBeat(dataBits: Int, addr: Referable[UInt], word64: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    val byteOff = addr.asBits.bits(2, 0).asUInt
    val wBits = word64.asBits
    val shifted64 = Wire(UInt(64))
    shifted64 := word64
    for k <- 1 until 8 do
      when(byteOff === k.U(3)) {
        shifted64 := (wBits.bits(63 - k * 8, 0) ## 0.B(k * 8)).asUInt
      }
    val wordsPerBeat = dataBits / 64
    val laneBits = Integer.numberOfTrailingZeros(wordsPerBeat)
    val lane = addr.asBits.bits(laneBits + 2, 3).asUInt
    val lanes = Seq.tabulate(wordsPerBeat) { l =>
      (lane === l.U(laneBits)).?(shifted64, 0.U(64)).asBits
    }
    lanes.reverse.reduce(_ ## _).asUInt

  private def placeMaskInBeat(dataBits: Int, addr: Referable[UInt], mask8: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    val byteOff = addr.asBits.bits(2, 0).asUInt
    val mBits = mask8.asBits
    val shiftedMask = Wire(UInt(8))
    shiftedMask := mask8
    for k <- 1 until 8 do
      when(byteOff === k.U(3)) {
        shiftedMask := (mBits.bits(7 - k, 0) ## 0.B(k)).asUInt
      }
    val wordsPerBeat = dataBits / 64
    val laneBits = Integer.numberOfTrailingZeros(wordsPerBeat)
    val lane = addr.asBits.bits(laneBits + 2, 3).asUInt
    val lanes = Seq.tabulate(wordsPerBeat) { l =>
      (lane === l.U(laneBits)).?(shiftedMask, 0.U(8)).asBits
    }
    lanes.reverse.reduce(_ ## _).asUInt

  private def extractWordFromBeat(dataBits: Int, addr: Referable[UInt], size: Referable[UInt], beatData: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    val wordsPerBeat = dataBits / 64
    val laneBits = Integer.numberOfTrailingZeros(wordsPerBeat)
    val lane = addr.asBits.bits(laneBits + 2, 3).asUInt
    val laneWord = Wire(UInt(64))
    laneWord := beatData.asBits.bits(63, 0).asUInt
    for l <- 1 until wordsPerBeat do
      when(lane === l.U(laneBits)) {
        laneWord := beatData.asBits.bits(l * 64 + 63, l * 64).asUInt
      }
    val byteOff = addr.asBits.bits(2, 0).asUInt
    val lBits = laneWord.asBits
    val shifted = Wire(Bits(64))
    shifted := lBits
    for k <- 1 until 8 do
      when(byteOff === k.U(3)) {
        shifted := 0.B(k * 8) ## lBits.bits(63, k * 8)
      }
    val out = Wire(UInt(64))
    out := shifted.asUInt
    when(size === 0.U(3)) { out := (0.B(56) ## shifted.bits(7, 0)).asUInt }
    when(size === 1.U(3)) { out := (0.B(48) ## shifted.bits(15, 0)).asUInt }
    when(size === 2.U(3)) { out := (0.B(32) ## shifted.bits(31, 0)).asUInt }
    out

  private def alignAddr(addrBits: Int, addr: Referable[UInt], size: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    val a = addr.asBits.bits(addrBits - 1, 0)
    val hi = a.bits(addrBits - 1, 6)
    val b5 = (size >= 6.U(3)).?(0.B(1), a.bit(5).asBits)
    val b4 = (size >= 5.U(3)).?(0.B(1), a.bit(4).asBits)
    val b3 = (size >= 4.U(3)).?(0.B(1), a.bit(3).asBits)
    val b2 = (size >= 3.U(3)).?(0.B(1), a.bit(2).asBits)
    val b1 = (size >= 2.U(3)).?(0.B(1), a.bit(1).asBits)
    val b0 = (size >= 1.U(3)).?(0.B(1), a.bit(0).asBits)
    (hi ## b5 ## b4 ## b3 ## b2 ## b1 ## b0).asUInt

  private def alignedWindowBe(beBits: Int, addr: Referable[UInt], size: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    val offBits = Integer.numberOfTrailingZeros(beBits)
    val off     = addr.asBits.bits(offBits - 1, 0)
    (0 until beBits).reverse.map { b =>
      val bBits = b.U(offBits).asBits
      val matchBits = (0 until offBits).map { k =>
        (size > k.U(3)) | (bBits.bit(k) === off.bit(k))
      }.reduce(_ & _)
      matchBits.asBits
    }.reduce(_ ## _).asUInt

  private def maskDataByBe(dataBits: Int, data: Referable[UInt], be: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    val bytes = dataBits / 8
    (0 until bytes).reverse.map { b =>
      be.asBits.bit(b).?(data.asBits.bits(b * 8 + 7, b * 8), 0.B(8))
    }.reduce(_ ## _).asUInt

  private def oneHotBeat(lineBeats: Int, beatBits: Int, beat: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    if lineBeats <= 1 then 1.U(1)
    else
      val out = Wire(UInt(lineBeats))
      out := 1.U(lineBeats)
      for b <- 1 until lineBeats do
        when(beat === b.U(beatBits)) { out := (1 << b).U(lineBeats) }
      out

  private def selectFirst(reqs: Seq[Referable[Bool]], idxW: Int)(using
    Arena, Context, Block, InstanceContext
  ): (Referable[Bool], Referable[UInt]) =
    val any = reqs.reduce(_ | _)
    val idx = reqs.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(idxW)) {
      case (prev, (r, i)) => r.?(i.U(idxW), prev)
    }
    (any, idx)

  private def selectRR(reqs: Seq[Referable[Bool]], rr: Referable[UInt], idxW: Int)(using
    Arena, Context, Block, InstanceContext
  ): (Referable[Bool], Referable[UInt]) =
    val n = reqs.size
    val any = reqs.reduce(_ | _)
    val out = Wire(UInt(idxW))
    out := 0.U(idxW)
    for start <- 0 until n do
      val rot = (0 until n).map(k => (start + k) % n)
      val pick = rot.reverse.foldLeft[Referable[UInt]](start.U(idxW)) { (prev, idx) =>
        reqs(idx).?(idx.U(idxW), prev)
      }
      when(rr === start.U(idxW)) { out := pick }
    (any, out)

  private def isFwdSnpOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === ChiESnpOp.SnpSharedFwd.U(5)) |
    (op === ChiESnpOp.SnpCleanFwd.U(5)) |
    (op === ChiESnpOp.SnpNotSharedDirtyFwd.U(5)) |
    (op === ChiESnpOp.SnpOnceFwd.U(5)) |
    (op === ChiESnpOp.SnpUniqueFwd.U(5)) |
    (op === ChiESnpOp.SnpPreferUniqueFwd.U(5))

  private def isUniqueSnpOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === ChiESnpOp.SnpUnique.U(5)) |
    (op === ChiESnpOp.SnpUniqueFwd.U(5)) |
    (op === ChiESnpOp.SnpPreferUnique.U(5)) |
    (op === ChiESnpOp.SnpPreferUniqueFwd.U(5))

  private def isInvSnpOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    isUniqueSnpOp(op) |
    (op === ChiESnpOp.SnpCleanInvalid.U(5)) |
    (op === ChiESnpOp.SnpMakeInvalid.U(5))

  private def isOnceSnpOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === ChiESnpOp.SnpOnce.U(5)) | (op === ChiESnpOp.SnpOnceFwd.U(5))

  private def isNoDataSnpOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === ChiESnpOp.SnpMakeInvalid.U(5)) |
    (op === ChiESnpOp.SnpQuery.U(5)) |
    (op === ChiESnpOp.SnpDVMOp.U(5)) |
    (op === ChiESnpOp.SnpStashUnique.U(5)) |
    (op === ChiESnpOp.SnpStashShared.U(5))

  private def isNonCancelWbSnpOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === ChiESnpOp.SnpQuery.U(5)) |
    (op === ChiESnpOp.SnpDVMOp.U(5)) |
    (op === ChiESnpOp.SnpStashUnique.U(5)) |
    (op === ChiESnpOp.SnpStashShared.U(5))

  private final class RxChannelBuf(
    val depth: Int,
    val flitBits: Int,
    val maxCred: Referable[UInt],
    val rxState: Referable[UInt],
    val txInRun: Referable[Bool],
    val rxLinkActiveReq: Referable[Bool],
    val chan: Ref[ChiEChannel],
    val isLCrdReturn: Referable[UInt] => Referable[Bool],
    val pop: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope):
    val ptrW = ptrWidth(depth)
    val sRun = ChiELinkState.Run.U(2)

    val mem      = Seq.fill(depth)(RegInit(0.U(flitBits)))
    val head     = RegInit(0.U(ptrW))
    val tail     = RegInit(0.U(ptrW))
    val count    = RegInit(0.U(5))
    val credOut  = RegInit(0.U(5))
    val lcrdvReg = RegInit(false.B)

    val flitIsReturn = isLCrdReturn(chan.flit)
    val canConsume   = chan.flitV & (credOut =/= 0.U(5))
    val fifoNonEmpty = count =/= 0.U(5)
    val bypassValid  = !fifoNonEmpty & canConsume & !flitIsReturn
    val bypassFire   = bypassValid & pop
    val push         = canConsume & !flitIsReturn & !bypassFire & (count < maxCred)
    val doPop        = pop & fifoNonEmpty

    val credAfter  = canConsume.?(subW(5, credOut, 1.U(5)), credOut)
    val countAfter = subW(5, addW(5, count, boolToU5(push)), boolToU5(doPop))
    val totalAfter = addW(5, credAfter, countAfter)
    val grantCred  = (rxState === sRun) & rxLinkActiveReq & txInRun & (totalAfter < maxCred)

    when(push) {
      for i <- 0 until depth do
        when(tail === i.U(ptrW)) { mem(i) := chan.flit }
      tail := incWrap(ptrW, depth, tail)
    }
    when(doPop) {
      head := incWrap(ptrW, depth, head)
    }
    count      := countAfter
    lcrdvReg   := grantCred
    credOut    := grantCred.?(addW(5, credAfter, 1.U(5)), credAfter)
    chan.lcrdv := lcrdvReg

    val valid: Referable[Bool] = fifoNonEmpty | bypassValid
    val fifoHead: Wire[UInt] = Wire(UInt(flitBits))
    fifoHead := mem(0)
    for i <- 1 until depth do
      when(head === i.U(ptrW)) { fifoHead := mem(i) }
    val headFlit: Wire[UInt] = Wire(UInt(flitBits))
    headFlit := fifoNonEmpty.?(fifoHead, chan.flit)

    val credEmptyNext: Referable[Bool] = (credAfter === 0.U(5)) & !lcrdvReg

  private final class MshrBank(parameter: DitDahA1ChiRnfParameter)(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope
  ):
    val p         = parameter.chi
    val link      = parameter.linkParameter
    val count     = parameter.mshrCount
    val idxW      = parameter.mshrIdxBits
    val lineBeats = parameter.lineBeats
    val beatBits  = parameter.beatBits

    val state           = Seq.fill(count)(RegInit(MIdle.U(2)))
    val chiOp           = Seq.fill(count)(RegInit(0.U(7)))
    val addr            = Seq.fill(count)(RegInit(0.U(p.addrBits)))
    val size            = Seq.fill(count)(RegInit(0.U(3)))
    val memAttr         = Seq.fill(count)(RegInit(0.U(4)))
    val snpAttr         = Seq.fill(count)(RegInit(false.B))
    val expCompAck      = Seq.fill(count)(RegInit(false.B))
    val isReadLine      = Seq.fill(count)(RegInit(false.B))
    val isReadSub       = Seq.fill(count)(RegInit(false.B))
    val isWriteBack     = Seq.fill(count)(RegInit(false.B))
    val isWriteFull     = Seq.fill(count)(RegInit(false.B))
    val isWritePtl      = Seq.fill(count)(RegInit(false.B))
    val isAtomicLoad    = Seq.fill(count)(RegInit(false.B))
    val isAtomicStore   = Seq.fill(count)(RegInit(false.B))
    val needsClusterRsp = Seq.fill(count)(RegInit(false.B))
    val origTxnId       = Seq.fill(count)(RegInit(0.U(link.txnIdBits)))
    val isRetry         = Seq.fill(count)(RegInit(false.B))
    val pCrdType        = Seq.fill(count)(RegInit(0.U(4)))
    val retrySrcId      = Seq.fill(count)(RegInit(0.U(p.nodeIdBits)))
    val homeNid         = Seq.fill(count)(RegInit(0.U(p.nodeIdBits)))
    val dbid            = Seq.fill(count)(RegInit(0.U(p.txnIdBits)))
    val resp            = Seq.fill(count)(RegInit(0.U(3)))
    val fault           = Seq.fill(count)(RegInit(false.B))
    val gotResp         = Seq.fill(count)(RegInit(false.B))
    val gotDbid         = Seq.fill(count)(RegInit(false.B))
    val rdBeatMask      = Seq.fill(count)(RegInit(0.U(lineBeats)))
    val wrBeatMask      = Seq.fill(count)(RegInit(0.U(lineBeats)))
    val wrSentMask      = Seq.fill(count)(RegInit(0.U(lineBeats)))
    val wbCancelled     = Seq.fill(count)(RegInit(false.B))
    val compAckPending  = Seq.fill(count)(RegInit(false.B))
    val clusterRspPend  = Seq.fill(count)(RegInit(false.B))
    val traceTag        = Seq.fill(count)(RegInit(false.B))
    val privileged      = Seq.fill(count)(RegInit(false.B))
    val fetch           = Seq.fill(count)(RegInit(false.B))
    val holdValid       = Seq.fill(count)(RegInit(false.B))
    val holdBeat        = Seq.fill(count)(RegInit(0.U(beatBits)))
    val holdData        = Seq.fill(count)(RegInit(0.U(p.dataBits)))
    val holdBe          = Seq.fill(count)(RegInit(0.U(p.beBits)))
    val wrData          = Seq.fill(count)(Seq.fill(lineBeats)(RegInit(0.U(p.dataBits))))
    val wrBe            = Seq.fill(count)(Seq.fill(lineBeats)(RegInit(0.U(p.beBits))))

    val pcrdPoolSize  = 2
    val pcrdPoolValid = Seq.fill(pcrdPoolSize)(RegInit(false.B))
    val pcrdPoolType  = Seq.fill(pcrdPoolSize)(RegInit(0.U(4)))
    val pcrdPoolSrc   = Seq.fill(pcrdPoolSize)(RegInit(0.U(p.nodeIdBits)))

    // Early write-data buffer for CoherentLinkSlice req/datOut decoupling (8 entries >= 4 banks + slice + margin)
    val earlyWrDepth    = 8
    val earlyWrIdxW     = 3
    val earlyWrValid    = Seq.fill(earlyWrDepth)(RegInit(false.B))
    val earlyWrTxnId    = Seq.fill(earlyWrDepth)(RegInit(0.U(link.txnIdBits)))
    val earlyWrBeatMask = Seq.fill(earlyWrDepth)(RegInit(0.U(lineBeats)))
    val earlyWrData     = Seq.fill(earlyWrDepth)(Seq.fill(lineBeats)(RegInit(0.U(p.dataBits))))
    val earlyWrMask     = Seq.fill(earlyWrDepth)(Seq.fill(lineBeats)(RegInit(0.U(p.beBits))))

    val activeVec = (0 until count).map(m => state(m) =/= MIdle.U(2))
    val freeVec   = (0 until count).map(m => state(m) === MIdle.U(2))
    val anyActive = activeVec.reduce(_ | _)
    val (anyFree, freeIdx) = selectFirst(freeVec, idxW)
    val activeCnt = activeVec.foldLeft[Referable[UInt]](0.U(4)) { (acc, a) =>
      addW(4, acc, a.?(1.U(4), 0.U(4)))
    }

  private final class SnoopeeState(parameter: DitDahA1ChiRnfParameter)(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope
  ):
    val p         = parameter.chi
    val lineBeats = parameter.lineBeats
    val beatBits  = parameter.beatBits

    val state          = RegInit(SIdle.U(3))
    val reg            = Reg(new ChiESnpFlit(p))
    val hit            = RegInit(false.B)
    val wasDirty       = RegInit(false.B)
    val gotDat         = RegInit(false.B)
    val fromWb         = RegInit(false.B)
    val ignoreTrailRsp = RegInit(false.B)
    val sendBeat       = RegInit(0.U(beatBits))
    val dataBuf        = Seq.fill(lineBeats)(RegInit(0.U(p.dataBits)))

    val active       = state =/= SIdle.U(3)
    val regLineTag   = reg.addr.asBits.bits(p.snpAddrBits - 1, 3).asUInt
    val regIsFwd     = isFwdSnpOp(reg.opcode)
    val regIsUniqFwd = (reg.opcode === ChiESnpOp.SnpUniqueFwd.U(5)) | (reg.opcode === ChiESnpOp.SnpPreferUniqueFwd.U(5))
    val regIsInv     = isInvSnpOp(reg.opcode)
    val regIsOnce    = isOnceSnpOp(reg.opcode)
    val regIsMakeInv = reg.opcode === ChiESnpOp.SnpMakeInvalid.U(5)
    val regIsQuery   = reg.opcode === ChiESnpOp.SnpQuery.U(5)
    val regIsDvm     = (reg.opcode === ChiESnpOp.SnpDVMOp.U(5)) |
                       (reg.opcode === ChiESnpOp.SnpStashUnique.U(5)) |
                       (reg.opcode === ChiESnpOp.SnpStashShared.U(5))
    val regIsNoDat   = regIsMakeInv | regIsQuery | regIsDvm

    val regIsShFwd = reg.opcode === ChiESnpOp.SnpSharedFwd.U(5)
    val dctFwdState = regIsOnce.?(
      ChiEResp.CompI.U(3),
      regIsUniqFwd.?(
        (wasDirty & !reg.retToSrc).?(ChiEResp.CompUD_PD.U(3), ChiEResp.CompUC.U(3)),
        (regIsShFwd & wasDirty & !reg.retToSrc).?(ChiEResp.CompSD_PD.U(3), ChiEResp.CompSC.U(3))
      )
    )
    val needsDataToHn = reg.retToSrc | (wasDirty & !regIsUniqFwd & !regIsShFwd)
    val finalResp = (!hit | regIsMakeInv | regIsDvm).?(
      ChiEResp.SnpI.U(3),
      regIsQuery.?(
        wasDirty.?(ChiEResp.SnpUC_UD.U(3), ChiEResp.SnpSC.U(3)),
        fromWb.?(
          needsDataToHn.?(ChiEResp.SnpI_PD.U(3), ChiEResp.SnpI.U(3)),
          regIsFwd.?(
            regIsUniqFwd.?(
              (wasDirty & reg.retToSrc).?(ChiEResp.SnpI_PD.U(3), ChiEResp.SnpI.U(3)),
              (wasDirty & (reg.retToSrc | !regIsShFwd)).?(ChiEResp.SnpSC_PD.U(3), ChiEResp.SnpSC.U(3))
            ),
            regIsInv.?(
              wasDirty.?(ChiEResp.SnpI_PD.U(3), ChiEResp.SnpI.U(3)),
              wasDirty.?(ChiEResp.SnpSC_PD.U(3), ChiEResp.SnpSC.U(3))
            )
          )
        )
      )
    )

  private final class TxChannelRegs(p: ChiEParameter, mshrIdxW: Int, beatBits: Int)(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope
  ):
    val reqCred    = RegInit(0.U(5))
    val reqPendReg = RegInit(false.B)
    val reqVReg    = RegInit(false.B)
    val reqFlitReg = RegInit(0.U(p.reqFlitBits))

    val rspCred    = RegInit(0.U(5))
    val rspPendReg = RegInit(false.B)
    val rspVReg    = RegInit(false.B)
    val rspFlitReg = RegInit(0.U(p.rspFlitBits))

    val datCred    = RegInit(0.U(5))
    val datPendReg = RegInit(false.B)
    val datVReg    = RegInit(false.B)
    val datFlitReg = RegInit(0.U(p.datFlitBits))

    val datLock    = RegInit(false.B)
    val datLockSnp = RegInit(false.B)
    val datLockIdx = RegInit(0.U(mshrIdxW))
    val datWrBeat  = RegInit(0.U(beatBits))

  private final case class FormalHooks(
    txRspSendAck: Referable[Bool],
    compAckIdx: Referable[UInt],
    txRspSendSnp: Referable[Bool],
    txDatSendSnp: Referable[Bool],
    txDatSendWr: Referable[Bool],
    txDatSendWr64B: Referable[Bool],
    wrDatIdx: Referable[UInt],
    rxRspIsDbid: Referable[Bool],
    rxRspIsComp: Referable[Bool],
    rxDatFwdFire: Referable[Bool],
    rxDatMshrIdx: Referable[UInt],
    rxDatIsComp: Referable[Bool],
    rxDatIsFinalBeat: Referable[Bool],
    rxDatHomeNid: Referable[UInt],
    rxDatDbid: Referable[UInt],
    rxDatSrcId: Referable[UInt],
    earlyWrOverflow: Referable[Bool]
  )

  private final case class ReqAllocInfo(
    accept: Referable[Bool],
    allocIdx: Referable[UInt],
    chiOp: Referable[UInt],
    memAttr: Referable[UInt],
    snpAttr: Referable[Bool],
    expCompAck: Referable[Bool],
    isWrAny: Referable[Bool],
    isWrPtl: Referable[Bool],
    alignedAddr: Referable[UInt],
    sizeClamped: Referable[UInt],
    privileged: Referable[Bool],
    fetch: Referable[Bool]
  )

  private def buildClusterReqAlloc(
    parameter: DitDahA1ChiRnfParameter,
    io: Interface[DitDahA1ChiRnfIO],
    mshr: MshrBank,
    snp: SnoopeeState,
    rxSnpBuf: RxChannelBuf,
    rxSnpLineTag: Referable[UInt],
    txInRun: Referable[Bool],
    rxInRun: Referable[Bool],
    syscoConnected: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): ReqAllocInfo =
    val p          = parameter.chi
    val homeNodeId = parameter.defaultHomeNodeId.U(p.nodeIdBits)

    val reqLineTag = io.cluster.req.bits.addr.asBits.bits(p.addrBits - 1, 6).asUInt
    val mshrSameLine = (0 until mshr.count).map { m =>
      mshr.activeVec(m) & (mshr.addr(m).asBits.bits(p.addrBits - 1, 6).asUInt === reqLineTag)
    }.reduce(_ | _)
    val snpSameLine = (snp.active & (snp.regLineTag === reqLineTag)) |
                      (rxSnpBuf.valid & (rxSnpLineTag === reqLineTag))

    val canAccept = txInRun & io.chi.txLinkActiveAck & io.linkEnable & rxInRun & io.chi.rxLinkActiveReq &
                    syscoConnected & mshr.anyFree & !mshrSameLine & !snpSameLine
    io.cluster.req.ready := canAccept
    val accept = io.cluster.req.valid & canAccept

    val cReq       = io.cluster.req.bits
    val cOp        = cReq.opcode
    val cIsRdSh    = cOp === CoherentReqOp.ReadShared.U(4)
    val cIsRdUn    = cOp === CoherentReqOp.ReadUnique.U(4)
    val cIsClUn    = cOp === CoherentReqOp.CleanUnique.U(4)
    val cIsWb      = cOp === CoherentReqOp.WriteBackFull.U(4)
    val cIsWrNoSnp = cOp === CoherentReqOp.WriteNoSnp.U(4)
    val cIsRdNoSnp = cOp === CoherentReqOp.ReadNoSnp.U(4)
    val cIsAtomic  = cOp === CoherentReqOp.Atomic.U(4)
    val cIsCmo     = cOp === CoherentReqOp.CmoCleanInv.U(4)
    val cIsWrUn    = cOp === CoherentReqOp.WriteUnique.U(4)

    val cAtomicKind      = cReq.atomicOp.asBits.bits(4, 3).asUInt
    val cAtomicSub       = cReq.atomicOp.asBits.bits(2, 0).asUInt
    val cAtomicIsStore   = cIsAtomic & (cAtomicKind === 1.U(2))
    val cAtomicIsSwap    = cIsAtomic & (cAtomicKind === 2.U(2))
    val cAtomicIsCompare = cIsAtomic & (cAtomicKind === 3.U(2))
    val cAtomicIsLoad    = cIsAtomic & (cAtomicKind === 0.U(2))

    val cAtomicChiOp = cAtomicIsStore.?(
      (ChiEReqOp.AtomicStoreAdd.U(7).asBits | (0.B(4) ## cAtomicSub.asBits)).asUInt,
      cAtomicIsSwap.?(
        ChiEReqOp.AtomicSwap.U(7),
        cAtomicIsCompare.?(
          ChiEReqOp.AtomicCompare.U(7),
          (ChiEReqOp.AtomicLoadAdd.U(7).asBits | (0.B(4) ## cAtomicSub.asBits)).asUInt
        )
      )
    )

    val cSizeClamped = (cIsRdSh | cIsRdUn | cIsClUn | cIsWb | cIsCmo).?(
      6.U(3),
      cAtomicIsCompare.?(
        (cReq.size === 0.U(3)).?(1.U(3), (cReq.size > 3.U(3)).?(3.U(3), cReq.size)),
        cIsAtomic.?(
          (cReq.size > 3.U(3)).?(3.U(3), cReq.size),
          (cReq.size > 6.U(3)).?(6.U(3), cReq.size)
        )
      )
    )
    val cIsFullSize = cSizeClamped === 6.U(3)

    val cChiOp = cIsRdSh.?(ChiEReqOp.ReadShared.U(7),
      cIsRdUn.?(ChiEReqOp.ReadUnique.U(7),
      cIsClUn.?(ChiEReqOp.CleanUnique.U(7),
      cIsWb.?(ChiEReqOp.WriteBackFull.U(7),
      cIsWrNoSnp.?(cIsFullSize.?(ChiEReqOp.WriteNoSnpFull.U(7), ChiEReqOp.WriteNoSnpPtl.U(7)),
      cIsRdNoSnp.?(ChiEReqOp.ReadNoSnp.U(7),
      cIsAtomic.?(cAtomicChiOp,
      cIsCmo.?(ChiEReqOp.CleanInvalid.U(7),
      cIsWrUn.?(cIsFullSize.?(ChiEReqOp.WriteUniqueFull.U(7), ChiEReqOp.WriteUniquePtl.U(7)),
        ChiEReqOp.ReadShared.U(7))))))))))

    val cMemAttr = (cIsRdSh | cIsRdUn | cIsClUn | cIsCmo).?(MemAttrNormalWbAlloc.U(4),
      (cIsWb | cIsWrUn).?(MemAttrNormalWbNoAlloc.U(4),
      (!cIsAtomic & (cReq.pbmt === 1.U(2))).?(MemAttrNormalNcEwa.U(4),
        MemAttrNormalNcNoEwa.U(4))))
    val cSnpAttr     = !(cIsRdNoSnp | cIsWrNoSnp)
    val cExpCompAck  = cIsRdSh | cIsRdUn | cIsClUn
    val cAlignedAddr = alignAddr(p.addrBits, cReq.addr, cSizeClamped)
    val cIsWrPtl     = (cIsWrNoSnp | cIsWrUn) & !cIsFullSize
    val cIsWrAny     = cIsWb | cIsWrNoSnp | cIsWrUn
    val cPriv        = cIsWb | cReq.privileged
    val cFetch       = !(cIsWrAny | cIsAtomic | cIsCmo) & cReq.fetch

    when(accept) {
      for m <- 0 until mshr.count do
        when(mshr.freeIdx === m.U(mshr.idxW)) {
          mshr.state(m)           := MSendReq.U(2)
          mshr.chiOp(m)           := cChiOp
          mshr.addr(m)            := cAlignedAddr
          mshr.size(m)            := cSizeClamped
          mshr.memAttr(m)         := cMemAttr
          mshr.snpAttr(m)         := cSnpAttr
          mshr.expCompAck(m)      := cExpCompAck
          mshr.isReadLine(m)      := cIsRdSh | cIsRdUn | (cIsRdNoSnp & cIsFullSize)
          mshr.isReadSub(m)       := cIsRdNoSnp & !cIsFullSize
          mshr.isWriteBack(m)     := cIsWb
          mshr.isWriteFull(m)     := (cIsWrNoSnp | cIsWrUn) & cIsFullSize
          mshr.isWritePtl(m)      := cIsWrPtl
          mshr.isAtomicLoad(m)    := cAtomicIsLoad | cAtomicIsSwap | cAtomicIsCompare
          mshr.isAtomicStore(m)   := cAtomicIsStore
          mshr.needsClusterRsp(m) := cIsClUn | cIsWb | cIsWrNoSnp | cIsWrUn | cIsCmo | cAtomicIsStore
          mshr.origTxnId(m)       := cReq.txnId
          mshr.isRetry(m)         := false.B
          mshr.pCrdType(m)        := 0.U(4)
          mshr.retrySrcId(m)      := 0.U(p.nodeIdBits)
          mshr.homeNid(m)         := homeNodeId
          mshr.dbid(m)            := 0.U(p.txnIdBits)
          mshr.resp(m)            := 0.U(3)
          mshr.fault(m)           := false.B
          mshr.gotResp(m)         := false.B
          mshr.gotDbid(m)         := false.B
          mshr.rdBeatMask(m)      := 0.U(mshr.lineBeats)
          mshr.wrBeatMask(m)      := cIsAtomic.?(1.U(mshr.lineBeats), 0.U(mshr.lineBeats))
          mshr.wrSentMask(m)      := 0.U(mshr.lineBeats)
          mshr.wbCancelled(m)     := false.B
          mshr.compAckPending(m)  := false.B
          mshr.clusterRspPend(m)  := false.B
          mshr.traceTag(m)        := false.B
          mshr.privileged(m)      := cPriv
          mshr.fetch(m)           := cFetch
          mshr.holdValid(m)       := false.B
          when(cIsAtomic) {
            val atomicBe = alignedWindowBe(p.beBits, cAlignedAddr, cSizeClamped)
            mshr.wrBe(m)(0)   := atomicBe
            mshr.wrData(m)(0) := maskDataByBe(p.dataBits, placeWordInBeat(p.dataBits, cAlignedAddr, cReq.data), atomicBe)
          }
        }
    }
    ReqAllocInfo(accept, mshr.freeIdx, cChiOp, cMemAttr, cSnpAttr, cExpCompAck, cIsWrAny, cIsWrPtl, cAlignedAddr, cSizeClamped, cPriv, cFetch)

  private def buildSnoopeeAndClusterOut(
    parameter: DitDahA1ChiRnfParameter,
    io: Interface[DitDahA1ChiRnfIO],
    mshr: MshrBank,
    snp: SnoopeeState,
    rxSnpBuf: RxChannelBuf,
    rxSnpUnpacked: Referable[ChiESnpFlit],
    rxSnpLineTag: Referable[UInt],
    rxSnpPop: Wire[Bool],
    reqAlloc: ReqAllocInfo
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Referable[Bool] =
    val p         = parameter.chi
    val link      = parameter.linkParameter
    val allBeatsU = ((1 << parameter.lineBeats) - 1).U(parameter.lineBeats)

    io.cluster.rspOut.ready := true.B

    val cDatOut   = io.cluster.datOut.bits
    val cDatIsSnp = (cDatOut.opcode === CoherentDatOp.SnpRespData.U(3)) |
                    (cDatOut.opcode === CoherentDatOp.CompDataFwd.U(3))
    val cDatIsWr  = (cDatOut.opcode === CoherentDatOp.CopyBackWrData.U(3)) |
                    (cDatOut.opcode === CoherentDatOp.NonCopyBackWrData.U(3))

    val activeWrHits = (0 until mshr.count).map { m =>
      val mNeedsWr = mshr.isWriteBack(m) | mshr.isWriteFull(m) | mshr.isWritePtl(m)
      mshr.activeVec(m) & mNeedsWr & (mshr.origTxnId(m) === cDatOut.txnId)
    }
    val hitActiveWr = activeWrHits.reduce(_ | _)
    val sameCycWrAccept = reqAlloc.accept & reqAlloc.isWrAny & (io.cluster.req.bits.txnId === cDatOut.txnId)

    val earlyMatchVec = (0 until mshr.earlyWrDepth).map(e => mshr.earlyWrValid(e) & (mshr.earlyWrTxnId(e) === cDatOut.txnId))
    val (hitEarlyWr, earlyMatchIdx) = selectFirst(earlyMatchVec, mshr.earlyWrIdxW)
    val earlyFreeVec = (0 until mshr.earlyWrDepth).map(e => !mshr.earlyWrValid(e))
    val (anyEarlyFree, earlyFreeIdx) = selectFirst(earlyFreeVec, mshr.earlyWrIdxW)

    // Class-2 sink: unconditionally ready so SnpRespData can never be HoL-blocked behind early write data
    io.cluster.datOut.ready := true.B
    val datOutFire = io.cluster.datOut.valid
    val earlyWrOverflow = datOutFire & cDatIsWr & !hitActiveWr & !sameCycWrAccept & !hitEarlyWr & !anyEarlyFree

    val cRspOut      = io.cluster.rspOut.bits
    val cRspOutIsSnp = (cRspOut.opcode === CoherentRspOp.SnpRespI.U(3)) |
                       (cRspOut.opcode === CoherentRspOp.SnpRespS.U(3)) |
                       (cRspOut.opcode === CoherentRspOp.SnpRespDirtyFwd.U(3))
    val snpRspOutNow = io.cluster.rspOut.valid & cRspOutIsSnp

    when(datOutFire & cDatIsSnp & (snp.state === SWaitCluster.U(3))) {
      for b <- 0 until mshr.lineBeats do
        when(cDatOut.beat === b.U(mshr.beatBits)) {
          snp.dataBuf(b) := cDatOut.data
        }
      snp.gotDat   := true.B
      snp.wasDirty := snp.wasDirty | cDatOut.dirty
      // Early DCT SSendFwd launch on final snoop data beat without waiting for trailing cluster.rspOut
      when(cDatOut.last & snp.regIsFwd & !snp.regIsNoDat) {
        snp.hit      := true.B
        snp.sendBeat := 0.U(mshr.beatBits)
        snp.state    := SSendFwd.U(3)
        when(!snpRspOutNow) {
          snp.ignoreTrailRsp := true.B
        }
      }
    }

    // Drain matching early write-data entry (and/or simultaneous cycle write-data) into newly allocated MSHR
    val reqEarlyMatchVec = (0 until mshr.earlyWrDepth).map(e => mshr.earlyWrValid(e) & (mshr.earlyWrTxnId(e) === io.cluster.req.bits.txnId))
    val (reqHitEarly, reqEarlyIdx) = selectFirst(reqEarlyMatchVec, mshr.earlyWrIdxW)
    when(reqAlloc.accept & reqAlloc.isWrAny) {
      val earlyMaskVal = Wire(UInt(mshr.lineBeats)); earlyMaskVal := 0.U(mshr.lineBeats)
      val earlyD = Seq.fill(mshr.lineBeats)(Wire(UInt(p.dataBits)))
      val earlyM = Seq.fill(mshr.lineBeats)(Wire(UInt(p.beBits)))
      for b <- 0 until mshr.lineBeats do { earlyD(b) := 0.U(p.dataBits); earlyM(b) := 0.U(p.beBits) }
      for e <- 0 until mshr.earlyWrDepth do
        when(reqHitEarly & (reqEarlyIdx === e.U(mshr.earlyWrIdxW))) {
          earlyMaskVal := mshr.earlyWrBeatMask(e)
          for b <- 0 until mshr.lineBeats do
            earlyD(b) := mshr.earlyWrData(e)(b)
            earlyM(b) := mshr.earlyWrMask(e)(b)
          mshr.earlyWrValid(e)    := false.B
          mshr.earlyWrBeatMask(e) := 0.U(mshr.lineBeats)
        }
      for m <- 0 until mshr.count do
        when(mshr.freeIdx === m.U(mshr.idxW)) {
          when(reqAlloc.isWrPtl) {
            val winBe = alignedWindowBe(p.beBits, reqAlloc.alignedAddr, reqAlloc.sizeClamped)
            when(datOutFire & cDatIsWr & sameCycWrAccept) {
              val ptlBe = (placeMaskInBeat(p.dataBits, reqAlloc.alignedAddr, cDatOut.mask.asBits.bits(7, 0).asUInt).asBits & winBe.asBits).asUInt
              val rawD  = placeWordInBeat(p.dataBits, reqAlloc.alignedAddr, cDatOut.data.asBits.bits(63, 0).asUInt)
              mshr.wrBe(m)(0)    := ptlBe
              mshr.wrData(m)(0)  := maskDataByBe(p.dataBits, rawD, ptlBe)
              mshr.wrBeatMask(m) := 1.U(mshr.lineBeats)
            }.otherwise {
              when(reqHitEarly) {
                val ptlBe = (placeMaskInBeat(p.dataBits, reqAlloc.alignedAddr, earlyM(0).asBits.bits(7, 0).asUInt).asBits & winBe.asBits).asUInt
                val rawD  = placeWordInBeat(p.dataBits, reqAlloc.alignedAddr, earlyD(0).asBits.bits(63, 0).asUInt)
                mshr.wrBe(m)(0)    := ptlBe
                mshr.wrData(m)(0)  := maskDataByBe(p.dataBits, rawD, ptlBe)
                mshr.wrBeatMask(m) := 1.U(mshr.lineBeats)
              }
            }
          }.otherwise {
            val curMask = Wire(UInt(mshr.lineBeats))
            curMask := reqHitEarly.?(earlyMaskVal, 0.U(mshr.lineBeats))
            when(reqHitEarly) {
              for b <- 0 until mshr.lineBeats do
                mshr.wrData(m)(b) := maskDataByBe(p.dataBits, earlyD(b), earlyM(b))
                mshr.wrBe(m)(b)   := earlyM(b)
            }
            when(datOutFire & cDatIsWr & sameCycWrAccept) {
              for b <- 0 until mshr.lineBeats do
                when(cDatOut.beat === b.U(mshr.beatBits)) {
                  mshr.wrData(m)(b) := maskDataByBe(p.dataBits, cDatOut.data, cDatOut.mask)
                  mshr.wrBe(m)(b)   := cDatOut.mask
                }
              val beatBit = oneHotBeat(mshr.lineBeats, mshr.beatBits, cDatOut.beat)
              mshr.wrBeatMask(m) := (curMask.asBits | beatBit.asBits).asUInt
            }.otherwise {
              mshr.wrBeatMask(m) := curMask
            }
          }
        }
    }

    when(datOutFire & cDatIsWr) {
      for m <- 0 until mshr.count do
        when(activeWrHits(m)) {
          when(mshr.isWritePtl(m)) {
            val winBe = alignedWindowBe(p.beBits, mshr.addr(m), mshr.size(m))
            val ptlBe = (placeMaskInBeat(p.dataBits, mshr.addr(m), cDatOut.mask.asBits.bits(7, 0).asUInt).asBits & winBe.asBits).asUInt
            val rawD  = placeWordInBeat(p.dataBits, mshr.addr(m), cDatOut.data.asBits.bits(63, 0).asUInt)
            mshr.wrBe(m)(0)    := ptlBe
            mshr.wrData(m)(0)  := maskDataByBe(p.dataBits, rawD, ptlBe)
            mshr.wrBeatMask(m) := 1.U(mshr.lineBeats)
          }.otherwise {
            for b <- 0 until mshr.lineBeats do
              when(cDatOut.beat === b.U(mshr.beatBits)) {
                mshr.wrData(m)(b)  := maskDataByBe(p.dataBits, cDatOut.data, cDatOut.mask)
                mshr.wrBe(m)(b)    := cDatOut.mask
                mshr.wrBeatMask(m) := (mshr.wrBeatMask(m).asBits | (1 << b).U(mshr.lineBeats).asBits).asUInt
              }
          }
        }
      when(!hitActiveWr & !sameCycWrAccept) {
        val targetEarlyIdx = hitEarlyWr.?(earlyMatchIdx, earlyFreeIdx)
        for e <- 0 until mshr.earlyWrDepth do
          when(targetEarlyIdx === e.U(mshr.earlyWrIdxW)) {
            mshr.earlyWrValid(e) := true.B
            mshr.earlyWrTxnId(e) := cDatOut.txnId
            for b <- 0 until mshr.lineBeats do
              when(cDatOut.beat === b.U(mshr.beatBits)) {
                mshr.earlyWrData(e)(b) := cDatOut.data
                mshr.earlyWrMask(e)(b) := cDatOut.mask
              }
            val beatBit = oneHotBeat(mshr.lineBeats, mshr.beatBits, cDatOut.beat)
            mshr.earlyWrBeatMask(e) := hitEarlyWr.?((mshr.earlyWrBeatMask(e).asBits | beatBit.asBits).asUInt, beatBit)
          }
      }
    }

    // Same-address Req-vs-Snp hazard rules (CHI-E Chapter 4)
    val rxSnpIsDvmOrStash = (rxSnpUnpacked.opcode === ChiESnpOp.SnpDVMOp.U(5)) |
                            (rxSnpUnpacked.opcode === ChiESnpOp.SnpStashUnique.U(5)) |
                            (rxSnpUnpacked.opcode === ChiESnpOp.SnpStashShared.U(5))
    val rxSnpNoCancelWb   = isNonCancelWbSnpOp(rxSnpUnpacked.opcode)

    val snpDeferHazard = (0 until mshr.count).map { m =>
      val sameLine    = mshr.activeVec(m) & (mshr.addr(m).asBits.bits(p.addrBits - 1, 6).asUInt === rxSnpLineTag)
      val waitCompAck = mshr.compAckPending(m) | (mshr.expCompAck(m) & mshr.gotResp(m))
      val waitWbDrain = mshr.isWriteBack(m) & mshr.gotDbid(m) & !mshr.wbCancelled(m)
      sameLine & (waitCompAck | waitWbDrain)
    }.reduce(_ | _) & !rxSnpIsDvmOrStash

    val snpWbHitVec = (0 until mshr.count).map { m =>
      val sameLine = mshr.activeVec(m) & (mshr.addr(m).asBits.bits(p.addrBits - 1, 6).asUInt === rxSnpLineTag)
      sameLine & mshr.isWriteBack(m) & !mshr.gotDbid(m) & !mshr.wbCancelled(m)
    }
    val (snpHitsPendingWbRaw, snpWbHitIdx) = selectFirst(snpWbHitVec, mshr.idxW)
    val snpHitsPendingWb = snpHitsPendingWbRaw & !rxSnpIsDvmOrStash
    val snpWbDataReady = Wire(Bool()); snpWbDataReady := false.B
    for m <- 0 until mshr.count do
      when(snpWbHitIdx === m.U(mshr.idxW)) {
        snpWbDataReady := mshr.wrBeatMask(m) === allBeatsU
      }

    val snpCanAccept = (snp.state === SIdle.U(3)) & !snp.ignoreTrailRsp & rxSnpBuf.valid & !snpDeferHazard &
                       (!snpHitsPendingWb | rxSnpNoCancelWb | snpWbDataReady)
    rxSnpPop := snpCanAccept

    when(snpCanAccept) {
      snp.reg      :<= rxSnpUnpacked
      snp.sendBeat := 0.U(mshr.beatBits)
      when(rxSnpIsDvmOrStash) {
        snp.hit      := false.B
        snp.wasDirty := false.B
        snp.gotDat   := false.B
        snp.fromWb   := false.B
        snp.state    := SSendRsp.U(3)
      }.otherwise {
        when(snpHitsPendingWb) {
          when(!rxSnpNoCancelWb) {
            for m <- 0 until mshr.count do
              when(snpWbHitIdx === m.U(mshr.idxW)) {
                mshr.wbCancelled(m) := true.B
                for b <- 0 until mshr.lineBeats do snp.dataBuf(b) := mshr.wrData(m)(b)
              }
          }
          snp.hit      := true.B
          snp.wasDirty := true.B
          snp.gotDat   := !rxSnpNoCancelWb
          snp.fromWb   := !rxSnpNoCancelWb
          when(isNoDataSnpOp(rxSnpUnpacked.opcode)) {
            snp.state := SSendRsp.U(3)
          }.otherwise {
            when(isFwdSnpOp(rxSnpUnpacked.opcode)) {
              snp.state := SSendFwd.U(3)
            }.otherwise {
              snp.state := SSendDat.U(3)
            }
          }
        }.otherwise {
          snp.hit      := false.B
          snp.wasDirty := false.B
          snp.gotDat   := false.B
          snp.fromWb   := false.B
          snp.state    := SProbeCluster.U(3)
        }
      }
    }

    val snpDirectProbe = snpCanAccept & !rxSnpIsDvmOrStash & !snpHitsPendingWb
    val snpDirectOp = isInvSnpOp(rxSnpUnpacked.opcode).?(
      (rxSnpUnpacked.opcode === ChiESnpOp.SnpCleanInvalid.U(5)).?(CoherentSnpOp.SnpCleanInvalid.U(3), CoherentSnpOp.SnpUnique.U(3)),
      isOnceSnpOp(rxSnpUnpacked.opcode).?(CoherentSnpOp.SnpOnce.U(3), CoherentSnpOp.SnpShared.U(3))
    )
    val snpDirectNoDat = isNoDataSnpOp(rxSnpUnpacked.opcode)
    val snpDirectRet = !snpDirectNoDat & (isFwdSnpOp(rxSnpUnpacked.opcode) | rxSnpUnpacked.retToSrc | isOnceSnpOp(rxSnpUnpacked.opcode))

    val clusterSnpOp = snp.regIsInv.?(
      (snp.reg.opcode === ChiESnpOp.SnpCleanInvalid.U(5)).?(CoherentSnpOp.SnpCleanInvalid.U(3), CoherentSnpOp.SnpUnique.U(3)),
      snp.regIsOnce.?(CoherentSnpOp.SnpOnce.U(3), CoherentSnpOp.SnpShared.U(3))
    )
    val snpIsStoredProbe = snp.state === SProbeCluster.U(3)
    io.cluster.snp.valid           := snpIsStoredProbe | snpDirectProbe
    io.cluster.snp.bits.opcode     := snpIsStoredProbe.?(clusterSnpOp, snpDirectOp)
    io.cluster.snp.bits.addr       := snpIsStoredProbe.?(
      (0.B(64 - p.addrBits) ## snp.reg.addr.asBits ## 0.B(3)).asUInt,
      (0.B(64 - p.addrBits) ## rxSnpUnpacked.addr.asBits ## 0.B(3)).asUInt
    )
    io.cluster.snp.bits.txnId      := 0.U(link.txnIdBits)
    io.cluster.snp.bits.srcId      := 0.U(link.nodeIdBits)
    io.cluster.snp.bits.dstId      := 0.U(link.nodeIdBits)
    io.cluster.snp.bits.fwdId      := 0.U(link.nodeIdBits)
    io.cluster.snp.bits.retToSrc   := snpIsStoredProbe.?(
      !snp.regIsNoDat & (snp.regIsFwd | snp.reg.retToSrc | snp.regIsOnce),
      snpDirectRet
    )
    io.cluster.snp.bits.invalidate := snpIsStoredProbe.?(snp.regIsInv, isInvSnpOp(rxSnpUnpacked.opcode))

    when(snpDirectProbe & io.cluster.snp.ready) {
      snp.state := SWaitCluster.U(3)
    }
    when(snpIsStoredProbe & io.cluster.snp.ready) {
      snp.state := SWaitCluster.U(3)
    }

    when(snp.ignoreTrailRsp & snpRspOutNow) {
      snp.ignoreTrailRsp := false.B
    }

    when((snp.state === SWaitCluster.U(3)) & snpRspOutNow & !(datOutFire & cDatIsSnp & cDatOut.last & snp.regIsFwd & !snp.regIsNoDat)) {
      val hitNow   = (cRspOut.opcode =/= CoherentRspOp.SnpRespI.U(3)) | snp.gotDat
      val dirtyNow = snp.wasDirty | cRspOut.dirty
      snp.hit      := hitNow
      snp.wasDirty := dirtyNow
      snp.sendBeat := 0.U(mshr.beatBits)
      when(snp.regIsNoDat) {
        snp.state := SSendRsp.U(3)
      }.otherwise {
        when(snp.regIsFwd & hitNow) {
          snp.state := SSendFwd.U(3)
        }.otherwise {
          when(!snp.regIsFwd & snp.gotDat) {
            snp.state := SSendDat.U(3)
          }.otherwise {
            snp.state := SSendRsp.U(3)
          }
        }
      }
    }
    earlyWrOverflow

  private def buildRxRspAndClusterRsp(
    parameter: DitDahA1ChiRnfParameter,
    io: Interface[DitDahA1ChiRnfIO],
    mshr: MshrBank,
    rxRspBuf: RxChannelBuf,
    rxRspPop: Wire[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): (Referable[Bool], Referable[Bool], Referable[Bool], Referable[UInt]) =
    val p        = parameter.chi
    val link     = parameter.linkParameter
    val myNodeId = parameter.nodeId.U(p.nodeIdBits)

    val rxRsp = ChiEFlitCodec.unpackRsp(p, rxRspBuf.headFlit)
    rxRspPop := rxRspBuf.valid

    val rxRspTgtMatch    = rxRsp.tgtId === myNodeId
    val rxRspTxnHiZero   = rxRsp.txnId.asBits.bits(p.txnIdBits - 1, mshr.idxW) === 0.B(p.txnIdBits - mshr.idxW)
    val rxRspIsComp      = rxRsp.opcode === ChiERspOp.Comp.U(5)
    val rxRspIsCompDbid  = rxRsp.opcode === ChiERspOp.CompDBIDResp.U(5)
    val rxRspIsDbid      = (rxRsp.opcode === ChiERspOp.DBIDResp.U(5)) | (rxRsp.opcode === ChiERspOp.DBIDRespOrd.U(5))
    val rxRspIsSepData   = rxRsp.opcode === ChiERspOp.RespSepData.U(5)
    val rxRspIsRetryAck  = rxRsp.opcode === ChiERspOp.RetryAck.U(5)
    val rxRspIsPCrdGrant = rxRsp.opcode === ChiERspOp.PCrdGrant.U(5)
    val rxRspFault       = rxRsp.respErr.asBits.bit(1)
    val rxRspMshrIdx     = rxRsp.txnId.asBits.bits(mshr.idxW - 1, 0).asUInt

    val pcrdWaitMatchVec = (0 until mshr.count).map { m =>
      (mshr.state(m) === MWaitPCrd.U(2)) & (mshr.pCrdType(m) === rxRsp.pCrdType) & (mshr.retrySrcId(m) === rxRsp.srcId)
    }
    val (anyPcrdWaitMatch, pcrdWaitIdx) = selectFirst(pcrdWaitMatchVec, mshr.idxW)

    val pcrdPoolMatchVec = (0 until mshr.pcrdPoolSize).map { k =>
      mshr.pcrdPoolValid(k) & (mshr.pcrdPoolType(k) === rxRsp.pCrdType) & (mshr.pcrdPoolSrc(k) === rxRsp.srcId)
    }
    val (anyPcrdPoolMatch, pcrdPoolMatchIdx) = selectFirst(pcrdPoolMatchVec, 1)
    val pcrdPoolFreeVec = (0 until mshr.pcrdPoolSize).map(k => !mshr.pcrdPoolValid(k))
    val (anyPcrdPoolFree, pcrdPoolFreeIdx) = selectFirst(pcrdPoolFreeVec, 1)

    when(rxRspBuf.valid & rxRspTgtMatch) {
      when(rxRspIsPCrdGrant) {
        when(anyPcrdWaitMatch) {
          for m <- 0 until mshr.count do
            when(pcrdWaitIdx === m.U(mshr.idxW)) {
              mshr.state(m)   := MSendReq.U(2)
              mshr.isRetry(m) := true.B
            }
        }.otherwise {
          when(anyPcrdPoolFree) {
            for k <- 0 until mshr.pcrdPoolSize do
              when(pcrdPoolFreeIdx === k.U(1)) {
                mshr.pcrdPoolValid(k) := true.B
                mshr.pcrdPoolType(k)  := rxRsp.pCrdType
                mshr.pcrdPoolSrc(k)   := rxRsp.srcId
              }
          }
        }
      }.otherwise {
        when(rxRspTxnHiZero) {
          for m <- 0 until mshr.count do
            val mNoPriorRsp = !mshr.gotResp(m) & !mshr.gotDbid(m) & !mshr.compAckPending(m) &
                              (mshr.rdBeatMask(m) === 0.U(mshr.lineBeats)) & !mshr.holdValid(m)
            val mIsWrite = mshr.isWriteBack(m) | mshr.isWriteFull(m) | mshr.isWritePtl(m) |
                           mshr.isAtomicLoad(m) | mshr.isAtomicStore(m)
            when((mshr.state(m) === MActive.U(2)) & (rxRspMshrIdx === m.U(mshr.idxW))) {
              when(rxRspIsRetryAck & mNoPriorRsp) {
                mshr.pCrdType(m)   := rxRsp.pCrdType
                mshr.retrySrcId(m) := rxRsp.srcId
                when(anyPcrdPoolMatch) {
                  mshr.state(m)   := MSendReq.U(2)
                  mshr.isRetry(m) := true.B
                  for k <- 0 until mshr.pcrdPoolSize do
                    when(pcrdPoolMatchIdx === k.U(1)) { mshr.pcrdPoolValid(k) := false.B }
                }.otherwise {
                  mshr.state(m) := MWaitPCrd.U(2)
                }
              }.otherwise {
                when(rxRspIsCompDbid & mIsWrite & !mshr.gotDbid(m)) {
                  mshr.gotDbid(m)  := true.B
                  mshr.gotResp(m)  := true.B
                  mshr.dbid(m)     := rxRsp.dbid
                  mshr.homeNid(m)  := rxRsp.srcId
                  mshr.resp(m)     := rxRsp.resp
                  mshr.fault(m)    := mshr.fault(m) | rxRspFault
                  mshr.traceTag(m) := mshr.traceTag(m) | rxRsp.traceTag
                }.otherwise {
                  when(rxRspIsDbid & mIsWrite & !mshr.gotDbid(m)) {
                    mshr.gotDbid(m)  := true.B
                    mshr.dbid(m)     := rxRsp.dbid
                    mshr.homeNid(m)  := rxRsp.srcId
                    mshr.traceTag(m) := mshr.traceTag(m) | rxRsp.traceTag
                  }.otherwise {
                    when(rxRspIsComp & !mshr.gotResp(m) & !mshr.compAckPending(m) & !mshr.isReadLine(m) & !mshr.isReadSub(m) & !mshr.isAtomicLoad(m)) {
                      mshr.gotResp(m)  := true.B
                      when(!mIsWrite) {
                        mshr.homeNid(m) := rxRsp.srcId
                        mshr.dbid(m)    := rxRsp.dbid
                      }
                      mshr.resp(m)     := rxRsp.resp
                      mshr.fault(m)    := mshr.fault(m) | rxRspFault
                      mshr.traceTag(m) := mshr.traceTag(m) | rxRsp.traceTag
                      when(mshr.needsClusterRsp(m) & !mIsWrite) {
                        mshr.clusterRspPend(m) := true.B
                      }
                      when(mshr.expCompAck(m)) {
                        mshr.compAckPending(m) := true.B
                      }
                    }.otherwise {
                      when(rxRspIsSepData & (mshr.isReadLine(m) | mshr.isReadSub(m)) & !mshr.gotResp(m)) {
                        mshr.gotResp(m)  := true.B
                        mshr.homeNid(m)  := rxRsp.srcId
                        mshr.dbid(m)     := rxRsp.dbid
                        mshr.resp(m)     := rxRsp.resp
                        mshr.fault(m)    := mshr.fault(m) | rxRspFault
                        mshr.traceTag(m) := mshr.traceTag(m) | rxRsp.traceTag
                      }
                    }
                  }
                }
              }
            }
        }
      }
    }

    val rspInLock     = RegInit(false.B)
    val rspInLockIdx  = RegInit(0.U(mshr.idxW))
    val rspInLockBits = Reg(new CoherentRsp(link))

    val cRspPendVec = (0 until mshr.count).map(m => (mshr.state(m) === MActive.U(2)) & mshr.clusterRspPend(m))
    val (anyClusterRspPend, clusterRspIdx) = selectFirst(cRspPendVec, mshr.idxW)

    // 0-cycle direct cluster.rspIn bypass for non-write Comp (CleanUnique / CMO) when unlocked and no queued rspIn pending
    val directCompHitVec = (0 until mshr.count).map { m =>
      val mIsWr = mshr.isWriteBack(m) | mshr.isWriteFull(m) | mshr.isWritePtl(m) | mshr.isAtomicLoad(m) | mshr.isAtomicStore(m)
      rxRspBuf.valid & rxRspTgtMatch & !rxRspIsPCrdGrant & rxRspTxnHiZero & rxRspIsComp &
      (mshr.state(m) === MActive.U(2)) & (rxRspMshrIdx === m.U(mshr.idxW)) &
      !mshr.gotResp(m) & !mshr.compAckPending(m) & !mshr.isReadLine(m) & !mshr.isReadSub(m) &
      !mIsWr & mshr.needsClusterRsp(m)
    }
    val anyDirectCompHit = !rspInLock & !anyClusterRspPend & directCompHitVec.reduce(_ | _)
    val directCompTxnId  = Wire(UInt(link.txnIdBits)); directCompTxnId := 0.U(link.txnIdBits)
    val directCompFault  = Wire(Bool()); directCompFault := rxRspFault
    val directCompExcl   = (rxRsp.resp === ChiEResp.CompUC.U(3)) | (rxRsp.resp === ChiEResp.CompUD_PD.U(3))
    for m <- 0 until mshr.count do
      when(rxRspMshrIdx === m.U(mshr.idxW)) {
        directCompTxnId := mshr.origTxnId(m)
        directCompFault := mshr.fault(m) | rxRspFault
      }

    val cRspTxnId = Wire(UInt(link.txnIdBits)); cRspTxnId := 0.U(link.txnIdBits)
    val cRspFault = Wire(Bool()); cRspFault := false.B
    val cRspExcl  = Wire(Bool()); cRspExcl := false.B
    val cRspIsWr  = Wire(Bool()); cRspIsWr := false.B
    for m <- 0 until mshr.count do
      when(clusterRspIdx === m.U(mshr.idxW)) {
        cRspTxnId := mshr.origTxnId(m)
        cRspFault := mshr.fault(m)
        cRspExcl  := (mshr.resp(m) === ChiEResp.CompUC.U(3)) | (mshr.resp(m) === ChiEResp.CompUD_PD.U(3))
        cRspIsWr  := mshr.isWriteBack(m) | mshr.isWriteFull(m) | mshr.isWritePtl(m) | mshr.isAtomicStore(m)
      }

    val nextRspInValid = anyClusterRspPend | anyDirectCompHit
    val nextRspInBits  = Wire(new CoherentRsp(link))
    nextRspInBits.opcode      := anyClusterRspPend.?(cRspIsWr.?(CoherentRspOp.WriteResp.U(3), CoherentRspOp.Comp.U(3)), CoherentRspOp.Comp.U(3))
    nextRspInBits.txnId       := anyClusterRspPend.?(cRspTxnId, directCompTxnId)
    nextRspInBits.srcId       := 0.U(link.nodeIdBits)
    nextRspInBits.dstId       := 0.U(link.nodeIdBits)
    nextRspInBits.fault       := anyClusterRspPend.?(cRspFault, directCompFault)
    nextRspInBits.exclusiveOk := anyClusterRspPend.?(cRspExcl, directCompExcl)
    nextRspInBits.dirty       := false.B
    val nextRspInIdx = anyClusterRspPend.?(clusterRspIdx, rxRspMshrIdx)

    io.cluster.rspIn.valid := rspInLock | nextRspInValid
    io.cluster.rspIn.bits  :<= rspInLock.?(rspInLockBits, nextRspInBits)

    when(!rspInLock & nextRspInValid & !io.cluster.rspIn.ready) {
      rspInLock     := true.B
      rspInLockIdx  := nextRspInIdx
      rspInLockBits :<= nextRspInBits
    }
    when(rspInLock & io.cluster.rspIn.ready) {
      rspInLock := false.B
    }

    val rspInFireAny = (rspInLock | nextRspInValid) & io.cluster.rspIn.ready
    val rspInFireIdx = rspInLock.?(rspInLockIdx, nextRspInIdx)
    when(rspInFireAny) {
      for m <- 0 until mshr.count do
        when((rspInFireIdx === m.U(mshr.idxW)) & (mshr.state(m) === MActive.U(2)) & (!rspInLock | mshr.clusterRspPend(m))) {
          mshr.clusterRspPend(m) := false.B
          when(!mshr.expCompAck(m)) {
            mshr.state(m) := MIdle.U(2)
          }
        }
    }

    (rxRspIsDbid, rxRspIsComp, rspInFireAny, rspInFireIdx)

  private def buildRxDatAndClusterDat(
    parameter: DitDahA1ChiRnfParameter,
    io: Interface[DitDahA1ChiRnfIO],
    mshr: MshrBank,
    rxDatBuf: RxChannelBuf,
    rxDatPop: Wire[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): (
    Referable[Bool], Referable[UInt], Referable[Bool], Referable[Bool],
    Referable[UInt], Referable[UInt], Referable[UInt]
  ) =
    val p         = parameter.chi
    val link      = parameter.linkParameter
    val allBeatsU = ((1 << parameter.lineBeats) - 1).U(parameter.lineBeats)
    val myNodeId  = parameter.nodeId.U(p.nodeIdBits)

    val rxDat          = ChiEFlitCodec.unpackDat(p, rxDatBuf.headFlit)
    val rxDatTgtMatch  = rxDat.tgtId === myNodeId
    val rxDatTxnHiZero = rxDat.txnId.asBits.bits(p.txnIdBits - 1, mshr.idxW) === 0.B(p.txnIdBits - mshr.idxW)
    val rxDatIsComp    = rxDat.opcode === ChiEDatOp.CompData.U(4)
    val rxDatIsSep     = rxDat.opcode === ChiEDatOp.DataSepResp.U(4)
    val rxDatValidOp   = (rxDatIsComp | rxDatIsSep) & rxDatTgtMatch & rxDatTxnHiZero
    val rxDatMshrIdx   = rxDat.txnId.asBits.bits(mshr.idxW - 1, 0).asUInt
    val rxDatBeat      = dataIdToBeat(p.dataBits, mshr.beatBits, rxDat.dataId)
    val rxDatFault     = rxDat.respErr.asBits.bit(1)

    val holdReadyVec = (0 until mshr.count).map(m => (mshr.state(m) === MActive.U(2)) & mshr.holdValid(m) & mshr.gotResp(m))
    val (anyHoldReady, holdReadyIdx) = selectFirst(holdReadyVec, mshr.idxW)

    val subOffW         = Integer.numberOfTrailingZeros(p.dataBits / 8)
    val rxDatIsSubLine  = Wire(Bool()); rxDatIsSubLine := false.B
    val rxDatOrigTxnId  = Wire(UInt(link.txnIdBits)); rxDatOrigTxnId := 0.U(link.txnIdBits)
    val rxDatAddrOff    = Wire(UInt(subOffW)); rxDatAddrOff := 0.U(subOffW)
    val rxDatSize       = Wire(UInt(3)); rxDatSize := 3.U(3)
    val rxDatCurMask    = Wire(UInt(mshr.lineBeats)); rxDatCurMask := 0.U(mshr.lineBeats)
    val rxDatGotResp    = Wire(Bool()); rxDatGotResp := false.B
    val rxDatSavedResp  = Wire(UInt(3)); rxDatSavedResp := 0.U(3)
    val rxDatSavedFault = Wire(Bool()); rxDatSavedFault := false.B
    val rxDatMshrActive = Wire(Bool()); rxDatMshrActive := false.B
    for m <- 0 until mshr.count do
      when(rxDatMshrIdx === m.U(mshr.idxW)) {
        val mExpectsDat = mshr.isReadLine(m) | mshr.isReadSub(m) | mshr.isAtomicLoad(m)
        rxDatIsSubLine  := mshr.isReadSub(m) | mshr.isAtomicLoad(m)
        rxDatOrigTxnId  := mshr.origTxnId(m)
        rxDatAddrOff    := mshr.addr(m).asBits.bits(subOffW - 1, 0).asUInt
        rxDatSize       := mshr.size(m)
        rxDatCurMask    := mshr.rdBeatMask(m)
        rxDatGotResp    := mshr.gotResp(m)
        rxDatSavedResp  := mshr.resp(m)
        rxDatSavedFault := mshr.fault(m)
        rxDatMshrActive := (mshr.state(m) === MActive.U(2)) & mExpectsDat &
                           !mshr.compAckPending(m) & !mshr.holdValid(m) & (mshr.rdBeatMask(m) =/= allBeatsU)
      }

    val rxDatBeatBit     = oneHotBeat(mshr.lineBeats, mshr.beatBits, rxDatBeat)
    val rxDatNextMask    = (rxDatCurMask.asBits | rxDatBeatBit.asBits).asUInt
    val rxDatIsFinalBeat = rxDatIsSubLine | (rxDatNextMask === allBeatsU)
    val rxDatShouldHold  = rxDatBuf.valid & rxDatIsSep & rxDatMshrActive & rxDatIsFinalBeat & !rxDatGotResp
    val rxDatDropInvalid = rxDatBuf.valid & (!rxDatValidOp | !rxDatMshrActive)
    val rxDatCanFwdNow   = !anyHoldReady & rxDatBuf.valid & rxDatValidOp & rxDatMshrActive & !rxDatShouldHold

    val holdOrigTxnId = Wire(UInt(link.txnIdBits)); holdOrigTxnId := 0.U(link.txnIdBits)
    val holdAddrOff   = Wire(UInt(subOffW)); holdAddrOff := 0.U(subOffW)
    val holdSize      = Wire(UInt(3)); holdSize := 3.U(3)
    val holdIsSub     = Wire(Bool()); holdIsSub := false.B
    val holdBeatVal   = Wire(UInt(mshr.beatBits)); holdBeatVal := 0.U(mshr.beatBits)
    val holdDataVal   = Wire(UInt(p.dataBits)); holdDataVal := 0.U(p.dataBits)
    val holdBeVal     = Wire(UInt(p.beBits)); holdBeVal := 0.U(p.beBits)
    val holdRespVal   = Wire(UInt(3)); holdRespVal := 0.U(3)
    val holdFaultVal  = Wire(Bool()); holdFaultVal := false.B
    for m <- 0 until mshr.count do
      when(holdReadyIdx === m.U(mshr.idxW)) {
        holdOrigTxnId := mshr.origTxnId(m)
        holdAddrOff   := mshr.addr(m).asBits.bits(subOffW - 1, 0).asUInt
        holdSize      := mshr.size(m)
        holdIsSub     := mshr.isReadSub(m) | mshr.isAtomicLoad(m)
        holdBeatVal   := mshr.holdBeat(m)
        holdDataVal   := mshr.holdData(m)
        holdBeVal     := mshr.holdBe(m)
        holdRespVal   := mshr.resp(m)
        holdFaultVal  := mshr.fault(m)
      }

    val fwdRespCode = rxDatIsComp.?(rxDat.resp, rxDatSavedResp)
    val fwdDirty    = (fwdRespCode === ChiEResp.CompUD_PD.U(3)) | (fwdRespCode === ChiEResp.CompSD_PD.U(3))
    val fwdExcl     = (fwdRespCode === ChiEResp.CompUC.U(3)) | (fwdRespCode === ChiEResp.CompUD_PD.U(3))
    val holdDirty   = (holdRespVal === ChiEResp.CompUD_PD.U(3)) | (holdRespVal === ChiEResp.CompSD_PD.U(3))
    val holdExcl    = (holdRespVal === ChiEResp.CompUC.U(3)) | (holdRespVal === ChiEResp.CompUD_PD.U(3))

    val rxDatSubData = (0.B(p.dataBits - 64) ## extractWordFromBeat(p.dataBits, rxDatAddrOff, rxDatSize, rxDat.data).asBits).asUInt
    val holdSubData  = (0.B(p.dataBits - 64) ## extractWordFromBeat(p.dataBits, holdAddrOff, holdSize, holdDataVal).asBits).asUInt

    val datInLock     = RegInit(false.B)
    val datInLockHold = RegInit(false.B)
    val datInLockIdx  = RegInit(0.U(mshr.idxW))
    val datInLockBits = Reg(new CoherentDat(link))

    val nextDatInValid = anyHoldReady | rxDatCanFwdNow
    val nextDatInBits  = Wire(new CoherentDat(link))
    nextDatInBits.opcode      := CoherentDatOp.CompData.U(3)
    nextDatInBits.txnId       := anyHoldReady.?(holdOrigTxnId, rxDatOrigTxnId)
    nextDatInBits.srcId       := 0.U(link.nodeIdBits)
    nextDatInBits.dstId       := 0.U(link.nodeIdBits)
    nextDatInBits.beat        := anyHoldReady.?(holdIsSub.?(0.U(mshr.beatBits), holdBeatVal), rxDatIsSubLine.?(0.U(mshr.beatBits), rxDatBeat))
    nextDatInBits.last        := anyHoldReady.?(true.B, rxDatIsFinalBeat)
    nextDatInBits.data        := anyHoldReady.?(holdIsSub.?(holdSubData, holdDataVal), rxDatIsSubLine.?(rxDatSubData, rxDat.data))
    nextDatInBits.mask        := anyHoldReady.?(holdBeVal, rxDat.be)
    nextDatInBits.dirty       := anyHoldReady.?(holdDirty, fwdDirty)
    nextDatInBits.fault       := anyHoldReady.?(holdFaultVal, rxDatSavedFault | rxDatFault)
    nextDatInBits.exclusiveOk := anyHoldReady.?(holdExcl, fwdExcl)

    io.cluster.datIn.valid := datInLock | nextDatInValid
    io.cluster.datIn.bits  :<= datInLock.?(datInLockBits, nextDatInBits)

    when(!datInLock & nextDatInValid & !io.cluster.datIn.ready) {
      datInLock     := true.B
      datInLockHold := anyHoldReady
      datInLockIdx  := anyHoldReady.?(holdReadyIdx, rxDatMshrIdx)
      datInLockBits :<= nextDatInBits
    }
    when(datInLock & io.cluster.datIn.ready) {
      datInLock := false.B
    }

    val holdFire       = (datInLock.?(datInLockHold, anyHoldReady)) & io.cluster.datIn.ready
    val holdFireIdx    = datInLock.?(datInLockIdx, holdReadyIdx)
    val rxDatFwdFire   = (datInLock.?(!datInLockHold & rxDatBuf.valid & rxDatValidOp & rxDatMshrActive, rxDatCanFwdNow)) & io.cluster.datIn.ready
    val rxDatHoldAllow = !datInLock & rxDatShouldHold
    val rxDatDropAllow = !datInLock & rxDatDropInvalid
    rxDatPop := rxDatDropAllow | rxDatHoldAllow | rxDatFwdFire

    when(holdFire) {
      for m <- 0 until mshr.count do
        when((holdFireIdx === m.U(mshr.idxW)) & (mshr.state(m) === MActive.U(2)) & mshr.holdValid(m)) {
          mshr.holdValid(m)  := false.B
          mshr.rdBeatMask(m) := allBeatsU
          when(mshr.expCompAck(m)) { mshr.compAckPending(m) := true.B }
        }
    }

    when(rxDatHoldAllow) {
      for m <- 0 until mshr.count do
        when(rxDatMshrIdx === m.U(mshr.idxW)) {
          mshr.holdValid(m) := true.B
          mshr.holdBeat(m)  := rxDatBeat
          mshr.holdData(m)  := rxDat.data
          mshr.holdBe(m)    := rxDat.be
          mshr.fault(m)     := mshr.fault(m) | rxDatFault
          mshr.traceTag(m)  := mshr.traceTag(m) | rxDat.traceTag
        }
    }

    when(rxDatFwdFire) {
      for m <- 0 until mshr.count do
        when(rxDatMshrIdx === m.U(mshr.idxW)) {
          mshr.rdBeatMask(m) := rxDatIsSubLine.?(allBeatsU, rxDatNextMask)
          mshr.fault(m)      := mshr.fault(m) | rxDatFault
          mshr.traceTag(m)   := mshr.traceTag(m) | rxDat.traceTag
          when(rxDatIsComp) {
            when(mshr.expCompAck(m)) {
              mshr.homeNid(m) := rxDat.homeNid
              mshr.dbid(m)    := rxDat.dbid
            }
            mshr.resp(m)    := rxDat.resp
            when(rxDatIsFinalBeat) {
              mshr.gotResp(m) := true.B
              when(mshr.expCompAck(m)) { mshr.compAckPending(m) := true.B }
            }
          }.otherwise {
            when(rxDatIsFinalBeat & mshr.expCompAck(m)) {
              mshr.compAckPending(m) := true.B
            }
          }
        }
    }

    (rxDatFwdFire, rxDatMshrIdx, rxDatIsComp, rxDatIsFinalBeat, rxDat.homeNid, rxDat.dbid, rxDat.srcId)

  private def buildTxSchedulers(
    parameter: DitDahA1ChiRnfParameter,
    io: Interface[DitDahA1ChiRnfIO],
    mshr: MshrBank,
    snp: SnoopeeState,
    tx: TxChannelRegs,
    txInRun: Referable[Bool],
    txInDeac: Referable[Bool],
    clusterRspFire: Referable[Bool],
    clusterRspIdx: Referable[UInt],
    reqAlloc: ReqAllocInfo
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): (
    Referable[Bool], Referable[UInt], Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[UInt]
  ) =
    val p          = parameter.chi
    val allBeatsU  = ((1 << parameter.lineBeats) - 1).U(parameter.lineBeats)
    val fullBeU    = ((BigInt(1) << p.beBits) - 1).U(p.beBits)
    val myNodeId   = parameter.nodeId.U(p.nodeIdBits)
    val homeNodeId = parameter.defaultHomeNodeId.U(p.nodeIdBits)

    // TXREQ (with 0-cycle direct launch when no queued MSendReq is pending)
    val txReqRr = RegInit(0.U(mshr.idxW))
    val reqSendVec = (0 until mshr.count).map(m => mshr.state(m) === MSendReq.U(2))
    val (anyReqSend, reqSendIdx) = selectRR(reqSendVec, txReqRr, mshr.idxW)
    val fastReqLaunch   = reqAlloc.accept & !anyReqSend
    val txReqHasCredit  = tx.reqCred =/= 0.U(5)
    val txReqSendNormal = txInRun & tx.reqPendReg & txReqHasCredit & (anyReqSend | fastReqLaunch)
    val txReqSendReturn = txInDeac & io.chi.txLinkActiveAck & tx.reqPendReg & txReqHasCredit
    val txReqFire       = txReqSendNormal | txReqSendReturn

    val reqFlit = Wire(new ChiEReqFlit(p))
    reqFlit.qos           := 0.U(4)
    reqFlit.tgtId         := homeNodeId
    reqFlit.srcId         := myNodeId
    reqFlit.txnId         := (0.B(p.txnIdBits - mshr.idxW) ## anyReqSend.?(reqSendIdx, reqAlloc.allocIdx).asBits).asUInt
    reqFlit.returnNid     := 0.U(p.nodeIdBits)
    reqFlit.stashNidValid := false.B
    reqFlit.returnTxnId   := 0.U(p.txnIdBits)
    reqFlit.opcode        := reqAlloc.chiOp
    reqFlit.size          := reqAlloc.sizeClamped
    reqFlit.addr          := reqAlloc.alignedAddr
    reqFlit.ns            := parameter.axiNonSecure.B
    reqFlit.likelyShared  := false.B
    reqFlit.allowRetry    := true.B
    reqFlit.order         := ChiEOrder.NoOrder.U(2)
    reqFlit.pCrdType      := 0.U(4)
    reqFlit.memAttr       := reqAlloc.memAttr
    reqFlit.snpAttr       := reqAlloc.snpAttr
    reqFlit.lpid          := 0.U(5)
    reqFlit.groupIdExt    := 0.U(3)
    reqFlit.excl          := false.B
    reqFlit.expCompAck    := reqAlloc.expCompAck
    reqFlit.tagOp         := 0.U(2)
    reqFlit.traceTag      := false.B
    reqFlit.rsvdc.foreach(_ := (0.B(p.reqRsvdcBits - 2) ## reqAlloc.fetch.asBits ## reqAlloc.privileged.asBits).asUInt)

    when(anyReqSend) {
      for m <- 0 until mshr.count do
        when(reqSendIdx === m.U(mshr.idxW)) {
          reqFlit.opcode     := mshr.chiOp(m)
          reqFlit.size       := mshr.size(m)
          reqFlit.addr       := mshr.addr(m)
          reqFlit.allowRetry := !mshr.isRetry(m)
          reqFlit.pCrdType   := mshr.isRetry(m).?(mshr.pCrdType(m), 0.U(4))
          reqFlit.memAttr    := mshr.memAttr(m)
          reqFlit.snpAttr    := mshr.snpAttr(m)
          reqFlit.expCompAck := mshr.expCompAck(m)
          reqFlit.rsvdc.foreach(_ := (0.B(p.reqRsvdcBits - 2) ## mshr.fetch(m).asBits ## mshr.privileged(m).asBits).asUInt)
        }
    }

    val txReqCredNext = subW(5, addW(5, tx.reqCred, boolToU5(io.chi.txReq.lcrdv)), boolToU5(txReqFire))
    tx.reqCred    := txReqCredNext
    tx.reqPendReg := txInRun | (txInDeac & io.chi.txLinkActiveAck & ((txReqCredNext =/= 0.U(5)) | io.chi.txReq.lcrdv))
    tx.reqVReg    := txReqFire
    when(txReqSendNormal) {
      val launchIdx = anyReqSend.?(reqSendIdx, reqAlloc.allocIdx)
      tx.reqFlitReg := ChiEFlitCodec.packReq(p, reqFlit)
      txReqRr       := incWrap(mshr.idxW, mshr.count, launchIdx)
      for m <- 0 until mshr.count do
        when(launchIdx === m.U(mshr.idxW)) { mshr.state(m) := MActive.U(2) }
    }.otherwise {
      when(txReqSendReturn) { tx.reqFlitReg := 0.U(p.reqFlitBits) }
    }

    // TXRSP (CompAck > SnpResp/SnpRespFwded + LCrdReturn)
    val compAckVec = (0 until mshr.count).map { m =>
      (mshr.state(m) === MActive.U(2)) & mshr.compAckPending(m) & !mshr.clusterRspPend(m)
    }
    val (anyCompAck, compAckIdx) = selectFirst(compAckVec, mshr.idxW)
    val snpWantsRsp     = snp.state === SSendRsp.U(3)
    val txRspHasCredit  = tx.rspCred =/= 0.U(5)
    val txRspSendAck    = txInRun & tx.rspPendReg & txRspHasCredit & anyCompAck
    val txRspSendSnp    = txInRun & tx.rspPendReg & txRspHasCredit & !anyCompAck & snpWantsRsp
    val txRspSendReturn = txInDeac & io.chi.txLinkActiveAck & tx.rspPendReg & txRspHasCredit
    val txRspFire       = txRspSendAck | txRspSendSnp | txRspSendReturn

    val rspFlit = Wire(new ChiERspFlit(p))
    rspFlit.qos      := 0.U(4)
    rspFlit.tgtId    := homeNodeId
    rspFlit.srcId    := myNodeId
    rspFlit.txnId    := 0.U(p.txnIdBits)
    rspFlit.opcode   := ChiERspOp.RespLCrdReturn.U(5)
    rspFlit.respErr  := ChiEResp.ErrOK.U(2)
    rspFlit.resp     := 0.U(3)
    rspFlit.fwdState := 0.U(3)
    rspFlit.cBusy    := 0.U(3)
    rspFlit.dbid     := 0.U(p.txnIdBits)
    rspFlit.pCrdType := 0.U(4)
    rspFlit.tagOp    := 0.U(2)
    rspFlit.traceTag := false.B

    when(txRspSendAck) {
      rspFlit.opcode := ChiERspOp.CompAck.U(5)
      for m <- 0 until mshr.count do
        when(compAckIdx === m.U(mshr.idxW)) {
          rspFlit.tgtId    := mshr.homeNid(m)
          rspFlit.txnId    := mshr.dbid(m)
          rspFlit.traceTag := mshr.traceTag(m)
        }
    }.otherwise {
      when(txRspSendSnp) {
        val isFwded = snp.regIsFwd & snp.hit & !snp.regIsNoDat
        rspFlit.qos      := snp.reg.qos
        rspFlit.tgtId    := snp.reg.srcId
        rspFlit.txnId    := snp.reg.txnId
        rspFlit.opcode   := isFwded.?(ChiERspOp.SnpRespFwded.U(5), ChiERspOp.SnpResp.U(5))
        rspFlit.resp     := snp.finalResp
        rspFlit.fwdState := isFwded.?(snp.dctFwdState, 0.U(3))
        rspFlit.traceTag := snp.reg.traceTag
      }
    }

    val txRspCredNext = subW(5, addW(5, tx.rspCred, boolToU5(io.chi.txRsp.lcrdv)), boolToU5(txRspFire))
    tx.rspCred    := txRspCredNext
    tx.rspPendReg := txInRun | (txInDeac & io.chi.txLinkActiveAck & ((txRspCredNext =/= 0.U(5)) | io.chi.txRsp.lcrdv))
    tx.rspVReg    := txRspFire
    when(txRspSendAck | txRspSendSnp) {
      tx.rspFlitReg := ChiEFlitCodec.packRsp(p, rspFlit)
    }.otherwise {
      when(txRspSendReturn) { tx.rspFlitReg := 0.U(p.rspFlitBits) }
    }

    when(txRspSendAck) {
      for m <- 0 until mshr.count do
        when(compAckIdx === m.U(mshr.idxW)) {
          mshr.compAckPending(m) := false.B
          mshr.state(m)          := MIdle.U(2)
        }
    }
    when(txRspSendSnp) { snp.state := SIdle.U(3) }

    // TXDAT (Frame-locked: DCT CompData / SnpRespData* > WrData + LCrdReturn)
    val snpWantsDat = (snp.state === SSendFwd.U(3)) | (snp.state === SSendDat.U(3))
    val mWrReadyVec = (0 until mshr.count).map { m =>
      val isFullWr = mshr.isWriteBack(m) | mshr.isWriteFull(m)
      val isPtlWr  = mshr.isWritePtl(m) | mshr.isAtomicLoad(m) | mshr.isAtomicStore(m)
      val dataReady = (mshr.isWriteBack(m) & mshr.wbCancelled(m)) |
                      (isFullWr & (mshr.wrBeatMask(m) === allBeatsU)) |
                      (isPtlWr & mshr.wrBeatMask(m).asBits.bit(0))
      val notAllSent = isFullWr.?(mshr.wrSentMask(m) =/= allBeatsU, !mshr.wrSentMask(m).asBits.bit(0))
      (mshr.state(m) === MActive.U(2)) & mshr.gotDbid(m) & dataReady & notAllSent
    }
    val (anyWrDatReady, rawWrDatIdx) = selectFirst(mWrReadyVec, mshr.idxW)

    val selSnpDat = tx.datLock.?(tx.datLockSnp & snpWantsDat, snpWantsDat)
    val wrDatIdx  = tx.datLock.?(tx.datLockIdx, rawWrDatIdx)
    val selWrDat  = tx.datLock.?(
      !tx.datLockSnp & (0 until mshr.count).map(m => (tx.datLockIdx === m.U(mshr.idxW)) & mWrReadyVec(m)).reduce(_ | _),
      !snpWantsDat & anyWrDatReady
    )

    val txDatHasCredit  = tx.datCred =/= 0.U(5)
    val txDatSendSnp    = txInRun & tx.datPendReg & txDatHasCredit & selSnpDat
    val txDatSendWr     = txInRun & tx.datPendReg & txDatHasCredit & selWrDat
    val txDatSendReturn = txInDeac & io.chi.txLinkActiveAck & tx.datPendReg & txDatHasCredit
    val txDatFire       = txDatSendSnp | txDatSendWr | txDatSendReturn

    val datFlit = Wire(new ChiEDatFlit(p))
    datFlit.qos        := 0.U(4)
    datFlit.tgtId      := homeNodeId
    datFlit.srcId      := myNodeId
    datFlit.txnId      := 0.U(p.txnIdBits)
    datFlit.homeNid    := 0.U(p.nodeIdBits)
    datFlit.opcode     := ChiEDatOp.DataLCrdReturn.U(4)
    datFlit.respErr    := ChiEResp.ErrOK.U(2)
    datFlit.resp       := 0.U(3)
    datFlit.dataSource := 0.U(4)
    datFlit.cBusy      := 0.U(3)
    datFlit.dbid       := 0.U(p.txnIdBits)
    datFlit.ccid       := 0.U(2)
    datFlit.dataId     := 0.U(2)
    datFlit.tagOp      := 0.U(2)
    datFlit.tag        := 0.U(p.tagBits)
    datFlit.tu         := 0.U(p.tuBits)
    datFlit.traceTag   := false.B
    datFlit.be         := fullBeU
    datFlit.data       := 0.U(p.dataBits)

    val snpCurData = Wire(UInt(p.dataBits)); snpCurData := snp.dataBuf(0)
    for b <- 1 until mshr.lineBeats do
      when(snp.sendBeat === b.U(mshr.beatBits)) { snpCurData := snp.dataBuf(b) }

    val wrIsWb      = Wire(Bool()); wrIsWb := false.B
    val wrIsFull    = Wire(Bool()); wrIsFull := false.B
    val wrCancelled = Wire(Bool()); wrCancelled := false.B
    val wrTgtId     = Wire(UInt(p.nodeIdBits)); wrTgtId := homeNodeId
    val wrDbid      = Wire(UInt(p.txnIdBits)); wrDbid := 0.U(p.txnIdBits)
    val wrAddrVal   = Wire(UInt(p.addrBits)); wrAddrVal := 0.U(p.addrBits)
    val wrBeatData  = Wire(UInt(p.dataBits)); wrBeatData := 0.U(p.dataBits)
    val wrBeatBe    = Wire(UInt(p.beBits)); wrBeatBe := 0.U(p.beBits)

    for m <- 0 until mshr.count do
      when(wrDatIdx === m.U(mshr.idxW)) {
        wrIsWb      := mshr.isWriteBack(m)
        wrIsFull    := mshr.isWriteBack(m) | mshr.isWriteFull(m)
        wrCancelled := mshr.isWriteBack(m) & mshr.wbCancelled(m)
        wrTgtId     := mshr.homeNid(m)
        wrDbid      := mshr.dbid(m)
        wrAddrVal   := mshr.addr(m)
        for b <- 0 until mshr.lineBeats do
          when((wrIsFull.?(tx.datWrBeat, 0.U(mshr.beatBits))) === b.U(mshr.beatBits)) {
            wrBeatData := mshr.wrData(m)(b)
            wrBeatBe   := mshr.wrBe(m)(b)
          }
      }

    when(txDatSendSnp) {
      val isDctFwd = snp.state === SSendFwd.U(3)
      datFlit.qos        := snp.reg.qos
      datFlit.tgtId      := isDctFwd.?(snp.reg.fwdNid, snp.reg.srcId)
      datFlit.txnId      := isDctFwd.?(snp.reg.fwdTxnId, snp.reg.txnId)
      datFlit.homeNid    := isDctFwd.?(snp.reg.srcId, 0.U(p.nodeIdBits))
      datFlit.opcode     := isDctFwd.?(ChiEDatOp.CompData.U(4),
                              snp.regIsFwd.?(ChiEDatOp.SnpRespDataFwded.U(4), ChiEDatOp.SnpRespData.U(4)))
      datFlit.resp       := isDctFwd.?(snp.dctFwdState, snp.finalResp)
      datFlit.dataSource := isDctFwd.?(2.U(4), snp.regIsFwd.?((0.B(1) ## snp.dctFwdState.asBits).asUInt, 0.U(4)))
      datFlit.dbid       := isDctFwd.?(snp.reg.txnId, 0.U(p.txnIdBits))
      datFlit.ccid       := isDctFwd.?(snp.reg.addr.asBits.bits(2, 1).asUInt, 0.U(2))
      datFlit.dataId     := beatToDataId(p.dataBits, snp.sendBeat)
      datFlit.traceTag   := snp.reg.traceTag
      datFlit.be         := isDctFwd.?(0.U(p.beBits), fullBeU)
      datFlit.data       := snpCurData
    }.otherwise {
      when(txDatSendWr) {
        val finalWrBe = wrCancelled.?(0.U(p.beBits), wrIsWb.?(fullBeU, wrBeatBe))
        datFlit.tgtId    := wrTgtId
        datFlit.txnId    := wrDbid
        datFlit.opcode   := wrIsWb.?(ChiEDatOp.CopyBackWrData.U(4), ChiEDatOp.NonCopyBackWrData.U(4))
        datFlit.resp     := wrIsWb.?(wrCancelled.?(ChiEResp.CompI.U(3), ChiEResp.CompUD_PD.U(3)), 0.U(3))
        datFlit.ccid     := wrAddrVal.asBits.bits(5, 4).asUInt
        datFlit.dataId   := wrIsFull.?(beatToDataId(p.dataBits, tx.datWrBeat), subLineDataId(p.dataBits, wrAddrVal))
        datFlit.traceTag := false.B
        datFlit.be       := finalWrBe
        datFlit.data     := maskDataByBe(p.dataBits, wrBeatData, finalWrBe)
      }
    }

    val txDatCredNext = subW(5, addW(5, tx.datCred, boolToU5(io.chi.txDat.lcrdv)), boolToU5(txDatFire))
    tx.datCred    := txDatCredNext
    tx.datPendReg := txInRun | (txInDeac & io.chi.txLinkActiveAck & ((txDatCredNext =/= 0.U(5)) | io.chi.txDat.lcrdv))
    tx.datVReg    := txDatFire
    when(txDatSendSnp | txDatSendWr) {
      tx.datFlitReg := ChiEFlitCodec.packDat(p, datFlit)
    }.otherwise {
      when(txDatSendReturn) { tx.datFlitReg := 0.U(p.datFlitBits) }
    }

    val snpLastBeat = snp.sendBeat === (mshr.lineBeats - 1).U(mshr.beatBits)
    val wrLastBeat  = !wrIsFull | (tx.datWrBeat === (mshr.lineBeats - 1).U(mshr.beatBits))

    when(txDatSendSnp) {
      when(snpLastBeat) {
        tx.datLock   := false.B
        snp.sendBeat := 0.U(mshr.beatBits)
        when(snp.state === SSendFwd.U(3)) {
          snp.state := snp.needsDataToHn.?(SSendDat.U(3), SSendRsp.U(3))
        }.otherwise {
          snp.state := SIdle.U(3)
        }
      }.otherwise {
        tx.datLock    := true.B
        tx.datLockSnp := true.B
        snp.sendBeat  := addW(mshr.beatBits, snp.sendBeat, 1.U(mshr.beatBits))
      }
    }.otherwise {
      when(txDatSendWr) {
        val sentBit = oneHotBeat(mshr.lineBeats, mshr.beatBits, wrIsFull.?(tx.datWrBeat, 0.U(mshr.beatBits)))
        for m <- 0 until mshr.count do
          when(wrDatIdx === m.U(mshr.idxW)) {
            mshr.wrSentMask(m) := wrIsFull.?((mshr.wrSentMask(m).asBits | sentBit.asBits).asUInt, allBeatsU)
          }
        when(wrLastBeat) {
          tx.datLock   := false.B
          tx.datWrBeat := 0.U(mshr.beatBits)
        }.otherwise {
          tx.datLock    := true.B
          tx.datLockSnp := false.B
          tx.datLockIdx := wrDatIdx
          tx.datWrBeat  := addW(mshr.beatBits, tx.datWrBeat, 1.U(mshr.beatBits))
        }
      }
    }

    // MSHR completion & retire for non-CompAck operations
    for m <- 0 until mshr.count do
      val isFullWr    = mshr.isWriteBack(m) | mshr.isWriteFull(m)
      val isPtlWr     = mshr.isWritePtl(m) | mshr.isAtomicStore(m)
      val isWrWithRsp = isFullWr | isPtlWr
      val wrDone      = isFullWr.?(mshr.wrSentMask(m) === allBeatsU, mshr.wrSentMask(m).asBits.bit(0))
      val rdDone      = (mshr.rdBeatMask(m) === allBeatsU) & !mshr.holdValid(m)
      when(mshr.state(m) === MActive.U(2)) {
        when(isWrWithRsp & mshr.gotResp(m) & wrDone & !mshr.clusterRspPend(m) & !(clusterRspFire & (clusterRspIdx === m.U(mshr.idxW)))) {
          mshr.clusterRspPend(m) := true.B
        }
        when((mshr.isReadLine(m) | mshr.isReadSub(m)) & !mshr.expCompAck(m) & mshr.gotResp(m) & rdDone) {
          mshr.state(m) := MIdle.U(2)
        }
        when(mshr.isAtomicLoad(m) & mshr.gotResp(m) & rdDone & mshr.wrSentMask(m).asBits.bit(0)) {
          mshr.state(m) := MIdle.U(2)
        }
      }

    (txRspSendAck, compAckIdx, txRspSendSnp, txDatSendSnp, txDatSendWr, txDatSendWr & wrIsFull, wrDatIdx)

  private def buildFormalLayers(
    parameter: DitDahA1ChiRnfParameter,
    io: Interface[DitDahA1ChiRnfIO],
    mshr: MshrBank,
    snp: SnoopeeState,
    tx: TxChannelRegs,
    rxSnpBuf: RxChannelBuf,
    rxRspBuf: RxChannelBuf,
    rxDatBuf: RxChannelBuf,
    txState: Referable[UInt],
    rxState: Referable[UInt],
    hooks: FormalHooks
  )(using Arena, Context, Block, InstanceContext, Seq[LayerTree]): Unit =
    if parameter.formalEnabled then
      val p         = parameter.chi
      val maxCred   = p.lCreditDepth.U(5)
      val sStop     = ChiELinkState.Stop.U(2)
      val sAct      = ChiELinkState.Activate.U(2)
      val sRun      = ChiELinkState.Run.U(2)
      val sDeac     = ChiELinkState.Deactivate.U(2)
      val txInRun   = txState === sRun
      val rxSnpChan = io.chi.rxSnp.get

      layer("Formal"):
        given ClockScope = ClockScope.posedge(io.clock.clock)
        given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

        val gWireTxReqCred = RegInit(0.U(5))
        val gWireTxRspCred = RegInit(0.U(5))
        val gWireTxDatCred = RegInit(0.U(5))
        val gPrevTxReqPend = RegInit(false.B)
        val gPrevTxRspPend = RegInit(false.B)
        val gPrevTxDatPend = RegInit(false.B)
        val gPrevTxAck     = RegInit(false.B)
        val gPrevTxReq     = RegInit(false.B)
        val gPrevRxReq     = RegInit(false.B)
        val gPrevRxAck     = RegInit(false.B)

        gWireTxReqCred := subW(5, addW(5, gWireTxReqCred, boolToU5(io.chi.txReq.lcrdv)), boolToU5(io.chi.txReq.flitV))
        gWireTxRspCred := subW(5, addW(5, gWireTxRspCred, boolToU5(io.chi.txRsp.lcrdv)), boolToU5(io.chi.txRsp.flitV))
        gWireTxDatCred := subW(5, addW(5, gWireTxDatCred, boolToU5(io.chi.txDat.lcrdv)), boolToU5(io.chi.txDat.flitV))
        gPrevTxReqPend := io.chi.txReq.flitPend
        gPrevTxRspPend := io.chi.txRsp.flitPend
        gPrevTxDatPend := io.chi.txDat.flitPend
        gPrevTxAck     := io.chi.txLinkActiveAck
        gPrevTxReq     := io.chi.txLinkActiveReq
        gPrevRxReq     := io.chi.rxLinkActiveReq
        gPrevRxAck     := io.chi.rxLinkActiveAck

        val txReqU    = ChiEFlitCodec.unpackReq(p, io.chi.txReq.flit)
        val txRspU    = ChiEFlitCodec.unpackRsp(p, io.chi.txRsp.flit)
        val txDatU    = ChiEFlitCodec.unpackDat(p, io.chi.txDat.flit)
        val rxSnpLive = ChiEFlitCodec.unpackSnp(p, rxSnpChan.flit)
        val rxRspLive = ChiEFlitCodec.unpackRsp(p, io.chi.rxRsp.flit)
        val rxDatLive = ChiEFlitCodec.unpackDat(p, io.chi.rxDat.flit)

        val gAckPending = Seq.fill(mshr.count)(RegInit(false.B))
        val gAckFromDmt = Seq.fill(mshr.count)(RegInit(false.B))
        for m <- 0 until mshr.count do
          when(hooks.rxDatFwdFire & (hooks.rxDatMshrIdx === m.U(mshr.idxW)) & hooks.rxDatIsComp & hooks.rxDatIsFinalBeat & mshr.expCompAck(m)) {
            gAckPending(m) := true.B
            gAckFromDmt(m) := hooks.rxDatSrcId =/= hooks.rxDatHomeNid
          }
          when(hooks.txRspSendAck & (hooks.compAckIdx === m.U(mshr.idxW))) {
            gAckPending(m) := false.B
          }

        val gDatBeatOpen  = RegInit(false.B)
        val gDatOpenTxn   = RegInit(0.U(p.txnIdBits))
        val gDatOpenTgt   = RegInit(0.U(p.nodeIdBits))
        val gDatOpenOp    = RegInit(0.U(4))
        val gDatFlitIs64B = RegInit(false.B)
        gDatFlitIs64B := hooks.txDatSendSnp | hooks.txDatSendWr64B
        val txDatIs64B = gDatFlitIs64B
        val txDatOpAlways64B =
          (txDatU.opcode === ChiEDatOp.CompData.U(4)) |
          (txDatU.opcode === ChiEDatOp.SnpRespData.U(4)) |
          (txDatU.opcode === ChiEDatOp.SnpRespDataFwded.U(4)) |
          (txDatU.opcode === ChiEDatOp.CopyBackWrData.U(4))

        when(io.chi.txDat.flitV & txDatIs64B & (mshr.lineBeats == 2).B) {
          when(!gDatBeatOpen) {
            gDatBeatOpen := true.B
            gDatOpenTxn  := txDatU.txnId
            gDatOpenTgt  := txDatU.tgtId
            gDatOpenOp   := txDatU.opcode
          }.otherwise {
            gDatBeatOpen := false.B
          }
        }

        layer("Assume"):
          val txAckRise = !gPrevTxAck & io.chi.txLinkActiveAck
          val txAckFall = gPrevTxAck & !io.chi.txLinkActiveAck
          DitDahA1Formal.assumeActive(!txAckRise | gPrevTxReq, "chi_rnf_assume_tx_ack_rise_after_req")
          DitDahA1Formal.assumeActive(!txAckFall | !gPrevTxReq, "chi_rnf_assume_tx_ack_fall_after_req_low")

          val rxReqRise = !gPrevRxReq & io.chi.rxLinkActiveReq
          val rxReqFall = gPrevRxReq & !io.chi.rxLinkActiveReq
          DitDahA1Formal.assumeActive(!rxReqRise | !gPrevRxAck, "chi_rnf_assume_rx_req_rise_in_stop")
          DitDahA1Formal.assumeActive(!rxReqFall | gPrevRxAck, "chi_rnf_assume_rx_req_fall_after_ack")

          DitDahA1Formal.assumeActive(!io.chi.txReq.lcrdv | (txInRun & (gWireTxReqCred < maxCred)), "chi_rnf_assume_txreq_lcrdv_legal")
          DitDahA1Formal.assumeActive(!io.chi.txRsp.lcrdv | (txInRun & (gWireTxRspCred < maxCred)), "chi_rnf_assume_txrsp_lcrdv_legal")
          DitDahA1Formal.assumeActive(!io.chi.txDat.lcrdv | (txInRun & (gWireTxDatCred < maxCred)), "chi_rnf_assume_txdat_lcrdv_legal")

          val rxActiveSt = (rxState === sRun) | (rxState === sDeac)
          DitDahA1Formal.assumeActive(!rxSnpChan.flitV | ((rxSnpBuf.credOut =/= 0.U(5)) & rxActiveSt), "chi_rnf_assume_rxsnp_has_credit")
          DitDahA1Formal.assumeActive(!io.chi.rxRsp.flitV | ((rxRspBuf.credOut =/= 0.U(5)) & rxActiveSt), "chi_rnf_assume_rxrsp_has_credit")
          DitDahA1Formal.assumeActive(!io.chi.rxDat.flitV | ((rxDatBuf.credOut =/= 0.U(5)) & rxActiveSt), "chi_rnf_assume_rxdat_has_credit")

          val legalSnpOp =
            (rxSnpLive.opcode === ChiESnpOp.SnpLCrdReturn.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpShared.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpUnique.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpOnce.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpCleanInvalid.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpMakeInvalid.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpDVMOp.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpQuery.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpSharedFwd.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpOnceFwd.U(5)) |
            (rxSnpLive.opcode === ChiESnpOp.SnpUniqueFwd.U(5))
          DitDahA1Formal.assumeActive(!rxSnpChan.flitV | legalSnpOp, "chi_rnf_assume_rxsnp_legal_op")

          val legalRspOp =
            (rxRspLive.opcode === ChiERspOp.RespLCrdReturn.U(5)) |
            (rxRspLive.opcode === ChiERspOp.Comp.U(5)) |
            (rxRspLive.opcode === ChiERspOp.CompDBIDResp.U(5)) |
            (rxRspLive.opcode === ChiERspOp.DBIDResp.U(5)) |
            (rxRspLive.opcode === ChiERspOp.RespSepData.U(5)) |
            (rxRspLive.opcode === ChiERspOp.RetryAck.U(5)) |
            (rxRspLive.opcode === ChiERspOp.PCrdGrant.U(5))
          DitDahA1Formal.assumeActive(!io.chi.rxRsp.flitV | legalRspOp, "chi_rnf_assume_rxrsp_legal_op")

          val legalDatOp =
            (rxDatLive.opcode === ChiEDatOp.DataLCrdReturn.U(4)) |
            (rxDatLive.opcode === ChiEDatOp.CompData.U(4)) |
            (rxDatLive.opcode === ChiEDatOp.DataSepResp.U(4))
          val legalDataId = if p.dataBits == 256 then (rxDatLive.dataId === 0.U(2)) | (rxDatLive.dataId === 2.U(2)) else true.B
          DitDahA1Formal.assumeActive(!io.chi.rxDat.flitV | (legalDatOp & legalDataId), "chi_rnf_assume_rxdat_legal_op")
          DitDahA1Formal.assumeActive(!io.cluster.req.valid | (io.cluster.req.bits.opcode <= CoherentReqOp.WriteUnique.U(4)), "chi_rnf_assume_cluster_req_op")

        layer("Safety"):
          DitDahA1Formal.assertActive(gWireTxReqCred === addW(5, tx.reqCred, boolToU5(tx.reqVReg)), "chi_rnf_txreq_credit_conservation")
          DitDahA1Formal.assertActive(gWireTxRspCred === addW(5, tx.rspCred, boolToU5(tx.rspVReg)), "chi_rnf_txrsp_credit_conservation")
          DitDahA1Formal.assertActive(gWireTxDatCred === addW(5, tx.datCred, boolToU5(tx.datVReg)), "chi_rnf_txdat_credit_conservation")

          DitDahA1Formal.assertActive(gWireTxReqCred <= maxCred, "chi_rnf_txreq_credit_no_overflow")
          DitDahA1Formal.assertActive(gWireTxRspCred <= maxCred, "chi_rnf_txrsp_credit_no_overflow")
          DitDahA1Formal.assertActive(gWireTxDatCred <= maxCred, "chi_rnf_txdat_credit_no_overflow")
          DitDahA1Formal.assertActive(tx.reqCred <= maxCred, "chi_rnf_txreq_cred_reg_max")
          DitDahA1Formal.assertActive(tx.rspCred <= maxCred, "chi_rnf_txrsp_cred_reg_max")
          DitDahA1Formal.assertActive(tx.datCred <= maxCred, "chi_rnf_txdat_cred_reg_max")

          DitDahA1Formal.assertActive(!io.chi.txReq.flitV | (gWireTxReqCred =/= 0.U(5)), "chi_rnf_txreq_credit_no_underflow")
          DitDahA1Formal.assertActive(!io.chi.txRsp.flitV | (gWireTxRspCred =/= 0.U(5)), "chi_rnf_txrsp_credit_no_underflow")
          DitDahA1Formal.assertActive(!io.chi.txDat.flitV | (gWireTxDatCred =/= 0.U(5)), "chi_rnf_txdat_credit_no_underflow")

          DitDahA1Formal.assertActive(!io.chi.txReq.flitV | gPrevTxReqPend, "chi_rnf_txreq_pend_before_v")
          DitDahA1Formal.assertActive(!io.chi.txRsp.flitV | gPrevTxRspPend, "chi_rnf_txrsp_pend_before_v")
          DitDahA1Formal.assertActive(!io.chi.txDat.flitV | gPrevTxDatPend, "chi_rnf_txdat_pend_before_v")

          DitDahA1Formal.assertActive(addW(5, rxSnpBuf.credOut, rxSnpBuf.count) <= maxCred, "chi_rnf_rxsnp_credit_bounded")
          DitDahA1Formal.assertActive(addW(5, rxRspBuf.credOut, rxRspBuf.count) <= maxCred, "chi_rnf_rxrsp_credit_bounded")
          DitDahA1Formal.assertActive(addW(5, rxDatBuf.credOut, rxDatBuf.count) <= maxCred, "chi_rnf_rxdat_credit_bounded")
          DitDahA1Formal.assertActive(rxSnpBuf.credOut <= maxCred, "chi_rnf_rxsnp_cred_max")
          DitDahA1Formal.assertActive(rxRspBuf.credOut <= maxCred, "chi_rnf_rxrsp_cred_max")
          DitDahA1Formal.assertActive(rxDatBuf.credOut <= maxCred, "chi_rnf_rxdat_cred_max")
          DitDahA1Formal.assertActive(rxSnpBuf.count <= maxCred, "chi_rnf_rxsnp_count_max")
          DitDahA1Formal.assertActive(rxRspBuf.count <= maxCred, "chi_rnf_rxrsp_count_max")
          DitDahA1Formal.assertActive(rxDatBuf.count <= maxCred, "chi_rnf_rxdat_count_max")
          DitDahA1Formal.assertActive(!rxSnpChan.lcrdv | ((rxState === sRun) & txInRun), "chi_rnf_rxsnp_no_lcrdv_outside_run")
          DitDahA1Formal.assertActive(!io.chi.rxRsp.lcrdv | ((rxState === sRun) & txInRun), "chi_rnf_rxrsp_no_lcrdv_outside_run")
          DitDahA1Formal.assertActive(!io.chi.rxDat.lcrdv | ((rxState === sRun) & txInRun), "chi_rnf_rxdat_no_lcrdv_outside_run")

          val txStoppedOrAct = (txState === sStop) | (txState === sAct)
          DitDahA1Formal.assertActive(io.chi.txLinkActiveReq === ((txState === sAct) | (txState === sRun)), "chi_rnf_tx_req_matches_state")
          DitDahA1Formal.assertActive(io.chi.rxLinkActiveAck === (rxState =/= sStop), "chi_rnf_rx_ack_matches_state")
          // Coupled TX/RX link activation NO_RACE & TXSACTIVE invariants (CHI-E Sections 13.5-13.6)
          DitDahA1Formal.assertActive(
            (!(txState === sDeac) | ((rxState =/= sRun) & (rxState =/= sAct))) &
            (!(txState === sStop) | ((rxState =/= sRun) & (rxState =/= sAct))) &
            (!((rxState === sStop) | (rxState === sAct)) | (!rxSnpChan.lcrdv & !io.chi.rxRsp.lcrdv & !io.chi.rxDat.lcrdv)),
            "chi_rnf_link_no_race"
          )
          val anyLinkOrFlitActivity =
            (txState =/= sStop) | (rxState =/= sStop) | io.chi.txLinkActiveReq | io.chi.rxLinkActiveAck |
            io.chi.txReq.flitV | io.chi.txRsp.flitV | io.chi.txDat.flitV |
            rxSnpChan.flitV | io.chi.rxRsp.flitV | io.chi.rxDat.flitV
          DitDahA1Formal.assertActive(!anyLinkOrFlitActivity | io.chi.txSActive, "chi_rnf_txsactive_no_lag")
          val rxAnyCredLive =
            (rxSnpBuf.credOut =/= 0.U(5)) | (rxRspBuf.credOut =/= 0.U(5)) | (rxDatBuf.credOut =/= 0.U(5)) |
            rxSnpChan.lcrdv | io.chi.rxRsp.lcrdv | io.chi.rxDat.lcrdv
          DitDahA1Formal.assertActive(
            !rxAnyCredLive | (txState === sRun),
            "chi_rnf_tx_stays_active_until_rx_credits_drained"
          )
          DitDahA1Formal.assertActive(
            !txStoppedOrAct | ((tx.reqCred === 0.U(5)) & (tx.rspCred === 0.U(5)) & (tx.datCred === 0.U(5)) &
              !tx.reqVReg & !tx.rspVReg & !tx.datVReg & !tx.reqPendReg & !tx.rspPendReg & !tx.datPendReg),
            "chi_rnf_no_flit_in_stop_act"
          )
          DitDahA1Formal.assertActive(!(io.chi.txReq.flitV & (txReqU.opcode =/= ChiEReqOp.ReqLCrdReturn.U(7))) | txInRun, "chi_rnf_no_req_outside_run")
          DitDahA1Formal.assertActive(!(io.chi.txRsp.flitV & (txRspU.opcode =/= ChiERspOp.RespLCrdReturn.U(5))) | txInRun, "chi_rnf_no_rsp_outside_run")
          DitDahA1Formal.assertActive(!(io.chi.txDat.flitV & (txDatU.opcode =/= ChiEDatOp.DataLCrdReturn.U(4))) | txInRun, "chi_rnf_no_dat_outside_run")
          DitDahA1Formal.assertActive(snp.state <= SSendRsp.U(3), "chi_rnf_snp_state_legal")
          DitDahA1Formal.assertActive(!((snp.state === SSendFwd.U(3)) | (snp.state === SSendDat.U(3))) | !snp.regIsNoDat, "chi_rnf_no_dat_state_for_query_dvm")

          val fPrevAckSent = RegInit(false.B)
          val fPrevAckHome = RegInit(0.U(p.nodeIdBits))
          val fPrevAckDbid = RegInit(0.U(p.txnIdBits))
          fPrevAckSent := hooks.txRspSendAck
          when(hooks.txRspSendAck) {
            for m <- 0 until mshr.count do
              when(hooks.compAckIdx === m.U(mshr.idxW)) {
                fPrevAckHome := mshr.homeNid(m)
                fPrevAckDbid := mshr.dbid(m)
              }
          }
          DitDahA1Formal.assertActive(
            !(io.chi.txRsp.flitV & (txRspU.opcode === ChiERspOp.CompAck.U(5))) |
            (fPrevAckSent & (txRspU.tgtId === fPrevAckHome) & (txRspU.txnId === fPrevAckDbid)),
            "chi_rnf_compack_targets_homenid_dbid"
          )

          if mshr.lineBeats == 2 then
            val wireBeat0Now = tx.datVReg & txDatIs64B & (txDatU.dataId === 0.U(2))
            val wireBeat1Now = tx.datVReg & txDatIs64B & (txDatU.dataId === 2.U(2))
            val datBeat0Ok = !gDatBeatOpen & (txDatU.dataId === 0.U(2))
            val datBeat1Ok = gDatBeatOpen & (txDatU.dataId === 2.U(2)) &
                             (txDatU.txnId === gDatOpenTxn) & (txDatU.tgtId === gDatOpenTgt) &
                             (txDatU.opcode === gDatOpenOp)
            DitDahA1Formal.assertActive(!gDatFlitIs64B | tx.datVReg, "chi_rnf_dat_64b_implies_v")
            DitDahA1Formal.assertActive(!(tx.datVReg & txDatOpAlways64B) | gDatFlitIs64B, "chi_rnf_dat_64b_op_tracked")
            DitDahA1Formal.assertActive(
              !(io.chi.txDat.flitV & txDatIs64B) | (datBeat0Ok | datBeat1Ok),
              "chi_rnf_64b_dat_dataid_00_then_10"
            )
            // Inductive invariants coupling gDatBeatOpen to RTL frame lock
            DitDahA1Formal.assertActive(gDatBeatOpen === ((tx.datLock & !wireBeat0Now) | wireBeat1Now), "chi_rnf_dat_open_matches_lock")
            DitDahA1Formal.assertActive(snp.sendBeat === (tx.datLock & tx.datLockSnp).?(1.U(1), 0.U(1)), "chi_rnf_snp_beat_matches_lock")
            DitDahA1Formal.assertActive(tx.datWrBeat === (tx.datLock & !tx.datLockSnp).?(1.U(1), 0.U(1)), "chi_rnf_wr_beat_matches_lock")
            DitDahA1Formal.assertActive(!(tx.datLock & tx.datLockSnp) | ((snp.state === SSendFwd.U(3)) | (snp.state === SSendDat.U(3))), "chi_rnf_snp_lock_state")

            val snpLockTgt = (snp.state === SSendFwd.U(3)).?(snp.reg.fwdNid, snp.reg.srcId)
            val snpLockTxn = (snp.state === SSendFwd.U(3)).?(snp.reg.fwdTxnId, snp.reg.txnId)
            val snpLockOp  = (snp.state === SSendFwd.U(3)).?(ChiEDatOp.CompData.U(4),
                               snp.regIsFwd.?(ChiEDatOp.SnpRespDataFwded.U(4), ChiEDatOp.SnpRespData.U(4)))
            val wrLockTgt  = Wire(UInt(p.nodeIdBits)); wrLockTgt := 0.U(p.nodeIdBits)
            val wrLockTxn  = Wire(UInt(p.txnIdBits)); wrLockTxn := 0.U(p.txnIdBits)
            val wrLockOp   = Wire(UInt(4)); wrLockOp := 0.U(4)
            val wrLockOk   = Wire(Bool()); wrLockOk := false.B
            for m <- 0 until mshr.count do
              when(tx.datLockIdx === m.U(mshr.idxW)) {
                wrLockTgt := mshr.homeNid(m)
                wrLockTxn := mshr.dbid(m)
                wrLockOp  := mshr.isWriteBack(m).?(ChiEDatOp.CopyBackWrData.U(4), ChiEDatOp.NonCopyBackWrData.U(4))
                wrLockOk  := (mshr.state(m) === MActive.U(2)) & mshr.gotDbid(m) & (mshr.isWriteBack(m) | mshr.isWriteFull(m)) & (mshr.wrSentMask(m) === 1.U(2))
              }
            DitDahA1Formal.assertActive(!(tx.datLock & !tx.datLockSnp) | wrLockOk, "chi_rnf_wr_lock_state")
            val lockMatchOpen = tx.datLockSnp.?(
              (gDatOpenTgt === snpLockTgt) & (gDatOpenTxn === snpLockTxn) & (gDatOpenOp === snpLockOp),
              (gDatOpenTgt === wrLockTgt) & (gDatOpenTxn === wrLockTxn) & (gDatOpenOp === wrLockOp)
            )
            DitDahA1Formal.assertActive(!(gDatBeatOpen & !wireBeat1Now) | lockMatchOpen, "chi_rnf_open_meta_matches_lock")
            val lockMatchWire0 = tx.datLockSnp.?(
              (txDatU.tgtId === snpLockTgt) & (txDatU.txnId === snpLockTxn) & (txDatU.opcode === snpLockOp),
              (txDatU.tgtId === wrLockTgt) & (txDatU.txnId === wrLockTxn) & (txDatU.opcode === wrLockOp)
            )
            DitDahA1Formal.assertActive(!wireBeat0Now | (tx.datLock & lockMatchWire0), "chi_rnf_wire0_matches_lock")

          DitDahA1Formal.assertActive(mshr.activeCnt <= mshr.count.U(4), "chi_rnf_mshr_count_bounded")
          for m <- 0 until mshr.count do
            DitDahA1Formal.assertActive(
              !gAckPending(m) | ((mshr.state(m) === MActive.U(2)) & mshr.compAckPending(m) & mshr.expCompAck(m)),
              s"chi_rnf_ack_mshr_active_$m"
            )
            DitDahA1Formal.assertActive(
              !mshr.compAckPending(m) | mshr.expCompAck(m),
              s"chi_rnf_mshr_compack_implies_exp_$m"
            )
            DitDahA1Formal.assertActive(
              !(mshr.expCompAck(m) & (mshr.isAtomicLoad(m) | mshr.isAtomicStore(m) | mshr.isWriteBack(m) |
                mshr.isWriteFull(m) | mshr.isWritePtl(m) | mshr.isReadSub(m))),
              s"chi_rnf_mshr_exp_ack_class_$m"
            )
            DitDahA1Formal.assertActive(
              !((mshr.isWriteBack(m) | mshr.isWriteFull(m)) & (mshr.isReadLine(m) | mshr.isReadSub(m) |
                mshr.isAtomicLoad(m) | mshr.isAtomicStore(m) | mshr.isWritePtl(m))),
              s"chi_rnf_mshr_fullwr_class_$m"
            )
            DitDahA1Formal.assertActive(
              !((mshr.isAtomicLoad(m) | mshr.isAtomicStore(m)) & (mshr.isWriteBack(m) | mshr.isWriteFull(m) | mshr.isWritePtl(m))),
              s"chi_rnf_mshr_atomic_excl_$m"
            )
            if mshr.lineBeats == 2 then
              DitDahA1Formal.assertActive(
                !((mshr.isWriteBack(m) | mshr.isWriteFull(m)) & mshr.clusterRspPend(m) & (mshr.wrSentMask(m) =/= 3.U(2))),
                s"chi_rnf_mshr_fullwr_rsp_order_$m"
              )
              DitDahA1Formal.assertActive(
                (mshr.wrSentMask(m) =/= 2.U(2)) &
                (!(mshr.wrSentMask(m) === 1.U(2)) | (tx.datLock & !tx.datLockSnp & (tx.datLockIdx === m.U(mshr.idxW)))),
                s"chi_rnf_mshr_wrsent_legal_$m"
              )
            DitDahA1Formal.assertActive(
              !(mshr.activeVec(m) & (mshr.isAtomicLoad(m) | mshr.isAtomicStore(m))) |
                ((mshr.size(m) <= 3.U(3)) & (mshr.wrBe(m)(0) === alignedWindowBe(p.beBits, mshr.addr(m), mshr.size(m)))),
              s"chi_rnf_atomic_mshr_be_size_$m"
            )
            for n <- (m + 1) until mshr.count do
              val bothActive = (mshr.state(m) =/= MIdle.U(2)) & (mshr.state(n) =/= MIdle.U(2))
              val sameAddr   = mshr.addr(m).asBits.bits(p.addrBits - 1, 6) === mshr.addr(n).asBits.bits(p.addrBits - 1, 6)
              DitDahA1Formal.assertActive(!(bothActive & sameAddr), s"chi_rnf_no_dup_line_mshr_${m}_${n}")

          val fPrevDctDat    = RegInit(false.B)
          val fPrevDctFwdNid = RegInit(0.U(p.nodeIdBits))
          val fPrevDctFwdTxn = RegInit(0.U(p.txnIdBits))
          val fPrevDctHome   = RegInit(0.U(p.nodeIdBits))
          val fPrevDctDbid   = RegInit(0.U(p.txnIdBits))
          val fPrevDctCcid   = RegInit(0.U(2))
          val fPrevSnpDat    = RegInit(false.B)
          val fPrevSnpDatOp  = RegInit(0.U(5))
          fPrevDctDat := hooks.txDatSendSnp & (snp.state === SSendFwd.U(3))
          fPrevSnpDat := hooks.txDatSendSnp
          when(hooks.txDatSendSnp) {
            fPrevSnpDatOp := snp.reg.opcode
          }
          when(hooks.txDatSendSnp & (snp.state === SSendFwd.U(3))) {
            fPrevDctFwdNid := snp.reg.fwdNid
            fPrevDctFwdTxn := snp.reg.fwdTxnId
            fPrevDctHome   := snp.reg.srcId
            fPrevDctDbid   := snp.reg.txnId
            fPrevDctCcid   := snp.reg.addr.asBits.bits(2, 1).asUInt
          }
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & (txDatU.opcode === ChiEDatOp.CompData.U(4))) |
            (fPrevDctDat & (txDatU.tgtId === fPrevDctFwdNid) & (txDatU.txnId === fPrevDctFwdTxn) &
             (txDatU.homeNid === fPrevDctHome) & (txDatU.dbid === fPrevDctDbid) &
             (txDatU.ccid === fPrevDctCcid) & (txDatU.dataSource === 2.U(4))),
            "chi_rnf_dct_compdata_routing"
          )
          // SnpQuery / SnpDVMOp / SnpMakeInvalid must never emit SnpRespData/SnpRespDataFwded/CompData
          val txDatIsSnpDat =
            (txDatU.opcode === ChiEDatOp.SnpRespData.U(4)) |
            (txDatU.opcode === ChiEDatOp.SnpRespDataFwded.U(4)) |
            (txDatU.opcode === ChiEDatOp.CompData.U(4))
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & txDatIsSnpDat) | (fPrevSnpDat & !isNoDataSnpOp(fPrevSnpDatOp)),
            "chi_rnf_no_dat_for_query_dvm_makeinv"
          )

          // WDAT CCID == Addr[5:4], WDAT TraceTag == REQ.TraceTag (0), Atomic BE window, and Data==0 where BE==0
          val fPrevWrDat      = RegInit(false.B)
          val fPrevWrCcid     = RegInit(0.U(2))
          val fPrevWrIsAtomic = RegInit(false.B)
          val fPrevWrAtomBe   = RegInit(0.U(p.beBits))
          fPrevWrDat := hooks.txDatSendWr
          when(hooks.txDatSendWr) {
            fPrevWrIsAtomic := false.B
            for m <- 0 until mshr.count do
              when(hooks.wrDatIdx === m.U(mshr.idxW)) {
                fPrevWrCcid     := mshr.addr(m).asBits.bits(5, 4).asUInt
                fPrevWrIsAtomic := mshr.isAtomicLoad(m) | mshr.isAtomicStore(m)
                fPrevWrAtomBe   := alignedWindowBe(p.beBits, mshr.addr(m), mshr.size(m))
              }
          }
          val txDatIsWr =
            (txDatU.opcode === ChiEDatOp.CopyBackWrData.U(4)) |
            (txDatU.opcode === ChiEDatOp.NonCopyBackWrData.U(4))
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & txDatIsWr) | (fPrevWrDat & (txDatU.ccid === fPrevWrCcid)),
            "chi_rnf_wdat_ccid_matches_req_addr"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & txDatIsWr) | !txDatU.traceTag,
            "chi_rnf_wdat_tracetag_matches_req"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & txDatIsWr & fPrevWrIsAtomic) | (txDatU.be === fPrevWrAtomBe),
            "chi_rnf_atomic_be_matches_size_window"
          )
          val wrBytesZeroWhereBeZero = (0 until p.beBits).map { b =>
            txDatU.be.asBits.bit(b) | (txDatU.data.asBits.bits(b * 8 + 7, b * 8) === 0.B(8))
          }.reduce(_ & _)
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & txDatIsWr) | wrBytesZeroWhereBeZero,
            "chi_rnf_wdat_zero_where_be_zero"
          )

          val fPrevSnpRspFwd = RegInit(false.B)
          val fPrevSnpSrc    = RegInit(0.U(p.nodeIdBits))
          val fPrevSnpTxn    = RegInit(0.U(p.txnIdBits))
          val fPrevSnpRspOp  = RegInit(0.U(5))
          fPrevSnpRspFwd := hooks.txRspSendSnp & snp.regIsFwd & snp.hit & !snp.regIsNoDat
          when(hooks.txRspSendSnp) {
            fPrevSnpSrc   := snp.reg.srcId
            fPrevSnpTxn   := snp.reg.txnId
            fPrevSnpRspOp := snp.reg.opcode
          }
          DitDahA1Formal.assertActive(
            !(io.chi.txRsp.flitV & (txRspU.opcode === ChiERspOp.SnpRespFwded.U(5))) |
            (fPrevSnpRspFwd & (txRspU.tgtId === fPrevSnpSrc) & (txRspU.txnId === fPrevSnpTxn)),
            "chi_rnf_dct_snprespfwded_routing"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txRsp.flitV & (txRspU.opcode === ChiERspOp.SnpResp.U(5)) & isNoDataSnpOp(fPrevSnpRspOp)) |
            !txRspU.resp.asBits.bit(2),
            "chi_rnf_no_pd_rsp_for_query_dvm_makeinv"
          )

          // Distilled safety checks: unconditional datOut ready, CompData SBZ BE=0, cancelled-WB SnpI/SnpI_PD, Decoupled stall stability
          DitDahA1Formal.assertActive(io.cluster.datOut.ready, "chi_rnf_datout_always_ready")
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & (txDatU.opcode === ChiEDatOp.CompData.U(4))) | (txDatU.be === 0.U(p.beBits)),
            "chi_rnf_compdata_be_zero"
          )
          val fPrevSnpFromWbRsp = RegInit(false.B)
          val fPrevSnpFromWbDat = RegInit(false.B)
          fPrevSnpFromWbRsp := hooks.txRspSendSnp & snp.fromWb
          fPrevSnpFromWbDat := hooks.txDatSendSnp & (snp.state === SSendDat.U(3)) & snp.fromWb
          DitDahA1Formal.assertActive(
            !((snp.state =/= SIdle.U(3)) & snp.fromWb & isNonCancelWbSnpOp(snp.reg.opcode)),
            "chi_rnf_fromwb_excludes_noncancel_snp"
          )
          val txRspIsSnpAny = (txRspU.opcode === ChiERspOp.SnpResp.U(5)) | (txRspU.opcode === ChiERspOp.SnpRespFwded.U(5))
          val txDatIsSnpToHn = (txDatU.opcode === ChiEDatOp.SnpRespData.U(4)) | (txDatU.opcode === ChiEDatOp.SnpRespDataFwded.U(4))
          DitDahA1Formal.assertActive(
            !(io.chi.txRsp.flitV & txRspIsSnpAny & fPrevSnpFromWbRsp) |
            ((txRspU.resp === ChiEResp.SnpI.U(3)) | (txRspU.resp === ChiEResp.SnpI_PD.U(3))),
            "chi_rnf_fromwb_snp_rsp_invalid_only"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & txDatIsSnpToHn & fPrevSnpFromWbDat) |
            ((txDatU.resp === ChiEResp.SnpI.U(3)) | (txDatU.resp === ChiEResp.SnpI_PD.U(3))),
            "chi_rnf_fromwb_snp_dat_invalid_only"
          )
          val rspInB = io.cluster.rspIn.bits
          val rspInPay = rspInB.opcode.asBits ## rspInB.txnId.asBits ## rspInB.srcId.asBits ## rspInB.dstId.asBits ##
            rspInB.fault.asBits ## rspInB.exclusiveOk.asBits ## rspInB.dirty.asBits
          val rspInPayW = 3 + parameter.linkParameter.txnIdBits + 2 * parameter.linkParameter.nodeIdBits + 3
          DitDahA1Formal.assertDecoupledStable(io.cluster.rspIn.valid, io.cluster.rspIn.ready, rspInPay, rspInPayW, "chi_rnf_cluster_rspin_stable")
          val datInB = io.cluster.datIn.bits
          val datInPay = datInB.opcode.asBits ## datInB.txnId.asBits ## datInB.beat.asBits ## datInB.last.asBits ##
            datInB.data.asBits ## datInB.mask.asBits ## datInB.dirty.asBits ## datInB.fault.asBits ## datInB.exclusiveOk.asBits
          val datInPayW = 3 + parameter.linkParameter.txnIdBits + parameter.beatBits + 1 + p.dataBits + p.beBits + 3
          DitDahA1Formal.assertDecoupledStable(io.cluster.datIn.valid, io.cluster.datIn.ready, datInPay, datInPayW, "chi_rnf_cluster_datin_stable")
          val _ = hooks.earlyWrOverflow

        layer("Cover"):
          val activeReads = (0 until mshr.count).foldLeft[Referable[UInt]](0.U(4)) { (acc, m) =>
            addW(4, acc, ((mshr.state(m) === MActive.U(2)) & mshr.isReadLine(m)).?(1.U(4), 0.U(4)))
          }
          DitDahA1Formal.coverActive(activeReads >= 2.U(4), "chi_rnf_cover_multi_mshr_reads")

          val cDctSawCompData = RegInit(false.B)
          when(io.chi.txDat.flitV & (txDatU.opcode === ChiEDatOp.CompData.U(4)) & (txDatU.dataId === 2.U(2))) {
            cDctSawCompData := true.B
          }
          DitDahA1Formal.coverActive(
            cDctSawCompData & io.chi.txRsp.flitV & (txRspU.opcode === ChiERspOp.SnpRespFwded.U(5)),
            "chi_rnf_cover_dct_hit_forward"
          )

          val cSawDmtAck = RegInit(false.B)
          when(hooks.txRspSendAck) {
            for m <- 0 until mshr.count do
              when((hooks.compAckIdx === m.U(mshr.idxW)) & gAckFromDmt(m)) { cSawDmtAck := true.B }
          }
          DitDahA1Formal.coverActive(
            cSawDmtAck & io.chi.txRsp.flitV & (txRspU.opcode === ChiERspOp.CompAck.U(5)),
            "chi_rnf_cover_dmt_compack_homenid"
          )

          val cSawSplitDbid = RegInit(false.B)
          val cSawSplitComp = RegInit(false.B)
          when(rxRspBuf.valid & hooks.rxRspIsDbid) { cSawSplitDbid := true.B }
          when(cSawSplitDbid & rxRspBuf.valid & hooks.rxRspIsComp) { cSawSplitComp := true.B }
          DitDahA1Formal.coverActive(
            cSawSplitComp & io.chi.txDat.flitV & (txDatU.opcode === ChiEDatOp.CopyBackWrData.U(4)),
            "chi_rnf_cover_split_dbid_comp_wb"
          )

          val cSawSameAddrHazard = RegInit(false.B)
          val anyExpAckSameAddrSnp = (0 until mshr.count).map { m =>
            (mshr.state(m) === MActive.U(2)) & mshr.expCompAck(m) &
            snp.active & (mshr.addr(m).asBits.bits(p.addrBits - 1, 6).asUInt === snp.regLineTag)
          }.reduce(_ | _)
          when(anyExpAckSameAddrSnp) { cSawSameAddrHazard := true.B }
          DitDahA1Formal.coverActive(
            cSawSameAddrHazard & io.chi.txRsp.flitV & (txRspU.opcode === ChiERspOp.CompAck.U(5)),
            "chi_rnf_cover_req_snp_same_addr_hazard"
          )

  def architecture(parameter: DitDahA1ChiRnfParameter) =
    val io = summon[Interface[DitDahA1ChiRnfIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val p       = parameter.chi
    val maxCred = p.lCreditDepth.U(5)
    val sStop   = ChiELinkState.Stop.U(2)
    val sAct    = ChiELinkState.Activate.U(2)
    val sRun    = ChiELinkState.Run.U(2)
    val sDeac   = ChiELinkState.Deactivate.U(2)

    val syscoReqReg = Option.when(p.enableSysco)(RegInit(false.B))
    val syscoAckIn: Referable[Bool] = io.chi.txSyscoAck.getOrElse(true.B)
    val syscoReqOut: Referable[Bool] = syscoReqReg.getOrElse(true.B)
    val syscoConnected: Referable[Bool] = syscoReqOut & syscoAckIn
    val syscoWantConn: Referable[Bool] = io.syscoReqIn.getOrElse(true.B)
    io.chi.txSyscoReq.foreach(_ := syscoReqReg.get)
    io.chi.rxSyscoAck.foreach(_ := io.chi.rxSyscoReq.get)
    io.syscoAckOut.foreach(_ := syscoAckIn)

    val fsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
    val txState      = fsm.io.txState
    val rxState      = fsm.io.rxState
    val txInRun      = fsm.io.txCanSendFlit
    val txInDeac     = fsm.io.txReturnCredits
    val rxInRun      = rxState === sRun
    val rxInActOrRun = (rxState === sAct) | rxInRun

    fsm.io.clock.clock     := io.clock.clock
    fsm.io.reset.reset     := io.reset.reset
    fsm.io.txEnable        := (io.linkEnable | io.chi.rxLinkActiveReq | rxInActOrRun | (if p.enableSysco then syscoReqOut | syscoAckIn else false.B)) & (rxState =/= sDeac)
    fsm.io.txLinkActiveAck := io.chi.txLinkActiveAck
    fsm.io.rxLinkActiveReq := io.chi.rxLinkActiveReq
    fsm.io.rxSActive       := io.chi.rxSActive
    fsm.io.rxReady         := (txState =/= sDeac) & !((txState === sStop) & io.chi.txLinkActiveAck)
    fsm.io.rxCreditFree    := false.B
    fsm.io.rxFlitV         := false.B

    val rxSnpChan = io.chi.rxSnp.get
    io.chi.txLinkActiveReq := fsm.io.txLinkActiveReq
    io.chi.rxLinkActiveAck := fsm.io.rxLinkActiveAck
    io.txLinkState         := txState
    io.rxLinkState         := rxState
    io.rxLinkActive        := fsm.io.rxActive | io.chi.rxRsp.flitPend | io.chi.rxDat.flitPend | rxSnpChan.flitPend

    val tx = new TxChannelRegs(p, parameter.mshrIdxBits, parameter.beatBits)
    io.chi.txReq.flitPend := tx.reqPendReg
    io.chi.txReq.flitV    := tx.reqVReg
    io.chi.txReq.flit     := tx.reqFlitReg
    io.chi.txRsp.flitPend := tx.rspPendReg
    io.chi.txRsp.flitV    := tx.rspVReg
    io.chi.txRsp.flit     := tx.rspFlitReg
    io.chi.txDat.flitPend := tx.datPendReg
    io.chi.txDat.flitV    := tx.datVReg
    io.chi.txDat.flit     := tx.datFlitReg

    val rxSnpPop  = Wire(Bool()); rxSnpPop := false.B
    val rxRspPop  = Wire(Bool()); rxRspPop := false.B
    val rxDatPop  = Wire(Bool()); rxDatPop := false.B

    val rxSnpBuf = new RxChannelBuf(
      p.lCreditDepth, p.snpFlitBits, maxCred, rxState, txInRun, io.chi.rxLinkActiveReq, rxSnpChan,
      raw => ChiEFlitCodec.unpackSnp(p, raw).opcode === ChiESnpOp.SnpLCrdReturn.U(5), rxSnpPop
    )
    val rxRspBuf = new RxChannelBuf(
      p.lCreditDepth, p.rspFlitBits, maxCred, rxState, txInRun, io.chi.rxLinkActiveReq, io.chi.rxRsp,
      raw => ChiEFlitCodec.unpackRsp(p, raw).opcode === ChiERspOp.RespLCrdReturn.U(5), rxRspPop
    )
    val rxDatBuf = new RxChannelBuf(
      p.lCreditDepth, p.datFlitBits, maxCred, rxState, txInRun, io.chi.rxLinkActiveReq, io.chi.rxDat,
      raw => ChiEFlitCodec.unpackDat(p, raw).opcode === ChiEDatOp.DataLCrdReturn.U(4), rxDatPop
    )
    fsm.io.rxCanDeactivate := rxSnpBuf.credEmptyNext & rxRspBuf.credEmptyNext & rxDatBuf.credEmptyNext &
                              !fsm.io.rxSendLcrdv & (fsm.io.rxCreditsOut === 0.U(5)) &
                              ((txState === sDeac) | (txState === sStop))

    val cReqB = io.cluster.req.bits
    val cRspB = io.cluster.rspOut.bits
    val cDatB = io.cluster.datOut.bits
    val diagReg = RegInit(false.B)
    diagReg :=
      cReqB.addr.asBits.bits(63, p.addrBits).xorR ^ cReqB.srcId.asBits.xorR ^ cReqB.dstId.asBits.xorR ^
      cReqB.mask.asBits.xorR ^ cReqB.fetch ^ cReqB.privileged ^ cReqB.scEligible ^ cReqB.write ^ cReqB.cacheOp.asBits.xorR ^
      cRspB.txnId.asBits.xorR ^ cRspB.srcId.asBits.xorR ^ cRspB.dstId.asBits.xorR ^ cRspB.fault ^ cRspB.exclusiveOk ^
      cDatB.srcId.asBits.xorR ^ cDatB.dstId.asBits.xorR ^ cDatB.last ^ cDatB.fault ^ cDatB.exclusiveOk ^
      rxSnpBuf.headFlit.asBits.xorR ^ rxRspBuf.headFlit.asBits.xorR ^ rxDatBuf.headFlit.asBits.xorR

    val mshr = new MshrBank(parameter)
    io.activeMshrs := mshr.activeCnt
    val snp = new SnoopeeState(parameter)

    val rxSnpUnpacked = ChiEFlitCodec.unpackSnp(p, rxSnpBuf.headFlit)
    val rxSnpLineTag  = rxSnpUnpacked.addr.asBits.bits(p.snpAddrBits - 1, 3).asUInt

    val reqAlloc = buildClusterReqAlloc(parameter, io, mshr, snp, rxSnpBuf, rxSnpLineTag, txInRun, rxInRun, syscoConnected & syscoWantConn)
    syscoReqReg.foreach { sreq =>
      val canDisconnect = !mshr.anyActive & !snp.active & !snp.ignoreTrailRsp & !rxSnpBuf.valid & !rxSnpChan.flitV &
        !tx.reqVReg & !tx.rspVReg & !tx.datVReg
      when(!sreq & !syscoAckIn & syscoWantConn) { sreq := true.B }
      when(sreq & syscoAckIn & !syscoWantConn & canDisconnect) { sreq := false.B }
    }
    val earlyWrOverflow = buildSnoopeeAndClusterOut(parameter, io, mshr, snp, rxSnpBuf, rxSnpUnpacked, rxSnpLineTag, rxSnpPop, reqAlloc)
    io.diagParity := diagReg ^ earlyWrOverflow
    val (rxRspIsDbid, rxRspIsComp, clusterRspFire, clusterRspIdx) =
      buildRxRspAndClusterRsp(parameter, io, mshr, rxRspBuf, rxRspPop)
    val (rxDatFwdFire, rxDatMshrIdx, rxDatIsComp, rxDatIsFinalBeat, rxDatHomeNid, rxDatDbid, rxDatSrcId) =
      buildRxDatAndClusterDat(parameter, io, mshr, rxDatBuf, rxDatPop)
    val (txRspSendAck, compAckIdx, txRspSendSnp, txDatSendSnp, txDatSendWr, txDatSendWr64B, wrDatIdx) =
      buildTxSchedulers(parameter, io, mshr, snp, tx, txInRun, txInDeac, clusterRspFire, clusterRspIdx, reqAlloc)

    fsm.io.txHasPending := mshr.anyActive | snp.active | rxSnpBuf.valid | rxRspBuf.valid | rxDatBuf.valid |
                           tx.reqVReg | tx.rspVReg | tx.datVReg | io.cluster.req.valid |
                           io.chi.rxLinkActiveReq | rxInActOrRun |
                           rxSnpChan.flitV | io.chi.rxRsp.flitV | io.chi.rxDat.flitV |
                           !rxSnpBuf.credEmptyNext | !rxRspBuf.credEmptyNext | !rxDatBuf.credEmptyNext
    fsm.io.txAllCreditsReturned :=
      (tx.reqCred === 0.U(5)) & (tx.rspCred === 0.U(5)) & (tx.datCred === 0.U(5)) &
      !tx.reqVReg & !tx.rspVReg & !tx.datVReg &
      !tx.reqPendReg & !tx.rspPendReg & !tx.datPendReg &
      !io.chi.txReq.lcrdv & !io.chi.txRsp.lcrdv & !io.chi.txDat.lcrdv

    io.chi.txSActive := fsm.io.txSActive | (txState =/= sStop) | (rxState =/= sStop) |
                        mshr.anyActive | snp.active | rxSnpBuf.valid | rxRspBuf.valid | rxDatBuf.valid |
                        tx.reqVReg | tx.rspVReg | tx.datVReg | tx.reqPendReg | tx.rspPendReg | tx.datPendReg

    io.idle := !mshr.anyActive & !snp.active &
               !rxSnpBuf.valid & !rxRspBuf.valid & !rxDatBuf.valid &
               !tx.reqVReg & !tx.rspVReg & !tx.datVReg &
               !io.cluster.req.valid &
               !rxSnpChan.flitV & !io.chi.rxRsp.flitV & !io.chi.rxDat.flitV

    val hooks = FormalHooks(
      txRspSendAck, compAckIdx, txRspSendSnp, txDatSendSnp, txDatSendWr, txDatSendWr64B, wrDatIdx,
      rxRspIsDbid, rxRspIsComp, rxDatFwdFire, rxDatMshrIdx,
      rxDatIsComp, rxDatIsFinalBeat, rxDatHomeNid, rxDatDbid, rxDatSrcId, earlyWrOverflow
    )
    buildFormalLayers(parameter, io, mshr, snp, tx, rxSnpBuf, rxRspBuf, rxDatBuf, txState, rxState, hooks)
    if p.enableSysco then
      DitDahA1Formal.assumeEnabled(parameter.formalEnabled):
        val fPrevSyscoReq = RegInit(false.B)
        val fPrevSyscoAck = RegInit(false.B)
        fPrevSyscoReq := syscoReqOut
        fPrevSyscoAck := syscoAckIn
        val ackRise = !fPrevSyscoAck & syscoAckIn
        val ackFall = fPrevSyscoAck & !syscoAckIn
        DitDahA1Formal.assumeActive(!ackRise | fPrevSyscoReq, "chi_rnf_assume_sysco_ack_rise_after_req")
        DitDahA1Formal.assumeActive(!ackFall | !fPrevSyscoReq, "chi_rnf_assume_sysco_ack_fall_after_req_low")
        DitDahA1Formal.assumeActive(!(!syscoReqOut & !syscoAckIn) | !rxSnpChan.flitV, "chi_rnf_assume_no_snp_when_sysco_disconnected")
      DitDahA1Formal.safetyEnabled(parameter.formalEnabled):
        val fPrevReq = RegInit(false.B)
        val fPrevAck = RegInit(false.B)
        val fPrevActive = RegInit(false.B)
        val fPrevSnpBusy = RegInit(false.B)
        fPrevReq := syscoReqOut
        fPrevAck := syscoAckIn
        fPrevActive := mshr.anyActive
        fPrevSnpBusy := snp.active | rxSnpBuf.valid
        val reqRise = !fPrevReq & syscoReqOut
        val reqFall = fPrevReq & !syscoReqOut
        DitDahA1Formal.assertActive(!reqRise | !fPrevAck, "chi_rnf_sysco_req_rise_only_when_ack_low")
        DitDahA1Formal.assertActive(!reqFall | fPrevAck, "chi_rnf_sysco_req_fall_only_when_ack_high")
        DitDahA1Formal.assertActive(!reqFall | (!fPrevActive & !fPrevSnpBusy), "chi_rnf_sysco_disconnect_requires_quiesced")
        DitDahA1Formal.assertActive(!(io.cluster.req.valid & io.cluster.req.ready) | syscoConnected, "chi_rnf_sysco_no_req_when_not_connected")
      DitDahA1Formal.coverEnabled(parameter.formalEnabled):
        DitDahA1Formal.coverActive(syscoReqOut & syscoAckIn, "chi_rnf_cover_sysco_connected")
        DitDahA1Formal.coverActive(!syscoReqOut & syscoAckIn, "chi_rnf_cover_sysco_disconnecting")
        DitDahA1Formal.coverActive(!syscoReqOut & syscoAckIn & snp.active, "chi_rnf_cover_sysco_snoop_during_disconnect")
