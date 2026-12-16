// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.*
import java.lang.foreign.Arena
import me.jiuyang.syntheke.*
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}
import upickle.default.{ReadWriter, Writer}

// -----------------------------------------------------------------------------
// Sideband Snoop-Target Routing Bundle & Syntheke Protocol (HN-F -> ICN)
// -----------------------------------------------------------------------------

class ChiSnpTargetBundle(nodeIdBits: Int) extends Bundle:
  require(nodeIdBits >= 7 && nodeIdBits <= 11, s"CHI nodeIdBits must be in [7, 11], got $nodeIdBits")
  val nodeId = Aligned(UInt(nodeIdBits))

object ChiSnpTargetProtocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  type ResetRef = DomainRef[ResetDomain.type]

  final case class Shape(nodeIdBits: Int = 7) derives Writer
  final case class Facts(clock: ClockRef, reset: ResetRef) derives Writer
  final case class EdgeValue(nodeIdBits: Int) derives Writer

  type Down = Endpoint[Shape, Facts]
  type Up   = Endpoint[Shape, Facts]
  type Edge = EdgeValue

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    check(down.params.nodeIdBits >= 7 && down.params.nodeIdBits <= 11, s"CHI snpTarget nodeIdBits out of range")
    check(
      down.params.nodeIdBits == up.params.nodeIdBits,
      s"CHI snpTarget nodeIdBits mismatch: ${down.params.nodeIdBits} vs ${up.params.nodeIdBits}"
    )
    for d <- down.facts; u <- up.facts do
      check(
        for _ <- d.clock.properties; _ <- u.clock.properties yield d.clock == u.clock,
        s"CHI snpTarget clock domain mismatch: ${d.clock} vs ${u.clock}"
      )
      check(
        for _ <- d.reset.properties; _ <- u.reset.properties yield d.reset == u.reset,
        s"CHI snpTarget reset domain mismatch: ${d.reset} vs ${u.reset}"
      )
    EdgeValue(down.params.nodeIdBits)

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (
      down.map(identity, x => Facts(f(x.clock), f(x.reset))),
      up.map(identity, x => Facts(f(x.clock), f(x.reset))),
      edge
    )

  def portType(edge: Edge): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(Vector(ProtocolInterface.Field("nodeId", ProtocolInterface.UInt(edge.nodeIdBits))))

// -----------------------------------------------------------------------------
// Reusable CHI-E Bit-Exact Field Slice Helpers & Per-Channel L-Credit Endpoints
// -----------------------------------------------------------------------------

private[a1] object ChiEChannelHelpers:
  def fieldU(raw: Referable[UInt], layout: Vector[ChiEFlitCodec.FieldSlice], name: String)(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    val f = layout.find(_.name == name).getOrElse(throw IllegalArgumentException(s"Unknown CHI field: $name"))
    raw.asBits.bits(f.msb, f.lsb).asUInt

  def fieldB(raw: Referable[UInt], layout: Vector[ChiEFlitCodec.FieldSlice], name: String)(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[Bool] =
    val f = layout.find(_.name == name).getOrElse(throw IllegalArgumentException(s"Unknown CHI field: $name"))
    require(f.width == 1, s"CHI field $name is not 1-bit")
    raw.asBits.bit(f.lsb)

  def addW(a: Referable[UInt], b: Referable[UInt], w: Int)(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    (a + b).asBits.bits(w - 1, 0).asUInt

  def subW(a: Referable[UInt], b: Referable[UInt], w: Int)(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    (a - b).asBits.bits(w - 1, 0).asUInt

  def boolU(b: Referable[Bool], w: Int)(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    b.?(1.U(w), 0.U(w))

  def log2Ceil(n: Int): Int =
    if n <= 1 then 1 else 32 - Integer.numberOfLeadingZeros(n - 1)

  final case class RxFifoHandle(
    deqValid: Referable[Bool],
    deqFlit: Referable[UInt],
    creditsOut: Referable[UInt],
    creditsOutNext: Referable[UInt],
    credEmptyNext: Referable[Bool],
    fifoUsed: Referable[UInt],
    lcrdvOut: Referable[Bool],
    enqFire: Referable[Bool]
  )

  /** Per-channel CHI-E RX L-Credit endpoint with registered FIFO, optional empty-FIFO cut-through, LCrdReturn absorption, and coupled TX/RX LCRDV gating. */
  def makeRxEndpointRaw(
    flitV: Referable[Bool],
    flit: Referable[UInt],
    flitBits: Int,
    lCreditDepth: Int,
    rxState: Referable[UInt],
    txInRun: Referable[Bool],
    rxLinkActiveReq: Referable[Bool],
    isLCrdReturn: Referable[UInt] => Referable[Bool],
    deqReady: Referable[Bool],
    cutThrough: Boolean = false
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): RxFifoHandle =
    val sRun    = ChiELinkState.Run.U(2)
    val maxCred = lCreditDepth.U(5)
    val ptrW    = log2Ceil(lCreditDepth)
    val depthM1 = (lCreditDepth - 1).U(ptrW)

    val mem       = Seq.fill(lCreditDepth)(RegInit(0.U(flitBits)))
    val rdPtr     = RegInit(0.U(ptrW))
    val wrPtr     = RegInit(0.U(ptrW))
    val countReg  = RegInit(0.U(5))
    val credOut   = RegInit(0.U(5))
    val lcrdvReg  = RegInit(false.B)

    val flitIsRet    = isLCrdReturn(flit)
    val canConsume   = flitV & (credOut =/= 0.U(5))
    val fifoNonEmpty = countReg =/= 0.U(5)
    val bypassValid  = if cutThrough then !fifoNonEmpty & canConsume & !flitIsRet else false.B

    val deqValid = fifoNonEmpty | bypassValid
    val fifoHead = Wire(UInt(flitBits))
    fifoHead := mem(0)
    for i <- 1 until lCreditDepth do
      when(rdPtr === i.U(ptrW)) { fifoHead := mem(i) }
    val deqFlit = if cutThrough then fifoNonEmpty.?(fifoHead, flit) else fifoHead

    val bypassFire = bypassValid & deqReady
    val enqFire    = canConsume & !flitIsRet & !bypassFire & (countReg < maxCred)
    val deqFire    = fifoNonEmpty & deqReady

    val nextCount  = subW(addW(countReg, boolU(enqFire, 5), 5), boolU(deqFire, 5), 5)
    val credAfter  = subW(credOut, boolU(canConsume, 5), 5)
    val totalAfter = addW(nextCount, credAfter, 5)
    val grantCred  = (rxState === sRun) & rxLinkActiveReq & txInRun & (totalAfter < maxCred)

    when(enqFire) {
      for i <- 0 until lCreditDepth do
        when(wrPtr === i.U(ptrW)) { mem(i) := flit }
      if lCreditDepth > 1 then
        wrPtr := (wrPtr === depthM1).?(0.U(ptrW), addW(wrPtr, 1.U(ptrW), ptrW))
    }
    when(deqFire) {
      if lCreditDepth > 1 then
        rdPtr := (rdPtr === depthM1).?(0.U(ptrW), addW(rdPtr, 1.U(ptrW), ptrW))
    }

    countReg := nextCount
    lcrdvReg := grantCred
    credOut  := grantCred.?(addW(credAfter, 1.U(5), 5), credAfter)

    RxFifoHandle(
      deqValid = deqValid,
      deqFlit = deqFlit,
      creditsOut = credOut,
      creditsOutNext = credAfter,
      credEmptyNext = (credAfter === 0.U(5)) & !lcrdvReg,
      fifoUsed = countReg,
      lcrdvOut = lcrdvReg,
      enqFire = enqFire
    )

  def makeRxEndpoint(
    ch: Ref[ChiEChannel],
    flitBits: Int,
    lCreditDepth: Int,
    rxState: Referable[UInt],
    txInRun: Referable[Bool],
    rxLinkActiveReq: Referable[Bool],
    isLCrdReturn: Referable[UInt] => Referable[Bool],
    deqReady: Referable[Bool],
    cutThrough: Boolean = false
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): RxFifoHandle =
    val h = makeRxEndpointRaw(ch.flitV, ch.flit, flitBits, lCreditDepth, rxState, txInRun, rxLinkActiveReq, isLCrdReturn, deqReady, cutThrough)
    ch.lcrdv := h.lcrdvOut
    h

  final case class TxHandle(
    enqReady: Referable[Bool],
    txFire: Referable[Bool],
    credits: Referable[UInt],
    allReturned: Referable[Bool],
    flitPendOut: Referable[Bool],
    flitVOut: Referable[Bool],
    flitOut: Referable[UInt]
  )

  /** Per-channel CHI-E TX L-Credit endpoint with registered FLITPEND/FLITV/FLIT. */
  def makeTxEndpoint(
    ch: Ref[ChiEChannel],
    flitBits: Int,
    lCreditDepth: Int,
    txState: Referable[UInt],
    enqValid: Referable[Bool],
    enqFlit: Referable[UInt],
    onFireSideband: Option[(Referable[Bool], Referable[Bool]) => Unit] = None
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): TxHandle =
    val sRun    = ChiELinkState.Run.U(2)
    val sDeac   = ChiELinkState.Deactivate.U(2)
    val maxCred = lCreditDepth.U(5)

    val credReg = RegInit(0.U(5))
    val pendReg = RegInit(false.B)
    val vReg    = RegInit(false.B)
    val flitReg = RegInit(0.U(flitBits))

    val inRun   = txState === sRun
    val inDeac  = txState === sDeac
    val canSend = inRun & pendReg & (credReg =/= 0.U(5))
    val txFire  = enqValid & canSend
    val retFire = inDeac & pendReg & (credReg =/= 0.U(5))
    val anyFire = txFire | retFire

    val credInc = ch.lcrdv & (credReg < maxCred)
    val nextCred = subW(addW(credReg, boolU(credInc, 5), 5), boolU(anyFire, 5), 5)

    credReg := nextCred
    pendReg := inRun | (inDeac & ((nextCred =/= 0.U(5)) | anyFire))
    vReg    := anyFire
    when(txFire) {
      flitReg := enqFlit
    }.otherwise {
      when(retFire) { flitReg := 0.U(flitBits) }
    }
    onFireSideband.foreach(fn => fn(txFire, retFire))

    ch.flitPend := pendReg
    ch.flitV    := vReg
    ch.flit     := flitReg

    TxHandle(
      enqReady = canSend,
      txFire = txFire,
      credits = credReg,
      allReturned = (credReg === 0.U(5)) & !vReg & !pendReg & !ch.lcrdv,
      flitPendOut = pendReg,
      flitVOut = vReg,
      flitOut = flitReg
    )

  /** Priority / round-robin selector returning index in [0, n-1]. */
  def rrSelect(valids: Seq[Referable[Bool]], ptr: Referable[UInt], idxW: Int)(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bool], Referable[UInt]) =
    val n = valids.size
    if n == 1 then (valids.head, 0.U(idxW))
    else
      val anyV = valids.reduce(_ | _)
      val picks = (0 until n).map { base =>
        (0 until n).reverse.foldLeft[Referable[UInt]](base.U(idxW)) { (acc, off) =>
          val k = (base + off) % n
          valids(k).?(k.U(idxW), acc)
        }
      }
      val chosen = Wire(UInt(idxW))
      chosen := picks(0)
      for base <- 1 until n do
        when(ptr === base.U(idxW)) { chosen := picks(base) }
      (anyV, chosen)

// -----------------------------------------------------------------------------
// DitDahA1ChiHnf: Directory Home Node (HN-F) with Non-Blocking PoC, True DCT & True DMT
// -----------------------------------------------------------------------------

case class DitDahA1ChiHnfParameter(
  chi: ChiEParameter = ChiEParameter(),
  hnfNodeId: Int = 16,
  snfNodeId: Int = 32,
  rnfNodeIds: Vector[Int] = Vector(0, 1),
  rniNodeIds: Vector[Int] = Vector(8),
  pocEntries: Int = 4,
  dirEntries: Int = 16,
  dirWays: Int = 1,
  enableFormalLayers: Boolean = false,
  exportIdle: Boolean = false
) extends Parameter derives ReadWriter:
  chi.validate()
  require(pocEntries >= 2 && pocEntries <= 8, s"HN-F pocEntries must be in [2, 8], got $pocEntries")
  require(dirEntries >= 2 && (dirEntries & (dirEntries - 1)) == 0, s"HN-F dirEntries must be power of 2 >= 2, got $dirEntries")
  require(Set(1, 2, 4).contains(dirWays), s"HN-F dirWays must be 1, 2, or 4, got $dirWays")
  require(dirEntries >= dirWays * 2, s"HN-F dirEntries ($dirEntries) must be >= 2 * dirWays ($dirWays)")
  require(rnfNodeIds.nonEmpty && rnfNodeIds.size <= 4, s"HN-F requires 1..4 RN-F node IDs, got ${rnfNodeIds.size}")
  require(rniNodeIds.size <= 2, s"HN-F supports 0..2 RN-I node IDs, got ${rniNodeIds.size}")
  private val maxNode = (1 << chi.nodeIdBits) - 1
  private val allIds = Vector(hnfNodeId, snfNodeId) ++ rnfNodeIds ++ rniNodeIds
  require(allIds.forall(id => id >= 0 && id <= maxNode), s"CHI node IDs out of [0, $maxNode]: $allIds")
  require(allIds.distinct.size == allIds.size, s"Duplicate CHI node IDs in HN-F config: $allIds")

  def numRnf: Int = rnfNodeIds.size
  def numRni: Int = rniNodeIds.size
  def dirSets: Int = dirEntries / dirWays
  def useSramDir: Boolean = dirWays > 1 || dirEntries > 64
  def lineBeats: Int = 512 / chi.dataBits
  def dataBytes: Int = chi.dataBits / 8

class DitDahA1ChiHnfLayers(parameter: DitDahA1ChiHnfParameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiHnfProbe(parameter: DitDahA1ChiHnfParameter)
    extends DVBundle[DitDahA1ChiHnfParameter, DitDahA1ChiHnfLayers](parameter)

class DitDahA1ChiHnfIO(parameter: DitDahA1ChiHnfParameter) extends HWBundle(parameter):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val icn    = Flipped(new ChiELinkPort(parameter.chi, hasSnp = true))
  val snpTgt = Aligned(new ChiSnpTargetBundle(parameter.chi.nodeIdBits))
  val mem    = Aligned(new ChiELinkPort(parameter.chi, hasSnp = false))
  val status = Aligned(new PulseBundle)
  val idle   = Option.when(parameter.exportIdle)(Aligned(Bool()))

@generator
object DitDahA1ChiHnf
    extends Generator[DitDahA1ChiHnfParameter, DitDahA1ChiHnfLayers, DitDahA1ChiHnfIO, DitDahA1ChiHnfProbe]:
  override def moduleName(parameter: DitDahA1ChiHnfParameter): String = "DitDahA1ChiHnf"

  def architecture(parameter: DitDahA1ChiHnfParameter) =
    import ChiEChannelHelpers.*

    val io = summon[Interface[DitDahA1ChiHnfIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val p          = parameter.chi
    val numRnf     = parameter.numRnf
    val rnfIdxW    = log2Ceil(numRnf)
    val pocCount   = parameter.pocEntries
    val pocIdxW    = log2Ceil(pocCount)
    val useSramDir = parameter.useSramDir
    val dirWays    = parameter.dirWays
    val dirWayW    = log2Ceil(dirWays)
    val dirCount   = parameter.dirSets
    val dirIdxW    = log2Ceil(dirCount)
    val lineBits   = p.addrBits - 6
    val dirTagW    = lineBits - dirIdxW
    val lineBeats  = parameter.lineBeats
    val beatIdxW   = log2Ceil(lineBeats)
    val dataBytes  = parameter.dataBytes
    val singleSize = Integer.numberOfTrailingZeros(dataBytes)
    val hnfIdU     = parameter.hnfNodeId.U(p.nodeIdBits)
    val snfIdU     = parameter.snfNodeId.U(p.nodeIdBits)

    val reqLayout = ChiEFlitCodec.reqLayout(p)
    val snpLayout = ChiEFlitCodec.snpLayout(p)
    val rspLayout = ChiEFlitCodec.rspLayout(p)
    val datLayout = ChiEFlitCodec.datLayout(p)

    // -------------------------------------------------------------------------
    // 1. Coupled Symmetric CHI-E Link Activation FSMs (ICN-side + Memory/SN-F-side)
    // -------------------------------------------------------------------------
    val sStop = ChiELinkState.Stop.U(2)
    val sAct  = ChiELinkState.Activate.U(2)
    val sRun  = ChiELinkState.Run.U(2)
    val sDeac = ChiELinkState.Deactivate.U(2)

    val icnLinkFsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
    val memLinkFsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))

    val icnTxState = icnLinkFsm.io.txState
    val icnRxState = icnLinkFsm.io.rxState
    val memTxState = memLinkFsm.io.txState
    val memRxState = memLinkFsm.io.rxState

    val icnTxInRun    = icnLinkFsm.io.txCanSendFlit
    val icnRxActOrRun = (icnRxState === sAct) | (icnRxState === sRun)
    val memTxInRun    = memLinkFsm.io.txCanSendFlit
    val memRxActOrRun = (memRxState === sAct) | (memRxState === sRun)

    val icnTxHasPend = Wire(Bool())
    val icnTxAllRet  = Wire(Bool())
    val icnRxCanDeac = Wire(Bool())
    val memTxHasPend = Wire(Bool())
    val memTxAllRet  = Wire(Bool())
    val memRxCanDeac = Wire(Bool())
    val memWakeNeed  = Wire(Bool())

    // Note: io.icn is Flipped(ChiELinkPort), so HN-F TX drives rxLinkActiveReq/rxSActive and receives rxLinkActiveAck;
    // HN-F RX receives txLinkActiveReq/txSActive and drives txLinkActiveAck.
    icnLinkFsm.io.clock.clock          := io.clock.clock
    icnLinkFsm.io.reset.reset          := io.reset.reset
    icnLinkFsm.io.txEnable             := (io.icn.txLinkActiveReq | icnRxActOrRun) & (icnRxState =/= sDeac)
    icnLinkFsm.io.txHasPending         := icnTxHasPend
    icnLinkFsm.io.txAllCreditsReturned := icnTxAllRet
    icnLinkFsm.io.txLinkActiveAck      := io.icn.rxLinkActiveAck
    icnLinkFsm.io.rxLinkActiveReq      := io.icn.txLinkActiveReq
    icnLinkFsm.io.rxSActive            := io.icn.txSActive
    icnLinkFsm.io.rxReady              := (icnTxState =/= sDeac) & !((icnTxState === sStop) & io.icn.rxLinkActiveAck)
    icnLinkFsm.io.rxCreditFree         := false.B
    icnLinkFsm.io.rxFlitV              := false.B
    icnLinkFsm.io.rxCanDeactivate      := icnRxCanDeac

    io.icn.rxLinkActiveReq := icnLinkFsm.io.txLinkActiveReq
    io.icn.txLinkActiveAck := icnLinkFsm.io.rxLinkActiveAck
    val icnSyscoAckReg = Option.when(p.enableSysco)(RegInit(false.B))
    val icnSyscoCanDrop = Wire(Bool()); icnSyscoCanDrop := false.B
    icnSyscoAckReg.foreach { ack =>
      when(!ack & io.icn.txSyscoReq.get) { ack := true.B }
      when(ack & !io.icn.txSyscoReq.get & icnSyscoCanDrop) { ack := false.B }
      io.icn.txSyscoAck.get := ack
      io.icn.rxSyscoReq.get := false.B
    }

    memLinkFsm.io.clock.clock          := io.clock.clock
    memLinkFsm.io.reset.reset          := io.reset.reset
    memLinkFsm.io.txEnable             := (io.mem.rxLinkActiveReq | memRxActOrRun | memWakeNeed) & (memRxState =/= sDeac)
    memLinkFsm.io.txHasPending         := memTxHasPend
    memLinkFsm.io.txAllCreditsReturned := memTxAllRet
    memLinkFsm.io.txLinkActiveAck      := io.mem.txLinkActiveAck
    memLinkFsm.io.rxLinkActiveReq      := io.mem.rxLinkActiveReq
    memLinkFsm.io.rxSActive            := io.mem.rxSActive
    memLinkFsm.io.rxReady              := (memTxState =/= sDeac) & !((memTxState === sStop) & io.mem.txLinkActiveAck)
    memLinkFsm.io.rxCreditFree         := false.B
    memLinkFsm.io.rxFlitV              := false.B
    memLinkFsm.io.rxCanDeactivate      := memRxCanDeac

    io.mem.txLinkActiveReq := memLinkFsm.io.txLinkActiveReq
    io.mem.rxLinkActiveAck := memLinkFsm.io.rxLinkActiveAck

    // -------------------------------------------------------------------------
    // 2. Independent Per-Channel L-Credit RX & TX Endpoints
    // -------------------------------------------------------------------------
    val rnReqReady  = Wire(Bool())
    val rnRspReady  = Wire(Bool())
    val rnDatReady  = Wire(Bool())
    val snfRspReady = Wire(Bool())
    val snfDatReady = Wire(Bool())

    val rnReqRx  = makeRxEndpoint(
      io.icn.txReq, p.reqFlitBits, p.lCreditDepth, icnRxState, icnTxInRun, io.icn.txLinkActiveReq,
      raw => fieldU(raw, reqLayout, "opcode") === ChiEReqOp.ReqLCrdReturn.U(7), rnReqReady, cutThrough = true
    )
    val rnRspRx  = makeRxEndpoint(
      io.icn.txRsp, p.rspFlitBits, p.lCreditDepth, icnRxState, icnTxInRun, io.icn.txLinkActiveReq,
      raw => fieldU(raw, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5), rnRspReady, cutThrough = true
    )
    val rnDatRx  = makeRxEndpoint(
      io.icn.txDat, p.datFlitBits, p.lCreditDepth, icnRxState, icnTxInRun, io.icn.txLinkActiveReq,
      raw => fieldU(raw, datLayout, "opcode") === ChiEDatOp.DataLCrdReturn.U(4), rnDatReady, cutThrough = true
    )
    val snfRspRx = makeRxEndpoint(
      io.mem.rxRsp, p.rspFlitBits, p.lCreditDepth, memRxState, memTxInRun, io.mem.rxLinkActiveReq,
      raw => fieldU(raw, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5), snfRspReady, cutThrough = true
    )
    val snfDatRx = makeRxEndpoint(
      io.mem.rxDat, p.datFlitBits, p.lCreditDepth, memRxState, memTxInRun, io.mem.rxLinkActiveReq,
      raw => fieldU(raw, datLayout, "opcode") === ChiEDatOp.DataLCrdReturn.U(4), snfDatReady, cutThrough = true
    )

    val snpSendValid = Wire(Bool())
    val snpSendFlit  = Wire(UInt(p.snpFlitBits))
    val snpSendTgtId = Wire(UInt(p.nodeIdBits))
    val snpTgtReg    = RegInit(0.U(p.nodeIdBits))

    val rnRspSendValid = Wire(Bool())
    val rnRspSendFlit  = Wire(UInt(p.rspFlitBits))
    val rnDatSendValid = Wire(Bool())
    val rnDatSendFlit  = Wire(UInt(p.datFlitBits))

    val memReqSendValid = Wire(Bool())
    val memReqSendFlit  = Wire(UInt(p.reqFlitBits))
    val memRspSendValid = Wire(Bool())
    val memRspSendFlit  = Wire(UInt(p.rspFlitBits))
    val memDatSendValid = Wire(Bool())
    val memDatSendFlit  = Wire(UInt(p.datFlitBits))

    val snpTx = makeTxEndpoint(
      io.icn.rxSnp.get, p.snpFlitBits, p.lCreditDepth, icnTxState, snpSendValid, snpSendFlit,
      Some((fire, ret) =>
        when(fire) { snpTgtReg := snpSendTgtId }.otherwise { when(ret) { snpTgtReg := 0.U(p.nodeIdBits) } }
      )
    )
    io.snpTgt.nodeId := snpTgtReg

    val rnRspTx  = makeTxEndpoint(io.icn.rxRsp, p.rspFlitBits, p.lCreditDepth, icnTxState, rnRspSendValid, rnRspSendFlit)
    val rnDatTx  = makeTxEndpoint(io.icn.rxDat, p.datFlitBits, p.lCreditDepth, icnTxState, rnDatSendValid, rnDatSendFlit)
    val memReqTx = makeTxEndpoint(io.mem.txReq, p.reqFlitBits, p.lCreditDepth, memTxState, memReqSendValid, memReqSendFlit)
    val memRspTx = makeTxEndpoint(io.mem.txRsp, p.rspFlitBits, p.lCreditDepth, memTxState, memRspSendValid, memRspSendFlit)
    val memDatTx = makeTxEndpoint(io.mem.txDat, p.datFlitBits, p.lCreditDepth, memTxState, memDatSendValid, memDatSendFlit)

    icnRxCanDeac := rnReqRx.credEmptyNext & rnRspRx.credEmptyNext & rnDatRx.credEmptyNext &
      !icnLinkFsm.io.rxSendLcrdv & (icnLinkFsm.io.rxCreditsOut === 0.U(5)) &
      ((icnTxState === sDeac) | (icnTxState === sStop))
    memRxCanDeac := snfRspRx.credEmptyNext & snfDatRx.credEmptyNext &
      !memLinkFsm.io.rxSendLcrdv & (memLinkFsm.io.rxCreditsOut === 0.U(5)) &
      ((memTxState === sDeac) | (memTxState === sStop))
    icnTxAllRet  := snpTx.allReturned & rnRspTx.allReturned & rnDatTx.allReturned
    memTxAllRet  := memReqTx.allReturned & memRspTx.allReturned & memDatTx.allReturned

    // -------------------------------------------------------------------------
    // 3. Exact Per-RN-F Directory / Snoop Filter (FF array or Multi-Way StorageArray SRAM)
    // -------------------------------------------------------------------------
    val dirValid    = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(false.B)))
    val dirTag      = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(0.U(dirTagW))))
    val dirSharers  = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(0.B(numRnf))))
    val dirHasOwner = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(false.B)))
    val dirOwner    = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(0.U(rnfIdxW))))
    val dirDirty    = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(false.B)))
    val dirUnique   = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(false.B)))

    val dirMetaW     = dirTagW + numRnf + 1 + rnfIdxW + 1 + 1
    val sramRdEn     = Option.when(useSramDir)(Wire(Bool()))
    val sramRdSet    = Option.when(useSramDir)(Wire(UInt(dirIdxW)))
    val sramWrEn     = Option.when(useSramDir)(Wire(Bool()))
    val sramWrSet    = Option.when(useSramDir)(Wire(UInt(dirIdxW)))
    val sramWrWay    = Option.when(useSramDir)(Wire(UInt(dirWayW)))
    val sramWrData   = Option.when(useSramDir)(Wire(UInt(dirMetaW)))
    val sramValidVec = Option.when(useSramDir)(Seq.fill(dirWays)(RegInit(0.B(dirCount))))
    val sramRdValid  = Option.when(useSramDir)(RegInit(0.B(dirWays)))
    val sramVictimRr = Option.when(useSramDir)(RegInit(0.U(dirWayW)))
    val sramReads    = Option.when(useSramDir) {
      Seq.tabulate(dirWays) { w =>
        StorageArray(
          s"chiHnfDir_w$w",
          dirCount,
          dirMetaW,
          sramRdSet.get,
          sramWrSet.get,
          sramWrData.get,
          sramWrEn.get & (sramWrWay.get === w.U(dirWayW)),
          sramRdEn.get,
          io.clock.clock
        )
      }
    }
    val pocDirWay      = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(0.U(dirWayW))))
    val pocDirLoaded   = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(false.B)))
    val pocDirWrPend   = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(false.B)))
    val pocDirValid    = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(false.B)))
    val pocDirEntryTag = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(0.U(dirTagW))))
    val pocDirSharers  = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(0.B(numRnf))))
    val pocDirHasOwner = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(false.B)))
    val pocDirOwner    = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(0.U(rnfIdxW))))
    val pocDirDirty    = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(false.B)))
    val pocDirUnique   = Option.when(useSramDir)(Seq.fill(pocCount)(RegInit(false.B)))

    def matchRnfNode(nodeId: Referable[UInt])(using Block): (Referable[Bool], Referable[UInt]) =
      val hits = parameter.rnfNodeIds.map(id => nodeId === id.U(p.nodeIdBits))
      val isRnf = hits.reduce(_ | _)
      val idx = hits.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(rnfIdxW)) {
        case (acc, (h, i)) => h.?(i.U(rnfIdxW), acc)
      }
      (isRnf, idx)

    def rnfNodeIdOf(idx: Referable[UInt])(using Block): Referable[UInt] =
      val out = Wire(UInt(p.nodeIdBits))
      out := parameter.rnfNodeIds.head.U(p.nodeIdBits)
      for i <- 1 until numRnf do
        when(idx === i.U(rnfIdxW)) { out := parameter.rnfNodeIds(i).U(p.nodeIdBits) }
      out

    def rnfBitMask(idx: Referable[UInt])(using Block): Referable[Bits] =
      if numRnf == 1 then 1.B(1)
      else
        val out = Wire(Bits(numRnf))
        out := 1.B(numRnf)
        for i <- 1 until numRnf do
          when(idx === i.U(rnfIdxW)) { out := (1 << i).B(numRnf) }
        out

    def rnfBitAt(mask: Referable[Bits], idx: Referable[UInt])(using Block): Referable[Bool] =
      if numRnf == 1 then mask.bit(0)
      else
        val out = Wire(Bool())
        out := mask.bit(0)
        for i <- 1 until numRnf do
          when(idx === i.U(rnfIdxW)) { out := mask.bit(i) }
        out

    def beatBitMask(idx: Referable[UInt])(using Block): Referable[Bits] =
      if lineBeats == 1 then 1.B(1)
      else
        val out = Wire(Bits(lineBeats))
        out := 1.B(lineBeats)
        for i <- 1 until lineBeats do
          when(idx === i.U(beatIdxW)) { out := (1 << i).B(lineBeats) }
        out

    def lowestSetIdx(mask: Referable[Bits])(using Block): Referable[UInt] =
      (0 until numRnf).reverse.foldLeft[Referable[UInt]](0.U(rnfIdxW)) { (acc, i) =>
        mask.bit(i).?(i.U(rnfIdxW), acc)
      }

    def dirClear(e: Int)(using Block): Unit =
      dirValid.get(e)    := false.B
      dirSharers.get(e)  := 0.B(numRnf)
      dirHasOwner.get(e) := false.B
      dirDirty.get(e)    := false.B
      dirUnique.get(e)   := false.B

    def dirSetSingle(e: Int, tag: Referable[UInt], ownerIdx: Referable[UInt], dirty: Referable[Bool])(using Block): Unit =
      dirValid.get(e)    := true.B
      dirTag.get(e)      := tag
      dirSharers.get(e)  := rnfBitMask(ownerIdx)
      dirHasOwner.get(e) := true.B
      dirOwner.get(e)    := ownerIdx
      dirDirty.get(e)    := dirty
      dirUnique.get(e)   := true.B

    def dirRemoveSharers(e: Int, dropMask: Referable[Bits])(using Block): Unit =
      val rem = dirSharers.get(e) & ~dropMask
      when(rem === 0.B(numRnf)) {
        dirClear(e)
      }.otherwise {
        dirSharers.get(e) := rem
        val ownerDropped = rnfBitAt(dropMask, dirOwner.get(e))
        when(dirHasOwner.get(e) & ownerDropped) {
          dirHasOwner.get(e) := false.B
          dirDirty.get(e)    := false.B
          dirUnique.get(e)   := false.B
        }.otherwise {
          when(dirHasOwner.get(e)) {
            dirUnique.get(e) := rem === rnfBitMask(dirOwner.get(e))
          }
        }
      }

    def dirUpdateShared(
      e: Int,
      tag: Referable[UInt],
      addIdx: Referable[UInt],
      addIsDirtyOwner: Referable[Bool],
      keepSnoopee: Referable[Bool],
      snoopeeIdx: Referable[UInt],
      snoopeeDirtyOwner: Referable[Bool]
    )(using Block): Unit =
      val addBit = rnfBitMask(addIdx)
      val snpBit = rnfBitMask(snoopeeIdx)
      val baseSh = dirValid.get(e).?(dirSharers.get(e), 0.B(numRnf))
      val pruned = keepSnoopee.?(baseSh, baseSh & ~snpBit)
      val nextSh = pruned | addBit
      val onlyRequester = nextSh === addBit
      dirValid.get(e)   := true.B
      dirTag.get(e)     := tag
      dirSharers.get(e) := nextSh
      when(onlyRequester) {
        dirHasOwner.get(e) := true.B
        dirOwner.get(e)    := addIdx
        dirUnique.get(e)   := true.B
        dirDirty.get(e)    := addIsDirtyOwner
      }.otherwise {
        dirUnique.get(e) := false.B
        when(addIsDirtyOwner) {
          dirHasOwner.get(e) := true.B
          dirOwner.get(e)    := addIdx
          dirDirty.get(e)    := true.B
        }.otherwise {
          when(keepSnoopee & snoopeeDirtyOwner) {
            dirHasOwner.get(e) := true.B
            dirOwner.get(e)    := snoopeeIdx
            dirDirty.get(e)    := true.B
          }.otherwise {
            dirHasOwner.get(e) := false.B
            dirDirty.get(e)    := false.B
          }
        }
      }

    // -------------------------------------------------------------------------
    // 4. Non-Blocking Multi-MSHR PoC Tracker (pocEntries = 2..8)
    // -------------------------------------------------------------------------
    val pIdle           = 0.U(4)
    val pLookup         = 1.U(4)
    val pSnpSend        = 2.U(4)
    val pSnpWait        = 3.U(4)
    val pMemRdReq       = 4.U(4)
    val pMemRdWait      = 5.U(4)
    val pSendRnRsp      = 6.U(4)
    val pWaitRnDat      = 7.U(4)
    val pMemWrReq       = 8.U(4)
    val pMemWrWaitDbid  = 9.U(4)
    val pMemWrSendDat   = 10.U(4)
    val pMemWrWaitComp  = 11.U(4)
    val pSendRnDat      = 12.U(4)
    val pWaitAck        = 13.U(4)
    val pMemRdRetryWait = 14.U(4)
    val pMemWrRetryWait = 15.U(4)

    val pocState         = Seq.fill(pocCount)(RegInit(pIdle))
    val pocSrcId         = Seq.fill(pocCount)(RegInit(0.U(p.nodeIdBits)))
    val pocTxnId         = Seq.fill(pocCount)(RegInit(0.U(p.txnIdBits)))
    val pocOpcode        = Seq.fill(pocCount)(RegInit(0.U(7)))
    val pocSize          = Seq.fill(pocCount)(RegInit(0.U(3)))
    val pocAddr          = Seq.fill(pocCount)(RegInit(0.U(p.addrBits)))
    val pocNs            = Seq.fill(pocCount)(RegInit(false.B))
    val pocQos           = Seq.fill(pocCount)(RegInit(0.U(4)))
    val pocMemAttr       = Seq.fill(pocCount)(RegInit(0.U(4)))
    val pocOrder         = Seq.fill(pocCount)(RegInit(0.U(2)))
    val pocTraceTag      = Seq.fill(pocCount)(RegInit(false.B))
    val pocRsvdc         = Option.when(p.reqRsvdcBits > 0)(Seq.fill(pocCount)(RegInit(0.U(p.reqRsvdcBits))))
    val pocExpCompAck    = Seq.fill(pocCount)(RegInit(false.B))
    val pocNeedRnReadRcpt = Seq.fill(pocCount)(RegInit(false.B))
    val pocSentRnReadRcpt = Seq.fill(pocCount)(RegInit(false.B))
    val pocIsRnf         = Seq.fill(pocCount)(RegInit(false.B))
    val pocSrcRnfIdx     = Seq.fill(pocCount)(RegInit(0.U(rnfIdxW)))
    val pocDirIdx        = Seq.fill(pocCount)(RegInit(0.U(dirIdxW)))
    val pocDirTag        = Seq.fill(pocCount)(RegInit(0.U(dirTagW)))

    val pocBackInv       = Seq.fill(pocCount)(RegInit(false.B))
    val pocMultiSnp      = Seq.fill(pocCount)(RegInit(false.B))
    val pocFwdPrimary    = Seq.fill(pocCount)(RegInit(0.U(rnfIdxW)))
    val pocSnpMask       = Seq.fill(pocCount)(RegInit(0.B(numRnf)))
    val pocSnpWait       = Seq.fill(pocCount)(RegInit(0.B(numRnf)))
    val pocSnpOp         = Seq.fill(pocCount)(RegInit(0.U(5)))
    val pocSnpFwd        = Seq.fill(pocCount)(RegInit(false.B))
    val pocSnpRetToSrc   = Seq.fill(pocCount)(RegInit(false.B))
    val pocSnpRetTarget  = Seq.fill(pocCount)(RegInit(0.U(rnfIdxW)))
    val pocSnpAddr       = Seq.fill(pocCount)(RegInit(0.U(p.snpAddrBits)))
    val pocSnpTargetIdx  = Seq.fill(pocCount)(RegInit(0.U(rnfIdxW)))
    val pocDctHit        = Seq.fill(pocCount)(RegInit(false.B))
    val pocFwdState      = Seq.fill(pocCount)(RegInit(0.U(3)))
    val pocSnpRespState  = Seq.fill(pocCount)(RegInit(0.U(3)))
    val pocSnpGotData    = Seq.fill(pocCount)(RegInit(false.B))
    val pocSnpDataDirty  = Seq.fill(pocCount)(RegInit(false.B))
    val pocSnpGotBeats   = Seq.fill(pocCount)(RegInit(0.B(lineBeats)))

    val pocNeedCompAck   = Seq.fill(pocCount)(RegInit(false.B))
    val pocGotCompAck    = Seq.fill(pocCount)(RegInit(false.B))
    val pocDmtSent       = Seq.fill(pocCount)(RegInit(false.B))
    val pocFwdSnpUsed    = Seq.fill(pocCount)(RegInit(false.B))
    val pocGotReadRcpt   = Seq.fill(pocCount)(RegInit(false.B))
    val pocGotSnfDbid    = Seq.fill(pocCount)(RegInit(false.B))
    val pocGotSnfComp    = Seq.fill(pocCount)(RegInit(false.B))
    val pocSnfDbid       = Seq.fill(pocCount)(RegInit(0.U(p.txnIdBits)))
    val pocMemIsRetry    = Seq.fill(pocCount)(RegInit(false.B))
    val pocMemPCrdType   = Seq.fill(pocCount)(RegInit(0.U(4)))
    val pocMemGotPGrant  = Seq.fill(pocCount)(RegInit(false.B))
    val pocWrSentDbid    = Seq.fill(pocCount)(RegInit(false.B))
    val pocWrCancelled   = Seq.fill(pocCount)(RegInit(false.B))
    val pocUseFullMemWr  = Seq.fill(pocCount)(RegInit(false.B))
    val pocRnRspOp       = Seq.fill(pocCount)(RegInit(0.U(5)))
    val pocRnRspResp     = Seq.fill(pocCount)(RegInit(0.U(3)))
    val pocRnDatResp     = Seq.fill(pocCount)(RegInit(0.U(3)))
    val pocRespErr       = Seq.fill(pocCount)(RegInit(0.U(2)))
    val pocWrGotBeats    = Seq.fill(pocCount)(RegInit(0.B(lineBeats)))
    val pocRdGotBeats    = Seq.fill(pocCount)(RegInit(0.B(lineBeats)))
    val pocSendBeat      = Seq.fill(pocCount)(RegInit(0.U(beatIdxW)))
    val pocLineData      = Seq.fill(pocCount)(Seq.fill(lineBeats)(RegInit(0.U(p.dataBits))))
    val pocLineBe        = Seq.fill(pocCount)(Seq.fill(lineBeats)(RegInit(0.U(dataBytes))))
    val pocSnpData       = Seq.fill(pocCount)(Seq.fill(lineBeats)(RegInit(0.U(p.dataBits))))

    def isReadSharedOp(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEReqOp.ReadShared.U(7)) | (op === ChiEReqOp.ReadClean.U(7))
    def isReadUniqueOp(op: Referable[UInt])(using Block): Referable[Bool] =
      op === ChiEReqOp.ReadUnique.U(7)
    def isReadOnceOp(op: Referable[UInt])(using Block): Referable[Bool] =
      op === ChiEReqOp.ReadOnce.U(7)
    def isReadNoSnpOp(op: Referable[UInt])(using Block): Referable[Bool] =
      op === ChiEReqOp.ReadNoSnp.U(7)
    def isAnyReadOp(op: Referable[UInt])(using Block): Referable[Bool] =
      isReadSharedOp(op) | isReadUniqueOp(op) | isReadOnceOp(op) | isReadNoSnpOp(op)
    def isMakeCleanUniqueOp(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEReqOp.CleanUnique.U(7)) | (op === ChiEReqOp.MakeUnique.U(7))
    def isCmoOp(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEReqOp.CleanShared.U(7)) | (op === ChiEReqOp.CleanInvalid.U(7)) | (op === ChiEReqOp.MakeInvalid.U(7))
    def isCopyBackWrOp(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEReqOp.WriteBackFull.U(7)) | (op === ChiEReqOp.WriteCleanFull.U(7)) | (op === ChiEReqOp.WriteEvictFull.U(7))
    def isWriteUniqueOp(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEReqOp.WriteUniqueFull.U(7)) | (op === ChiEReqOp.WriteUniquePtl.U(7))
    def isWriteNoSnpOp(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEReqOp.WriteNoSnpFull.U(7)) | (op === ChiEReqOp.WriteNoSnpPtl.U(7))
    def isPtlWriteOp(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEReqOp.WriteUniquePtl.U(7)) | (op === ChiEReqOp.WriteNoSnpPtl.U(7))
    def isPassDirtySnpResp(resp: Referable[UInt])(using Block): Referable[Bool] =
      (resp === ChiEResp.SnpI_PD.U(3)) | (resp === ChiEResp.SnpSC_PD.U(3)) | (resp === ChiEResp.SnpUC_PD.U(3))

    def expectedWrBeatMask(op: Referable[UInt], size: Referable[UInt], addr: Referable[UInt])(using Block): Referable[Bits] =
      val fullMask = ((1 << lineBeats) - 1).B(lineBeats)
      if lineBeats == 1 then 1.B(1)
      else
        val isSingle = isPtlWriteOp(op) & (size <= singleSize.U(3))
        val beatIdx = addr.asBits.bits(5, 6 - beatIdxW).asUInt
        val singleMask = beatBitMask(beatIdx)
        isSingle.?(singleMask, fullMask)

    def expectedRdBeatMask(op: Referable[UInt], size: Referable[UInt], addr: Referable[UInt])(using Block): Referable[Bits] =
      val fullMask = ((1 << lineBeats) - 1).B(lineBeats)
      if lineBeats == 1 then 1.B(1)
      else
        val isSingle = isReadNoSnpOp(op) & (size <= singleSize.U(3))
        val beatIdx = addr.asBits.bits(5, 6 - beatIdxW).asUInt
        val singleMask = beatBitMask(beatIdx)
        isSingle.?(singleMask, fullMask)

    def dataIdToBeatIdx(dataId: Referable[UInt])(using Block): Referable[UInt] =
      if lineBeats == 1 then 0.U(beatIdxW)
      else if lineBeats == 2 then dataId.asBits.bit(1).?(1.U(beatIdxW), 0.U(beatIdxW))
      else dataId.asBits.bits(beatIdxW - 1, 0).asUInt

    def beatIdxToDataId(beatIdx: Referable[UInt])(using Block): Referable[UInt] =
      if lineBeats == 1 then 0.U(2)
      else if lineBeats == 2 then beatIdx.asBits.bit(0).?(2.U(2), 0.U(2))
      else beatIdx.asBits.bits(1, 0).asUInt

    def mergeBeatBytes(oldBeat: Referable[UInt], newBeat: Referable[UInt], be: Referable[UInt])(using Block): Referable[UInt] =
      (0 until dataBytes).reverse.map { b =>
        val nb = newBeat.asBits.bits(b * 8 + 7, b * 8)
        val ob = oldBeat.asBits.bits(b * 8 + 7, b * 8)
        be.asBits.bit(b).?(nb, ob)
      }.reduce(_ ## _).asUInt

    val anyPocActive = pocState.map(_ =/= pIdle).reduce(_ | _)
    val icnRxPending = rnReqRx.deqValid | rnRspRx.deqValid | rnDatRx.deqValid |
      io.icn.txReq.flitV | io.icn.txRsp.flitV | io.icn.txDat.flitV
    val icnTxPending = snpTx.flitVOut | rnRspTx.flitVOut | rnDatTx.flitVOut |
      snpSendValid | rnRspSendValid | rnDatSendValid
    val memRxPending = snfRspRx.deqValid | snfDatRx.deqValid |
      io.mem.rxRsp.flitV | io.mem.rxDat.flitV
    val memTxPending = memReqTx.flitVOut | memRspTx.flitVOut | memDatTx.flitVOut |
      memReqSendValid | memRspSendValid | memDatSendValid

    val icnSyscoRxPending = rnRspRx.deqValid | rnDatRx.deqValid |
      io.icn.txRsp.flitV | io.icn.txDat.flitV
    icnTxHasPend := anyPocActive | icnRxPending | icnTxPending | io.icn.txLinkActiveReq | icnRxActOrRun
    icnSyscoCanDrop := !anyPocActive & !icnSyscoRxPending & !icnTxPending
    memTxHasPend := anyPocActive | memRxPending | memTxPending | io.mem.rxLinkActiveReq | memRxActOrRun
    memWakeNeed  := anyPocActive | memTxPending | (icnRxState =/= sStop) | io.icn.txLinkActiveReq

    // Zero-lag TXSACTIVE driven combinationally from any active link, pending transaction, or flit activity
    io.icn.rxSActive := icnLinkFsm.io.txSActive | (icnTxState =/= sStop) | (icnRxState =/= sStop) |
      io.icn.rxLinkActiveReq | io.icn.txLinkActiveAck | anyPocActive | icnRxPending | icnTxPending |
      snpTx.flitPendOut | rnRspTx.flitPendOut | rnDatTx.flitPendOut |
      io.icn.txReq.flitPend | io.icn.txRsp.flitPend | io.icn.txDat.flitPend
    io.mem.txSActive := memLinkFsm.io.txSActive | (memTxState =/= sStop) | (memRxState =/= sStop) |
      io.mem.txLinkActiveReq | io.mem.rxLinkActiveAck | anyPocActive | memRxPending | memTxPending |
      memReqTx.flitPendOut | memRspTx.flitPendOut | memDatTx.flitPendOut |
      io.mem.rxRsp.flitPend | io.mem.rxDat.flitPend

    // -------------------------------------------------------------------------
    // 5. REQ Allocation with Strict Same-Line / Same-Dir-Set / BackInv Serialization
    // -------------------------------------------------------------------------
    val inReqRaw       = rnReqRx.deqFlit
    val inReqOp        = fieldU(inReqRaw, reqLayout, "opcode")
    val inReqSrcId     = fieldU(inReqRaw, reqLayout, "srcId")
    val inReqTxnId     = fieldU(inReqRaw, reqLayout, "txnId")
    val inReqSize      = fieldU(inReqRaw, reqLayout, "size")
    val inReqAddr      = fieldU(inReqRaw, reqLayout, "addr")
    val inReqNs        = fieldB(inReqRaw, reqLayout, "ns")
    val inReqQos       = fieldU(inReqRaw, reqLayout, "qos")
    val inReqMemAttr   = fieldU(inReqRaw, reqLayout, "memAttr")
    val inReqOrder     = fieldU(inReqRaw, reqLayout, "order")
    val inReqExpAck    = fieldB(inReqRaw, reqLayout, "expCompAck")
    val inReqTraceTag  = fieldB(inReqRaw, reqLayout, "traceTag")
    val inReqRsvdc     = Option.when(p.reqRsvdcBits > 0)(fieldU(inReqRaw, reqLayout, "rsvdc"))
    val inReqIsLCrdRet = inReqOp === ChiEReqOp.ReqLCrdReturn.U(7)

    val inReqDirIdx    = inReqAddr.asBits.bits(6 + dirIdxW - 1, 6).asUInt
    val inReqDirTag    = inReqAddr.asBits.bits(p.addrBits - 1, 6 + dirIdxW).asUInt
    val (inReqIsRnf, inReqRnfIdx) = matchRnfNode(inReqSrcId)

    val pocFreeMask = (0 until pocCount).map { m =>
      val wrFree = pocDirWrPend.map(p => !p(m)).getOrElse(true.B)
      (pocState(m) === pIdle) & wrFree
    }
    val anyPocFree  = pocFreeMask.reduce(_ | _)
    val freePocIdx  = pocFreeMask.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(pocIdxW)) {
      case (acc, (f, i)) => f.?(i.U(pocIdxW), acc)
    }

    // Serialize same-64B-line, same-directory-set, and active back-invalidation victim lines until prior PoC finishes!
    val reqHazard = (0 until pocCount).map { m =>
      val wrPend      = pocDirWrPend.map(_(m)).getOrElse(false.B)
      val busy        = (pocState(m) =/= pIdle) | wrPend
      val sameDirSet  = pocDirIdx(m) === inReqDirIdx
      val sameLine    = pocAddr(m).asBits.bits(p.addrBits - 1, 6) === inReqAddr.asBits.bits(p.addrBits - 1, 6)
      val sameSnpLine = pocBackInv(m) & (pocSnpAddr(m).asBits.bits(p.snpAddrBits - 1, 3) === inReqAddr.asBits.bits(p.addrBits - 1, 6))
      busy & (sameDirSet | sameLine | sameSnpLine)
    }.reduce(_ | _)

    val syscoAllDisconnected: Referable[Bool] =
      if p.enableSysco then !io.icn.txSyscoReq.get & !icnSyscoAckReg.get else false.B
    val syscoAllowAlloc: Referable[Bool] =
      if p.enableSysco then io.icn.txSyscoReq.get | (!inReqIsRnf & !icnSyscoAckReg.get) else true.B
    val canAllocReq = anyPocFree & !reqHazard & syscoAllowAlloc
    rnReqReady := inReqIsLCrdRet | canAllocReq
    val allocReqFire = rnReqRx.deqValid & !inReqIsLCrdRet & canAllocReq

    sramRdEn.foreach(_ := allocReqFire)
    sramRdSet.foreach(_ := inReqDirIdx)
    if useSramDir then
      def balancedBitSelect(bits: Referable[Bits], idx: Referable[UInt], nBits: Int)(using Block): Referable[Bool] =
        def step(cur: Seq[Referable[Bool]], bitPos: Int): Referable[Bool] =
          if cur.size == 1 then cur.head
          else
            val sel = idx.asBits.bit(bitPos)
            val next = cur.grouped(2).map(g => if g.size == 2 then sel.?(g(1), g(0)) else g(0)).toSeq
            step(next, bitPos + 1)
        step((0 until nBits).map(i => bits.bit(i)), 0)
      when(allocReqFire) {
        sramRdValid.get := (0 until dirWays).reverse.map[Referable[Bits]] { w =>
          balancedBitSelect(sramValidVec.get(w), inReqDirIdx, parameter.dirSets).asBits
        }.reduce(_ ## _)
      }

    when(allocReqFire) {
      for m <- 0 until pocCount do
        when(freePocIdx === m.U(pocIdxW)) {
          pocState(m)        := pLookup
          pocRespErr(m)      := 0.U(2)
          pocFwdSnpUsed(m)   := false.B
          pocDirLoaded.foreach(_(m) := false.B)
          pocSrcId(m)        := inReqSrcId
          pocTxnId(m)        := inReqTxnId
          pocOpcode(m)       := inReqOp
          pocSize(m)         := inReqSize
          pocAddr(m)         := inReqAddr
          pocNs(m)           := inReqNs
          pocQos(m)          := inReqQos
          pocMemAttr(m)      := inReqMemAttr
          pocOrder(m)        := inReqOrder
          pocTraceTag(m)     := inReqTraceTag
          pocRsvdc.foreach(_(m) := inReqRsvdc.get)
          pocExpCompAck(m)   := inReqExpAck
          pocNeedRnReadRcpt(m) := isReadNoSnpOp(inReqOp) & (inReqOrder =/= ChiEOrder.NoOrder.U(2))
          pocSentRnReadRcpt(m) := false.B
          pocIsRnf(m)        := inReqIsRnf
          pocSrcRnfIdx(m)    := inReqRnfIdx
          pocDirIdx(m)       := inReqDirIdx
          pocDirTag(m)       := inReqDirTag
          pocBackInv(m)      := false.B
          pocMultiSnp(m)     := false.B
          pocFwdPrimary(m)   := 0.U(rnfIdxW)
          pocSnpMask(m)      := 0.B(numRnf)
          pocSnpWait(m)      := 0.B(numRnf)
          pocSnpFwd(m)       := false.B
          pocSnpRetToSrc(m)  := false.B
          pocSnpRetTarget(m) := 0.U(rnfIdxW)
          pocSnpAddr(m)      := inReqAddr.asBits.bits(p.addrBits - 1, 3).asUInt
          pocDctHit(m)       := false.B
          pocFwdState(m)     := 0.U(3)
          pocSnpRespState(m) := 0.U(3)
          pocSnpGotData(m)   := false.B
          pocSnpDataDirty(m) := false.B
          pocSnpGotBeats(m)  := 0.B(lineBeats)
          pocNeedCompAck(m)  := isReadSharedOp(inReqOp) | isReadUniqueOp(inReqOp) | isMakeCleanUniqueOp(inReqOp) |
            ((isReadOnceOp(inReqOp) | isReadNoSnpOp(inReqOp) | isWriteUniqueOp(inReqOp) | isWriteNoSnpOp(inReqOp)) & inReqExpAck)
          pocGotCompAck(m)   := false.B
          pocDmtSent(m)      := false.B
          pocGotReadRcpt(m)  := false.B
          pocGotSnfDbid(m)   := false.B
          pocGotSnfComp(m)   := false.B
          pocMemIsRetry(m)   := false.B
          pocMemPCrdType(m)  := 0.U(4)
          pocMemGotPGrant(m) := false.B
          pocWrSentDbid(m)   := false.B
          pocWrCancelled(m)  := false.B
          pocUseFullMemWr(m) := !isPtlWriteOp(inReqOp)
          pocWrGotBeats(m)   := 0.B(lineBeats)
          pocRdGotBeats(m)   := 0.B(lineBeats)
          pocSendBeat(m)     := 0.U(beatIdxW)
          for b <- 0 until lineBeats do
            pocLineBe(m)(b) := 0.U(dataBytes)
        }
    }

    // -------------------------------------------------------------------------
    // 6. Inbound RN RSP/DAT and SN-F RSP/DAT Capture (Independent & Always Ready)
    // -------------------------------------------------------------------------
    rnRspReady  := true.B
    rnDatReady  := true.B
    snfRspReady := true.B
    snfDatReady := true.B

    val inRnRspOp    = fieldU(rnRspRx.deqFlit, rspLayout, "opcode")
    val inRnRspSrc   = fieldU(rnRspRx.deqFlit, rspLayout, "srcId")
    val inRnRspTxn   = fieldU(rnRspRx.deqFlit, rspLayout, "txnId")
    val inRnRspResp  = fieldU(rnRspRx.deqFlit, rspLayout, "resp")
    val inRnRspFwdSt = fieldU(rnRspRx.deqFlit, rspLayout, "fwdState")
    val inRnRspSlot  = inRnRspTxn.asBits.bits(pocIdxW - 1, 0).asUInt
    val (inRnRspIsRnf, inRnRspRnfIdx) = matchRnfNode(inRnRspSrc)

    val rspSnpClrMask = Seq.fill(pocCount)(Wire(Bits(numRnf)))
    val datSnpClrMask = Seq.fill(pocCount)(Wire(Bits(numRnf)))
    for m <- 0 until pocCount do
      rspSnpClrMask(m) := 0.B(numRnf)
      datSnpClrMask(m) := 0.B(numRnf)

    when(rnRspRx.deqValid) {
      for m <- 0 until pocCount do
        when((pocState(m) =/= pIdle) & (inRnRspSlot === m.U(pocIdxW))) {
          when(inRnRspOp === ChiERspOp.CompAck.U(5)) {
            pocGotCompAck(m) := true.B
          }.otherwise {
            when((inRnRspOp === ChiERspOp.SnpResp.U(5)) | (inRnRspOp === ChiERspOp.SnpRespFwded.U(5))) {
              when(inRnRspIsRnf) {
                rspSnpClrMask(m) := rnfBitMask(inRnRspRnfIdx)
              }
              pocSnpRespState(m) := inRnRspResp
              when(inRnRspOp === ChiERspOp.SnpRespFwded.U(5)) {
                pocDctHit(m)   := true.B
                pocFwdState(m) := inRnRspFwdSt
              }
            }
          }
        }
    }

    val inRnDatOp     = fieldU(rnDatRx.deqFlit, datLayout, "opcode")
    val inRnDatSrc    = fieldU(rnDatRx.deqFlit, datLayout, "srcId")
    val inRnDatTxn    = fieldU(rnDatRx.deqFlit, datLayout, "txnId")
    val inRnDatResp   = fieldU(rnDatRx.deqFlit, datLayout, "resp")
    val inRnDatFwdSt  = fieldU(rnDatRx.deqFlit, datLayout, "dataSource").asBits.bits(2, 0).asUInt
    val inRnDatDataId = fieldU(rnDatRx.deqFlit, datLayout, "dataId")
    val inRnDatBe     = fieldU(rnDatRx.deqFlit, datLayout, "be")
    val inRnDatData   = fieldU(rnDatRx.deqFlit, datLayout, "data")
    val inRnDatSlot   = inRnDatTxn.asBits.bits(pocIdxW - 1, 0).asUInt
    val inRnDatBeat   = dataIdToBeatIdx(inRnDatDataId)
    val inRnDatBeatBit = beatBitMask(inRnDatBeat)
    val (inRnDatIsRnf, inRnDatRnfIdx) = matchRnfNode(inRnDatSrc)
    val allBeatsMask  = ((1 << lineBeats) - 1).B(lineBeats)

    when(rnDatRx.deqValid) {
      for m <- 0 until pocCount do
        when((pocState(m) =/= pIdle) & (inRnDatSlot === m.U(pocIdxW))) {
          val isSnpDat = (inRnDatOp === ChiEDatOp.SnpRespData.U(4)) |
            (inRnDatOp === ChiEDatOp.SnpRespDataPtl.U(4)) |
            (inRnDatOp === ChiEDatOp.SnpRespDataFwded.U(4))
          val isWrDat = (inRnDatOp === ChiEDatOp.CopyBackWrData.U(4)) |
            (inRnDatOp === ChiEDatOp.NonCopyBackWrData.U(4)) |
            (inRnDatOp === ChiEDatOp.NCBWrDataCompAck.U(4))

          when(isSnpDat) {
            val nextSnpBeats = pocSnpGotBeats(m) | inRnDatBeatBit
            pocSnpGotBeats(m) := nextSnpBeats
            pocSnpGotData(m)  := true.B
            pocSnpRespState(m) := inRnDatResp
            when(isPassDirtySnpResp(inRnDatResp)) { pocSnpDataDirty(m) := true.B }
            when(inRnDatOp === ChiEDatOp.SnpRespDataFwded.U(4)) {
              pocDctHit(m)   := true.B
              pocFwdState(m) := inRnDatFwdSt
            }
            for b <- 0 until lineBeats do
              when(inRnDatBeat === b.U(beatIdxW)) { pocSnpData(m)(b) := inRnDatData }
            when((nextSnpBeats === allBeatsMask) & inRnDatIsRnf) {
              datSnpClrMask(m) := rnfBitMask(inRnDatRnfIdx)
            }
          }.otherwise {
            when(isWrDat) {
              pocWrGotBeats(m) := pocWrGotBeats(m) | inRnDatBeatBit
              for b <- 0 until lineBeats do
                when(inRnDatBeat === b.U(beatIdxW)) {
                  pocLineData(m)(b) := inRnDatData
                  pocLineBe(m)(b)   := inRnDatBe
                }
              when((inRnDatOp === ChiEDatOp.CopyBackWrData.U(4)) & (inRnDatResp === ChiEResp.CompI.U(3))) {
                pocWrCancelled(m) := true.B
              }
              when(inRnDatOp === ChiEDatOp.NCBWrDataCompAck.U(4)) {
                pocGotCompAck(m) := true.B
              }
            }
          }
        }
    }

    // Atomically clear both RSP SnpResp and DAT SnpRespData completions when they arrive on the same cycle
    for m <- 0 until pocCount do
      val combinedClr = rspSnpClrMask(m) | datSnpClrMask(m)
      when(combinedClr =/= 0.B(numRnf)) {
        pocSnpWait(m) := pocSnpWait(m) & ~combinedClr
      }

    val inSnfRspOp       = fieldU(snfRspRx.deqFlit, rspLayout, "opcode")
    val inSnfRspTxn      = fieldU(snfRspRx.deqFlit, rspLayout, "txnId")
    val inSnfRspErr      = fieldU(snfRspRx.deqFlit, rspLayout, "respErr")
    val inSnfRspDbid     = fieldU(snfRspRx.deqFlit, rspLayout, "dbid")
    val inSnfRspPCrdType = fieldU(snfRspRx.deqFlit, rspLayout, "pCrdType")
    val inSnfRspSlot     = inSnfRspTxn.asBits.bits(pocIdxW - 1, 0).asUInt

    val pCrdWaitHits = (0 until pocCount).map { m =>
      val waiting = (pocState(m) === pMemRdRetryWait) | (pocState(m) === pMemWrRetryWait)
      waiting & !pocMemGotPGrant(m) & (pocMemPCrdType(m) === inSnfRspPCrdType)
    }
    val pCrdGrantIdx = pCrdWaitHits.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(pocIdxW)) {
      case (acc, (h, i)) => h.?(i.U(pocIdxW), acc)
    }
    val pCrdAnyWait = pCrdWaitHits.reduce(_ | _)

    when(snfRspRx.deqValid) {
      when(inSnfRspOp === ChiERspOp.PCrdGrant.U(5)) {
        when(pCrdAnyWait) {
          for m <- 0 until pocCount do
            when(pCrdGrantIdx === m.U(pocIdxW)) {
              pocMemGotPGrant(m) := true.B
            }
        }
      }.otherwise {
        for m <- 0 until pocCount do
          when((pocState(m) =/= pIdle) & (inSnfRspSlot === m.U(pocIdxW))) {
            when(inSnfRspOp === ChiERspOp.ReadReceipt.U(5)) {
              pocGotReadRcpt(m) := true.B
            }.otherwise {
              when(inSnfRspOp === ChiERspOp.DBIDResp.U(5)) {
                pocGotSnfDbid(m) := true.B
                pocSnfDbid(m)    := inSnfRspDbid
              }.otherwise {
                when(inSnfRspOp === ChiERspOp.Comp.U(5)) {
                  pocGotSnfComp(m) := true.B
                  when(inSnfRspErr =/= 0.U(2)) { pocRespErr(m) := inSnfRspErr }
                }.otherwise {
                  when(inSnfRspOp === ChiERspOp.CompDBIDResp.U(5)) {
                    pocGotSnfDbid(m) := true.B
                    pocGotSnfComp(m) := true.B
                    pocSnfDbid(m)    := inSnfRspDbid
                    when(inSnfRspErr =/= 0.U(2)) { pocRespErr(m) := inSnfRspErr }
                  }.otherwise {
                    when(inSnfRspOp === ChiERspOp.RetryAck.U(5)) {
                      when(((pocState(m) === pWaitAck) & pocDmtSent(m)) | (pocState(m) === pMemRdWait)) {
                        pocDmtSent(m)      := false.B
                        pocGotReadRcpt(m)  := false.B
                        pocMemPCrdType(m)  := inSnfRspPCrdType
                        pocMemGotPGrant(m) := false.B
                        pocState(m)        := pMemRdRetryWait
                      }.otherwise {
                        when(pocState(m) === pMemWrWaitDbid) {
                          pocMemPCrdType(m)  := inSnfRspPCrdType
                          pocMemGotPGrant(m) := false.B
                          pocState(m)        := pMemWrRetryWait
                        }
                      }
                    }
                  }
                }
              }
            }
          }
      }
    }

    val inSnfDatOp     = fieldU(snfDatRx.deqFlit, datLayout, "opcode")
    val inSnfDatTxn    = fieldU(snfDatRx.deqFlit, datLayout, "txnId")
    val inSnfDatErr    = fieldU(snfDatRx.deqFlit, datLayout, "respErr")
    val inSnfDatDataId = fieldU(snfDatRx.deqFlit, datLayout, "dataId")
    val inSnfDatData   = fieldU(snfDatRx.deqFlit, datLayout, "data")
    val inSnfDatSlot   = inSnfDatTxn.asBits.bits(pocIdxW - 1, 0).asUInt
    val inSnfDatBeat   = dataIdToBeatIdx(inSnfDatDataId)
    val inSnfDatBeatBit = beatBitMask(inSnfDatBeat)

    when(snfDatRx.deqValid) {
      for m <- 0 until pocCount do
        when((pocState(m) === pMemRdWait) & (inSnfDatSlot === m.U(pocIdxW)) & (inSnfDatOp === ChiEDatOp.CompData.U(4))) {
          pocRdGotBeats(m) := pocRdGotBeats(m) | inSnfDatBeatBit
          when(inSnfDatErr =/= 0.U(2)) { pocRespErr(m) := inSnfDatErr }
          for b <- 0 until lineBeats do
            when(inSnfDatBeat === b.U(beatIdxW)) { pocLineData(m)(b) := inSnfDatData }
        }
    }

    // -------------------------------------------------------------------------
    // 7. Outbound Channel Arbiters (SNP, RN RSP, RN DAT, MEM REQ, MEM DAT)
    // -------------------------------------------------------------------------
    // 7a. SNP TX Arbiter
    val snpRr = RegInit(0.U(pocIdxW))
    val snpCands = (0 until pocCount).map(m => (pocState(m) === pSnpSend) & (pocSnpMask(m) =/= 0.B(numRnf)))
    val (snpAny, snpSel) = rrSelect(snpCands, snpRr, pocIdxW)
    val snpFlitW = Wire(new ChiESnpFlit(p))
    snpFlitW.qos         := 0.U(4)
    snpFlitW.srcId       := hnfIdU
    snpFlitW.txnId       := 0.U(p.txnIdBits)
    snpFlitW.fwdNid      := 0.U(p.nodeIdBits)
    snpFlitW.fwdTxnId    := 0.U(p.txnIdBits)
    snpFlitW.opcode      := 0.U(5)
    snpFlitW.addr        := 0.U(p.snpAddrBits)
    snpFlitW.ns          := false.B
    snpFlitW.doNotGoToSD := false.B
    snpFlitW.retToSrc    := false.B
    snpFlitW.traceTag    := false.B
    snpSendTgtId         := parameter.rnfNodeIds.head.U(p.nodeIdBits)

    for m <- 0 until pocCount do
      when(snpSel === m.U(pocIdxW)) {
        val tgtIdx = lowestSetIdx(pocSnpMask(m))
        snpSendTgtId         := rnfNodeIdOf(tgtIdx)
        snpFlitW.qos         := pocQos(m)
        snpFlitW.srcId       := hnfIdU
        snpFlitW.txnId       := m.U(p.txnIdBits)
        snpFlitW.fwdNid      := pocSnpFwd(m).?(pocSrcId(m), 0.U(p.nodeIdBits))
        snpFlitW.fwdTxnId    := pocSnpFwd(m).?(pocTxnId(m), 0.U(p.txnIdBits))
        snpFlitW.opcode      := pocSnpOp(m)
        snpFlitW.addr        := pocSnpAddr(m)
        snpFlitW.ns          := pocNs(m)
        snpFlitW.doNotGoToSD := true.B
        snpFlitW.retToSrc    := pocSnpRetToSrc(m) & (tgtIdx === pocSnpRetTarget(m))
        snpFlitW.traceTag    := pocTraceTag(m)
      }
    snpSendValid := snpAny
    snpSendFlit  := ChiEFlitCodec.packSnp(p, snpFlitW)
    when(snpTx.txFire) {
      snpRr := (snpSel === (pocCount - 1).U(pocIdxW)).?(0.U(pocIdxW), addW(snpSel, 1.U(pocIdxW), pocIdxW))
    }

    // 7b. RN RSP TX Arbiter
    val rnRspRr = RegInit(0.U(pocIdxW))
    val rnRspCands = (0 until pocCount).map(m => pocState(m) === pSendRnRsp)
    val (rnRspAny, rnRspSel) = rrSelect(rnRspCands, rnRspRr, pocIdxW)
    val rnRspFlitW = Wire(new ChiERspFlit(p))
    rnRspFlitW.qos      := 0.U(4)
    rnRspFlitW.tgtId    := 0.U(p.nodeIdBits)
    rnRspFlitW.srcId    := hnfIdU
    rnRspFlitW.txnId    := 0.U(p.txnIdBits)
    rnRspFlitW.opcode   := 0.U(5)
    rnRspFlitW.respErr  := ChiEResp.ErrOK.U(2)
    rnRspFlitW.resp     := 0.U(3)
    rnRspFlitW.fwdState := 0.U(3)
    rnRspFlitW.cBusy    := 0.U(3)
    rnRspFlitW.dbid     := 0.U(p.txnIdBits)
    rnRspFlitW.pCrdType := 0.U(4)
    rnRspFlitW.tagOp    := 0.U(2)
    rnRspFlitW.traceTag := false.B
    for m <- 0 until pocCount do
      when(rnRspSel === m.U(pocIdxW)) {
        val isNoErrRsp = (pocRnRspOp(m) === ChiERspOp.ReadReceipt.U(5)) | (pocRnRspOp(m) === ChiERspOp.DBIDResp.U(5))
        rnRspFlitW.qos      := pocQos(m)
        rnRspFlitW.tgtId    := pocSrcId(m)
        rnRspFlitW.srcId    := hnfIdU
        rnRspFlitW.txnId    := pocTxnId(m)
        rnRspFlitW.opcode   := pocRnRspOp(m)
        rnRspFlitW.respErr  := isNoErrRsp.?(ChiEResp.ErrOK.U(2), pocRespErr(m))
        rnRspFlitW.resp     := pocRnRspResp(m)
        rnRspFlitW.dbid     := (pocRnRspOp(m) === ChiERspOp.ReadReceipt.U(5)).?(0.U(p.txnIdBits), m.U(p.txnIdBits))
        rnRspFlitW.traceTag := pocTraceTag(m)
      }
    rnRspSendValid := rnRspAny
    rnRspSendFlit  := ChiEFlitCodec.packRsp(p, rnRspFlitW)
    when(rnRspTx.txFire) {
      rnRspRr := (rnRspSel === (pocCount - 1).U(pocIdxW)).?(0.U(pocIdxW), addW(rnRspSel, 1.U(pocIdxW), pocIdxW))
    }

    // 7c. RN DAT TX Arbiter (Non-DCT / Non-DMT Relay CompData)
    val rnDatRr = RegInit(0.U(pocIdxW))
    val rnDatCands = (0 until pocCount).map(m => pocState(m) === pSendRnDat)
    val (rnDatAny, rnDatSel) = rrSelect(rnDatCands, rnDatRr, pocIdxW)
    val rnDatFlitW = Wire(new ChiEDatFlit(p))
    rnDatFlitW.qos        := 0.U(4)
    rnDatFlitW.tgtId      := 0.U(p.nodeIdBits)
    rnDatFlitW.srcId      := hnfIdU
    rnDatFlitW.txnId      := 0.U(p.txnIdBits)
    rnDatFlitW.homeNid    := hnfIdU
    rnDatFlitW.opcode     := ChiEDatOp.CompData.U(4)
    rnDatFlitW.respErr    := ChiEResp.ErrOK.U(2)
    rnDatFlitW.resp       := ChiEResp.CompUC.U(3)
    rnDatFlitW.dataSource := 0.U(4)
    rnDatFlitW.cBusy      := 0.U(3)
    rnDatFlitW.dbid       := 0.U(p.txnIdBits)
    rnDatFlitW.ccid       := 0.U(2)
    rnDatFlitW.dataId     := 0.U(2)
    rnDatFlitW.tagOp      := 0.U(2)
    rnDatFlitW.tag        := 0.U(p.tagBits)
    rnDatFlitW.tu         := 0.U(p.tuBits)
    rnDatFlitW.traceTag   := false.B
    rnDatFlitW.be         := 0.U(dataBytes)
    rnDatFlitW.data       := 0.U(p.dataBits)
    for m <- 0 until pocCount do
      when(rnDatSel === m.U(pocIdxW)) {
        val isSingleRd = isReadNoSnpOp(pocOpcode(m)) & (pocSize(m) <= singleSize.U(3))
        val activeBeat = if lineBeats == 1 then 0.U(beatIdxW) else isSingleRd.?(pocAddr(m).asBits.bits(5, 6 - beatIdxW).asUInt, pocSendBeat(m))
        rnDatFlitW.qos      := pocQos(m)
        rnDatFlitW.tgtId    := pocSrcId(m)
        rnDatFlitW.txnId    := pocTxnId(m)
        rnDatFlitW.respErr  := pocRespErr(m)
        rnDatFlitW.resp     := pocRnDatResp(m)
        rnDatFlitW.dbid     := m.U(p.txnIdBits)
        rnDatFlitW.ccid     := pocAddr(m).asBits.bits(5, 4).asUInt
        rnDatFlitW.dataId   := beatIdxToDataId(activeBeat)
        rnDatFlitW.traceTag := pocTraceTag(m)
        for b <- 0 until lineBeats do
          when(activeBeat === b.U(beatIdxW)) { rnDatFlitW.data := pocLineData(m)(b) }
      }
    rnDatSendValid := rnDatAny
    rnDatSendFlit  := ChiEFlitCodec.packDat(p, rnDatFlitW)
    when(rnDatTx.txFire) {
      rnDatRr := (rnDatSel === (pocCount - 1).U(pocIdxW)).?(0.U(pocIdxW), addW(rnDatSel, 1.U(pocIdxW), pocIdxW))
    }

    // 7d. MEM REQ TX Arbiter (True DMT ReadNoSnp + WriteNoSnpFull/Ptl)
    // Serialize ordered ReadNoSnp (Order != NoOrder) until prior ordered ReadNoSnp receives ReadReceipt.
    def isOrderedMemRd(k: Int)(using Block): Referable[Bool] = !pocNeedCompAck(k)
    val anyPendingOrderedMemRd = (0 until pocCount).map { k =>
      val inOrdWait = ((pocState(k) === pWaitAck) & pocDmtSent(k)) | (pocState(k) === pMemRdWait)
      inOrdWait & isOrderedMemRd(k) & !pocGotReadRcpt(k)
    }.reduce(_ | _)
    val memReqRr = RegInit(0.U(pocIdxW))
    val memReqCands = (0 until pocCount).map(m =>
      ((pocState(m) === pMemRdReq) & (!isOrderedMemRd(m) | !anyPendingOrderedMemRd)) |
      (pocState(m) === pMemWrReq)
    )
    val (memReqAny, memReqSel) = rrSelect(memReqCands, memReqRr, pocIdxW)
    val memReqFlitW = Wire(new ChiEReqFlit(p))
    memReqFlitW.qos           := 0.U(4)
    memReqFlitW.tgtId         := snfIdU
    memReqFlitW.srcId         := hnfIdU
    memReqFlitW.txnId         := 0.U(p.txnIdBits)
    memReqFlitW.returnNid     := hnfIdU
    memReqFlitW.stashNidValid := false.B
    memReqFlitW.returnTxnId   := 0.U(p.txnIdBits)
    memReqFlitW.opcode        := ChiEReqOp.ReadNoSnp.U(7)
    memReqFlitW.size          := 6.U(3)
    memReqFlitW.addr          := 0.U(p.addrBits)
    memReqFlitW.ns            := false.B
    memReqFlitW.likelyShared  := false.B
    memReqFlitW.allowRetry    := true.B
    memReqFlitW.order         := ChiEOrder.NoOrder.U(2)
    memReqFlitW.pCrdType      := 0.U(4)
    memReqFlitW.memAttr       := ChiEMemAttr.NormalWbAlloc.U(4)
    memReqFlitW.snpAttr       := false.B
    memReqFlitW.lpid          := 0.U(5)
    memReqFlitW.groupIdExt    := 0.U(3)
    memReqFlitW.excl          := false.B
    memReqFlitW.expCompAck    := false.B
    memReqFlitW.tagOp         := 0.U(2)
    memReqFlitW.traceTag      := false.B
    memReqFlitW.rsvdc.foreach(_ := 0.U(p.reqRsvdcBits))

    for m <- 0 until pocCount do
      when(memReqSel === m.U(pocIdxW)) {
        val isRd = pocState(m) === pMemRdReq
        val lineAddr = (pocAddr(m).asBits.bits(p.addrBits - 1, 6) ## 0.B(6)).asUInt
        val backInvLine = (pocSnpAddr(m).asBits.bits(p.snpAddrBits - 1, 3) ## 0.B(6)).asUInt
        memReqFlitW.qos        := pocQos(m)
        memReqFlitW.txnId      := m.U(p.txnIdBits)
        memReqFlitW.ns         := pocNs(m)
        memReqFlitW.allowRetry := !pocMemIsRetry(m)
        memReqFlitW.pCrdType   := pocMemIsRetry(m).?(pocMemPCrdType(m), 0.U(4))
        memReqFlitW.traceTag   := pocTraceTag(m)
        memReqFlitW.rsvdc.foreach(_ := pocRsvdc.get(m))
        // Normalize MemAttr strictly into legal ICN_SNF Normal Memory encodings {0x0, 0x1, 0x5, 0xd} (Device=0)
        val snfSafeMemAttr: Referable[UInt] = (pocMemAttr(m).asBits.bit(1) | !pocMemAttr(m).asBits.bit(2)).?(
          pocMemAttr(m).asBits.bit(0).?(0x1.U(4), 0x0.U(4)),
          pocMemAttr(m).asBits.bit(3).?(0xd.U(4), 0x5.U(4))
        )
        when(isRd) {
          val isRdNoSnp = isReadNoSnpOp(pocOpcode(m))
          val useDmtNow = p.enableDmt.B & !isRdNoSnp
          memReqFlitW.opcode      := ChiEReqOp.ReadNoSnp.U(7)
          memReqFlitW.size        := isRdNoSnp.?(pocSize(m), 6.U(3))
          memReqFlitW.addr        := isRdNoSnp.?(pocAddr(m), lineAddr)
          memReqFlitW.memAttr     := isRdNoSnp.?(snfSafeMemAttr, ChiEMemAttr.NormalWbAlloc.U(4))
          memReqFlitW.returnNid   := useDmtNow.?(pocSrcId(m), hnfIdU)
          memReqFlitW.returnTxnId := useDmtNow.?(pocTxnId(m), m.U(p.txnIdBits))
          memReqFlitW.order       := (!pocNeedCompAck(m)).?(ChiEOrder.RequestAccepted.U(2), ChiEOrder.NoOrder.U(2))
        }.otherwise {
          val isFull = pocBackInv(m) | pocUseFullMemWr(m) | isAnyReadOp(pocOpcode(m)) | isMakeCleanUniqueOp(pocOpcode(m)) | isCmoOp(pocOpcode(m))
          val isPassthroughWr = !pocBackInv(m) & isWriteNoSnpOp(pocOpcode(m))
          memReqFlitW.opcode      := isFull.?(ChiEReqOp.WriteNoSnpFull.U(7), ChiEReqOp.WriteNoSnpPtl.U(7))
          memReqFlitW.size        := isFull.?(6.U(3), pocSize(m))
          memReqFlitW.addr        := pocBackInv(m).?(backInvLine, isFull.?(lineAddr, pocAddr(m)))
          memReqFlitW.memAttr     := isPassthroughWr.?(snfSafeMemAttr, ChiEMemAttr.NormalWbAlloc.U(4))
          memReqFlitW.order       := ChiEOrder.NoOrder.U(2)
          memReqFlitW.returnNid   := 0.U(p.nodeIdBits)
          memReqFlitW.returnTxnId := 0.U(p.txnIdBits)
        }
      }
    memReqSendValid := memReqAny
    memReqSendFlit  := ChiEFlitCodec.packReq(p, memReqFlitW)
    when(memReqTx.txFire) {
      memReqRr := (memReqSel === (pocCount - 1).U(pocIdxW)).?(0.U(pocIdxW), addW(memReqSel, 1.U(pocIdxW), pocIdxW))
    }

    // 7e. MEM RSP TX (CompAck for separate-data ReadNoSnpSep responses if received from SN-F)
    val memRspFlitW = Wire(new ChiERspFlit(p))
    memRspFlitW.qos      := 0.U(4)
    memRspFlitW.tgtId    := snfIdU
    memRspFlitW.srcId    := hnfIdU
    memRspFlitW.txnId    := inSnfDatTxn
    memRspFlitW.opcode   := ChiERspOp.CompAck.U(5)
    memRspFlitW.respErr  := ChiEResp.ErrOK.U(2)
    memRspFlitW.resp     := ChiEResp.CompI.U(3)
    memRspFlitW.fwdState := 0.U(3)
    memRspFlitW.cBusy    := 0.U(3)
    memRspFlitW.dbid     := 0.U(p.txnIdBits)
    memRspFlitW.pCrdType := 0.U(4)
    memRspFlitW.tagOp    := 0.U(2)
    memRspFlitW.traceTag := false.B
    memRspSendValid      := snfDatRx.deqValid & (inSnfDatOp === ChiEDatOp.DataSepResp.U(4))
    memRspSendFlit       := ChiEFlitCodec.packRsp(p, memRspFlitW)

    // 7f. MEM DAT TX Arbiter (NonCopyBackWrData to SN-F)
    val memDatRr = RegInit(0.U(pocIdxW))
    val memDatCands = (0 until pocCount).map(m => pocState(m) === pMemWrSendDat)
    val (memDatAny, memDatSel) = rrSelect(memDatCands, memDatRr, pocIdxW)
    val memDatFlitW = Wire(new ChiEDatFlit(p))
    memDatFlitW.qos        := 0.U(4)
    memDatFlitW.tgtId      := snfIdU
    memDatFlitW.srcId      := hnfIdU
    memDatFlitW.txnId      := 0.U(p.txnIdBits)
    memDatFlitW.homeNid    := 0.U(p.nodeIdBits)
    memDatFlitW.opcode     := ChiEDatOp.NonCopyBackWrData.U(4)
    memDatFlitW.respErr    := ChiEResp.ErrOK.U(2)
    memDatFlitW.resp       := ChiEResp.CompI.U(3)
    memDatFlitW.dataSource := 0.U(4)
    memDatFlitW.cBusy      := 0.U(3)
    memDatFlitW.dbid       := 0.U(p.txnIdBits)
    memDatFlitW.ccid       := 0.U(2)
    memDatFlitW.dataId     := 0.U(2)
    memDatFlitW.tagOp      := 0.U(2)
    memDatFlitW.tag        := 0.U(p.tagBits)
    memDatFlitW.tu         := 0.U(p.tuBits)
    memDatFlitW.traceTag   := false.B
    memDatFlitW.be         := ((BigInt(1) << dataBytes) - 1).U(dataBytes)
    memDatFlitW.data       := 0.U(p.dataBits)
    for m <- 0 until pocCount do
      when(memDatSel === m.U(pocIdxW)) {
        val isFull = pocBackInv(m) | pocUseFullMemWr(m) | isAnyReadOp(pocOpcode(m)) | isMakeCleanUniqueOp(pocOpcode(m)) | isCmoOp(pocOpcode(m))
        val isSinglePtl = !isFull & (pocSize(m) <= singleSize.U(3))
        val activeBeat = if lineBeats == 1 then 0.U(beatIdxW) else isSinglePtl.?(pocAddr(m).asBits.bits(5, 6 - beatIdxW).asUInt, pocSendBeat(m))
        memDatFlitW.qos      := pocQos(m)
        memDatFlitW.txnId    := pocSnfDbid(m)
        memDatFlitW.ccid     := isFull.?(0.U(2), pocAddr(m).asBits.bits(5, 4).asUInt)
        memDatFlitW.dataId   := beatIdxToDataId(activeBeat)
        memDatFlitW.traceTag := pocTraceTag(m)
        for b <- 0 until lineBeats do
          when(activeBeat === b.U(beatIdxW)) {
            memDatFlitW.data := pocLineData(m)(b)
            memDatFlitW.be   := isFull.?(((BigInt(1) << dataBytes) - 1).U(dataBytes), pocLineBe(m)(b))
          }
      }
    memDatSendValid := memDatAny
    memDatSendFlit  := ChiEFlitCodec.packDat(p, memDatFlitW)
    when(memDatTx.txFire) {
      memDatRr := (memDatSel === (pocCount - 1).U(pocIdxW)).?(0.U(pocIdxW), addW(memDatSel, 1.U(pocIdxW), pocIdxW))
    }

    // Per-PoC unified directory update command wires (single shared directory write port per entry)
    // dirCmdOp: 0=NOP, 1=CLEAR, 2=SET_SINGLE, 3=REMOVE_MASK, 4=UPDATE_SHARED, 5=CLEAR_OWNER_DIRTY
    val dirCmdOp       = Seq.fill(pocCount)(Wire(UInt(3)))
    val dirCmdMask     = Seq.fill(pocCount)(Wire(Bits(numRnf)))
    val dirCmdDirty    = Seq.fill(pocCount)(Wire(Bool()))
    val dirCmdKeepSnp  = Seq.fill(pocCount)(Wire(Bool()))
    val dirCmdSnpDirty = Seq.fill(pocCount)(Wire(Bool()))
    for m <- 0 until pocCount do
      dirCmdOp(m)       := 0.U(3)
      dirCmdMask(m)     := 0.B(numRnf)
      dirCmdDirty(m)    := false.B
      dirCmdKeepSnp(m)  := false.B
      dirCmdSnpDirty(m) := false.B

    // -------------------------------------------------------------------------
    // 8. Per-PoC State Machine Progression & Directory Updates
    // -------------------------------------------------------------------------
    val pocCurValidW    = Seq.fill(pocCount)(Wire(Bool()))
    val pocCurTagW      = Seq.fill(pocCount)(Wire(UInt(dirTagW)))
    val pocCurSharersW  = Seq.fill(pocCount)(Wire(Bits(numRnf)))
    val pocCurHasOwnerW = Seq.fill(pocCount)(Wire(Bool()))
    val pocCurOwnerW    = Seq.fill(pocCount)(Wire(UInt(rnfIdxW)))
    val pocCurDirtyW    = Seq.fill(pocCount)(Wire(Bool()))
    val pocCurUniqueW   = Seq.fill(pocCount)(Wire(Bool()))

    val sramWayUnpacked = Option.when(useSramDir) {
      val uniqueLsb = 0
      val dirtyLsb  = 1
      val ownerLsb  = 2
      val hasOwnLsb = 2 + rnfIdxW
      val shLsb     = hasOwnLsb + 1
      val tagLsb    = shLsb + numRnf
      Seq.tabulate(dirWays) { w =>
        val raw = sramReads.get(w).asBits
        (
          sramRdValid.get.bit(w),
          raw.bits(tagLsb + dirTagW - 1, tagLsb).asUInt,
          raw.bits(shLsb + numRnf - 1, shLsb),
          raw.bit(hasOwnLsb),
          raw.bits(ownerLsb + rnfIdxW - 1, ownerLsb).asUInt,
          raw.bit(dirtyLsb),
          raw.bit(uniqueLsb)
        )
      }
    }

    for m <- 0 until pocCount do
      // Lookup current directory entry for pocDirIdx(m)
      val curValid    = Wire(Bool())
      val curTag      = Wire(UInt(dirTagW))
      val curSharers  = Wire(Bits(numRnf))
      val curHasOwner = Wire(Bool())
      val curOwner    = Wire(UInt(rnfIdxW))
      val curDirty    = Wire(Bool())
      val curUnique   = Wire(Bool())

      if !useSramDir then
        curValid    := dirValid.get(0)
        curTag      := dirTag.get(0)
        curSharers  := dirSharers.get(0)
        curHasOwner := dirHasOwner.get(0)
        curOwner    := dirOwner.get(0)
        curDirty    := dirDirty.get(0)
        curUnique   := dirUnique.get(0)
        for e <- 1 until dirCount do
          when(pocDirIdx(m) === e.U(dirIdxW)) {
            curValid    := dirValid.get(e)
            curTag      := dirTag.get(e)
            curSharers  := dirSharers.get(e)
            curHasOwner := dirHasOwner.get(e)
            curOwner    := dirOwner.get(e)
            curDirty    := dirDirty.get(e)
            curUnique   := dirUnique.get(e)
          }
      else
        val ways = sramWayUnpacked.get
        val wayHits = (0 until dirWays).map(w => ways(w)._1 & (ways(w)._2 === pocDirTag(m)))
        val anyHit  = wayHits.reduce(_ | _)
        val hitWay  = wayHits.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(dirWayW)) {
          case (acc, (h, w)) => h.?(w.U(dirWayW), acc)
        }
        val wayFree = (0 until dirWays).map(w => !ways(w)._1)
        val anyFree = wayFree.reduce(_ | _)
        val freeWay = wayFree.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(dirWayW)) {
          case (acc, (f, w)) => f.?(w.U(dirWayW), acc)
        }
        val selWay = anyHit.?(hitWay, anyFree.?(freeWay, sramVictimRr.get))
        val sValid    = Wire(Bool());        sValid    := ways(0)._1
        val sTag      = Wire(UInt(dirTagW)); sTag      := ways(0)._2
        val sSharers  = Wire(Bits(numRnf));  sSharers  := ways(0)._3
        val sHasOwner = Wire(Bool());        sHasOwner := ways(0)._4
        val sOwner    = Wire(UInt(rnfIdxW)); sOwner    := ways(0)._5
        val sDirty    = Wire(Bool());        sDirty    := ways(0)._6
        val sUnique   = Wire(Bool());        sUnique   := ways(0)._7
        for w <- 1 until dirWays do
          when(selWay === w.U(dirWayW)) {
            sValid    := ways(w)._1
            sTag      := ways(w)._2
            sSharers  := ways(w)._3
            sHasOwner := ways(w)._4
            sOwner    := ways(w)._5
            sDirty    := ways(w)._6
            sUnique   := ways(w)._7
          }
        val loaded = pocDirLoaded.get(m)
        curValid    := loaded.?(pocDirValid.get(m), sValid)
        curTag      := loaded.?(pocDirEntryTag.get(m), sTag)
        curSharers  := loaded.?(pocDirSharers.get(m), sSharers)
        curHasOwner := loaded.?(pocDirHasOwner.get(m), sHasOwner)
        curOwner    := loaded.?(pocDirOwner.get(m), sOwner)
        curDirty    := loaded.?(pocDirDirty.get(m), sDirty)
        curUnique   := loaded.?(pocDirUnique.get(m), sUnique)

        when((pocState(m) === pLookup) & !loaded) {
          pocDirWay.get(m)      := selWay
          pocDirLoaded.get(m)   := true.B
          pocDirValid.get(m)    := sValid
          pocDirEntryTag.get(m) := sTag
          pocDirSharers.get(m)  := sSharers
          pocDirHasOwner.get(m) := sHasOwner
          pocDirOwner.get(m)    := sOwner
          pocDirDirty.get(m)    := sDirty
          pocDirUnique.get(m)   := sUnique
          when(!anyHit & !anyFree) {
            if dirWays > 1 then
              sramVictimRr.get := (sramVictimRr.get === (dirWays - 1).U(dirWayW)).?(0.U(dirWayW), addW(sramVictimRr.get, 1.U(dirWayW), dirWayW))
          }
        }

      pocCurValidW(m)    := curValid
      pocCurTagW(m)      := curTag
      pocCurSharersW(m)  := curSharers
      pocCurHasOwnerW(m) := curHasOwner
      pocCurOwnerW(m)    := curOwner
      pocCurDirtyW(m)    := curDirty
      pocCurUniqueW(m)   := curUnique

      val selfMask     = pocIsRnf(m).?(rnfBitMask(pocSrcRnfIdx(m)), 0.B(numRnf))
      val tagMatch     = curValid & (curTag === pocDirTag(m))
      val tagConflict  = curValid & (curTag =/= pocDirTag(m)) & (curSharers =/= 0.B(numRnf))
      val otherSharers = (tagMatch & !syscoAllDisconnected).?(curSharers & ~selfMask, 0.B(numRnf))
      val hasOtherSh   = otherSharers =/= 0.B(numRnf)
      val ownerInOther = curHasOwner & rnfBitAt(otherSharers, curOwner)
      val primaryTgt   = ownerInOther.?(curOwner, lowestSetIdx(otherSharers))
      val primaryMask  = rnfBitMask(primaryTgt)
      val extraSharers = otherSharers & ~primaryMask
      val hasExtraSh   = extraSharers =/= 0.B(numRnf)
      val victimSnpAddr = (curTag.asBits ## pocDirIdx(m).asBits ## 0.B(3)).asUInt
      val victimLine    = curTag.asBits ## pocDirIdx(m).asBits
      val reqSnpAddr    = pocAddr(m).asBits.bits(p.addrBits - 1, 3).asUInt
      val victimRetTgt  = curHasOwner.?(curOwner, lowestSetIdx(curSharers))
      val victimBusyOther = (0 until pocCount).filter(_ != m).map { k =>
        val kBusy    = pocState(k) =/= pIdle
        val kSameReq = pocAddr(k).asBits.bits(p.addrBits - 1, 6) === victimLine
        val kSameSnp = pocBackInv(k) & (pocSnpAddr(k).asBits.bits(p.snpAddrBits - 1, 3) === victimLine)
        val kSameDir = pocDirIdx(k) === pocDirIdx(m)
        kBusy & (kSameReq | kSameSnp | kSameDir)
      }.reduce(_ | _)

      // State 1: P_LOOKUP
      when(pocState(m) === pLookup) {
        val op = pocOpcode(m)
        val needDirAlloc = pocIsRnf(m) & (isReadSharedOp(op) | isReadUniqueOp(op) | isMakeCleanUniqueOp(op))
        when(needDirAlloc & tagConflict) {
          when(!victimBusyOther) {
            pocBackInv(m)      := true.B
            pocSnpMask(m)      := curSharers
            pocSnpWait(m)      := curSharers
            pocSnpOp(m)        := ChiESnpOp.SnpCleanInvalid.U(5)
            pocSnpFwd(m)       := false.B
            pocSnpRetToSrc(m)  := false.B
            pocSnpRetTarget(m) := victimRetTgt
            pocSnpAddr(m)      := victimSnpAddr
            pocSnpGotData(m)   := false.B
            pocSnpDataDirty(m) := false.B
            pocSnpGotBeats(m)  := 0.B(lineBeats)
            pocState(m)        := pSnpSend
          }
        }.otherwise {
          when(op === ChiEReqOp.Evict.U(7)) {
            when(tagMatch & pocIsRnf(m)) {
              dirCmdOp(m)   := 3.U(3)
              dirCmdMask(m) := selfMask
            }
            pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
            pocRnRspResp(m) := ChiEResp.CompI.U(3)
            pocState(m)     := pSendRnRsp
          }.otherwise {
            when(isCopyBackWrOp(op)) {
              pocRnRspOp(m)   := ChiERspOp.CompDBIDResp.U(5)
              pocRnRspResp(m) := ChiEResp.CompI.U(3)
              pocState(m)     := pSendRnRsp
            }.otherwise {
              when(isReadNoSnpOp(op)) {
                pocMemIsRetry(m) := false.B
                pocState(m)      := pMemRdReq
              }.otherwise {
                when(isReadSharedOp(op) | isReadOnceOp(op)) {
                  when(hasOtherSh) {
                    pocSnpMask(m)      := primaryMask
                    pocSnpWait(m)      := primaryMask
                    pocSnpTargetIdx(m) := primaryTgt
                    pocSnpRetTarget(m) := primaryTgt
                    pocSnpAddr(m)      := reqSnpAddr
                    pocSnpGotData(m)   := false.B
                    pocSnpDataDirty(m) := false.B
                    pocSnpGotBeats(m)  := 0.B(lineBeats)
                    pocDctHit(m)       := false.B
                    val useDctFwd      = p.enableDct.B & !pocFwdSnpUsed(m)
                    pocSnpFwd(m)      := useDctFwd
                    pocSnpRetToSrc(m) := !useDctFwd
                    when(useDctFwd) {
                      pocFwdSnpUsed(m) := true.B
                      pocSnpOp(m)      := isReadOnceOp(op).?(
                        ChiESnpOp.SnpOnceFwd.U(5),
                        (op === ChiEReqOp.ReadClean.U(7)).?(ChiESnpOp.SnpCleanFwd.U(5), ChiESnpOp.SnpSharedFwd.U(5))
                      )
                    }.otherwise {
                      pocSnpOp(m) := isReadOnceOp(op).?(
                        ChiESnpOp.SnpOnce.U(5),
                        (op === ChiEReqOp.ReadClean.U(7)).?(ChiESnpOp.SnpClean.U(5), ChiESnpOp.SnpShared.U(5))
                      )
                    }
                    pocState(m) := pSnpSend
                  }.otherwise {
                    when(syscoAllDisconnected & tagMatch) {
                      dirCmdOp(m) := 1.U(3)
                    }
                    pocMemIsRetry(m) := false.B
                    pocState(m)      := pMemRdReq
                  }
                }.otherwise {
                  when(isReadUniqueOp(op)) {
                    when(hasOtherSh) {
                      pocSnpAddr(m)      := reqSnpAddr
                      pocSnpRetTarget(m) := primaryTgt
                      pocSnpGotData(m)   := false.B
                      pocSnpDataDirty(m) := false.B
                      pocSnpGotBeats(m)  := 0.B(lineBeats)
                      pocDctHit(m)       := false.B
                      val useUniqDctFwd = p.enableDct.B & !pocFwdSnpUsed(m)
                      when(useUniqDctFwd) {
                        when(hasExtraSh) {
                          pocMultiSnp(m)    := true.B
                          pocFwdPrimary(m)  := primaryTgt
                          pocSnpMask(m)     := extraSharers
                          pocSnpWait(m)     := extraSharers
                          pocSnpFwd(m)      := false.B
                          pocSnpRetToSrc(m) := false.B
                          pocSnpOp(m)       := ChiESnpOp.SnpMakeInvalid.U(5)
                        }.otherwise {
                          pocSnpMask(m)      := primaryMask
                          pocSnpWait(m)      := primaryMask
                          pocSnpTargetIdx(m) := primaryTgt
                          pocSnpFwd(m)       := true.B
                          pocFwdSnpUsed(m)   := true.B
                          pocSnpRetToSrc(m)  := false.B
                          pocSnpOp(m)        := ChiESnpOp.SnpUniqueFwd.U(5)
                        }
                      }.otherwise {
                        pocSnpMask(m)      := otherSharers
                        pocSnpWait(m)      := otherSharers
                        pocSnpTargetIdx(m) := primaryTgt
                        pocSnpFwd(m)       := false.B
                        pocSnpRetToSrc(m)  := true.B
                        pocSnpOp(m)        := ChiESnpOp.SnpUnique.U(5)
                      }
                      pocState(m) := pSnpSend
                    }.otherwise {
                      when(syscoAllDisconnected & tagMatch) {
                        dirCmdOp(m) := 1.U(3)
                      }
                      pocMemIsRetry(m) := false.B
                      pocState(m)      := pMemRdReq
                    }
                  }.otherwise {
                    when(isMakeCleanUniqueOp(op)) {
                      when(hasOtherSh) {
                        pocSnpMask(m)      := otherSharers
                        pocSnpWait(m)      := otherSharers
                        pocSnpRetTarget(m) := primaryTgt
                        pocSnpAddr(m)      := reqSnpAddr
                        pocSnpFwd(m)       := false.B
                        pocSnpRetToSrc(m)  := false.B
                        pocSnpOp(m)        := (op === ChiEReqOp.CleanUnique.U(7)).?(
                          ChiESnpOp.SnpCleanInvalid.U(5),
                          ChiESnpOp.SnpMakeInvalid.U(5)
                        )
                        pocSnpGotData(m)   := false.B
                        pocSnpDataDirty(m) := false.B
                        pocSnpGotBeats(m)  := 0.B(lineBeats)
                        pocState(m)        := pSnpSend
                      }.otherwise {
                        when(pocIsRnf(m)) {
                          dirCmdOp(m)    := 2.U(3)
                          dirCmdDirty(m) := false.B
                        }.otherwise {
                          when(syscoAllDisconnected & tagMatch) {
                            dirCmdOp(m) := 1.U(3)
                          }
                        }
                        pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
                        pocRnRspResp(m) := ChiEResp.CompUC.U(3)
                        pocState(m)     := pSendRnRsp
                      }
                    }.otherwise {
                      when(isCmoOp(op)) {
                        when(hasOtherSh) {
                          pocSnpMask(m)      := otherSharers
                          pocSnpWait(m)      := otherSharers
                          pocSnpRetTarget(m) := primaryTgt
                          pocSnpAddr(m)      := reqSnpAddr
                          pocSnpFwd(m)       := false.B
                          pocSnpRetToSrc(m)  := false.B
                          pocSnpOp(m)        := (op === ChiEReqOp.MakeInvalid.U(7)).?(
                            ChiESnpOp.SnpMakeInvalid.U(5),
                            ChiESnpOp.SnpCleanInvalid.U(5)
                          )
                          pocSnpGotData(m)   := false.B
                          pocSnpDataDirty(m) := false.B
                          pocSnpGotBeats(m)  := 0.B(lineBeats)
                          pocState(m)        := pSnpSend
                        }.otherwise {
                          when(tagMatch) {
                            when(op === ChiEReqOp.CleanShared.U(7)) {
                              dirCmdOp(m) := 5.U(3)
                            }.otherwise {
                              dirCmdOp(m) := 1.U(3)
                            }
                          }
                          pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
                          pocRnRspResp(m) := ChiEResp.CompI.U(3)
                          pocState(m)     := pSendRnRsp
                        }
                      }.otherwise {
                        // WriteUniqueFull / WriteUniquePtl / WriteNoSnpFull / WriteNoSnpPtl
                        when(isWriteUniqueOp(op) & hasOtherSh) {
                          val isPtl = op === ChiEReqOp.WriteUniquePtl.U(7)
                          pocSnpMask(m)      := otherSharers
                          pocSnpWait(m)      := otherSharers
                          pocSnpRetTarget(m) := primaryTgt
                          pocSnpAddr(m)      := reqSnpAddr
                          pocSnpFwd(m)       := false.B
                          pocSnpRetToSrc(m)  := false.B
                          pocSnpOp(m)        := isPtl.?(ChiESnpOp.SnpCleanInvalid.U(5), ChiESnpOp.SnpMakeInvalid.U(5))
                          pocSnpGotData(m)   := false.B
                          pocSnpDataDirty(m) := false.B
                          pocSnpGotBeats(m)  := 0.B(lineBeats)
                          pocState(m)        := pSnpSend
                        }.otherwise {
                          when(isWriteUniqueOp(op) & tagMatch) {
                            dirCmdOp(m) := 1.U(3)
                          }
                          pocRnRspOp(m)   := ChiERspOp.DBIDResp.U(5)
                          pocRnRspResp(m) := ChiEResp.CompI.U(3)
                          pocState(m)     := pSendRnRsp
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }

      // State 2: P_SNP_SEND
      when(pocState(m) === pSnpSend) {
        when(snpTx.txFire & (snpSel === m.U(pocIdxW))) {
          val sentIdx  = lowestSetIdx(pocSnpMask(m))
          val nextMask = pocSnpMask(m) & ~rnfBitMask(sentIdx)
          pocSnpMask(m) := nextMask
          when(nextMask === 0.B(numRnf)) { pocState(m) := pSnpWait }
        }
      }

      // State 3: P_SNP_WAIT
      when((pocState(m) === pSnpWait) & (pocSnpWait(m) === 0.B(numRnf))) {
        val op = pocOpcode(m)
        when(pocBackInv(m)) {
          dirCmdOp(m) := 1.U(3)
          when(pocSnpGotData(m) & pocSnpDataDirty(m)) {
            for b <- 0 until lineBeats do pocLineData(m)(b) := pocSnpData(m)(b)
            pocGotSnfDbid(m) := false.B
            pocGotSnfComp(m) := false.B
            pocMemIsRetry(m) := false.B
            pocState(m)      := pMemWrReq
          }.otherwise {
            pocBackInv(m)      := false.B
            pocSnpGotData(m)   := false.B
            pocSnpDataDirty(m) := false.B
            pocSnpGotBeats(m)  := 0.B(lineBeats)
            pocState(m)        := pLookup
          }
        }.otherwise {
          when(pocMultiSnp(m)) {
            // Extra sharers invalidated; now send SnpUniqueFwd to primary owner
            dirCmdOp(m)   := 3.U(3)
            dirCmdMask(m) := extraSharers
            val pMask = rnfBitMask(pocFwdPrimary(m))
            pocMultiSnp(m)     := false.B
            pocSnpMask(m)      := pMask
            pocSnpWait(m)      := pMask
            pocSnpTargetIdx(m) := pocFwdPrimary(m)
            pocSnpFwd(m)       := true.B
            pocFwdSnpUsed(m)   := true.B
            pocSnpRetToSrc(m)  := false.B
            pocSnpOp(m)        := ChiESnpOp.SnpUniqueFwd.U(5)
            pocSnpGotData(m)   := false.B
            pocSnpDataDirty(m) := false.B
            pocSnpGotBeats(m)  := 0.B(lineBeats)
            pocDctHit(m)       := false.B
            pocState(m)        := pSnpSend
          }.otherwise {
            when(isReadSharedOp(op) | isReadUniqueOp(op) | isReadOnceOp(op)) {
              when(pocDctHit(m)) {
                // True DCT hit! Snoopee sent CompData directly to requester!
                when(pocIsRnf(m) & !isReadOnceOp(op)) {
                  val snpKeep = (pocSnpRespState(m) === ChiEResp.SnpSC.U(3)) |
                    (pocSnpRespState(m) === ChiEResp.SnpSD.U(3)) |
                    (pocSnpRespState(m) === ChiEResp.SnpSC_PD.U(3))
                  val snpStillDirty = pocSnpRespState(m) === ChiEResp.SnpSD.U(3)
                  val reqGotDirty = (pocFwdState(m) === ChiEResp.CompUD_PD.U(3)) | (pocFwdState(m) === ChiEResp.CompSD_PD.U(3))
                  dirCmdOp(m)       := isReadUniqueOp(op).?(2.U(3), 4.U(3))
                  dirCmdDirty(m)    := reqGotDirty
                  dirCmdKeepSnp(m)  := snpKeep
                  dirCmdSnpDirty(m) := snpStillDirty
                }
                when(pocSnpGotData(m) & pocSnpDataDirty(m)) {
                  for b <- 0 until lineBeats do pocLineData(m)(b) := pocSnpData(m)(b)
                  pocGotSnfDbid(m) := false.B
                  pocGotSnfComp(m) := false.B
                  pocMemIsRetry(m) := false.B
                  pocState(m)      := pMemWrReq
                }.otherwise {
                  pocState(m) := pWaitAck
                }
              }.otherwise {
                when(pocSnpGotData(m)) {
                  // Relay mode or non-DCT snoop data returned to HN-F
                  for b <- 0 until lineBeats do pocLineData(m)(b) := pocSnpData(m)(b)
                  val snpKeep = !isReadUniqueOp(op) & (
                    (pocSnpRespState(m) === ChiEResp.SnpSC.U(3)) |
                    (pocSnpRespState(m) === ChiEResp.SnpSD.U(3)) |
                    (pocSnpRespState(m) === ChiEResp.SnpSC_PD.U(3))
                  )
                  when(pocIsRnf(m) & !isReadOnceOp(op)) {
                    dirCmdOp(m)       := isReadUniqueOp(op).?(2.U(3), 4.U(3))
                    dirCmdDirty(m)    := false.B
                    dirCmdKeepSnp(m)  := snpKeep
                    dirCmdSnpDirty(m) := false.B
                  }
                  pocRnDatResp(m) := isReadOnceOp(op).?(
                    ChiEResp.CompI.U(3),
                    isReadUniqueOp(op).?(ChiEResp.CompUC.U(3), snpKeep.?(ChiEResp.CompSC.U(3), ChiEResp.CompUC.U(3)))
                  )
                  pocSendBeat(m) := 0.U(beatIdxW)
                  pocState(m)    := pSendRnDat
                }.otherwise {
                  // DCT / Snoop miss (silent clean eviction at snoopee): clear missed snoopee,
                  // re-check remaining peer sharers in pLookup before falling back to True DMT!
                  val snpMaskCleared = isReadUniqueOp(op).?(otherSharers, rnfBitMask(pocSnpTargetIdx(m)))
                  val remOtherSh     = otherSharers & ~snpMaskCleared
                  when(tagMatch) {
                    dirCmdOp(m)   := 3.U(3)
                    dirCmdMask(m) := snpMaskCleared
                  }
                  when((isReadSharedOp(op) | isReadOnceOp(op)) & (remOtherSh =/= 0.B(numRnf))) {
                    pocState(m) := pLookup
                  }.otherwise {
                    when(syscoAllDisconnected & tagMatch) {
                      dirCmdOp(m) := 1.U(3)
                    }
                    pocMemIsRetry(m) := false.B
                    pocState(m)      := pMemRdReq
                  }
                }
              }
            }.otherwise {
              when(isMakeCleanUniqueOp(op)) {
                when(pocSnpGotData(m) & pocSnpDataDirty(m)) {
                  when(tagMatch) {
                    dirCmdOp(m)   := 3.U(3)
                    dirCmdMask(m) := otherSharers
                  }
                  for b <- 0 until lineBeats do pocLineData(m)(b) := pocSnpData(m)(b)
                  pocGotSnfDbid(m) := false.B
                  pocGotSnfComp(m) := false.B
                  pocMemIsRetry(m) := false.B
                  pocState(m)      := pMemWrReq
                }.otherwise {
                  when(pocIsRnf(m)) {
                    dirCmdOp(m)    := 2.U(3)
                    dirCmdDirty(m) := false.B
                  }
                  pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
                  pocRnRspResp(m) := ChiEResp.CompUC.U(3)
                  pocState(m)     := pSendRnRsp
                }
              }.otherwise {
                when(isCmoOp(op)) {
                  when(tagMatch) {
                    when(op === ChiEReqOp.CleanShared.U(7)) {
                      dirCmdOp(m)   := 3.U(3)
                      dirCmdMask(m) := otherSharers
                    }.otherwise {
                      dirCmdOp(m) := 1.U(3)
                    }
                  }
                  when(pocSnpGotData(m) & pocSnpDataDirty(m)) {
                    for b <- 0 until lineBeats do pocLineData(m)(b) := pocSnpData(m)(b)
                    pocGotSnfDbid(m) := false.B
                    pocGotSnfComp(m) := false.B
                    pocMemIsRetry(m) := false.B
                    pocState(m)      := pMemWrReq
                  }.otherwise {
                    pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
                    pocRnRspResp(m) := ChiEResp.CompI.U(3)
                    pocState(m)     := pSendRnRsp
                  }
                }.otherwise {
                  // WriteUniqueFull / WriteUniquePtl: clear full directory entry & send DBIDResp to requester
                  when(tagMatch) {
                    dirCmdOp(m) := 1.U(3)
                  }
                  pocRnRspOp(m)   := ChiERspOp.DBIDResp.U(5)
                  pocRnRspResp(m) := ChiEResp.CompI.U(3)
                  pocState(m)     := pSendRnRsp
                }
              }
            }
          }
        }
      }

      // State 4: P_MEM_RD_REQ (True DMT ReadNoSnp or Non-DMT Relay ReadNoSnp)
      when(pocState(m) === pMemRdReq) {
        when(memReqTx.txFire & (memReqSel === m.U(pocIdxW))) {
          val op = pocOpcode(m)
          val useDmtNow = p.enableDmt.B & !isReadNoSnpOp(op)
          pocGotReadRcpt(m) := false.B
          when(useDmtNow) {
            pocDmtSent(m) := true.B
            when(pocIsRnf(m) & (isReadSharedOp(op) | isReadUniqueOp(op))) {
              dirCmdOp(m)    := 2.U(3)
              dirCmdDirty(m) := false.B
            }
            pocState(m) := pWaitAck
          }.otherwise {
            pocRdGotBeats(m) := 0.B(lineBeats)
            pocState(m)      := pMemRdWait
          }
        }
      }

      // State 5: P_MEM_RD_WAIT (Non-DMT relay only)
      val expRdBeats = expectedRdBeatMask(pocOpcode(m), pocSize(m), pocAddr(m))
      when((pocState(m) === pMemRdWait) & ((pocRdGotBeats(m) & expRdBeats) === expRdBeats) & (!isOrderedMemRd(m) | pocGotReadRcpt(m))) {
        val op = pocOpcode(m)
        when(pocIsRnf(m) & (isReadSharedOp(op) | isReadUniqueOp(op))) {
          dirCmdOp(m)    := 2.U(3)
          dirCmdDirty(m) := false.B
        }
        pocRnDatResp(m) := (isReadOnceOp(op) | isReadNoSnpOp(op)).?(ChiEResp.CompI.U(3), ChiEResp.CompUC.U(3))
        pocSendBeat(m)  := 0.U(beatIdxW)
        pocState(m)     := pSendRnDat
      }

      // State 6: P_SEND_RN_RSP
      when(pocState(m) === pSendRnRsp) {
        when(rnRspTx.txFire & (rnRspSel === m.U(pocIdxW))) {
          val op = pocOpcode(m)
          when((op === ChiEReqOp.Evict.U(7)) | isCmoOp(op) | isReadNoSnpOp(op)) {
            pocState(m) := pIdle
          }.otherwise {
            when(isMakeCleanUniqueOp(op)) {
              pocState(m) := pWaitAck
            }.otherwise {
              when(isCopyBackWrOp(op)) {
                pocWrSentDbid(m) := true.B
                pocState(m)      := pWaitRnDat
              }.otherwise {
                // WriteUnique / WriteNoSnp: first DBIDResp -> P_WAIT_RN_DAT; second Comp -> P_WAIT_ACK/P_IDLE
                when(!pocWrSentDbid(m)) {
                  pocWrSentDbid(m) := true.B
                  pocState(m)      := pWaitRnDat
                }.otherwise {
                  pocState(m) := pocNeedCompAck(m).?(pWaitAck, pIdle)
                }
              }
            }
          }
        }
      }

      // State 7: P_WAIT_RN_DAT
      val expWrBeats = expectedWrBeatMask(pocOpcode(m), pocSize(m), pocAddr(m))
      when((pocState(m) === pWaitRnDat) & ((pocWrGotBeats(m) & expWrBeats) === expWrBeats)) {
        val op = pocOpcode(m)
        when(isCopyBackWrOp(op) & pocWrCancelled(m)) {
          when(tagMatch & pocIsRnf(m) & (op =/= ChiEReqOp.WriteCleanFull.U(7))) {
            dirCmdOp(m)   := 3.U(3)
            dirCmdMask(m) := selfMask
          }
          pocState(m) := pIdle
        }.otherwise {
          // Byte-merge dirty snoop data under partial WriteUniquePtl so dirty CPU bytes are never lost!
          when((op === ChiEReqOp.WriteUniquePtl.U(7)) & pocSnpGotData(m)) {
            for b <- 0 until lineBeats do
              pocLineData(m)(b) := mergeBeatBytes(pocSnpData(m)(b), pocLineData(m)(b), pocLineBe(m)(b))
              pocLineBe(m)(b)   := ((BigInt(1) << dataBytes) - 1).U(dataBytes)
            pocUseFullMemWr(m) := true.B
          }
          pocGotSnfDbid(m) := false.B
          pocGotSnfComp(m) := false.B
          pocMemIsRetry(m) := false.B
          pocState(m)      := pMemWrReq
        }
      }

      // State 8: P_MEM_WR_REQ
      when(pocState(m) === pMemWrReq) {
        when(memReqTx.txFire & (memReqSel === m.U(pocIdxW))) {
          pocSendBeat(m) := 0.U(beatIdxW)
          pocState(m)    := pMemWrWaitDbid
        }
      }

      // State 9: P_MEM_WR_WAIT_DBID
      when((pocState(m) === pMemWrWaitDbid) & pocGotSnfDbid(m)) {
        pocSendBeat(m) := 0.U(beatIdxW)
        pocState(m)    := pMemWrSendDat
      }

      // State 10: P_MEM_WR_SEND_DAT
      when(pocState(m) === pMemWrSendDat) {
        when(memDatTx.txFire & (memDatSel === m.U(pocIdxW))) {
          val isFull = pocBackInv(m) | pocUseFullMemWr(m) | isAnyReadOp(pocOpcode(m)) | isMakeCleanUniqueOp(pocOpcode(m)) | isCmoOp(pocOpcode(m))
          val isSingle = (lineBeats == 1).B | (!isFull & (pocSize(m) <= singleSize.U(3)))
          val lastBeat = isSingle | (pocSendBeat(m) === (lineBeats - 1).U(beatIdxW))
          when(lastBeat) {
            pocState(m) := pMemWrWaitComp
          }.otherwise {
            pocSendBeat(m) := addW(pocSendBeat(m), 1.U(beatIdxW), beatIdxW)
          }
        }
      }

      // State 11: P_MEM_WR_WAIT_COMP
      when((pocState(m) === pMemWrWaitComp) & pocGotSnfComp(m)) {
        val op = pocOpcode(m)
        when(pocBackInv(m)) {
          pocBackInv(m)      := false.B
          pocRespErr(m)      := 0.U(2)
          pocSnpGotData(m)   := false.B
          pocSnpDataDirty(m) := false.B
          pocSnpGotBeats(m)  := 0.B(lineBeats)
          pocState(m)        := pLookup
        }.otherwise {
          when(isCopyBackWrOp(op)) {
            when(tagMatch & pocIsRnf(m)) {
              when(op === ChiEReqOp.WriteCleanFull.U(7)) {
                dirCmdOp(m) := 5.U(3)
              }.otherwise {
                dirCmdOp(m)   := 3.U(3)
                dirCmdMask(m) := selfMask
              }
            }
            pocState(m) := pIdle
          }.otherwise {
            when(isWriteUniqueOp(op) | isWriteNoSnpOp(op)) {
              pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
              pocRnRspResp(m) := ChiEResp.CompI.U(3)
              pocState(m)     := pSendRnRsp
            }.otherwise {
              when(isMakeCleanUniqueOp(op)) {
                when(pocIsRnf(m)) {
                  dirCmdOp(m)    := 2.U(3)
                  dirCmdDirty(m) := false.B
                }
                pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
                pocRnRspResp(m) := ChiEResp.CompUC.U(3)
                pocState(m)     := pSendRnRsp
              }.otherwise {
                when(isCmoOp(op)) {
                  pocRnRspOp(m)   := ChiERspOp.Comp.U(5)
                  pocRnRspResp(m) := ChiEResp.CompI.U(3)
                  pocState(m)     := pSendRnRsp
                }.otherwise {
                  pocState(m) := pWaitAck
                }
              }
            }
          }
        }
      }

      // State 12: P_SEND_RN_DAT (Non-DCT / Non-DMT Relay CompData)
      when(pocState(m) === pSendRnDat) {
        when(rnDatTx.txFire & (rnDatSel === m.U(pocIdxW))) {
          val isSingleRd = isReadNoSnpOp(pocOpcode(m)) & (pocSize(m) <= singleSize.U(3))
          val lastBeat = (lineBeats == 1).B | isSingleRd | (pocSendBeat(m) === (lineBeats - 1).U(beatIdxW))
          when(lastBeat) {
            when(pocSnpGotData(m) & pocSnpDataDirty(m)) {
              pocGotSnfDbid(m) := false.B
              pocGotSnfComp(m) := false.B
              pocMemIsRetry(m) := false.B
              pocState(m)      := pMemWrReq
            }.otherwise {
              pocState(m) := pWaitAck
            }
          }.otherwise {
            pocSendBeat(m) := addW(pocSendBeat(m), 1.U(beatIdxW), beatIdxW)
          }
        }
      }

      // State 13: P_WAIT_ACK
      when(pocState(m) === pWaitAck) {
        val ackDone = pocNeedCompAck(m).?(pocGotCompAck(m), (!pocDmtSent(m)) | pocGotReadRcpt(m))
        when(ackDone) {
          pocDmtSent(m) := false.B
          when(pocNeedRnReadRcpt(m) & !pocSentRnReadRcpt(m)) {
            pocSentRnReadRcpt(m) := true.B
            pocRnRspOp(m)        := ChiERspOp.ReadReceipt.U(5)
            pocRnRspResp(m)      := 0.U(3)
            pocState(m)          := pSendRnRsp
          }.otherwise {
            pocState(m) := pIdle
          }
        }
      }

      // State 14: P_MEM_RD_RETRY_WAIT (await matching PCrdGrant before re-issuing ReadNoSnp with AllowRetry=0)
      when((pocState(m) === pMemRdRetryWait) & pocMemGotPGrant(m)) {
        pocMemIsRetry(m)   := true.B
        pocMemGotPGrant(m) := false.B
        pocState(m)        := pMemRdReq
      }

      // State 15: P_MEM_WR_RETRY_WAIT (await matching PCrdGrant before re-issuing WriteNoSnp with AllowRetry=0)
      when((pocState(m) === pMemWrRetryWait) & pocMemGotPGrant(m)) {
        pocMemIsRetry(m)   := true.B
        pocMemGotPGrant(m) := false.B
        pocState(m)        := pMemWrReq
      }

    // Unified single-level directory update block (PoC entries hold mutually exclusive pocDirIdx!)
    val sramObsBit = Wire(Bool()); sramObsBit := false.B
    if !useSramDir then
      for e <- 0 until dirCount do
        val eHits = (0 until pocCount).map(m => (dirCmdOp(m) =/= 0.U(3)) & (pocDirIdx(m) === e.U(dirIdxW)))
        val eAny  = eHits.reduce(_ | _)
        val eSrc  = eHits.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(pocIdxW)) {
          case (acc, (h, m)) => h.?(m.U(pocIdxW), acc)
        }
        val eOp       = Wire(UInt(3));       eOp       := dirCmdOp(0)
        val eTag      = Wire(UInt(dirTagW)); eTag      := pocDirTag(0)
        val eSrcIdx   = Wire(UInt(rnfIdxW)); eSrcIdx   := pocSrcRnfIdx(0)
        val eMask     = Wire(Bits(numRnf));  eMask     := dirCmdMask(0)
        val eDirty    = Wire(Bool());        eDirty    := dirCmdDirty(0)
        val eKeepSnp  = Wire(Bool());        eKeepSnp  := dirCmdKeepSnp(0)
        val eSnpIdx   = Wire(UInt(rnfIdxW)); eSnpIdx   := pocSnpTargetIdx(0)
        val eSnpDirty = Wire(Bool());        eSnpDirty := dirCmdSnpDirty(0)
        for m <- 1 until pocCount do
          when(eSrc === m.U(pocIdxW)) {
            eOp       := dirCmdOp(m)
            eTag      := pocDirTag(m)
            eSrcIdx   := pocSrcRnfIdx(m)
            eMask     := dirCmdMask(m)
            eDirty    := dirCmdDirty(m)
            eKeepSnp  := dirCmdKeepSnp(m)
            eSnpIdx   := pocSnpTargetIdx(m)
            eSnpDirty := dirCmdSnpDirty(m)
          }
        when(eAny) {
          when(eOp === 1.U(3)) {
            dirClear(e)
          }.otherwise {
            when(eOp === 2.U(3)) {
              dirSetSingle(e, eTag, eSrcIdx, eDirty)
            }.otherwise {
              when(eOp === 3.U(3)) {
                dirRemoveSharers(e, eMask)
              }.otherwise {
                when(eOp === 4.U(3)) {
                  dirUpdateShared(e, eTag, eSrcIdx, eDirty, eKeepSnp, eSnpIdx, eSnpDirty)
                }.otherwise {
                  when((eOp === 5.U(3)) & dirHasOwner.get(e) & (dirOwner.get(e) === eSrcIdx)) {
                    dirDirty.get(e) := false.B
                  }
                }
              }
            }
          }
        }
    else
      // SRAM directory path: update per-PoC cached way state immediately and drain to 1W StorageArray
      val wrCands = (0 until pocCount).map(m => pocDirWrPend.get(m))
      val anyWr   = wrCands.foldLeft[Referable[Bool]](false.B)(_ | _)
      val wrPoc   = wrCands.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(pocIdxW)) {
        case (acc, (v, m)) => v.?(m.U(pocIdxW), acc)
      }
      val wSet      = Wire(UInt(dirIdxW)); wSet      := pocDirIdx(0)
      val wWay      = Wire(UInt(dirWayW)); wWay      := pocDirWay.get(0)
      val wValid    = Wire(Bool());        wValid    := pocDirValid.get(0)
      val wTag      = Wire(UInt(dirTagW)); wTag      := pocDirEntryTag.get(0)
      val wSharers  = Wire(Bits(numRnf));  wSharers  := pocDirSharers.get(0)
      val wHasOwner = Wire(Bool());        wHasOwner := pocDirHasOwner.get(0)
      val wOwner    = Wire(UInt(rnfIdxW)); wOwner    := pocDirOwner.get(0)
      val wDirty    = Wire(Bool());        wDirty    := pocDirDirty.get(0)
      val wUnique   = Wire(Bool());        wUnique   := pocDirUnique.get(0)
      for m <- 1 until pocCount do
        when(wrPoc === m.U(pocIdxW)) {
          wSet      := pocDirIdx(m)
          wWay      := pocDirWay.get(m)
          wValid    := pocDirValid.get(m)
          wTag      := pocDirEntryTag.get(m)
          wSharers  := pocDirSharers.get(m)
          wHasOwner := pocDirHasOwner.get(m)
          wOwner    := pocDirOwner.get(m)
          wDirty    := pocDirDirty.get(m)
          wUnique   := pocDirUnique.get(m)
        }
      val sramWrFire = anyWr & !allocReqFire
      sramWrEn.get   := sramWrFire
      sramWrSet.get  := wSet
      sramWrWay.get  := wWay
      sramWrData.get := (wTag.asBits ## wSharers ## wHasOwner.asBits ## wOwner.asBits ## wDirty.asBits ## wUnique.asBits).asUInt
      val wrSetMask = (0 until dirCount).reverse.map(s => (wSet === s.U(dirIdxW)).asBits).reduce(_ ## _)
      when(sramWrFire) {
        for w <- 0 until dirWays do
          when(wWay === w.U(dirWayW)) {
            sramValidVec.get(w) := wValid.?(sramValidVec.get(w) | wrSetMask, sramValidVec.get(w) & ~wrSetMask)
          }
      }

      for m <- 0 until pocCount do
        val op        = dirCmdOp(m)
        val cValid    = pocCurValidW(m)
        val cSharers  = pocCurSharersW(m)
        val cHasOwner = pocCurHasOwnerW(m)
        val cOwner    = pocCurOwnerW(m)
        val cDirty    = pocCurDirtyW(m)
        val cUnique   = pocCurUniqueW(m)
        when(op =/= 0.U(3)) {
          pocDirWrPend.get(m) := true.B
          when(op === 1.U(3)) {
            pocDirValid.get(m)    := false.B
            pocDirSharers.get(m)  := 0.B(numRnf)
            pocDirHasOwner.get(m) := false.B
            pocDirDirty.get(m)    := false.B
            pocDirUnique.get(m)   := false.B
          }.otherwise {
            when(op === 2.U(3)) {
              pocDirValid.get(m)    := true.B
              pocDirEntryTag.get(m) := pocDirTag(m)
              pocDirSharers.get(m)  := rnfBitMask(pocSrcRnfIdx(m))
              pocDirHasOwner.get(m) := true.B
              pocDirOwner.get(m)    := pocSrcRnfIdx(m)
              pocDirDirty.get(m)    := dirCmdDirty(m)
              pocDirUnique.get(m)   := true.B
            }.otherwise {
              when(op === 3.U(3)) {
                val rem = cSharers & ~dirCmdMask(m)
                when(rem === 0.B(numRnf)) {
                  pocDirValid.get(m)    := false.B
                  pocDirSharers.get(m)  := 0.B(numRnf)
                  pocDirHasOwner.get(m) := false.B
                  pocDirDirty.get(m)    := false.B
                  pocDirUnique.get(m)   := false.B
                }.otherwise {
                  pocDirSharers.get(m) := rem
                  val ownerDropped = rnfBitAt(dirCmdMask(m), cOwner)
                  when(cHasOwner & ownerDropped) {
                    pocDirHasOwner.get(m) := false.B
                    pocDirDirty.get(m)    := false.B
                    pocDirUnique.get(m)   := false.B
                  }.otherwise {
                    when(cHasOwner) {
                      pocDirUnique.get(m) := rem === rnfBitMask(cOwner)
                    }
                  }
                }
              }.otherwise {
                when(op === 4.U(3)) {
                  val addBit = rnfBitMask(pocSrcRnfIdx(m))
                  val snpBit = rnfBitMask(pocSnpTargetIdx(m))
                  val baseSh = cValid.?(cSharers, 0.B(numRnf))
                  val pruned = dirCmdKeepSnp(m).?(baseSh, baseSh & ~snpBit)
                  val nextSh = pruned | addBit
                  val onlyReq = nextSh === addBit
                  pocDirValid.get(m)    := true.B
                  pocDirEntryTag.get(m) := pocDirTag(m)
                  pocDirSharers.get(m)  := nextSh
                  when(onlyReq) {
                    pocDirHasOwner.get(m) := true.B
                    pocDirOwner.get(m)    := pocSrcRnfIdx(m)
                    pocDirUnique.get(m)   := true.B
                    pocDirDirty.get(m)    := dirCmdDirty(m)
                  }.otherwise {
                    pocDirUnique.get(m) := false.B
                    when(dirCmdDirty(m)) {
                      pocDirHasOwner.get(m) := true.B
                      pocDirOwner.get(m)    := pocSrcRnfIdx(m)
                      pocDirDirty.get(m)    := true.B
                    }.otherwise {
                      when(dirCmdKeepSnp(m) & dirCmdSnpDirty(m)) {
                        pocDirHasOwner.get(m) := true.B
                        pocDirOwner.get(m)    := pocSnpTargetIdx(m)
                        pocDirDirty.get(m)    := true.B
                      }.otherwise {
                        pocDirHasOwner.get(m) := false.B
                        pocDirDirty.get(m)    := false.B
                      }
                    }
                  }
                }.otherwise {
                  when((op === 5.U(3)) & cHasOwner & (cOwner === pocSrcRnfIdx(m))) {
                    pocDirDirty.get(m) := false.B
                  }
                }
              }
            }
          }
        }.otherwise {
          when(sramWrFire & (wrPoc === m.U(pocIdxW))) {
            pocDirWrPend.get(m) := false.B
          }
        }
        val _ = (cDirty, cUnique)

      sramObsBit := pocDirDirty.get.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
        pocDirUnique.get.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
        pocCurDirtyW.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
        pocCurUniqueW.foldLeft[Referable[Bool]](false.B)(_ ^ _)

    val anyDirWrPend = pocDirWrPend.map(_.foldLeft[Referable[Bool]](false.B)(_ | _)).getOrElse(false.B)
    io.idle.foreach(_ := !anyPocActive & !anyDirWrPend & !icnRxPending & !icnTxPending & !memRxPending & !memTxPending)

    // Status pulse (also keeps unused link FSM telemetry observed cleanly for -Wall)
    val obsReg = RegInit(false.B)
    obsReg := anyPocActive ^ sramObsBit ^
      icnLinkFsm.io.txCanSendFlit ^ icnLinkFsm.io.txReturnCredits ^ icnLinkFsm.io.rxSendLcrdv ^
      icnLinkFsm.io.rxActive ^ icnLinkFsm.io.rxCreditsOut.asBits.xorR ^
      memLinkFsm.io.txCanSendFlit ^ memLinkFsm.io.txReturnCredits ^ memLinkFsm.io.rxSendLcrdv ^
      memLinkFsm.io.rxActive ^ memLinkFsm.io.rxCreditsOut.asBits.xorR ^
      io.icn.txReq.flitPend ^ io.icn.txRsp.flitPend ^ io.icn.txDat.flitPend ^
      io.mem.rxRsp.flitPend ^ io.mem.rxDat.flitPend ^
      rnReqRx.fifoUsed.asBits.xorR ^ rnRspRx.fifoUsed.asBits.xorR ^ rnDatRx.fifoUsed.asBits.xorR ^
      snfRspRx.fifoUsed.asBits.xorR ^ snfDatRx.fifoUsed.asBits.xorR ^
      rnReqRx.creditsOutNext.asBits.xorR ^ rnRspRx.creditsOutNext.asBits.xorR ^ rnDatRx.creditsOutNext.asBits.xorR ^
      snfRspRx.creditsOutNext.asBits.xorR ^ snfDatRx.creditsOutNext.asBits.xorR ^
      rnReqRx.deqFlit.asBits.xorR ^ rnRspRx.deqFlit.asBits.xorR ^ rnDatRx.deqFlit.asBits.xorR ^
      snfRspRx.deqFlit.asBits.xorR ^ snfDatRx.deqFlit.asBits.xorR ^
      snpTx.credits.asBits.xorR ^ rnRspTx.credits.asBits.xorR ^ rnDatTx.credits.asBits.xorR ^
      memReqTx.credits.asBits.xorR ^ memRspTx.credits.asBits.xorR ^ memDatTx.credits.asBits.xorR
    io.status.tick := obsReg

    // -------------------------------------------------------------------------
    // 9. DV Formal Layers (Formal/{Assume, Safety, Cover})
    // -------------------------------------------------------------------------
    if parameter.enableFormalLayers then
      val maxCred = p.lCreditDepth.U(5)

      layer("Formal"):
        given ClockScope = ClockScope.posedge(io.clock.clock)
        given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

        val fPrevIcnTxAck = RegInit(false.B)
        val fPrevIcnRxReq = RegInit(false.B)
        val fPrevMemTxAck = RegInit(false.B)
        val fPrevMemRxReq = RegInit(false.B)
        fPrevIcnTxAck := io.icn.rxLinkActiveAck
        fPrevIcnRxReq := io.icn.txLinkActiveReq
        fPrevMemTxAck := io.mem.txLinkActiveAck
        fPrevMemRxReq := io.mem.rxLinkActiveReq

        // Capture exact launched SNP / CRSP / RDAT / MEM-REQ / MEM-DAT metadata for 1-cycle-registered output proofs
        val fSnpFire         = RegInit(false.B)
        val fSnpWasFwd       = RegInit(false.B)
        val fSnpExpNid       = RegInit(0.U(p.nodeIdBits))
        val fSnpExpTxn       = RegInit(0.U(p.txnIdBits))
        val fSnpExpTrace     = RegInit(false.B)
        val fSnpWasBackInv   = RegInit(false.B)
        val fPocRetSent      = Seq.fill(pocCount)(RegInit(false.B))
        fSnpFire := snpTx.txFire
        for m <- 0 until pocCount do
          when((pocState(m) === pIdle) | (pocState(m) === pLookup) | (pocState(m) === pSnpWait)) {
            fPocRetSent(m) := false.B
          }
        when(snpTx.txFire) {
          for m <- 0 until pocCount do
            when(snpSel === m.U(pocIdxW)) {
              fSnpWasFwd     := pocSnpFwd(m)
              fSnpExpNid     := pocSrcId(m)
              fSnpExpTxn     := pocTxnId(m)
              fSnpExpTrace   := pocTraceTag(m)
              fSnpWasBackInv := pocBackInv(m)
              when(snpFlitW.retToSrc) { fPocRetSent(m) := true.B }
            }
        }
        val fMemDatFire = RegInit(false.B)
        fMemDatFire := memDatTx.txFire

        val fRnRspFire     = RegInit(false.B)
        val fRnRspExpTrace = RegInit(false.B)
        fRnRspFire := rnRspTx.txFire
        when(rnRspTx.txFire) {
          for m <- 0 until pocCount do
            when(rnRspSel === m.U(pocIdxW)) { fRnRspExpTrace := pocTraceTag(m) }
        }

        val fRnDatFire     = RegInit(false.B)
        val fRnDatExpTrace = RegInit(false.B)
        fRnDatFire := rnDatTx.txFire
        when(rnDatTx.txFire) {
          for m <- 0 until pocCount do
            when(rnDatSel === m.U(pocIdxW)) { fRnDatExpTrace := pocTraceTag(m) }
        }

        val fMemReqFire       = RegInit(false.B)
        val fMemReqWasDmt     = RegInit(false.B)
        val fMemReqExpNid     = RegInit(0.U(p.nodeIdBits))
        val fMemReqExpTxn     = RegInit(0.U(p.txnIdBits))
        val fMemReqExpTrace   = RegInit(false.B)
        val fMemReqExpAllowRt = RegInit(true.B)
        fMemReqFire := memReqTx.txFire
        when(memReqTx.txFire) {
          for m <- 0 until pocCount do
            when(memReqSel === m.U(pocIdxW)) {
              fMemReqWasDmt     := (pocState(m) === pMemRdReq) & p.enableDmt.B & !isReadNoSnpOp(pocOpcode(m))
              fMemReqExpNid     := pocSrcId(m)
              fMemReqExpTxn     := pocTxnId(m)
              fMemReqExpTrace   := pocTraceTag(m)
              fMemReqExpAllowRt := !pocMemIsRetry(m)
            }
        }

        val fDirSharersPrev = Option.when(!useSramDir)(Seq.fill(dirCount)(RegInit(0.B(numRnf))))
        if !useSramDir then
          for e <- 0 until dirCount do fDirSharersPrev.get(e) := dirSharers.get(e)

        layer("Assume"):
          // Compliant CHI peer link handshakes
          DitDahA1Formal.assumeActive(!(!fPrevIcnTxAck & io.icn.rxLinkActiveAck) | io.icn.rxLinkActiveReq, "hnf_assume_icn_tx_ack_rise")
          DitDahA1Formal.assumeActive(!(fPrevIcnTxAck & !io.icn.rxLinkActiveAck) | !io.icn.rxLinkActiveReq, "hnf_assume_icn_tx_ack_fall")
          DitDahA1Formal.assumeActive(!(!fPrevIcnRxReq & io.icn.txLinkActiveReq) | !io.icn.txLinkActiveAck, "hnf_assume_icn_rx_req_rise")
          DitDahA1Formal.assumeActive(!(fPrevIcnRxReq & !io.icn.txLinkActiveReq) | io.icn.txLinkActiveAck, "hnf_assume_icn_rx_req_fall")

          DitDahA1Formal.assumeActive(!(!fPrevMemTxAck & io.mem.txLinkActiveAck) | io.mem.txLinkActiveReq, "hnf_assume_mem_tx_ack_rise")
          DitDahA1Formal.assumeActive(!(fPrevMemTxAck & !io.mem.txLinkActiveAck) | !io.mem.txLinkActiveReq, "hnf_assume_mem_tx_ack_fall")
          DitDahA1Formal.assumeActive(!(!fPrevMemRxReq & io.mem.rxLinkActiveReq) | !io.mem.rxLinkActiveAck, "hnf_assume_mem_rx_req_rise")
          DitDahA1Formal.assumeActive(!(fPrevMemRxReq & !io.mem.rxLinkActiveReq) | io.mem.rxLinkActiveAck, "hnf_assume_mem_rx_req_fall")

          // Compliant peer credit rules: no flit when receiver lent 0 credits; no lcrdv when TX already at maxCred or outside RUN
          DitDahA1Formal.assumeActive(!io.icn.txReq.flitV | (rnReqRx.creditsOut =/= 0.U(5)), "hnf_assume_rn_req_has_cred")
          DitDahA1Formal.assumeActive(!io.icn.txRsp.flitV | (rnRspRx.creditsOut =/= 0.U(5)), "hnf_assume_rn_rsp_has_cred")
          DitDahA1Formal.assumeActive(!io.icn.txDat.flitV | (rnDatRx.creditsOut =/= 0.U(5)), "hnf_assume_rn_dat_has_cred")
          DitDahA1Formal.assumeActive(!io.mem.rxRsp.flitV | (snfRspRx.creditsOut =/= 0.U(5)), "hnf_assume_snf_rsp_has_cred")
          DitDahA1Formal.assumeActive(!io.mem.rxDat.flitV | (snfDatRx.creditsOut =/= 0.U(5)), "hnf_assume_snf_dat_has_cred")

          DitDahA1Formal.assumeActive(!io.icn.rxSnp.get.lcrdv | ((icnTxState === sRun) & (snpTx.credits < maxCred)), "hnf_assume_snp_lcrdv_legal")
          DitDahA1Formal.assumeActive(!io.icn.rxRsp.lcrdv | ((icnTxState === sRun) & (rnRspTx.credits < maxCred)), "hnf_assume_rn_rsp_lcrdv_legal")
          DitDahA1Formal.assumeActive(!io.icn.rxDat.lcrdv | ((icnTxState === sRun) & (rnDatTx.credits < maxCred)), "hnf_assume_rn_dat_lcrdv_legal")
          DitDahA1Formal.assumeActive(!io.mem.txReq.lcrdv | ((memTxState === sRun) & (memReqTx.credits < maxCred)), "hnf_assume_mem_req_lcrdv_legal")
          DitDahA1Formal.assumeActive(!io.mem.txRsp.lcrdv | ((memTxState === sRun) & (memRspTx.credits < maxCred)), "hnf_assume_mem_rsp_lcrdv_legal")
          DitDahA1Formal.assumeActive(!io.mem.txDat.lcrdv | ((memTxState === sRun) & (memDatTx.credits < maxCred)), "hnf_assume_mem_dat_lcrdv_legal")

        layer("Safety"):
          // 1. PoC same-line, same-directory-set, and back-invalidation victim mutual exclusion across all active PoC entries
          for i <- 0 until pocCount; j <- (i + 1) until pocCount do
            val bothActive = (pocState(i) =/= pIdle) & (pocState(j) =/= pIdle)
            val lineI      = pocAddr(i).asBits.bits(p.addrBits - 1, 6)
            val lineJ      = pocAddr(j).asBits.bits(p.addrBits - 1, 6)
            val snpLineI   = pocSnpAddr(i).asBits.bits(p.snpAddrBits - 1, 3)
            val snpLineJ   = pocSnpAddr(j).asBits.bits(p.snpAddrBits - 1, 3)
            val sameLine   = lineI === lineJ
            val sameSet    = pocDirIdx(i) === pocDirIdx(j)
            val biHitJ     = pocBackInv(i) & (snpLineI === lineJ)
            val biHitI     = pocBackInv(j) & (snpLineJ === lineI)
            val biHitBi    = pocBackInv(i) & pocBackInv(j) & (snpLineI === snpLineJ)
            DitDahA1Formal.assertActive(!(bothActive & sameLine), s"hnf_poc_same_line_mutex_${i}_${j}")
            DitDahA1Formal.assertActive(!(bothActive & sameSet), s"hnf_poc_same_set_mutex_${i}_${j}")
            DitDahA1Formal.assertActive(!(bothActive & (biHitJ | biHitI | biHitBi)), s"hnf_poc_backinv_mutex_${i}_${j}")

          // 2. Exact L-Credit bounds on all RX & TX channels (zero overflow, FIFO+lent <= maxCred)
          def rxCredSafe(r: RxFifoHandle)(using Block): Referable[Bool] =
            (r.fifoUsed <= maxCred) & (r.creditsOut <= maxCred) & (addW(r.fifoUsed, r.creditsOut, 5) <= maxCred)
          DitDahA1Formal.assertActive(rxCredSafe(rnReqRx), "hnf_lcred_rn_req_bound")
          DitDahA1Formal.assertActive(rxCredSafe(rnRspRx), "hnf_lcred_rn_rsp_bound")
          DitDahA1Formal.assertActive(rxCredSafe(rnDatRx), "hnf_lcred_rn_dat_bound")
          DitDahA1Formal.assertActive(rxCredSafe(snfRspRx), "hnf_lcred_snf_rsp_bound")
          DitDahA1Formal.assertActive(rxCredSafe(snfDatRx), "hnf_lcred_snf_dat_bound")
          DitDahA1Formal.assertActive(snpTx.credits <= maxCred, "hnf_lcred_snp_tx_bound")
          DitDahA1Formal.assertActive(rnRspTx.credits <= maxCred, "hnf_lcred_rn_rsp_tx_bound")
          DitDahA1Formal.assertActive(rnDatTx.credits <= maxCred, "hnf_lcred_rn_dat_tx_bound")
          DitDahA1Formal.assertActive(memReqTx.credits <= maxCred, "hnf_lcred_mem_req_tx_bound")
          DitDahA1Formal.assertActive(memDatTx.credits <= maxCred, "hnf_lcred_mem_dat_tx_bound")

          // 3. No flit outside RUN/DEACTIVATE, no lcrdv outside RUN, coupled TX/RX NO_RACE & zero-lag TXSACTIVE
          val icnTxOff = (icnTxState === sStop) | (icnTxState === sAct)
          val memTxOff = (memTxState === sStop) | (memTxState === sAct)
          DitDahA1Formal.assertActive(!icnTxOff | (!io.icn.rxSnp.get.flitV & !io.icn.rxRsp.flitV & !io.icn.rxDat.flitV), "hnf_no_icn_flit_outside_run")
          DitDahA1Formal.assertActive(!memTxOff | (!io.mem.txReq.flitV & !io.mem.txRsp.flitV & !io.mem.txDat.flitV), "hnf_no_mem_flit_outside_run")
          DitDahA1Formal.assertActive((icnRxState === sRun) | (!io.icn.txReq.lcrdv & !io.icn.txRsp.lcrdv & !io.icn.txDat.lcrdv), "hnf_no_icn_lcrdv_outside_run")
          DitDahA1Formal.assertActive((memRxState === sRun) | (!io.mem.rxRsp.lcrdv & !io.mem.rxDat.lcrdv), "hnf_no_mem_lcrdv_outside_run")
          DitDahA1Formal.assertActive(
            (!(icnTxState === sDeac) | ((icnRxState =/= sRun) & (icnRxState =/= sAct))) &
            (!(icnTxState === sStop) | ((icnRxState =/= sRun) & (icnRxState =/= sAct))) &
            (!((icnTxState === sAct) | (icnTxState === sRun)) | (icnRxState =/= sStop)),
            "hnf_icn_link_no_race"
          )
          DitDahA1Formal.assertActive(
            (!(memTxState === sDeac) | ((memRxState =/= sRun) & (memRxState =/= sAct))) &
            (!(memTxState === sStop) | ((memRxState =/= sRun) & (memRxState =/= sAct))),
            "hnf_mem_link_no_race"
          )
          val icnAnyAct = (icnTxState =/= sStop) | (icnRxState =/= sStop) | io.icn.rxLinkActiveReq | io.icn.txLinkActiveAck |
            io.icn.rxSnp.get.flitV | io.icn.rxRsp.flitV | io.icn.rxDat.flitV |
            io.icn.txReq.flitV | io.icn.txRsp.flitV | io.icn.txDat.flitV
          val memAnyAct = (memTxState =/= sStop) | (memRxState =/= sStop) | io.mem.txLinkActiveReq | io.mem.rxLinkActiveAck |
            io.mem.txReq.flitV | io.mem.txRsp.flitV | io.mem.txDat.flitV |
            io.mem.rxRsp.flitV | io.mem.rxDat.flitV
          DitDahA1Formal.assertActive(!icnAnyAct | io.icn.rxSActive, "hnf_icn_txsactive_no_lag")
          DitDahA1Formal.assertActive(!memAnyAct | io.mem.txSActive, "hnf_mem_txsactive_no_lag")

          // 4. Directory coherence invariants (FF directory or SRAM RUW exclusion & cached-way coherence)
          if !useSramDir then
            for e <- 0 until dirCount do
              val ownerInSh = rnfBitAt(dirSharers.get(e), dirOwner.get(e))
              DitDahA1Formal.assertActive(
                dirValid.get(e) | ((dirSharers.get(e) === 0.B(numRnf)) & !dirHasOwner.get(e) & !dirDirty.get(e) & !dirUnique.get(e)),
                s"hnf_dir_invalid_empty_$e"
              )
              DitDahA1Formal.assertActive(!dirDirty.get(e) | dirHasOwner.get(e), s"hnf_dir_dirty_has_owner_$e")
              DitDahA1Formal.assertActive(!dirUnique.get(e) | dirHasOwner.get(e), s"hnf_dir_unique_has_owner_$e")
              DitDahA1Formal.assertActive(!dirHasOwner.get(e) | (dirValid.get(e) & ownerInSh), s"hnf_dir_owner_in_sharers_$e")
              DitDahA1Formal.assertActive(!dirUnique.get(e) | (dirSharers.get(e) === rnfBitMask(dirOwner.get(e))), s"hnf_dir_unique_sole_sharer_$e")

            // 5. RN-I isolation: when ONLY RN-I PoC entries are active, no new sharer bit is ever added
            val anyRnfPocActive = (0 until pocCount).map(m => (pocState(m) =/= pIdle) & pocIsRnf(m)).reduce(_ | _)
            val fPrevAnyRnfActive = RegInit(false.B)
            fPrevAnyRnfActive := anyRnfPocActive
            for e <- 0 until dirCount do
              val addedSharers = dirSharers.get(e) & ~fDirSharersPrev.get(e)
              DitDahA1Formal.assertActive(fPrevAnyRnfActive | (addedSharers === 0.B(numRnf)), s"hnf_rni_never_sets_sharer_$e")
          else
            DitDahA1Formal.assertActive(
              !(sramRdEn.get & sramWrEn.get & (sramRdSet.get === sramWrSet.get)),
              "hnf_sram_dir_no_ruw_collision"
            )
            for m <- 0 until pocCount do
              val pOwnInSh = rnfBitAt(pocDirSharers.get(m), pocDirOwner.get(m))
              DitDahA1Formal.assertActive(
                !pocDirWrPend.get(m) | (!pocDirDirty.get(m) | pocDirHasOwner.get(m)),
                s"hnf_sram_dir_dirty_has_owner_$m"
              )
              DitDahA1Formal.assertActive(
                !pocDirWrPend.get(m) | (!pocDirHasOwner.get(m) | (pocDirValid.get(m) & pOwnInSh)),
                s"hnf_sram_dir_owner_in_sharers_$m"
              )

          // 6. DCT Snp*Fwd carries exact requester fwdNid/fwdTxnId, DoNotGoToSD=1, single RetToSrc=1, TraceTag propagated
          val outSnpOp        = fieldU(io.icn.rxSnp.get.flit, snpLayout, "opcode")
          val outSnpFwdNid    = fieldU(io.icn.rxSnp.get.flit, snpLayout, "fwdNid")
          val outSnpFwdTxn    = fieldU(io.icn.rxSnp.get.flit, snpLayout, "fwdTxnId")
          val outSnpDoNotSD   = fieldB(io.icn.rxSnp.get.flit, snpLayout, "doNotGoToSD")
          val outSnpRetToSrc  = fieldB(io.icn.rxSnp.get.flit, snpLayout, "retToSrc")
          val outSnpTrace     = fieldB(io.icn.rxSnp.get.flit, snpLayout, "traceTag")
          val outSnpNonRet    = io.icn.rxSnp.get.flitV & (outSnpOp =/= ChiESnpOp.SnpLCrdReturn.U(5))
          val outSnpIsInvNoRt = (outSnpOp === ChiESnpOp.SnpCleanInvalid.U(5)) | (outSnpOp === ChiESnpOp.SnpMakeInvalid.U(5))
          DitDahA1Formal.assertActive(
            !(fSnpFire & fSnpWasFwd) | (io.icn.rxSnp.get.flitV & (outSnpFwdNid === fSnpExpNid) & (outSnpFwdTxn === fSnpExpTxn)),
            "hnf_dct_snp_fwd_fields_exact"
          )
          DitDahA1Formal.assertActive(!(io.icn.rxSnp.get.flitV & !fSnpFire) | (outSnpOp === ChiESnpOp.SnpLCrdReturn.U(5)), "hnf_snp_ret_when_not_data")
          DitDahA1Formal.assertActive(!outSnpNonRet | outSnpDoNotSD, "hnf_snp_donotgotosd_set")
          DitDahA1Formal.assertActive(!(io.icn.rxSnp.get.flitV & outSnpIsInvNoRt) | !outSnpRetToSrc, "hnf_snp_cleaninvalid_rettosrc_zero")
          DitDahA1Formal.assertActive(!fSnpFire | (outSnpTrace === fSnpExpTrace), "hnf_snp_tracetag_propagated")
          // Single-snoopee RetToSrc=1 per PoC snoop phase (never emit RetToSrc=1 twice in one snoop phase)
          val retAlreadySentOnSel = (0 until pocCount).map(m => (snpSel === m.U(pocIdxW)) & fPocRetSent(m)).reduce(_ | _)
          DitDahA1Formal.assertActive(!(snpTx.txFire & snpFlitW.retToSrc) | !retAlreadySentOnSel, "hnf_snp_single_rettosrc")
          // Non-backinv snoop never targets the initiating master on its own active request line
          DitDahA1Formal.assertActive(!(fSnpFire & !fSnpWasBackInv) | (io.snpTgt.nodeId =/= fSnpExpNid), "hnf_snp_no_self_snoop")
          if p.enableSysco then
            DitDahA1Formal.assertActive(!syscoAllDisconnected | !outSnpNonRet, "hnf_sysco_no_snp_when_disconnected")
            DitDahA1Formal.assertActive(
              !(syscoAllDisconnected & rnReqRx.deqValid & !inReqIsLCrdRet & !inReqIsRnf & anyPocFree & !reqHazard) | allocReqFire,
              "hnf_sysco_rni_not_blocked_when_disconnected"
            )

          // 7. DMT ReadNoSnp carries exact returnNid/returnTxnId; AllowRetry=1 on initial attempt; TraceTag propagated
          val outMemOp        = fieldU(io.mem.txReq.flit, reqLayout, "opcode")
          val outMemRetNid    = fieldU(io.mem.txReq.flit, reqLayout, "returnNid")
          val outMemRetTxn    = fieldU(io.mem.txReq.flit, reqLayout, "returnTxnId")
          val outMemAllowRt   = fieldB(io.mem.txReq.flit, reqLayout, "allowRetry")
          val outMemTrace     = fieldB(io.mem.txReq.flit, reqLayout, "traceTag")
          val outMemIsWr      = (outMemOp === ChiEReqOp.WriteNoSnpFull.U(7)) | (outMemOp === ChiEReqOp.WriteNoSnpPtl.U(7))
          DitDahA1Formal.assertActive(
            !(fMemReqFire & fMemReqWasDmt) | (io.mem.txReq.flitV & (outMemRetNid === fMemReqExpNid) & (outMemRetTxn === fMemReqExpTxn)),
            "hnf_dmt_readnosnp_return_fields_exact"
          )
          DitDahA1Formal.assertActive(
            !(io.mem.txReq.flitV & outMemIsWr) | ((outMemRetNid === 0.U(p.nodeIdBits)) & (outMemRetTxn === 0.U(p.txnIdBits))),
            "hnf_mem_wr_return_sbz"
          )
          // ICN_SNF REQ.Order strictly in {0, 1} (0 on writes) and REQ.MemAttr strictly Normal Memory (Device=0)
          val outMemNonRet  = io.mem.txReq.flitV & (outMemOp =/= ChiEReqOp.ReqLCrdReturn.U(7))
          val outMemAttr    = fieldU(io.mem.txReq.flit, reqLayout, "memAttr")
          val outMemOrder   = fieldU(io.mem.txReq.flit, reqLayout, "order")
          val outMemAttrOk  = (outMemAttr === 0x0.U(4)) | (outMemAttr === 0x1.U(4)) | (outMemAttr === 0x5.U(4)) | (outMemAttr === 0xd.U(4))
          val outMemOrderOk = outMemIsWr.?(outMemOrder === 0.U(2), outMemOrder <= 1.U(2))
          DitDahA1Formal.assertActive(
            !outMemNonRet | (outMemAttrOk & outMemOrderOk),
            "hnf_mem_req_snf_order_and_memattr_legal"
          )
          // Coherent reads in pMemRdReq / pMemRdRetryWait / pMemRdWait / DMT pWaitAck must never leave un-snooped peer sharers
          // and each PoC transaction emits at most one forwarding snoop (ARM IHI 0050E Section 4.3).
          val fPocFwdSent = Seq.fill(pocCount)(RegInit(false.B))
          for m <- 0 until pocCount do
            val isAllocM = allocReqFire & (freePocIdx === m.U(pocIdxW))
            val isFwdFireM = snpTx.txFire & (snpSel === m.U(pocIdxW)) & pocSnpFwd(m)
            val snpMaskU = pocSnpMask(m).asUInt
            val snpMaskOneHotOrZero = (snpMaskU.asBits & subW(snpMaskU, 1.U(numRnf), numRnf).asBits) === 0.B(numRnf)
            DitDahA1Formal.assertActive(!(isFwdFireM & fPocFwdSent(m)), s"hnf_at_most_one_fwd_snoop_per_poc_$m")
            DitDahA1Formal.assertActive(!fPocFwdSent(m) | pocFwdSnpUsed(m), s"hnf_fwd_sent_implies_used_$m")
            DitDahA1Formal.assertActive(!((pocState(m) === pSnpSend) & pocSnpFwd(m)) | (pocFwdSnpUsed(m) & !fPocFwdSent(m) & snpMaskOneHotOrZero), s"hnf_fwd_send_not_repeated_$m")
            DitDahA1Formal.assertActive(!pocMultiSnp(m) | (((pocState(m) === pSnpSend) | (pocState(m) === pSnpWait)) & !pocFwdSnpUsed(m) & !pocBackInv(m)), s"hnf_multisp_before_fwd_$m")
            when(isAllocM) {
              fPocFwdSent(m) := false.B
            }.otherwise {
              when(isFwdFireM) { fPocFwdSent(m) := true.B }
            }
          for m <- 0 until pocCount do
            val isCohRd      = isReadSharedOp(pocOpcode(m)) | isReadUniqueOp(pocOpcode(m)) | isReadOnceOp(pocOpcode(m))
            val inMemRdPhase = (pocState(m) === pMemRdReq) | (pocState(m) === pMemRdRetryWait) |
              (pocState(m) === pMemRdWait) | ((pocState(m) === pWaitAck) & pocDmtSent(m))
            val curTagMatch  = pocCurValidW(m) & (pocCurTagW(m) === pocDirTag(m))
            val curSelfMask  = pocIsRnf(m).?(rnfBitMask(pocSrcRnfIdx(m)), 0.B(numRnf))
            val curOtherSh   = curTagMatch.?(pocCurSharersW(m) & ~curSelfMask, 0.B(numRnf))
            DitDahA1Formal.assertActive(
              !(inMemRdPhase & isCohRd) | (curOtherSh === 0.B(numRnf)),
              s"hnf_mem_rd_no_remaining_peer_sharers_$m"
            )
          DitDahA1Formal.assertActive(!fMemReqFire | (outMemAllowRt === fMemReqExpAllowRt), "hnf_mem_req_allow_retry_exact")
          DitDahA1Formal.assertActive(!fMemReqFire | (outMemTrace === fMemReqExpTrace), "hnf_mem_req_tracetag_propagated")
          val memReqLaunchingOrdered = memReqTx.txFire & (memReqFlitW.opcode === ChiEReqOp.ReadNoSnp.U(7)) & (memReqFlitW.order =/= ChiEOrder.NoOrder.U(2))
          DitDahA1Formal.assertActive(!memReqLaunchingOrdered | !anyPendingOrderedMemRd, "hnf_mem_ordered_rd_serialized")
          for i <- 0 until pocCount; j <- (i + 1) until pocCount do
            val ordI = (((pocState(i) === pWaitAck) & pocDmtSent(i)) | (pocState(i) === pMemRdWait)) & isOrderedMemRd(i) & !pocGotReadRcpt(i)
            val ordJ = (((pocState(j) === pWaitAck) & pocDmtSent(j)) | (pocState(j) === pMemRdWait)) & isOrderedMemRd(j) & !pocGotReadRcpt(j)
            DitDahA1Formal.assertActive(!(ordI & ordJ), s"hnf_mem_ordered_rd_at_most_one_${i}_${j}")

          // 8. CRSP & RDAT TraceTag propagation, CompData BE=0 (SBZ), + NonCopyBackWrData HomeNID=0 (SBZ)
          val outRnRspTrace  = fieldB(io.icn.rxRsp.flit, rspLayout, "traceTag")
          val outRnDatOp     = fieldU(io.icn.rxDat.flit, datLayout, "opcode")
          val outRnDatBe     = fieldU(io.icn.rxDat.flit, datLayout, "be")
          val outRnDatTrace  = fieldB(io.icn.rxDat.flit, datLayout, "traceTag")
          val outMemDatOp    = fieldU(io.mem.txDat.flit, datLayout, "opcode")
          val outMemDatHome  = fieldU(io.mem.txDat.flit, datLayout, "homeNid")
          DitDahA1Formal.assertActive(!fRnRspFire | (outRnRspTrace === fRnRspExpTrace), "hnf_rn_rsp_tracetag_propagated")
          DitDahA1Formal.assertActive(!fRnDatFire | (outRnDatTrace === fRnDatExpTrace), "hnf_rn_dat_tracetag_propagated")
          DitDahA1Formal.assertActive(
            !(io.icn.rxDat.flitV & (outRnDatOp === ChiEDatOp.CompData.U(4))) | (outRnDatBe === 0.U(dataBytes)),
            "hnf_compdata_be_zero"
          )
          DitDahA1Formal.assertActive(!(io.mem.txDat.flitV & !fMemDatFire) | (outMemDatOp === ChiEDatOp.DataLCrdReturn.U(4)), "hnf_mem_dat_ret_when_not_data")
          DitDahA1Formal.assertActive(
            !(io.mem.txDat.flitV & (outMemDatOp === ChiEDatOp.NonCopyBackWrData.U(4))) | (outMemDatHome === 0.U(p.nodeIdBits)),
            "hnf_ncb_wrdat_home_nid_zero"
          )

          // 9. PoC inductive helpers (retSent/snpMask/source-ID consistency)
          for m <- 0 until pocCount do
            val retTgtStillMasked = rnfBitAt(pocSnpMask(m), pocSnpRetTarget(m))
            val srcMatchesRnfId   = pocSrcId(m) === rnfNodeIdOf(pocSrcRnfIdx(m))
            val srcNotAnyRnfId    = (0 until numRnf).map(r => pocSrcId(m) =/= parameter.rnfNodeIds(r).U(p.nodeIdBits)).reduce(_ & _)
            val srcIdConsistent   = pocIsRnf(m).?(srcMatchesRnfId, srcNotAnyRnfId)
            DitDahA1Formal.assertActive(!(pocState(m) =/= pIdle) | srcIdConsistent, s"hnf_poc_src_id_consistent_$m")
            DitDahA1Formal.assertActive(!(pocState(m) === pSnpSend) | !(fPocRetSent(m) & retTgtStillMasked), s"hnf_poc_ret_target_once_$m")
            DitDahA1Formal.assertActive(!(pocState(m) === pSnpSend) | !(!pocBackInv(m) & pocIsRnf(m) & rnfBitAt(pocSnpMask(m), pocSrcRnfIdx(m))), s"hnf_poc_mask_no_self_$m")
            DitDahA1Formal.assertActive(!(pocMultiSnp(m) & pocIsRnf(m)) | (pocFwdPrimary(m) =/= pocSrcRnfIdx(m)), s"hnf_poc_multisp_primary_not_self_$m")
            val inBackInvPhase = (pocState(m) === pSnpSend) | (pocState(m) === pSnpWait) |
              (pocState(m) === pMemWrReq) | (pocState(m) === pMemWrRetryWait) |
              (pocState(m) === pMemWrWaitDbid) | (pocState(m) === pMemWrSendDat) | (pocState(m) === pMemWrWaitComp)
            DitDahA1Formal.assertActive(!pocBackInv(m) | inBackInvPhase, s"hnf_poc_backinv_clean_$m")
            val pocSnpIsInvNoRt = (pocSnpOp(m) === ChiESnpOp.SnpCleanInvalid.U(5)) | (pocSnpOp(m) === ChiESnpOp.SnpMakeInvalid.U(5))
            DitDahA1Formal.assertActive(!(pocState(m) === pSnpSend) | !pocSnpIsInvNoRt | !pocSnpRetToSrc(m), s"hnf_poc_inv_snp_rettosrc_zero_$m")
            DitDahA1Formal.assertActive(!pocDmtSent(m) | (pocState(m) === pWaitAck), s"hnf_poc_dmtsent_only_waitack_$m")

        layer("Cover"):
          val cSawDmt = RegInit(false.B)
          val cSawDct = RegInit(false.B)
          when(fMemReqFire & fMemReqWasDmt) { cSawDmt := true.B }
          when(fSnpFire & fSnpWasFwd) { cSawDct := true.B }

          DitDahA1Formal.coverActive(fMemReqFire & fMemReqWasDmt, "hnf_cover_dmt_readnosnp")
          DitDahA1Formal.coverActive(fSnpFire & fSnpWasFwd, "hnf_cover_dct_snp_fwd")
          DitDahA1Formal.coverActive(cSawDmt & !anyPocActive, "hnf_cover_dmt_complete_drain")
          DitDahA1Formal.coverActive(cSawDct & !anyPocActive, "hnf_cover_dct_complete_drain")
          if pocCount >= 2 then
            DitDahA1Formal.coverActive((pocState(0) =/= pIdle) & (pocState(1) =/= pIdle), "hnf_cover_parallel_multi_poc")
