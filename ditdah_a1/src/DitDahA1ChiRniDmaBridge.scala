// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.{ClockBundle, ResetBundle}
import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}
import upickle.default.ReadWriter

/** Configuration contract for the AMBA 5 CHI Issue E RN-I IO-Coherent DMA Bridge. */
case class DitDahA1ChiRniDmaBridgeParameter(
  chi: ChiEParameter = ChiEParameter(),
  axiAddressBits: Int = 48,
  axiDataBits: Int = 128,
  axiIdBits: Int = 4,
  axiRegionBits: Int = 4,
  maxOutstanding: Int = 4,
  srcNodeId: Int = 8,
  homeNodeId: Int = 2,
  homeNodeCount: Int = 1,
  homeNodeInterleaveBit: Int = 8,
  baseTxnId: Int = 0,
  memoryRegions: Seq[MemoryRegion] = Seq(
    MemoryRegion(base = BigInt("80000000", 16), size = BigInt("40000000", 16), dataCacheable = true)
  ),
  enableFormalLayers: Boolean = false
) extends Parameter derives ReadWriter:
  chi.validate()
  require(axiAddressBits >= 32 && axiAddressBits <= 64, s"axiAddressBits must be in [32, 64], got $axiAddressBits")
  require(Set(64, 128, 256, 512).contains(axiDataBits), s"axiDataBits must be 64, 128, 256, or 512, got $axiDataBits")
  require(axiIdBits >= 1 && axiIdBits <= 8, s"axiIdBits must be in [1, 8], got $axiIdBits")
  require(axiRegionBits == 0 || axiRegionBits == 4, s"axiRegionBits must be 0 or 4, got $axiRegionBits")
  require(maxOutstanding >= 1 && maxOutstanding <= 4, s"maxOutstanding must be in [1, 4], got $maxOutstanding")
  require(srcNodeId >= 0 && srcNodeId < (1 << chi.nodeIdBits), s"srcNodeId $srcNodeId out of range")
  require(homeNodeCount >= 1 && (homeNodeCount & (homeNodeCount - 1)) == 0, s"homeNodeCount must be a power of two, got $homeNodeCount")
  require(homeNodeId >= 0 && homeNodeId + homeNodeCount <= (1 << chi.nodeIdBits), s"homeNodeId range out of bounds")
  require(homeNodeInterleaveBit >= 6 && homeNodeInterleaveBit < chi.addrBits, s"homeNodeInterleaveBit out of range")
  require(baseTxnId >= 0 && baseTxnId + maxOutstanding <= (1 << chi.txnIdBits), s"baseTxnId range out of bounds")

  def axiParameter: AxiParameter = AxiParameter(
    addressBits = axiAddressBits,
    dataBits = axiDataBits,
    idBits = axiIdBits,
    regionBits = axiRegionBits
  )

  def formalEnabled: Boolean = enableFormalLayers || chi.enableFormalLayers

class DitDahA1ChiRniDmaBridgeLayers(parameter: DitDahA1ChiRniDmaBridgeParameter) extends LayerInterface(parameter):
  def layers = if parameter.formalEnabled then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiRniDmaBridgeProbe(parameter: DitDahA1ChiRniDmaBridgeParameter)
    extends DVBundle[DitDahA1ChiRniDmaBridgeParameter, DitDahA1ChiRniDmaBridgeLayers](parameter)

class DitDahA1ChiRniDmaBridgeIO(parameter: DitDahA1ChiRniDmaBridgeParameter) extends HWBundle(parameter):
  val clock    = Flipped(new ClockBundle)
  val reset    = Flipped(new ResetBundle)
  val txEnable = Flipped(Bool())
  val dmaAxi   = Flipped(new AxiBundle(parameter.axiParameter))
  val chi      = Aligned(new ChiELinkPort(parameter.chi, hasSnp = false))
  val idle     = Aligned(Bool())

/** Standard AXI4 Slave to AMBA 5 CHI Issue E RN-I IO-coherent DMA bridge (hasSnp = false).
  *
  * Supports 1..4 concurrent outstanding AXI4 transactions with out-of-order cross-ID
  * completion, strict same-ID ordering, same-64B-line hazard serialization, INCR/WRAP/FIXED
  * bursts, narrow/partial strobes, PMA checks, ReadOnce/ReadNoSnp, WriteUniqueFull/Ptl,
  * WriteNoSnpFull/Ptl, CompDBIDResp and split DBIDResp+Comp responses, EndpointOrder
  * serialization with ReadReceipt tracking, protocol retry, and race-free CHI link control.
  */
@generator
object DitDahA1ChiRniDmaBridge
    extends Generator[
      DitDahA1ChiRniDmaBridgeParameter,
      DitDahA1ChiRniDmaBridgeLayers,
      DitDahA1ChiRniDmaBridgeIO,
      DitDahA1ChiRniDmaBridgeProbe
    ]:
  override def moduleName(parameter: DitDahA1ChiRniDmaBridgeParameter): String = "DitDahA1ChiRniDmaBridge"

  private def mergeWord(oldWord: Referable[UInt], newWord: Referable[UInt], strb: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    (0 until 8).reverse.map { b =>
      val nb = newWord.asBits.bits(b * 8 + 7, b * 8)
      val ob = oldWord.asBits.bits(b * 8 + 7, b * 8)
      strb.asBits.bit(b).?(nb, ob)
    }.reduce(_ ## _).asUInt

  private def addW(w: Int, a: Referable[UInt], b: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    (a + b).asBits.bits(w - 1, 0).asUInt

  private def subW(w: Int, a: Referable[UInt], b: Referable[UInt])(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    (a - b).asBits.bits(w - 1, 0).asUInt

  private def incMod(w: Int, v: Referable[UInt], mod: Int)(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    if mod <= 1 then 0.U(w)
    else (v === (mod - 1).U(w)).?(0.U(w), addW(w, v, 1.U(w)))

  private def dataIdForBeat(beatIdx: Int, dataBits: Int): Int =
    dataBits match
      case 512 => 0
      case 256 => if beatIdx == 0 then 0 else 2
      case 128 => beatIdx & 3
      case other => throw IllegalArgumentException(s"Unsupported CHI dataBits: $other")

  private def dataIdForAddr(addr: Referable[UInt], dataBits: Int)(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    dataBits match
      case 512 => 0.U(2)
      case 256 => (addr.asBits.bit(5).asBits ## 0.B(1)).asUInt
      case 128 => addr.asBits.bits(5, 4).asUInt
      case other => throw IllegalArgumentException(s"Unsupported CHI dataBits: $other")

  private def beatIndexFromAddr(addr: Referable[UInt], dataBits: Int, beatBits: Int)(using
    Arena, Context, Block, InstanceContext
  ): Referable[UInt] =
    dataBits match
      case 512 => 0.U(beatBits)
      case 256 => addr.asBits.bit(5).asBits.asUInt
      case 128 => addr.asBits.bits(5, 4).asUInt
      case other => throw IllegalArgumentException(s"Unsupported CHI dataBits: $other")

  def architecture(parameter: DitDahA1ChiRniDmaBridgeParameter) =
    val io = summon[Interface[DitDahA1ChiRniDmaBridgeIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val p = parameter.chi
    val axi = io.dmaAxi
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiWords = axiBits / 64
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val chiDataBits = p.dataBits
    val chiDataBytes = chiDataBits / 8
    val chiWordsPerBeat = chiDataBits / 64
    val chiLineBeats = 64 / chiDataBytes
    val chiBeatBits = math.max(1, Integer.numberOfTrailingZeros(chiLineBeats))
    val chiSizeLog = Integer.numberOfTrailingZeros(chiDataBytes)
    val maxOut = parameter.maxOutstanding
    val slotBits = math.max(1, 32 - Integer.numberOfLeadingZeros(maxOut - 1))
    val paHi = math.min(parameter.axiAddressBits, p.addrBits) - 1
    val maxRxCred = p.lCreditDepth.U(5)
    val maxTxCred = 15.U(5)

    val sStop = ChiELinkState.Stop.U(2)
    val sAct  = ChiELinkState.Activate.U(2)
    val sRun  = ChiELinkState.Run.U(2)
    val sDeac = ChiELinkState.Deactivate.U(2)

    // Slot state encodings
    val stIdle       = 0.U(4)
    val stRdSendReq  = 1.U(4)
    val stRdWaitDat  = 2.U(4)
    val stRdSendR    = 3.U(4)
    val stWrCollect  = 4.U(4)
    val stWrSendReq  = 5.U(4)
    val stWrInflight = 6.U(4)
    val stWrSendB    = 7.U(4)
    val stWaitPCrd   = 8.U(4)

    // CHI-E MemAttr encodings: {Allocate[3], Cacheable[2], Device[1], EWA[0]}
    // Note: 4'b0100 (Cacheable + Non-EWA) is forbidden by CHI-E Table A-2.
    val memAttrDevNonEwa = 2.U(4) // 4'b0010
    val memAttrDevEwa    = 3.U(4) // 4'b0011
    val memAttrNcNonEwa  = 0.U(4) // 4'b0000
    val memAttrNcEwa     = 1.U(4) // 4'b0001
    val memAttrWbNoAlloc = 5.U(4) // 4'b0101 (Cacheable=1, Device=0, EWA=1)

    def slotTxnId(s: Int)(using Block): Referable[UInt] =
      (parameter.baseTxnId + s).U(p.txnIdBits)

    def targetHnId(addr64: Referable[UInt])(using Block): Referable[UInt] =
      if parameter.homeNodeCount <= 1 then
        parameter.homeNodeId.U(p.nodeIdBits)
      else
        val idxBits = Integer.numberOfTrailingZeros(parameter.homeNodeCount)
        val idx = addr64.asBits.bits(parameter.homeNodeInterleaveBit + idxBits - 1, parameter.homeNodeInterleaveBit).asUInt
        val extIdx = if p.nodeIdBits > idxBits then (0.B(p.nodeIdBits - idxBits) ## idx.asBits).asUInt else idx
        addW(p.nodeIdBits, parameter.homeNodeId.U(p.nodeIdBits), extIdx)

    def regionHit(addr64: Referable[UInt], r: MemoryRegion)(using Block): Referable[Bool] =
      val isPow2 = (r.size > 0) && ((r.size & (r.size - 1)) == 0)
      val aligned = isPow2 && ((r.base & (r.size - 1)) == 0)
      if aligned then
        val lowBits = java.lang.Long.numberOfTrailingZeros(r.size.toLong)
        if lowBits >= 64 then true.B
        else addr64.asBits.bits(63, lowBits).asUInt === (r.base >> lowBits).U(64 - lowBits)
      else
        val minAddr = r.base.U(64)
        val maxAddr = (r.base + r.size - 1).U(64)
        (addr64 >= minAddr) & (addr64 <= maxAddr)

    def lineRegionHit(addr64: Referable[UInt], r: MemoryRegion)(using Block): Referable[Bool] =
      val isPow2 = (r.size >= 64) && ((r.size & (r.size - 1)) == 0)
      val aligned = isPow2 && ((r.base & (r.size - 1)) == 0)
      if aligned then
        val lowBits = java.lang.Long.numberOfTrailingZeros(r.size.toLong)
        if lowBits >= 64 then true.B
        else addr64.asBits.bits(63, lowBits).asUInt === (r.base >> lowBits).U(64 - lowBits)
      else
        val lineHi = addr64.asBits.bits(63, 6).asUInt
        val minLine = (r.base + 63) >> 6
        val maxLine = (r.base + r.size - 64) >> 6
        if minLine > maxLine then false.B
        else (lineHi >= minLine.U(58)) & (lineHi <= maxLine.U(58))

    def pmaMatch(addr64: Referable[UInt], pred: MemoryRegion => Boolean, fullLine: Boolean)(using Block): Referable[Bool] =
      val regions = parameter.memoryRegions.filter(pred)
      if regions.isEmpty then false.B
      else regions.map(r => if fullLine then lineRegionHit(addr64, r) else regionHit(addr64, r)).reduce(_ | _)

    def pmaAccessible(addr64: Referable[UInt], isWrite: Boolean)(using Block): Referable[Bool] =
      pmaMatch(addr64, r => if isWrite then r.writable else r.readable, fullLine = false)

    def pmaCacheable(addr64: Referable[UInt], isWrite: Boolean)(using Block): Referable[Bool] =
      pmaMatch(addr64, r => !r.device && r.dataCacheable && r.size >= 64 && (if isWrite then r.writable else r.readable), fullLine = true)

    def pmaDevice(addr64: Referable[UInt])(using Block): Referable[Bool] =
      pmaMatch(addr64, r => r.device, fullLine = false)

    def advanceBurst(
      addr: Referable[UInt],
      burst: Referable[UInt],
      step7: Referable[UInt],
      aMask6: Referable[UInt],
      wm10: Referable[UInt]
    )(using Block): (Referable[UInt], Referable[UInt], Referable[Bool]) =
      val offset = addr.asBits.bits(11, 0)
      val lo6 = offset.bits(5, 0) & aMask6.asBits
      val incrSum7 = ((0.B(1) ## lo6).asUInt + step7).asBits.bits(6, 0)
      val incrCarry = incrSum7.bit(6)
      val hi6 = offset.bits(11, 6)
      val nextHi6 = incrCarry.?((hi6.asUInt + 1.U(6)).asBits.bits(5, 0), hi6)
      val incremented = nextHi6 ## incrSum7.bits(5, 0)
      val wrapMask = 0.B(2) ## wm10.asBits
      val wrapped = (incremented & wrapMask) | (offset & ~wrapMask)
      val isFixed = burst === 0.U(2)
      val isWrap = burst === 2.U(2)
      val nextOffset = isFixed.?(offset, isWrap.?(wrapped, incremented))
      val nextAddr = (addr.asBits.bits(63, 12) ## nextOffset).asUInt
      val nextLine = (nextAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
      val crossedLine = isFixed.?(false.B, isWrap.?(wrapped.bits(9, 6) =/= offset.bits(9, 6), incrCarry))
      (nextAddr, nextLine, crossedLine)

    def isLegalBurst(addr: Referable[UInt], burst: Referable[UInt], sz: Referable[UInt], len: Referable[UInt])(using
      Block
    ): Referable[Bool] =
      val isFixed = burst === 0.U(2)
      val isIncr = burst === 1.U(2)
      val isWrap = burst === 2.U(2)
      val wrapLenOk = (len === 1.U(8)) | (len === 3.U(8)) | (len === 7.U(8)) | (len === 15.U(8))
      val addrAligned = (addr.asBits.bits(5, 0) & ~DitDahA1DmaCoherenceBridge.alignMask6(sz, axiSizeLog).asBits) === 0.B(6)
      val invOff12 = ~addr.asBits.bits(11, 0)
      val incrFits = (0 to axiSizeLog).map { s =>
        val limitW = 12 - s
        val fits =
          if limitW > 9 then
            (invOff12.bits(11, s + 8) =/= 0.B(limitW - 8)) | (len <= invOff12.bits(s + 7, s).asUInt)
          else if limitW == 9 then
            invOff12.bit(11) | (len <= invOff12.bits(10, s).asUInt)
          else if limitW == 8 then
            len <= invOff12.bits(11, s).asUInt
          else if limitW == 7 then
            !len.asBits.bit(7) & (len.asBits.bits(6, 0).asUInt <= invOff12.bits(11, s).asUInt)
          else
            (len.asBits.bits(7, limitW) === 0.B(8 - limitW)) &
              (len.asBits.bits(limitW - 1, 0).asUInt <= invOff12.bits(11, s).asUInt)
        (sz === s.U(3)) & fits
      }.reduce(_ | _)
      (sz <= axiSizeLog.U(3)) & ((isIncr & incrFits) | (isFixed & (len <= 15.U(8))) |
        (isWrap & wrapLenOk & addrAligned))

    def isMultiLineBurst(addr: Referable[UInt], burst: Referable[UInt], sz: Referable[UInt], len: Referable[UInt])(using
      Block
    ): Referable[Bool] =
      val wm10 = DitDahA1DmaCoherenceBridge.wrapMask10(sz, len, axiSizeLog)
      val invOff6 = ~addr.asBits.bits(5, 0)
      val incrMulti = (0 to axiSizeLog).map { s =>
        val limitW = 6 - s
        val multi =
          if limitW == 0 then
            len =/= 0.U(8)
          else if limitW == 1 then
            (len.asBits.bits(7, 1) =/= 0.B(7)) | (len.asBits.bit(0) & !invOff6.bit(5))
          else
            (len.asBits.bits(7, limitW) =/= 0.B(8 - limitW)) |
              (len.asBits.bits(limitW - 1, 0).asUInt > invOff6.bits(5, s).asUInt)
        (sz === s.U(3)) & multi
      }.reduce(_ | _)
      val wrapMulti = wm10.asBits.bits(9, 6) =/= 0.B(4)
      (burst === 0.U(2)).?(false.B, (burst === 2.U(2)).?(wrapMulti, incrMulti))

    // -------------------------------------------------------------------------
    // Per-Slot Transaction State (1..4 concurrent outstanding AXI4 slots)
    // -------------------------------------------------------------------------
    val sState       = Seq.fill(maxOut)(RegInit(stIdle))
    val sIsWr        = Seq.fill(maxOut)(RegInit(false.B))
    val sAddr        = Seq.fill(maxOut)(RegInit(0.U(64)))
    // Latched address of the beat/line currently being issued on CHI (immune to nextAddr advance)
    val sReqAddr     = Seq.fill(maxOut)(RegInit(0.U(64)))
    val sLineAddr    = Seq.fill(maxOut)(RegInit(0.U(64)))
    val sId          = Seq.fill(maxOut)(RegInit(0.U(parameter.axiIdBits)))
    val sLen         = Seq.fill(maxOut)(RegInit(0.U(8)))
    val sSize        = Seq.fill(maxOut)(RegInit(0.U(3)))
    val sBurst       = Seq.fill(maxOut)(RegInit(1.U(2)))
    val sCache       = Seq.fill(maxOut)(RegInit(0.U(4)))
    val sProt        = Seq.fill(maxOut)(RegInit(0.U(3)))
    val sQos         = Seq.fill(maxOut)(RegInit(0.U(4)))
    val sStep        = Seq.fill(maxOut)(RegInit(1.U(7)))
    val sAlignMask   = Seq.fill(maxOut)(RegInit(63.U(6)))
    val sWrapMask    = Seq.fill(maxOut)(RegInit(1.U(10)))
    val sMultiLine   = Seq.fill(maxOut)(RegInit(false.B))
    val sBeat        = Seq.fill(maxOut)(RegInit(0.U(8)))
    val sBurstOk     = Seq.fill(maxOut)(RegInit(true.B))
    val sFault       = Seq.fill(maxOut)(RegInit(false.B))
    val sWrDone      = Seq.fill(maxOut)(RegInit(false.B))
    val sLineBuf     = Seq.fill(maxOut)(Seq.fill(8)(RegInit(0.U(64))))
    val sMaskBuf     = Seq.fill(maxOut)(Seq.fill(8)(RegInit(0.U(8))))
    val sOlderAll    = Seq.fill(maxOut)(RegInit(0.B(maxOut)))
    val sOlderSameId = Seq.fill(maxOut)(RegInit(0.B(maxOut)))

    // Per-slot CHI-E transaction tracking
    val sChiSingleBeat   = Seq.fill(maxOut)(RegInit(false.B))
    val sRdBeatMask      = Seq.fill(maxOut)(RegInit(0.B(chiLineBeats)))
    val sRdGotResp       = Seq.fill(maxOut)(RegInit(false.B))
    val sNeedReadReceipt = Seq.fill(maxOut)(RegInit(false.B))
    val sGotDbid         = Seq.fill(maxOut)(RegInit(false.B))
    val sGotComp         = Seq.fill(maxOut)(RegInit(false.B))
    val sDatSent         = Seq.fill(maxOut)(RegInit(false.B))
    val sDatBeat         = Seq.fill(maxOut)(RegInit(0.U(chiBeatBits)))
    val sDbid            = Seq.fill(maxOut)(RegInit(0.U(p.txnIdBits)))
    val sDatTgt          = Seq.fill(maxOut)(RegInit(0.U(p.nodeIdBits)))
    val sAllowRetry      = Seq.fill(maxOut)(RegInit(true.B))
    val sPCrdType        = Seq.fill(maxOut)(RegInit(0.U(4)))
    val sRetryTgt        = Seq.fill(maxOut)(RegInit(0.U(p.nodeIdBits)))

    // Ordered request launch serialization (CHI-E Sec 4.10: no second Order!=0 REQ before ReadReceipt/DBIDResp)
    val orderedReqPending = RegInit(false.B)
    val orderedReqSlot    = RegInit(0.U(slotBits))

    // Pending PCrdGrant pool (depth = maxOut, handles PCrdGrant arriving before RetryAck)
    val pcrdPoolValid = Seq.fill(maxOut)(RegInit(false.B))
    val pcrdPoolType  = Seq.fill(maxOut)(RegInit(0.U(4)))
    val pcrdPoolSrc   = Seq.fill(maxOut)(RegInit(0.U(p.nodeIdBits)))

    // -------------------------------------------------------------------------
    // AMBA 5 CHI-E Link Layer FSM (Race-Free Coordinated TX/RX per CHI-E Sec 13.6.3)
    // -------------------------------------------------------------------------
    val txStateReg    = RegInit(sStop)
    val txReqActReg   = RegInit(false.B)
    val txSActReg     = RegInit(false.B)

    val txReqCredReg  = RegInit(0.U(5))
    val txRspCredReg  = RegInit(0.U(5))
    val txDatCredReg  = RegInit(0.U(5))

    val txReqFlitVReg = RegInit(false.B)
    val txReqFlitReg  = RegInit(0.U(p.reqFlitBits))
    val txRspFlitVReg = RegInit(false.B)
    val txRspFlitReg  = RegInit(0.U(p.rspFlitBits))
    val txDatFlitVReg = RegInit(false.B)
    val txDatFlitReg  = RegInit(0.U(p.datFlitBits))

    val rxStateReg      = RegInit(sStop)
    val rxAckReg        = RegInit(false.B)
    val rxRspCredOutReg = RegInit(0.U(5))
    val rxDatCredOutReg = RegInit(0.U(5))
    val rxRspLcrdvReg   = RegInit(false.B)
    val rxDatLcrdvReg   = RegInit(false.B)

    val anySlotActive = sState.map(_ =/= stIdle).reduce(_ | _)
    val allTxCredZero = (txReqCredReg === 0.U(5)) & (txRspCredReg === 0.U(5)) & (txDatCredReg === 0.U(5))
    val anyTxFlitV    = txReqFlitVReg | txRspFlitVReg | txDatFlitVReg
    io.idle := !anySlotActive & !anyTxFlitV

    val txReqIssueNormal = Wire(Bool())
    val txDatIssueNormal = Wire(Bool())
    val txReqIssueReturn = (txStateReg === sDeac) & io.chi.txLinkActiveAck & (txReqCredReg =/= 0.U(5))
    val txRspIssueReturn = (txStateReg === sDeac) & io.chi.txLinkActiveAck & (txRspCredReg =/= 0.U(5))
    val txDatIssueReturn = (txStateReg === sDeac) & io.chi.txLinkActiveAck & (txDatCredReg =/= 0.U(5))

    val anyTxIssue = txReqIssueNormal | txDatIssueNormal | txReqIssueReturn | txRspIssueReturn | txDatIssueReturn

    // Coordinate TX activation/deactivation with RX to prevent NO_RACE violations
    val rxInActOrRun = (rxStateReg === sAct) | (rxStateReg === sRun)
    val txWantUp     = io.txEnable | anySlotActive | io.chi.rxLinkActiveReq | rxInActOrRun

    when(txStateReg === sStop) {
      when(txWantUp & !io.chi.txLinkActiveAck & (rxStateReg =/= sDeac)) {
        txStateReg  := sAct
        txReqActReg := true.B
      }
    }.otherwise {
      when(txStateReg === sAct) {
        when(io.chi.txLinkActiveAck) {
          txStateReg := sRun
        }
      }.otherwise {
        when(txStateReg === sRun) {
          when(!txWantUp & !anyTxIssue & !anyTxFlitV) {
            txStateReg  := sDeac
            txReqActReg := false.B
          }
        }.otherwise {
          when(!io.chi.txLinkActiveAck & allTxCredZero & !anyTxFlitV) {
            txStateReg := sStop
          }
        }
      }
    }
    txSActReg := io.txEnable | anySlotActive | anyTxFlitV | (txStateReg =/= sStop) |
      io.chi.rxSActive | io.chi.rxRsp.flitPend | io.chi.rxDat.flitPend

    io.chi.txLinkActiveReq := txReqActReg
    io.chi.txSActive       := txSActReg

    // RX Link FSM + independent RX L-Credit tracking for rxRsp & rxDat (always-sink)
    val rxRspCanConsume = io.chi.rxRsp.flitV & (rxRspCredOutReg =/= 0.U(5))
    val rxDatCanConsume = io.chi.rxDat.flitV & (rxDatCredOutReg =/= 0.U(5))
    val rxRspCredAfter  = rxRspCanConsume.?(subW(5, rxRspCredOutReg, 1.U(5)), rxRspCredOutReg)
    val rxDatCredAfter  = rxDatCanConsume.?(subW(5, rxDatCredOutReg, 1.U(5)), rxDatCredOutReg)
    // Only grant RX L-Credits while both RX and TX are cleanly in RUN
    val rxGrantEnable   = (rxStateReg === sRun) & io.chi.rxLinkActiveReq & (txStateReg === sRun)
    val rxRspGrant      = rxGrantEnable & (rxRspCredAfter < maxRxCred)
    val rxDatGrant      = rxGrantEnable & (rxDatCredAfter < maxRxCred)
    val rxCanActivate   = io.chi.rxLinkActiveReq & (txStateReg =/= sDeac) & !((txStateReg === sStop) & io.chi.txLinkActiveAck)
    val rxCanStop       = (rxRspCredAfter === 0.U(5)) & (rxDatCredAfter === 0.U(5)) &
      !rxRspLcrdvReg & !rxDatLcrdvReg & ((txStateReg === sDeac) | (txStateReg === sStop)) & !io.chi.rxLinkActiveReq

    when(rxStateReg === sStop) {
      rxRspLcrdvReg := false.B
      rxDatLcrdvReg := false.B
      when(rxCanActivate) {
        rxStateReg := sAct
        rxAckReg   := true.B
      }
    }.otherwise {
      when(rxStateReg === sAct) {
        rxRspLcrdvReg := false.B
        rxDatLcrdvReg := false.B
        rxStateReg    := io.chi.rxLinkActiveReq.?(sRun, sDeac)
      }.otherwise {
        when(rxStateReg === sRun) {
          rxRspLcrdvReg   := rxRspGrant
          rxDatLcrdvReg   := rxDatGrant
          rxRspCredOutReg := rxRspGrant.?(addW(5, rxRspCredAfter, 1.U(5)), rxRspCredAfter)
          rxDatCredOutReg := rxDatGrant.?(addW(5, rxDatCredAfter, 1.U(5)), rxDatCredAfter)
          when(!io.chi.rxLinkActiveReq) {
            rxStateReg := sDeac
          }
        }.otherwise {
          rxRspLcrdvReg   := false.B
          rxDatLcrdvReg   := false.B
          rxRspCredOutReg := rxRspCredAfter
          rxDatCredOutReg := rxDatCredAfter
          when(rxCanStop) {
            rxStateReg := sStop
            rxAckReg   := false.B
          }
        }
      }
    }

    io.chi.rxLinkActiveAck := rxAckReg
    io.chi.rxRsp.lcrdv     := rxRspLcrdvReg
    io.chi.rxDat.lcrdv     := rxDatLcrdvReg

    // -------------------------------------------------------------------------
    // AXI4 AR / AW Slot Allocation (strict AW->W FIFO, round-robin AR/AW)
    // -------------------------------------------------------------------------
    val wFifo = Seq.fill(maxOut)(RegInit(0.U(slotBits)))
    val wHead = RegInit(0.U(slotBits))
    val wTail = RegInit(0.U(slotBits))
    val wCnt  = RegInit(0.U(slotBits + 1))

    val padBits  = 64 - parameter.axiAddressBits
    val arAddr64 = if padBits > 0 then (0.B(padBits) ## axi.ar.bits.addr.asBits).asUInt else axi.ar.bits.addr
    val awAddr64 = if padBits > 0 then (0.B(padBits) ## axi.aw.bits.addr.asBits).asUInt else axi.aw.bits.addr

    val linkAccept = (txStateReg === sRun) & io.chi.txLinkActiveAck & io.txEnable
    val slotFree   = sState.map(_ === stIdle)
    val anyFree    = slotFree.reduce(_ | _)
    val freeSlot   = if maxOut == 1 then 0.U(1) else
      slotFree.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(slotBits)) {
        case (pSlot, (f, idx)) => f.?(idx.U(slotBits), pSlot)
      }
    val prefWr   = RegInit(false.B)
    val wCanPush = if maxOut == 1 then true.B else wCnt < maxOut.U(slotBits + 1)
    val arReady  = linkAccept & anyFree & (!axi.aw.valid | !wCanPush | !prefWr)
    val awReady  = linkAccept & anyFree & wCanPush & (!axi.ar.valid | prefWr)
    val acceptAr = arReady & axi.ar.valid
    val acceptAw = awReady & axi.aw.valid
    axi.ar.ready := arReady
    axi.aw.ready := awReady

    val rRetire = Seq.fill(maxOut)(Wire(Bool()))
    val bRetire = Seq.fill(maxOut)(Wire(Bool()))
    for s <- 0 until maxOut do { rRetire(s) := false.B; bRetire(s) := false.B }

    val activeMask = (0 until maxOut).reverse.map(s => (sState(s) =/= stIdle).asBits).reduce(_ ## _)
    val retireMask = (0 until maxOut).reverse.map(s => (rRetire(s) | bRetire(s)).asBits).reduce(_ ## _)
    val arSameIdMask = (0 until maxOut).reverse.map(s =>
      ((sState(s) =/= stIdle) & !sIsWr(s) & (sId(s) === axi.ar.bits.id)).asBits).reduce(_ ## _)
    val awSameIdMask = (0 until maxOut).reverse.map(s =>
      ((sState(s) =/= stIdle) & sIsWr(s) & (sId(s) === axi.aw.bits.id)).asBits).reduce(_ ## _)

    for s <- 0 until maxOut do
      sOlderAll(s)    := sOlderAll(s) & ~retireMask
      sOlderSameId(s) := sOlderSameId(s) & ~retireMask

    when(acceptAr) {
      prefWr := true.B
      val bOk = isLegalBurst(arAddr64, axi.ar.bits.burst, axi.ar.bits.size, axi.ar.bits.len)
      val ok  = bOk & pmaAccessible(arAddr64, isWrite = false)
      for s <- 0 until maxOut do
        when(freeSlot === s.U(slotBits)) {
          sIsWr(s)            := false.B
          sAddr(s)            := arAddr64
          sReqAddr(s)         := arAddr64
          sLineAddr(s)        := (arAddr64.asBits.bits(63, 6) ## 0.B(6)).asUInt
          sId(s)              := axi.ar.bits.id
          sLen(s)             := axi.ar.bits.len
          sSize(s)            := axi.ar.bits.size
          sBurst(s)           := axi.ar.bits.burst
          sCache(s)           := axi.ar.bits.cache
          sProt(s)            := axi.ar.bits.prot
          sQos(s)             := axi.ar.bits.qos
          sStep(s)            := DitDahA1DmaCoherenceBridge.beatStep7(axi.ar.bits.size, axiSizeLog)
          sAlignMask(s)       := DitDahA1DmaCoherenceBridge.alignMask6(axi.ar.bits.size, axiSizeLog)
          sWrapMask(s)        := DitDahA1DmaCoherenceBridge.wrapMask10(axi.ar.bits.size, axi.ar.bits.len, axiSizeLog)
          sMultiLine(s)       := isMultiLineBurst(arAddr64, axi.ar.bits.burst, axi.ar.bits.size, axi.ar.bits.len)
          sBeat(s)            := 0.U(8)
          sBurstOk(s)         := bOk
          sFault(s)           := !ok
          sWrDone(s)          := false.B
          sChiSingleBeat(s)   := false.B
          sRdBeatMask(s)      := 0.B(chiLineBeats)
          sRdGotResp(s)       := false.B
          sNeedReadReceipt(s) := false.B
          sGotDbid(s)         := false.B
          sGotComp(s)         := false.B
          sDatSent(s)         := false.B
          sDatBeat(s)         := 0.U(chiBeatBits)
          sAllowRetry(s)      := true.B
          sPCrdType(s)        := 0.U(4)
          sRetryTgt(s)        := targetHnId(arAddr64)
          sOlderAll(s)        := activeMask & ~retireMask
          sOlderSameId(s)     := arSameIdMask & ~retireMask
          for k <- 0 until 8 do sLineBuf(s)(k) := 0.U(64)
          sState(s) := ok.?(stRdSendReq, stRdSendR)
        }
    }

    when(acceptAw) {
      prefWr := false.B
      val bOk = isLegalBurst(awAddr64, axi.aw.bits.burst, axi.aw.bits.size, axi.aw.bits.len)
      for s <- 0 until maxOut do
        when(freeSlot === s.U(slotBits)) {
          sIsWr(s)            := true.B
          sAddr(s)            := awAddr64
          sReqAddr(s)         := awAddr64
          sLineAddr(s)        := (awAddr64.asBits.bits(63, 6) ## 0.B(6)).asUInt
          sId(s)              := axi.aw.bits.id
          sLen(s)             := axi.aw.bits.len
          sSize(s)            := axi.aw.bits.size
          sBurst(s)           := axi.aw.bits.burst
          sCache(s)           := axi.aw.bits.cache
          sProt(s)            := axi.aw.bits.prot
          sQos(s)             := axi.aw.bits.qos
          sStep(s)            := DitDahA1DmaCoherenceBridge.beatStep7(axi.aw.bits.size, axiSizeLog)
          sAlignMask(s)       := DitDahA1DmaCoherenceBridge.alignMask6(axi.aw.bits.size, axiSizeLog)
          sWrapMask(s)        := DitDahA1DmaCoherenceBridge.wrapMask10(axi.aw.bits.size, axi.aw.bits.len, axiSizeLog)
          sMultiLine(s)       := isMultiLineBurst(awAddr64, axi.aw.bits.burst, axi.aw.bits.size, axi.aw.bits.len)
          sBeat(s)            := 0.U(8)
          sBurstOk(s)         := bOk
          sFault(s)           := !bOk
          sWrDone(s)          := false.B
          sChiSingleBeat(s)   := false.B
          sRdBeatMask(s)      := 0.B(chiLineBeats)
          sRdGotResp(s)       := false.B
          sNeedReadReceipt(s) := false.B
          sGotDbid(s)         := false.B
          sGotComp(s)         := false.B
          sDatSent(s)         := false.B
          sDatBeat(s)         := 0.U(chiBeatBits)
          sAllowRetry(s)      := true.B
          sPCrdType(s)        := 0.U(4)
          sRetryTgt(s)        := targetHnId(awAddr64)
          sOlderAll(s)        := activeMask & ~retireMask
          sOlderSameId(s)     := awSameIdMask & ~retireMask
          for k <- 0 until 8 do { sLineBuf(s)(k) := 0.U(64); sMaskBuf(s)(k) := 0.U(8) }
          sState(s) := stWrCollect
        }
    }

    // -------------------------------------------------------------------------
    // CHI-E TX REQ Arbitration & Flit Packing (same-line, ordered, and retry serialization)
    // -------------------------------------------------------------------------
    val reqRr = RegInit(0.U(slotBits))
    val rdLinePmaOk = (0 until maxOut).map(s => pmaAccessible(sReqAddr(s), isWrite = false))
    val slotIsDev = (0 until maxOut).map(s => pmaDevice(sReqAddr(s)) | !sCache(s).asBits.bit(1))
    val slotIsDevCurAddr = (0 until maxOut).map(s => pmaDevice(sAddr(s)) | !sCache(s).asBits.bit(1))
    val slotIsCacheable = (0 until maxOut).map { s =>
      val axiCacheable = sCache(s).asBits.bit(1) & (sCache(s).asBits.bit(2) | sCache(s).asBits.bit(3))
      val pmaC = sIsWr(s).?(pmaCacheable(sLineAddr(s), isWrite = true), pmaCacheable(sLineAddr(s), isWrite = false))
      !slotIsDev(s) & pmaC & axiCacheable
    }
    val slotWrFullMask = (0 until maxOut).map(s =>
      (0 until 8).map(k => sMaskBuf(s)(k) === 255.U(8)).reduce(_ & _))

    // Serialize new AllowRetry=1 requests while any slot is retried / waiting to re-issue with AllowRetry=0
    val anyRetryPending = (0 until maxOut).map { k =>
      (sState(k) === stWaitPCrd) |
        (((sState(k) === stRdSendReq) | (sState(k) === stWrSendReq)) & !sAllowRetry(k))
    }.reduce(_ | _)

    val rawReqCands = (0 until maxOut).map { s =>
      val wantReq = ((sState(s) === stRdSendReq) & rdLinePmaOk(s)) | (sState(s) === stWrSendReq)
      val ordBlocked   = orderedReqPending & slotIsDev(s)
      val retryBlocked = anyRetryPending & sAllowRetry(s)
      val lineBlocked = if maxOut == 1 then false.B else
        (0 until maxOut).filter(_ != s).map { k =>
          val samePage = sLineAddr(k).asBits.bits(paHi, 12) === sLineAddr(s).asBits.bits(paHi, 12)
          val sameLine = samePage & (sLineAddr(k).asBits.bits(11, 6) === sLineAddr(s).asBits.bits(11, 6))
          val kInFlight = (sState(k) === stRdWaitDat) | (sState(k) === stWrInflight) | (sState(k) === stWaitPCrd)
          val pendingFixed = (sState(k) === stRdSendR) & slotIsDevCurAddr(k) & (sBurst(k) === 0.U(2)) & (sBeat(k) =/= sLen(k))
          val kOlderActive = sOlderAll(s).bit(k) &
            ((sState(k) === stRdSendReq) | kInFlight | pendingFixed | (sState(k) === stWrCollect) | (sState(k) === stWrSendReq))
          val kOlderMulti = sOlderAll(s).bit(k) & sMultiLine(k) &
            (sState(k) =/= stIdle) & (sState(k) =/= stWrSendB) &
            !((sState(k) === stRdSendR) & (sBeat(k) === sLen(k)))
          (sameLine & (kInFlight | kOlderActive)) | (samePage & kOlderMulti)
        }.reduce(_ | _)
      wantReq & !ordBlocked & !retryBlocked & !lineBlocked
    }

    // Crossed-line PMA fault detected on registered sReqAddr (initial launch only; retried REQs already passed PMA)
    for s <- 0 until maxOut do
      when((sState(s) === stRdSendReq) & !rdLinePmaOk(s) & sAllowRetry(s)) {
        sFault(s) := true.B
        sState(s) := stRdSendR
      }

    val reqAny  = rawReqCands.reduce(_ | _)
    val reqSlot = if maxOut == 1 then 0.U(1) else DitDahA1MemoryArbiter.select(rawReqCands, reqRr)
    txReqIssueNormal := (txStateReg === sRun) & io.chi.txLinkActiveAck & reqAny & (txReqCredReg =/= 0.U(5))

    val reqIsWr        = Wire(Bool()); reqIsWr := sIsWr(0)
    val reqIsDev       = Wire(Bool()); reqIsDev := slotIsDev(0)
    val reqIsCacheable = Wire(Bool()); reqIsCacheable := slotIsCacheable(0)
    val reqWrFull      = Wire(Bool()); reqWrFull := slotWrFullMask(0)
    val reqAddr        = Wire(UInt(64)); reqAddr := sReqAddr(0)
    val reqLineAddr    = Wire(UInt(64)); reqLineAddr := sLineAddr(0)
    val reqSize        = Wire(UInt(3)); reqSize := sSize(0)
    val reqCache       = Wire(UInt(4)); reqCache := sCache(0)
    val reqProt        = Wire(UInt(3)); reqProt := sProt(0)
    val reqQos         = Wire(UInt(4)); reqQos := sQos(0)
    val reqAllowRetry  = Wire(Bool()); reqAllowRetry := sAllowRetry(0)
    val reqPCrdType    = Wire(UInt(4)); reqPCrdType := sPCrdType(0)
    val reqRetryTgt    = Wire(UInt(p.nodeIdBits)); reqRetryTgt := sRetryTgt(0)
    val reqTxn         = Wire(UInt(p.txnIdBits)); reqTxn := slotTxnId(0)
    for s <- 1 until maxOut do
      when(reqSlot === s.U(slotBits)) {
        reqIsWr        := sIsWr(s)
        reqIsDev       := slotIsDev(s)
        reqIsCacheable := slotIsCacheable(s)
        reqWrFull      := slotWrFullMask(s)
        reqAddr        := sReqAddr(s)
        reqLineAddr    := sLineAddr(s)
        reqSize        := sSize(s)
        reqCache       := sCache(s)
        reqProt        := sProt(s)
        reqQos         := sQos(s)
        reqAllowRetry  := sAllowRetry(s)
        reqPCrdType    := sPCrdType(s)
        reqRetryTgt    := sRetryTgt(s)
        reqTxn         := slotTxnId(s)
      }

    val reqSingleBeat = reqIsDev & (reqSize <= chiSizeLog.U(3))
    val reqEwa        = reqCache.asBits.bit(0)
    // CHI-E legal MemAttr: Device -> 0010/0011, Cacheable -> 0101 (never 0100!), NC -> 0000/0001
    val reqMemAttr = reqIsDev.?(
      reqEwa.?(memAttrDevEwa, memAttrDevNonEwa),
      reqIsCacheable.?(memAttrWbNoAlloc, reqEwa.?(memAttrNcEwa, memAttrNcNonEwa))
    )
    // CHI-E requires EndpointOrder (2'b11) for Device-nRnE (0010); legal for all Device accesses
    val reqOrder = reqIsDev.?(ChiEOrder.EndpointOrder.U(2), ChiEOrder.NoOrder.U(2))
    val reqOpcode = reqIsWr.?(
      reqIsCacheable.?(
        reqWrFull.?(ChiEReqOp.WriteUniqueFull.U(7), ChiEReqOp.WriteUniquePtl.U(7)),
        (reqWrFull & !reqSingleBeat).?(ChiEReqOp.WriteNoSnpFull.U(7), ChiEReqOp.WriteNoSnpPtl.U(7))
      ),
      reqIsCacheable.?(ChiEReqOp.ReadOnce.U(7), ChiEReqOp.ReadNoSnp.U(7))
    )

    val reqFlit = Wire(new ChiEReqFlit(p))
    reqFlit.qos           := reqQos
    reqFlit.tgtId         := reqAllowRetry.?(targetHnId(reqLineAddr), reqRetryTgt)
    reqFlit.srcId         := parameter.srcNodeId.U(p.nodeIdBits)
    reqFlit.txnId         := reqTxn
    reqFlit.returnNid     := 0.U(p.nodeIdBits)
    reqFlit.stashNidValid := false.B
    reqFlit.returnTxnId   := 0.U(p.txnIdBits)
    reqFlit.opcode        := reqOpcode
    reqFlit.size          := reqSingleBeat.?(reqSize, 6.U(3))
    reqFlit.addr          := reqSingleBeat.?(reqAddr.asBits.bits(p.addrBits - 1, 0).asUInt, reqLineAddr.asBits.bits(p.addrBits - 1, 0).asUInt)
    reqFlit.ns            := reqProt.asBits.bit(1)
    reqFlit.likelyShared  := false.B
    reqFlit.allowRetry    := reqAllowRetry
    reqFlit.order         := reqOrder
    reqFlit.pCrdType      := reqAllowRetry.?(0.U(4), reqPCrdType)
    reqFlit.memAttr       := reqMemAttr
    reqFlit.snpAttr       := reqIsCacheable
    reqFlit.lpid          := 0.U(5)
    reqFlit.groupIdExt    := 0.U(3)
    reqFlit.excl          := false.B
    reqFlit.expCompAck    := false.B
    reqFlit.tagOp         := 0.U(2)
    reqFlit.traceTag      := false.B
    reqFlit.rsvdc.foreach { r =>
      val instrBit = (!reqIsWr) & reqProt.asBits.bit(2)
      val privBit  = reqProt.asBits.bit(0)
      r := (0.B(p.reqRsvdcBits - 2) ## instrBit.asBits ## privBit.asBits).asUInt
    }
    val packedReqFlit = ChiEFlitCodec.packReq(p, reqFlit)

    // Registered TX REQ output stage (FLITPEND asserted on cycle T -> FLITV on cycle T+1)
    val txReqTake  = txReqIssueNormal | txReqIssueReturn
    val txReqLcrdv = io.chi.txReq.lcrdv
    txReqFlitVReg := txReqTake
    when(txReqIssueNormal) {
      txReqFlitReg := packedReqFlit
    }.otherwise {
      when(txReqIssueReturn) { txReqFlitReg := 0.U(p.reqFlitBits) }
    }
    txReqCredReg := subW(5, addW(5, txReqCredReg, txReqLcrdv.?(1.U(5), 0.U(5))), txReqTake.?(1.U(5), 0.U(5)))

    io.chi.txReq.flitPend := txReqTake
    io.chi.txReq.flitV    := txReqFlitVReg
    io.chi.txReq.flit     := txReqFlitReg

    // Registered TX RSP output stage (RN-I only returns unused L-Credits on DEACTIVATE)
    val txRspTake  = txRspIssueReturn
    val txRspLcrdv = io.chi.txRsp.lcrdv
    txRspFlitVReg := txRspTake
    when(txRspTake) { txRspFlitReg := 0.U(p.rspFlitBits) }
    txRspCredReg := subW(5, addW(5, txRspCredReg, txRspLcrdv.?(1.U(5), 0.U(5))), txRspTake.?(1.U(5), 0.U(5)))

    io.chi.txRsp.flitPend := txRspTake
    io.chi.txRsp.flitV    := txRspFlitVReg
    io.chi.txRsp.flit     := txRspFlitReg

    // -------------------------------------------------------------------------
    // CHI-E TX DAT (NonCopyBackWrData 0x03, exact DBID, BE, and CCID == REQ.Addr[5:4])
    // -------------------------------------------------------------------------
    val datLock      = RegInit(false.B)
    val datLockSlot  = RegInit(0.U(slotBits))
    val datRr        = RegInit(0.U(slotBits))
    val datCands     = (0 until maxOut).map(s => (sState(s) === stWrInflight) & sGotDbid(s) & !sDatSent(s))
    val datLockValid = if maxOut == 1 then datCands.head else
      (0 until maxOut).map(s => (datLockSlot === s.U(slotBits)) & datCands(s)).reduce(_ | _)
    val datAny  = datLock.?(datLockValid, datCands.reduce(_ | _))
    val datSlot = if maxOut == 1 then 0.U(1) else
      datLock.?(datLockSlot, DitDahA1MemoryArbiter.select(datCands, datRr))
    txDatIssueNormal := (txStateReg === sRun) & io.chi.txLinkActiveAck & datAny & (txDatCredReg =/= 0.U(5))

    val dCurBeat       = Wire(UInt(chiBeatBits)); dCurBeat := sDatBeat(0)
    val dCurSingleBeat = Wire(Bool()); dCurSingleBeat := sChiSingleBeat(0)
    val dCurReqAddr    = Wire(UInt(64)); dCurReqAddr := sReqAddr(0)
    val dCurSize       = Wire(UInt(3)); dCurSize := sSize(0)
    val dCurDbid       = Wire(UInt(p.txnIdBits)); dCurDbid := sDbid(0)
    val dCurTgt        = Wire(UInt(p.nodeIdBits)); dCurTgt := sDatTgt(0)
    val dCurQos        = Wire(UInt(4)); dCurQos := sQos(0)
    val dCurLine = Seq.tabulate(8) { k =>
      val w = Wire(UInt(64)); w := sLineBuf(0)(k)
      for s <- 1 until maxOut do when(datSlot === s.U(slotBits)) { w := sLineBuf(s)(k) }
      w
    }
    val dCurMask = Seq.tabulate(8) { k =>
      val w = Wire(UInt(8)); w := sMaskBuf(0)(k)
      for s <- 1 until maxOut do when(datSlot === s.U(slotBits)) { w := sMaskBuf(s)(k) }
      w
    }
    for s <- 1 until maxOut do
      when(datSlot === s.U(slotBits)) {
        dCurBeat       := sDatBeat(s)
        dCurSingleBeat := sChiSingleBeat(s)
        dCurReqAddr    := sReqAddr(s)
        dCurSize       := sSize(s)
        dCurDbid       := sDbid(s)
        dCurTgt        := sDatTgt(s)
        dCurQos        := sQos(s)
      }

    val dEffBeat    = dCurSingleBeat.?(beatIndexFromAddr(dCurReqAddr, chiDataBits, chiBeatBits), dCurBeat)
    val dIsLastBeat = dCurSingleBeat | (dCurBeat === (chiLineBeats - 1).U(chiBeatBits))
    val dCcid       = dCurSingleBeat.?(dCurReqAddr.asBits.bits(5, 4).asUInt, 0.U(2))
    val dDataId     = Wire(UInt(2))
    dDataId := dataIdForBeat(0, chiDataBits).U(2)
    val dPayload = Wire(UInt(chiDataBits))
    val dRawBe   = Wire(UInt(chiDataBytes))
    dPayload := (0 until chiWordsPerBeat).reverse.map(w => dCurLine(w).asBits).reduce(_ ## _).asUInt
    dRawBe   := (0 until chiWordsPerBeat).reverse.map(w => dCurMask(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until chiLineBeats do
      when(dEffBeat === b.U(chiBeatBits)) {
        dDataId  := dataIdForBeat(b, chiDataBits).U(2)
        dPayload := (0 until chiWordsPerBeat).reverse.map(w => dCurLine(b * chiWordsPerBeat + w).asBits).reduce(_ ## _).asUInt
        dRawBe   := (0 until chiWordsPerBeat).reverse.map(w => dCurMask(b * chiWordsPerBeat + w).asBits).reduce(_ ## _).asUInt
      }
    // Enforce WDAT.BE strictly inside [REQ.Addr, align(REQ.Addr) + 2^Size) on single-beat writes
    val dAddrOff = dCurReqAddr.asBits.bits(chiSizeLog - 1, 0).asUInt
    val dWinMask = (0 until chiDataBytes).reverse.map { byteIdx =>
      val geAddr = byteIdx.U(chiSizeLog) >= dAddrOff
      val sameContainer = (0 to chiSizeLog).map { sz =>
        val ok =
          if sz >= chiSizeLog then true.B
          else (byteIdx >> sz).U(chiSizeLog - sz) === dAddrOff.asBits.bits(chiSizeLog - 1, sz).asUInt
        (dCurSize === sz.U(3)) & ok
      }.reduce(_ | _)
      (geAddr & sameContainer).asBits
    }.reduce(_ ## _).asUInt
    val dBe = dCurSingleBeat.?((dRawBe.asBits & dWinMask.asBits).asUInt, dRawBe)

    val datFlit = Wire(new ChiEDatFlit(p))
    datFlit.qos        := dCurQos
    datFlit.tgtId      := dCurTgt
    datFlit.srcId      := parameter.srcNodeId.U(p.nodeIdBits)
    datFlit.txnId      := dCurDbid
    datFlit.homeNid    := 0.U(p.nodeIdBits)
    datFlit.opcode     := ChiEDatOp.NonCopyBackWrData.U(4)
    datFlit.respErr    := ChiEResp.ErrOK.U(2)
    datFlit.resp       := ChiEResp.CompI.U(3)
    datFlit.dataSource := 0.U(4)
    datFlit.cBusy      := 0.U(3)
    datFlit.dbid       := 0.U(p.txnIdBits)
    datFlit.ccid       := dCcid
    datFlit.dataId     := dDataId
    datFlit.tagOp      := 0.U(2)
    datFlit.tag        := 0.U(p.tagBits)
    datFlit.tu         := 0.U(p.tuBits)
    datFlit.traceTag   := false.B
    datFlit.be         := dBe
    datFlit.data       := dPayload
    val packedDatFlit = ChiEFlitCodec.packDat(p, datFlit)

    val txDatTake  = txDatIssueNormal | txDatIssueReturn
    val txDatLcrdv = io.chi.txDat.lcrdv
    txDatFlitVReg := txDatTake
    when(txDatIssueNormal) {
      txDatFlitReg := packedDatFlit
    }.otherwise {
      when(txDatIssueReturn) { txDatFlitReg := 0.U(p.datFlitBits) }
    }
    txDatCredReg := subW(5, addW(5, txDatCredReg, txDatLcrdv.?(1.U(5), 0.U(5))), txDatTake.?(1.U(5), 0.U(5)))

    io.chi.txDat.flitPend := txDatTake
    io.chi.txDat.flitV    := txDatFlitVReg
    io.chi.txDat.flit     := txDatFlitReg

    when(txDatIssueNormal) {
      when(dIsLastBeat) {
        datLock := false.B
        if maxOut > 1 then datRr := incMod(slotBits, datSlot, maxOut)
      }.otherwise {
        datLock     := true.B
        datLockSlot := datSlot
      }
    }

    // -------------------------------------------------------------------------
    // CHI-E RX RSP & RX DAT Unpack and Demux
    // -------------------------------------------------------------------------
    val rxRsp = ChiEFlitCodec.unpackRsp(p, io.chi.rxRsp.flit)
    val rxDat = ChiEFlitCodec.unpackDat(p, io.chi.rxDat.flit)

    val rxRspValid       = rxRspCanConsume & (rxRsp.opcode =/= ChiERspOp.RespLCrdReturn.U(5))
    val rxRspIsComp      = rxRspValid & (rxRsp.opcode === ChiERspOp.Comp.U(5))
    val rxRspIsDbid      = rxRspValid & ((rxRsp.opcode === ChiERspOp.DBIDResp.U(5)) | (rxRsp.opcode === ChiERspOp.DBIDRespOrd.U(5)))
    val rxRspIsCompDbid  = rxRspValid & (rxRsp.opcode === ChiERspOp.CompDBIDResp.U(5))
    val rxRspIsSepResp   = rxRspValid & (rxRsp.opcode === ChiERspOp.RespSepData.U(5))
    val rxRspIsReadRcpt  = rxRspValid & (rxRsp.opcode === ChiERspOp.ReadReceipt.U(5))
    val rxRspIsRetry     = rxRspValid & (rxRsp.opcode === ChiERspOp.RetryAck.U(5))
    val rxRspIsPCrd      = rxRspValid & (rxRsp.opcode === ChiERspOp.PCrdGrant.U(5))
    val rxRspErr         = rxRsp.respErr =/= ChiEResp.ErrOK.U(2)

    val rxDatValid     = rxDatCanConsume & ((rxDat.opcode === ChiEDatOp.CompData.U(4)) | (rxDat.opcode === ChiEDatOp.DataSepResp.U(4)))
    val rxDatIsCompDat = rxDatValid & (rxDat.opcode === ChiEDatOp.CompData.U(4))
    val rxDatErr       = rxDat.respErr =/= ChiEResp.ErrOK.U(2)

    // Protocol retry PCrdGrant pool management (exact (srcId, pCrdType) matching)
    val pcrdWaitMatchIn = (0 until maxOut).map(s =>
      (sState(s) === stWaitPCrd) & rxRspIsPCrd & (sPCrdType(s) === rxRsp.pCrdType) & (sRetryTgt(s) === rxRsp.srcId))
    val pcrdConsumedIn = pcrdWaitMatchIn.reduce(_ | _)
    val pcrdWakeInSlot = if maxOut == 1 then 0.U(1) else DitDahA1MemoryArbiter.select(pcrdWaitMatchIn, 0.U(slotBits))

    // Match waiting slots against stored PCrdGrant pool entries (when not woken directly by incoming)
    val poolMatchSlot = (0 until maxOut).map { s =>
      (0 until maxOut).map(e =>
        (sState(s) === stWaitPCrd) & pcrdPoolValid(e) & (sPCrdType(s) === pcrdPoolType(e)) & (sRetryTgt(s) === pcrdPoolSrc(e))
      ).reduce(_ | _)
    }
    val pcrdConsumedPool = !pcrdConsumedIn & poolMatchSlot.reduce(_ | _)
    val pcrdWakePoolSlot = if maxOut == 1 then 0.U(1) else DitDahA1MemoryArbiter.select(poolMatchSlot, 0.U(slotBits))
    val wakePoolEntryMask = (0 until maxOut).map { e =>
      pcrdPoolValid(e) & (0 until maxOut).map(s =>
        (pcrdWakePoolSlot === s.U(slotBits)) & (sPCrdType(s) === pcrdPoolType(e)) & (sRetryTgt(s) === pcrdPoolSrc(e))
      ).reduce(_ | _)
    }
    val wakePoolIdx = if maxOut == 1 then 0.U(1) else DitDahA1MemoryArbiter.select(wakePoolEntryMask, 0.U(slotBits))

    val poolFreeMask = pcrdPoolValid.map(v => !v)
    val poolHasFree  = poolFreeMask.reduce(_ | _)
    val poolFreeIdx  = if maxOut == 1 then 0.U(1) else DitDahA1MemoryArbiter.select(poolFreeMask, 0.U(slotBits))

    when(pcrdConsumedPool) {
      for e <- 0 until maxOut do
        when(wakePoolIdx === e.U(slotBits)) { pcrdPoolValid(e) := false.B }
    }
    when(rxRspIsPCrd & !pcrdConsumedIn & poolHasFree) {
      for e <- 0 until maxOut do
        when(poolFreeIdx === e.U(slotBits)) {
          pcrdPoolValid(e) := true.B
          pcrdPoolType(e)  := rxRsp.pCrdType
          pcrdPoolSrc(e)   := rxRsp.srcId
        }
    }

    for s <- 0 until maxOut do
      val wakeIn   = pcrdConsumedIn & (pcrdWakeInSlot === s.U(slotBits))
      val wakePool = pcrdConsumedPool & (pcrdWakePoolSlot === s.U(slotBits))
      when(wakeIn | wakePool) {
        sAllowRetry(s) := false.B
        sState(s)      := sIsWr(s).?(stWrSendReq, stRdSendReq)
      }

    // Clear orderedReqPending when the pending ordered slot receives ReadReceipt, DBIDResp, CompDBIDResp, or RetryAck
    val orderedSlotClear = orderedReqPending & rxRspValid & (0 until maxOut).map { s =>
      val isOrdSlot = orderedReqSlot === s.U(slotBits)
      val txnHit    = rxRsp.txnId === slotTxnId(s)
      val rdClear   = (sState(s) === stRdWaitDat) & sNeedReadReceipt(s) & (rxRspIsReadRcpt | rxRspIsRetry)
      val wrClear   = (sState(s) === stWrInflight) & !sGotDbid(s) & (rxRspIsDbid | rxRspIsCompDbid | rxRspIsRetry)
      isOrdSlot & txnHit & (rdClear | wrClear)
    }.reduce(_ | _)
    when(orderedSlotClear) {
      orderedReqPending := false.B
    }

    // Per-slot RX DAT (CompData / DataSepResp) & RX RSP (ReadReceipt / RespSepData / RetryAck) for Reads
    for s <- 0 until maxOut do
      val txnDatHit = rxDatValid & (rxDat.txnId === slotTxnId(s))
      val txnRspHit = rxRspValid & (rxRsp.txnId === slotTxnId(s))
      when(sState(s) === stRdWaitDat) {
        val singleBeatBit = (0 until chiLineBeats).reverse.map(b =>
          (dataIdForAddr(sReqAddr(s), chiDataBits) === dataIdForBeat(b, chiDataBits).U(2)).asBits).reduce(_ ## _)
        val expectedMask = sChiSingleBeat(s).?(singleBeatBit, ((1 << chiLineBeats) - 1).B(chiLineBeats))
        val incomingBeatMask = (0 until chiLineBeats).reverse.map(b =>
          (txnDatHit & (rxDat.dataId === dataIdForBeat(b, chiDataBits).U(2))).asBits).reduce(_ ## _)
        val nextBeatMask = sRdBeatMask(s) | incomingBeatMask
        val nextGotResp  = sRdGotResp(s) | (txnDatHit & rxDatIsCompDat) | (txnRspHit & rxRspIsSepResp)
        val nextNeedRr   = sNeedReadReceipt(s) & !(txnRspHit & rxRspIsReadRcpt)

        when(txnDatHit) {
          for b <- 0 until chiLineBeats do
            when(rxDat.dataId === dataIdForBeat(b, chiDataBits).U(2)) {
              for w <- 0 until chiWordsPerBeat do
                sLineBuf(s)(b * chiWordsPerBeat + w) := rxDat.data.asBits.bits(w * 64 + 63, w * 64).asUInt
            }
          sFault(s) := sFault(s) | rxDatErr
        }
        when(txnRspHit & rxRspIsSepResp) {
          sFault(s) := sFault(s) | rxRspErr
        }
        sRdBeatMask(s)      := nextBeatMask
        sRdGotResp(s)       := nextGotResp
        sNeedReadReceipt(s) := nextNeedRr

        when(txnRspHit & rxRspIsRetry) {
          sNeedReadReceipt(s) := false.B
          sPCrdType(s)        := rxRsp.pCrdType
          sRetryTgt(s)        := rxRsp.srcId
          sState(s)           := stWaitPCrd
        }.otherwise {
          when(((nextBeatMask & expectedMask) === expectedMask) & nextGotResp & !nextNeedRr) {
            sState(s) := stRdSendR
          }
        }
      }

    // Per-slot WR_INFLIGHT (CompDBIDResp, Split DBIDResp + Comp, NonCopyBackWrData, RetryAck)
    for s <- 0 until maxOut do
      val txnRspHit  = rxRspValid & (rxRsp.txnId === slotTxnId(s))
      val hitDbid    = txnRspHit & (rxRspIsDbid | rxRspIsCompDbid)
      val hitComp    = txnRspHit & (rxRspIsComp | rxRspIsCompDbid)
      val hitRetry   = txnRspHit & rxRspIsRetry
      val hitDat     = txDatIssueNormal & (datSlot === s.U(slotBits))
      val hitLastDat = hitDat & dIsLastBeat

      when(sState(s) === stWrInflight) {
        val nextGotDbid = sGotDbid(s) | hitDbid
        val nextGotComp = sGotComp(s) | hitComp
        val nextDatSent = sDatSent(s) | hitLastDat

        when(hitDbid) {
          sGotDbid(s) := true.B
          sDbid(s)    := rxRsp.dbid
          sDatTgt(s)  := rxRsp.srcId
          sFault(s)   := sFault(s) | rxRspErr
        }
        when(hitComp) {
          sGotComp(s) := true.B
          sFault(s)   := sFault(s) | rxRspErr
        }
        when(hitDat) {
          when(dIsLastBeat) {
            sDatSent(s) := true.B
            sDatBeat(s) := 0.U(chiBeatBits)
          }.otherwise {
            sDatBeat(s) := addW(chiBeatBits, sDatBeat(s), 1.U(chiBeatBits))
          }
        }

        when(hitRetry & !sGotDbid(s) & !sGotComp(s)) {
          sPCrdType(s) := rxRsp.pCrdType
          sRetryTgt(s) := rxRsp.srcId
          sState(s)    := stWaitPCrd
        }.otherwise {
          when(nextGotDbid & nextGotComp & nextDatSent) {
            when(sWrDone(s)) {
              sState(s) := stWrSendB
            }.otherwise {
              sReqAddr(s)       := sAddr(s)
              sLineAddr(s)      := (sAddr(s).asBits.bits(63, 6) ## 0.B(6)).asUInt
              sChiSingleBeat(s) := false.B
              sAllowRetry(s)    := true.B
              sGotDbid(s)    := false.B
              sGotComp(s)    := false.B
              sDatSent(s)    := false.B
              for k <- 0 until 8 do { sLineBuf(s)(k) := 0.U(64); sMaskBuf(s)(k) := 0.U(8) }
              sState(s) := stWrCollect
            }
          }
        }
      }

    // -------------------------------------------------------------------------
    // Shared Per-Slot Burst Advancement
    // -------------------------------------------------------------------------
    val slotAdv = (0 until maxOut).map { s =>
      val (nextAddr, nextLine, crossedLine) = advanceBurst(sAddr(s), sBurst(s), sStep(s), sAlignMask(s), sWrapMask(s))
      val devEachBeat = slotIsDevCurAddr(s)
      (nextAddr, nextLine, crossedLine | devEachBeat)
    }

    // -------------------------------------------------------------------------
    // AXI4 R Channel (OOO across different ARIDs, strict FIFO within same ARID)
    // -------------------------------------------------------------------------
    val rLock     = RegInit(false.B)
    val rLockSlot = RegInit(0.U(slotBits))
    val rRr       = RegInit(0.U(slotBits))
    val rawRCands = (0 until maxOut).map(s => (sState(s) === stRdSendR) & (sOlderSameId(s) === 0.B(maxOut)))
    val rSlot = if maxOut == 1 then 0.U(1) else
      rLock.?(rLockSlot, DitDahA1MemoryArbiter.select(rawRCands, rRr))
    val rValid = if maxOut == 1 then rawRCands.head else
      rLock.?(true.B, rawRCands.reduce(_ | _))

    val rCurAddr  = Wire(UInt(64)); rCurAddr := sAddr(0)
    val rCurId    = Wire(UInt(parameter.axiIdBits)); rCurId := sId(0)
    val rCurBeat  = Wire(UInt(8)); rCurBeat := sBeat(0)
    val rCurLen   = Wire(UInt(8)); rCurLen := sLen(0)
    val rCurFault = Wire(Bool()); rCurFault := sFault(0)
    val rCurLine = Seq.tabulate(8) { k =>
      val w = Wire(UInt(64)); w := sLineBuf(0)(k)
      for s <- 1 until maxOut do when(rSlot === s.U(slotBits)) { w := sLineBuf(s)(k) }
      w
    }
    for s <- 1 until maxOut do
      when(rSlot === s.U(slotBits)) {
        rCurAddr := sAddr(s); rCurId := sId(s); rCurBeat := sBeat(s); rCurLen := sLen(s); rCurFault := sFault(s)
      }

    val rdSliceIdx = if (64 / axiBytes) == 1 then 0.U(1) else rCurAddr.asBits.bits(5, axiSizeLog).asUInt
    val rdBeatData = Wire(UInt(axiBits))
    rdBeatData := (0 until axiWords).reverse.map(w => rCurLine(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until (64 / axiBytes) do
      when(rdSliceIdx === b.U(6 - axiSizeLog)) {
        rdBeatData := (0 until axiWords).reverse.map(w => rCurLine(b * axiWords + w).asBits).reduce(_ ## _).asUInt
      }

    axi.r.valid     := rValid
    axi.r.bits.data := rCurFault.?(0.U(axiBits), rdBeatData)
    axi.r.bits.resp := rCurFault.?(2.U(2), 0.U(2))
    axi.r.bits.id   := rCurId
    axi.r.bits.last := rCurBeat === rCurLen

    when(rValid) {
      when(axi.r.ready) {
        rLock := false.B
        if maxOut > 1 then
          when(rCurBeat === rCurLen) { rRr := incMod(slotBits, rSlot, maxOut) }
        for s <- 0 until maxOut do
          when(rSlot === s.U(slotBits)) {
            when(sBeat(s) === sLen(s)) {
              rRetire(s)        := true.B
              sChiSingleBeat(s) := false.B
              sState(s)         := stIdle
            }.otherwise {
              val (nextAddr, nextLine, crossedLine) = slotAdv(s)
              sAddr(s) := nextAddr
              sBeat(s) := addW(8, sBeat(s), 1.U(8))
              when(crossedLine) {
                sReqAddr(s)         := nextAddr
                sLineAddr(s)        := nextLine
                sFault(s)           := !sBurstOk(s)
                sChiSingleBeat(s)   := false.B
                sRdBeatMask(s)      := 0.B(chiLineBeats)
                sRdGotResp(s)       := false.B
                sNeedReadReceipt(s) := false.B
                sAllowRetry(s)      := true.B
                for k <- 0 until 8 do sLineBuf(s)(k) := 0.U(64)
                sState(s) := sBurstOk(s).?(stRdSendReq, stRdSendR)
              }
            }
          }
      }.otherwise {
        rLock     := true.B
        rLockSlot := rSlot
      }
    }

    // -------------------------------------------------------------------------
    // AXI4 W Channel Collection (strict AW-to-W FIFO ordering)
    // -------------------------------------------------------------------------
    val wCurSlot = Wire(UInt(slotBits)); wCurSlot := wFifo(0)
    for i <- 1 until maxOut do when(wHead === i.U(slotBits)) { wCurSlot := wFifo(i) }
    val wSlotInCollect = if maxOut == 1 then sState.head === stWrCollect else
      (wCnt =/= 0.U(slotBits + 1)) &
        (0 until maxOut).map(s => (wCurSlot === s.U(slotBits)) & (sState(s) === stWrCollect)).reduce(_ | _)
    axi.w.ready := wSlotInCollect

    val wFire = axi.w.valid & wSlotInCollect
    val wPush = acceptAw
    val wPop  = wFire & axi.w.bits.last
    when(wPush) {
      for i <- 0 until maxOut do when(wTail === i.U(slotBits)) { wFifo(i) := freeSlot }
      if maxOut > 1 then wTail := (wTail === (maxOut - 1).U(slotBits)).?(0.U(slotBits), addW(slotBits, wTail, 1.U(slotBits)))
    }
    when(wPop) {
      if maxOut > 1 then wHead := (wHead === (maxOut - 1).U(slotBits)).?(0.U(slotBits), addW(slotBits, wHead, 1.U(slotBits)))
    }
    when(wPush & !wPop) { wCnt := addW(slotBits + 1, wCnt, 1.U(slotBits + 1)) }
    when(!wPush & wPop) { wCnt := subW(slotBits + 1, wCnt, 1.U(slotBits + 1)) }

    when(wFire) {
      for s <- 0 until maxOut do
        when(wCurSlot === s.U(slotBits)) {
          val expectedLast = sBeat(s) === sLen(s)
          val mismatch     = axi.w.bits.last ^ expectedLast
          when(mismatch) { sFault(s) := true.B }
          val wrSliceIdx = if (64 / axiBytes) == 1 then 0.U(1) else sAddr(s).asBits.bits(5, axiSizeLog).asUInt
          for b <- 0 until (64 / axiBytes) do
            val hitSlice = if (64 / axiBytes) == 1 then true.B else wrSliceIdx === b.U(6 - axiSizeLog)
            when(hitSlice & sBurstOk(s) & !sFault(s) & !mismatch) {
              for w <- 0 until axiWords do
                val slotWord = b * axiWords + w
                val wd = axi.w.bits.data.asBits.bits(w * 64 + 63, w * 64).asUInt
                val ws = axi.w.bits.strb.asBits.bits(w * 8 + 7, w * 8).asUInt
                sLineBuf(s)(slotWord) := mergeWord(sLineBuf(s)(slotWord), wd, ws)
                sMaskBuf(s)(slotWord) := (sMaskBuf(s)(slotWord).asBits | ws.asBits).asUInt
            }
          val (nextAddr, nextLine, crossedLine) = slotAdv(s)
          val linePmaOk = sBurstOk(s) & !sFault(s) & !mismatch & pmaAccessible(sAddr(s), isWrite = true)
          when(axi.w.bits.last) {
            sWrDone(s)        := true.B
            sReqAddr(s)       := sAddr(s)
            sChiSingleBeat(s) := false.B
            when(linePmaOk) {
              sState(s) := stWrSendReq
            }.otherwise {
              sFault(s) := true.B
              sState(s) := stWrSendB
            }
          }
          when(!axi.w.bits.last & !expectedLast) {
            sAddr(s) := nextAddr
            sBeat(s) := addW(8, sBeat(s), 1.U(8))
            when(crossedLine) {
              // Latch current beat address into sReqAddr BEFORE sAddr advances to nextAddr!
              sReqAddr(s)       := sAddr(s)
              sChiSingleBeat(s) := false.B
              when(linePmaOk) {
                sState(s) := stWrSendReq
              }.otherwise {
                sFault(s)         := true.B
                sReqAddr(s)       := nextAddr
                sLineAddr(s)      := nextLine
                sChiSingleBeat(s) := false.B
                for k <- 0 until 8 do { sLineBuf(s)(k) := 0.U(64); sMaskBuf(s)(k) := 0.U(8) }
              }
            }
          }
        }
    }

    // -------------------------------------------------------------------------
    // AXI4 B Channel (OOO across different AWIDs, strict FIFO within same AWID)
    // -------------------------------------------------------------------------
    val bLock     = RegInit(false.B)
    val bLockSlot = RegInit(0.U(slotBits))
    val bRr       = RegInit(0.U(slotBits))
    val rawBCands = (0 until maxOut).map(s => (sState(s) === stWrSendB) & (sOlderSameId(s) === 0.B(maxOut)))
    val bSlot = if maxOut == 1 then 0.U(1) else
      bLock.?(bLockSlot, DitDahA1MemoryArbiter.select(rawBCands, bRr))
    val bValid = if maxOut == 1 then rawBCands.head else
      bLock.?(true.B, rawBCands.reduce(_ | _))

    val bCurId    = Wire(UInt(parameter.axiIdBits)); bCurId := sId(0)
    val bCurFault = Wire(Bool()); bCurFault := sFault(0)
    for s <- 1 until maxOut do
      when(bSlot === s.U(slotBits)) { bCurId := sId(s); bCurFault := sFault(s) }

    axi.b.valid     := bValid
    axi.b.bits.id   := bCurId
    axi.b.bits.resp := bCurFault.?(2.U(2), 0.U(2))
    when(bValid) {
      when(axi.b.ready) {
        bLock := false.B
        if maxOut > 1 then bRr := incMod(slotBits, bSlot, maxOut)
        for s <- 0 until maxOut do
          when(bSlot === s.U(slotBits)) {
            bRetire(s)        := true.B
            sChiSingleBeat(s) := false.B
            sState(s)         := stIdle
          }
      }.otherwise {
        bLock     := true.B
        bLockSlot := bSlot
      }
    }

    // Advance slot state on CHI TX REQ issue
    when(txReqIssueNormal) {
      if maxOut > 1 then reqRr := incMod(slotBits, reqSlot, maxOut)
      when(reqOrder =/= ChiEOrder.NoOrder.U(2)) {
        orderedReqPending := true.B
        orderedReqSlot    := reqSlot
      }
      for s <- 0 until maxOut do
        when(reqSlot === s.U(slotBits)) {
          sChiSingleBeat(s) := reqSingleBeat
          sAllowRetry(s)    := true.B
          sPCrdType(s)      := 0.U(4)
          when(sIsWr(s)) {
            sGotDbid(s) := false.B
            sGotComp(s) := false.B
            sDatSent(s) := false.B
            sDatBeat(s) := 0.U(chiBeatBits)
            sState(s)   := stWrInflight
          }.otherwise {
            sRdBeatMask(s)      := 0.B(chiLineBeats)
            sRdGotResp(s)       := false.B
            sNeedReadReceipt(s) := reqOrder =/= ChiEOrder.NoOrder.U(2)
            sState(s)           := stRdWaitDat
          }
        }
    }

    // -------------------------------------------------------------------------
    // Native Zaozi DV Formal Layers (Formal/{Assume, Safety, Cover})
    // -------------------------------------------------------------------------
    if parameter.formalEnabled then
      layer("Formal"):
        given ClockScope = ClockScope.posedge(io.clock.clock)
        given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

        val gPrevTxAck   = RegInit(false.B)
        val gPrevTxReq   = RegInit(false.B)
        val gPrevRxReq   = RegInit(false.B)
        val gPrevRxAck   = RegInit(false.B)
        val gPrevTxState = RegInit(sStop)
        val gPrevRxState = RegInit(sStop)
        val gHasPrev     = RegInit(false.B)

        val gPrevReqPend = RegInit(false.B)
        val gPrevRspPend = RegInit(false.B)
        val gPrevDatPend = RegInit(false.B)

        // Ghost conservation & protocol trackers
        val gRdOutstanding       = RegInit(0.U(5))
        val gWrOutstanding       = RegInit(0.U(5))
        val gDatIssuedNormal     = RegInit(false.B)
        val gDatExpDbid          = RegInit(0.U(p.txnIdBits))
        val gDatExpTgt           = RegInit(0.U(p.nodeIdBits))
        val gDatExpDataId        = RegInit(0.U(2))
        val gDatExpCcid          = RegInit(0.U(2))
        val gDatExpWinMask       = RegInit(((BigInt(1) << chiDataBytes) - 1).U(chiDataBytes))
        val gDatHadDbid          = RegInit(false.B)
        val gReqIssuedNormal     = RegInit(false.B)
        val gReqPrevOrdPending   = RegInit(false.B)
        val gReqPrevRetryPending = RegInit(false.B)
        val gReqHadPcrd          = RegInit(false.B)
        val gPcrdCreditsAvail    = RegInit(0.U(5))

        val gTxReqPeerCred = RegInit(0.U(5))
        val gTxRspPeerCred = RegInit(0.U(5))
        val gTxDatPeerCred = RegInit(0.U(5))

        gPrevTxAck   := io.chi.txLinkActiveAck
        gPrevTxReq   := io.chi.txLinkActiveReq
        gPrevRxReq   := io.chi.rxLinkActiveReq
        gPrevRxAck   := io.chi.rxLinkActiveAck
        gPrevTxState := txStateReg
        gPrevRxState := rxStateReg
        gHasPrev     := true.B

        gPrevReqPend := io.chi.txReq.flitPend
        gPrevRspPend := io.chi.txRsp.flitPend
        gPrevDatPend := io.chi.txDat.flitPend

        val rdInc = acceptAr
        val rdDec = axi.r.valid & axi.r.ready & axi.r.bits.last
        gRdOutstanding := subW(5, addW(5, gRdOutstanding, rdInc.?(1.U(5), 0.U(5))), rdDec.?(1.U(5), 0.U(5)))

        val wrInc = acceptAw
        val wrDec = axi.b.valid & axi.b.ready
        gWrOutstanding := subW(5, addW(5, gWrOutstanding, wrInc.?(1.U(5), 0.U(5))), wrDec.?(1.U(5), 0.U(5)))

        val pcrdInc = rxRspIsPCrd & (pcrdConsumedIn | poolHasFree)
        val pcrdDec = txReqIssueNormal & !reqAllowRetry
        gPcrdCreditsAvail := subW(5, addW(5, gPcrdCreditsAvail, pcrdInc.?(1.U(5), 0.U(5))), pcrdDec.?(1.U(5), 0.U(5)))

        gTxReqPeerCred := subW(5, addW(5, gTxReqPeerCred, io.chi.txReq.lcrdv.?(1.U(5), 0.U(5))), io.chi.txReq.flitV.?(1.U(5), 0.U(5)))
        gTxRspPeerCred := subW(5, addW(5, gTxRspPeerCred, io.chi.txRsp.lcrdv.?(1.U(5), 0.U(5))), io.chi.txRsp.flitV.?(1.U(5), 0.U(5)))
        gTxDatPeerCred := subW(5, addW(5, gTxDatPeerCred, io.chi.txDat.lcrdv.?(1.U(5), 0.U(5))), io.chi.txDat.flitV.?(1.U(5), 0.U(5)))

        gDatIssuedNormal := txDatIssueNormal
        when(txDatIssueNormal) {
          gDatExpDbid    := dCurDbid
          gDatExpTgt     := dCurTgt
          gDatExpDataId  := dDataId
          gDatExpCcid    := dCcid
          gDatExpWinMask := dCurSingleBeat.?(dWinMask, ((BigInt(1) << chiDataBytes) - 1).U(chiDataBytes))
          gDatHadDbid    := (0 until maxOut).map(s => (datSlot === s.U(slotBits)) & (sState(s) === stWrInflight) & sGotDbid(s)).reduce(_ | _)
        }

        gReqIssuedNormal := txReqIssueNormal
        when(txReqIssueNormal) {
          gReqPrevOrdPending   := orderedReqPending
          gReqPrevRetryPending := anyRetryPending
          gReqHadPcrd          := gPcrdCreditsAvail =/= 0.U(5)
        }

        layer("Assume"):
          // Standard CHI-E 4-phase TX/RX link handshake peer assumptions
          val txAckRise = !gPrevTxAck & io.chi.txLinkActiveAck
          val txAckFall = gPrevTxAck & !io.chi.txLinkActiveAck
          DitDahA1Formal.assumeActive(!txAckRise | gPrevTxReq, "rni_assume_tx_ack_rise")
          DitDahA1Formal.assumeActive(!txAckFall | !gPrevTxReq, "rni_assume_tx_ack_fall")
          DitDahA1Formal.assumeActive(
            !txAckFall | ((gTxReqPeerCred === 0.U(5)) & (gTxRspPeerCred === 0.U(5)) & (gTxDatPeerCred === 0.U(5))),
            "rni_assume_tx_ack_fall_after_cred_return"
          )

          val rxReqRise = !gPrevRxReq & io.chi.rxLinkActiveReq
          val rxReqFall = gPrevRxReq & !io.chi.rxLinkActiveReq
          DitDahA1Formal.assumeActive(!rxReqRise | !gPrevRxAck, "rni_assume_rx_req_rise")
          DitDahA1Formal.assumeActive(!rxReqFall | gPrevRxAck, "rni_assume_rx_req_fall")

          // Compliant peer TX L-Credit grants (only in RUN, bounded <= 15)
          DitDahA1Formal.assumeActive(!io.chi.txReq.lcrdv | ((txStateReg === sRun) & (gTxReqPeerCred < maxTxCred)), "rni_assume_tx_req_lcrdv")
          DitDahA1Formal.assumeActive(!io.chi.txRsp.lcrdv | ((txStateReg === sRun) & (gTxRspPeerCred < maxTxCred)), "rni_assume_tx_rsp_lcrdv")
          DitDahA1Formal.assumeActive(!io.chi.txDat.lcrdv | ((txStateReg === sRun) & (gTxDatPeerCred < maxTxCred)), "rni_assume_tx_dat_lcrdv")

          // Compliant peer RX flits (credit-checked, active link states only)
          val rxActiveSt = (rxStateReg === sRun) | (rxStateReg === sDeac)
          DitDahA1Formal.assumeActive(!io.chi.rxRsp.flitV | ((rxRspCredOutReg =/= 0.U(5)) & rxActiveSt), "rni_assume_rx_rsp_credit")
          DitDahA1Formal.assumeActive(!io.chi.rxDat.flitV | ((rxDatCredOutReg =/= 0.U(5)) & rxActiveSt), "rni_assume_rx_dat_credit")

          // Compliant AXI4 master channel stability
          val arPack = axi.ar.bits.id.asBits ## axi.ar.bits.addr.asBits ## axi.ar.bits.len.asBits ##
            axi.ar.bits.size.asBits ## axi.ar.bits.burst.asBits ## axi.ar.bits.cache.asBits ##
            axi.ar.bits.prot.asBits ## axi.ar.bits.qos.asBits
          val arW = parameter.axiIdBits + parameter.axiAddressBits + 8 + 3 + 2 + 4 + 3 + 4
          DitDahA1Formal.assumeDecoupledStable(axi.ar.valid, axi.ar.ready, arPack, arW, "rni_assume_axi_ar_stable")

          val awPack = axi.aw.bits.id.asBits ## axi.aw.bits.addr.asBits ## axi.aw.bits.len.asBits ##
            axi.aw.bits.size.asBits ## axi.aw.bits.burst.asBits ## axi.aw.bits.cache.asBits ##
            axi.aw.bits.prot.asBits ## axi.aw.bits.qos.asBits
          DitDahA1Formal.assumeDecoupledStable(axi.aw.valid, axi.aw.ready, awPack, arW, "rni_assume_axi_aw_stable")

          val wPack = axi.w.bits.data.asBits ## axi.w.bits.strb.asBits ## axi.w.bits.last.asBits
          val wW = axiBits + axiBytes + 1
          DitDahA1Formal.assumeDecoupledStable(axi.w.valid, axi.w.ready, wPack, wW, "rni_assume_axi_w_stable")

        layer("Safety"):
          // 1. Legal CHI Link FSM transitions & NO_RACE invariants
          val txLegalStep =
            (txStateReg === gPrevTxState) |
            ((gPrevTxState === sStop) & (txStateReg === sAct)) |
            ((gPrevTxState === sAct) & (txStateReg === sRun)) |
            ((gPrevTxState === sRun) & (txStateReg === sDeac)) |
            ((gPrevTxState === sDeac) & (txStateReg === sStop))
          val rxLegalStep =
            (rxStateReg === gPrevRxState) |
            ((gPrevRxState === sStop) & (rxStateReg === sAct)) |
            ((gPrevRxState === sAct) & (rxStateReg === sRun)) |
            ((gPrevRxState === sRun) & (rxStateReg === sDeac)) |
            ((gPrevRxState === sDeac) & (rxStateReg === sStop))

          DitDahA1Formal.assertActive(!gHasPrev | txLegalStep, "rni_tx_legal_transitions")
          DitDahA1Formal.assertActive(!gHasPrev | rxLegalStep, "rni_rx_legal_transitions")
          DitDahA1Formal.assertActive(io.chi.txLinkActiveReq === ((txStateReg === sAct) | (txStateReg === sRun)), "rni_tx_req_matches_state")
          DitDahA1Formal.assertActive(io.chi.rxLinkActiveAck === (rxStateReg =/= sStop), "rni_rx_ack_matches_state")
          DitDahA1Formal.assertActive(
            (!(txStateReg === sDeac) | ((rxStateReg =/= sRun) & (rxStateReg =/= sAct))) &
            (!(txStateReg === sStop) | ((rxStateReg =/= sRun) & (rxStateReg =/= sAct))) &
            (!((rxStateReg === sStop) | (rxStateReg === sAct)) | (!rxRspLcrdvReg & !rxDatLcrdvReg)),
            "chi_rni_link_no_race"
          )

          // 2. No flit outside RUN/DEACTIVATE, FLITPEND-before-FLITV, no LCRDV outside RUN
          val txInStopOrAct = (txStateReg === sStop) | (txStateReg === sAct)
          DitDahA1Formal.assertActive(
            !txInStopOrAct | (!io.chi.txReq.flitV & !io.chi.txRsp.flitV & !io.chi.txDat.flitV &
              !io.chi.txReq.flitPend & !io.chi.txRsp.flitPend & !io.chi.txDat.flitPend),
            "rni_no_flit_outside_run"
          )
          DitDahA1Formal.assertActive(!io.chi.txReq.flitV | gPrevReqPend, "rni_tx_req_pend_before_v")
          DitDahA1Formal.assertActive(!io.chi.txRsp.flitV | gPrevRspPend, "rni_tx_rsp_pend_before_v")
          DitDahA1Formal.assertActive(!io.chi.txDat.flitV | gPrevDatPend, "rni_tx_dat_pend_before_v")
          DitDahA1Formal.assertActive(!io.chi.rxRsp.lcrdv | (rxStateReg === sRun), "rni_rx_rsp_no_lcrdv_outside_run")
          DitDahA1Formal.assertActive(!io.chi.rxDat.lcrdv | (rxStateReg === sRun), "rni_rx_dat_no_lcrdv_outside_run")

          // 3. L-Credit bounds and exact credit conservation
          DitDahA1Formal.assertActive(
            gTxReqPeerCred === addW(5, txReqCredReg, txReqFlitVReg.?(1.U(5), 0.U(5))),
            "rni_tx_req_credit_conserved"
          )
          DitDahA1Formal.assertActive(
            gTxRspPeerCred === addW(5, txRspCredReg, txRspFlitVReg.?(1.U(5), 0.U(5))),
            "rni_tx_rsp_credit_conserved"
          )
          DitDahA1Formal.assertActive(
            gTxDatPeerCred === addW(5, txDatCredReg, txDatFlitVReg.?(1.U(5), 0.U(5))),
            "rni_tx_dat_credit_conserved"
          )
          DitDahA1Formal.assertActive(
            (txReqCredReg <= maxTxCred) & (txRspCredReg <= maxTxCred) & (txDatCredReg <= maxTxCred),
            "rni_tx_credits_bounded"
          )
          DitDahA1Formal.assertActive(
            (rxRspCredOutReg <= maxRxCred) & (rxDatCredOutReg <= maxRxCred),
            "rni_rx_credits_bounded"
          )
          DitDahA1Formal.assertActive(
            !(rxStateReg === sStop) | ((rxRspCredOutReg === 0.U(5)) & (rxDatCredOutReg === 0.U(5))),
            "rni_rx_credits_zero_in_stop"
          )
          DitDahA1Formal.assertActive(
            !(txStateReg === sStop) | (allTxCredZero & !anyTxFlitV),
            "rni_tx_credits_zero_in_stop"
          )

          // 4. CHI-E TX REQ legality (valid opcodes, no MemAttr=0100, Device->EndpointOrder, ordered serialization)
          val outReq = ChiEFlitCodec.unpackReq(p, io.chi.txReq.flit)
          val legalReqOp =
            (outReq.opcode === ChiEReqOp.ReadOnce.U(7)) |
            (outReq.opcode === ChiEReqOp.ReadNoSnp.U(7)) |
            (outReq.opcode === ChiEReqOp.WriteUniqueFull.U(7)) |
            (outReq.opcode === ChiEReqOp.WriteUniquePtl.U(7)) |
            (outReq.opcode === ChiEReqOp.WriteNoSnpFull.U(7)) |
            (outReq.opcode === ChiEReqOp.WriteNoSnpPtl.U(7))
          val reqOpIsSnp =
            (outReq.opcode === ChiEReqOp.ReadOnce.U(7)) |
            (outReq.opcode === ChiEReqOp.WriteUniqueFull.U(7)) |
            (outReq.opcode === ChiEReqOp.WriteUniquePtl.U(7))
          DitDahA1Formal.assertActive(
            !(io.chi.txReq.flitV & gReqIssuedNormal) |
              (legalReqOp & !(outReq.memAttr.asBits.bit(2) & outReq.memAttr.asBits.bit(1)) &
                (outReq.snpAttr === reqOpIsSnp) &
                (outReq.srcId === parameter.srcNodeId.U(p.nodeIdBits))),
            "rni_req_flit_legal"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txReq.flitV & gReqIssuedNormal) | (outReq.memAttr =/= 4.U(4)),
            "chi_rni_memattr_no_cacheable_nonewa"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txReq.flitV & gReqIssuedNormal) |
              (!outReq.memAttr.asBits.bit(1) | (outReq.order === ChiEOrder.EndpointOrder.U(2))),
            "chi_rni_dev_nrne_endpoint_order"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txReq.flitV & gReqIssuedNormal) |
              (!(outReq.order =/= 0.U(2)) | !gReqPrevOrdPending),
            "chi_rni_ordered_req_serialized"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txReq.flitV & gReqIssuedNormal) |
              ((!gReqPrevRetryPending | !outReq.allowRetry) & (outReq.allowRetry | gReqHadPcrd)),
            "chi_rni_retry_allowretry_discipline"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txReq.flitV & !gReqIssuedNormal) | (outReq.opcode === ChiEReqOp.ReqLCrdReturn.U(7)),
            "rni_req_deac_lcrd_return_only"
          )

          // 5. CHI-E TX DAT legality (exact NonCopyBackWrData with valid DBID, DataID 00/10, BE window, and CCID == REQ.Addr[5:4])
          val outDat = ChiEFlitCodec.unpackDat(p, io.chi.txDat.flit)
          val validDataId = if chiDataBits == 256 then
            (outDat.dataId === 0.U(2)) | (outDat.dataId === 2.U(2))
          else if chiDataBits == 512 then
            outDat.dataId === 0.U(2)
          else true.B
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & gDatIssuedNormal) |
              ((outDat.opcode === ChiEDatOp.NonCopyBackWrData.U(4)) &
                gDatHadDbid &
                (outDat.txnId === gDatExpDbid) &
                (outDat.tgtId === gDatExpTgt) &
                (outDat.dataId === gDatExpDataId) &
                validDataId &
                (outDat.srcId === parameter.srcNodeId.U(p.nodeIdBits))),
            "rni_wrdat_valid_dbid_and_dataid"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & gDatIssuedNormal) |
              ((outDat.be.asBits & ~gDatExpWinMask.asBits) === 0.B(chiDataBytes)),
            "chi_rni_wdat_be_in_req_window"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & gDatIssuedNormal) | (outDat.ccid === gDatExpCcid),
            "chi_rni_wdat_ccid_matches_req_addr"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.txDat.flitV & !gDatIssuedNormal) | (outDat.opcode === ChiEDatOp.DataLCrdReturn.U(4)),
            "rni_dat_deac_lcrd_return_only"
          )

          // 6. ReadOnce / ReadNoSnp receives all required CompData beats + ReadReceipt before AXI RLAST
          val rSlotAllBeatsOk = (0 until maxOut).map { s =>
            val singleBeatBit = (0 until chiLineBeats).reverse.map(b =>
              (dataIdForAddr(sReqAddr(s), chiDataBits) === dataIdForBeat(b, chiDataBits).U(2)).asBits).reduce(_ ## _)
            val expectedMask = sChiSingleBeat(s).?(singleBeatBit, ((1 << chiLineBeats) - 1).B(chiLineBeats))
            (rSlot === s.U(slotBits)) & (sFault(s) | (((sRdBeatMask(s) & expectedMask) === expectedMask) & sRdGotResp(s) & !sNeedReadReceipt(s)))
          }.reduce(_ | _)
          DitDahA1Formal.assertActive(
            !(axi.r.valid & axi.r.bits.last) | rSlotAllBeatsOk,
            "rni_read_all_beats_before_rlast"
          )
          DitDahA1Formal.assertActive(
            !(txStateReg === sDeac) | !sNeedReadReceipt.foldLeft[Referable[Bool]](false.B)(_ | _),
            "chi_rni_ordered_rd_waits_readreceipt"
          )

          // 7. AXI4 R/B channel stability & response conservation (zero slot leak!)
          val rOutPack = axi.r.bits.id.asBits ## axi.r.bits.data.asBits ## axi.r.bits.resp.asBits ## axi.r.bits.last.asBits
          DitDahA1Formal.assertDecoupledStable(axi.r.valid, axi.r.ready, rOutPack, parameter.axiIdBits + axiBits + 3, "rni_axi_r_stable")
          val bOutPack = axi.b.bits.id.asBits ## axi.b.bits.resp.asBits
          DitDahA1Formal.assertDecoupledStable(axi.b.valid, axi.b.ready, bOutPack, parameter.axiIdBits + 2, "rni_axi_b_stable")

          val activeRdSlots = (0 until maxOut).foldLeft[Referable[UInt]](0.U(5))((acc, s) =>
            addW(5, acc, ((sState(s) =/= stIdle) & !sIsWr(s)).?(1.U(5), 0.U(5))))
          val activeWrSlots = (0 until maxOut).foldLeft[Referable[UInt]](0.U(5))((acc, s) =>
            addW(5, acc, ((sState(s) =/= stIdle) & sIsWr(s)).?(1.U(5), 0.U(5))))
          DitDahA1Formal.assertActive((gRdOutstanding <= maxOut.U(5)) & (activeRdSlots === gRdOutstanding), "rni_axi_rd_conservation_no_leak")
          DitDahA1Formal.assertActive((gWrOutstanding <= maxOut.U(5)) & (activeWrSlots === gWrOutstanding), "rni_axi_wr_conservation_no_leak")

          // Inductive slot-state invariants for clean unbounded k-induction
          for s <- 0 until maxOut do
            val isRdSt = (sState(s) === stRdSendReq) | (sState(s) === stRdWaitDat) | (sState(s) === stRdSendR)
            val isWrSt = (sState(s) === stWrCollect) | (sState(s) === stWrSendReq) | (sState(s) === stWrInflight) | (sState(s) === stWrSendB)
            DitDahA1Formal.assertActive(sState(s) <= stWaitPCrd, s"rni_slot_state_legal_$s")
            DitDahA1Formal.assertActive(!isRdSt | !sIsWr(s), s"rni_rd_state_matches_iswr_$s")
            DitDahA1Formal.assertActive(!isWrSt | sIsWr(s), s"rni_wr_state_matches_iswr_$s")
            DitDahA1Formal.assertActive(!(sState(s) === stWrCollect) | !sWrDone(s), s"rni_wr_collect_not_done_$s")
            DitDahA1Formal.assertActive(!(sState(s) === stWrSendB) | sWrDone(s), s"rni_wr_send_b_is_done_$s")
            DitDahA1Formal.assertActive(!sNeedReadReceipt(s) | (sState(s) === stRdWaitDat), s"rni_need_rr_only_in_wait_$s")
            DitDahA1Formal.assertActive(
              ((sState(s) === stRdSendReq) | (sState(s) === stWrSendReq)) | sAllowRetry(s),
              s"rni_no_allowretry_only_on_reissue_$s"
            )
            DitDahA1Formal.assertActive(!sChiSingleBeat(s) | slotIsDev(s), s"rni_single_beat_implies_dev_$s")
            DitDahA1Formal.assertActive(!(sState(s) === stWrCollect) | !sChiSingleBeat(s), s"rni_wr_collect_no_single_beat_$s")
            DitDahA1Formal.assertActive(
              !((sState(s) === stRdSendReq) | (sState(s) === stRdWaitDat) | ((sState(s) === stWaitPCrd) & !sIsWr(s)) | ((sState(s) === stRdSendR) & sChiSingleBeat(s))) |
                (sReqAddr(s) === sAddr(s)),
              s"rni_rd_req_addr_sync_$s"
            )
            val expMaskS = sChiSingleBeat(s).?(
              (0 until chiLineBeats).reverse.map(b =>
                (dataIdForAddr(sReqAddr(s), chiDataBits) === dataIdForBeat(b, chiDataBits).U(2)).asBits).reduce(_ ## _),
              ((1 << chiLineBeats) - 1).B(chiLineBeats)
            )
            DitDahA1Formal.assertActive(
              !(sState(s) === stRdSendR) | sFault(s) |
                (sRdGotResp(s) & !sNeedReadReceipt(s) & ((sRdBeatMask(s) & expMaskS) === expMaskS)),
              s"rni_rd_send_r_has_beats_$s"
            )
          DitDahA1Formal.assertActive(
            !orderedReqPending |
              (0 until maxOut).map(s =>
                (orderedReqSlot === s.U(slotBits)) &
                  (((sState(s) === stRdWaitDat) & sNeedReadReceipt(s)) | ((sState(s) === stWrInflight) & !sGotDbid(s)))
              ).reduce(_ | _),
            "rni_ordered_pending_active"
          )
          DitDahA1Formal.assertActive(!rLock |
            (0 until maxOut).map(s => (rLockSlot === s.U(slotBits)) & rawRCands(s)).reduce(_ | _), "rni_rlock_valid")
          DitDahA1Formal.assertActive(!bLock |
            (0 until maxOut).map(s => (bLockSlot === s.U(slotBits)) & rawBCands(s)).reduce(_ | _), "rni_block_valid")
          DitDahA1Formal.assertActive(!datLock | datLockValid, "rni_datlock_valid")
          val pcrdHeldSlots = (0 until maxOut).foldLeft[Referable[UInt]](0.U(5))((acc, s) =>
            addW(5, acc, (((sState(s) === stRdSendReq) | (sState(s) === stWrSendReq)) & !sAllowRetry(s)).?(1.U(5), 0.U(5))))
          val pcrdPoolCnt = (0 until maxOut).foldLeft[Referable[UInt]](0.U(5))((acc, e) =>
            addW(5, acc, pcrdPoolValid(e).?(1.U(5), 0.U(5))))
          DitDahA1Formal.assertActive(
            (gPcrdCreditsAvail <= (2 * maxOut).U(5)) & (gPcrdCreditsAvail === addW(5, pcrdHeldSlots, pcrdPoolCnt)),
            "rni_pcrd_credit_conservation"
          )
          val wNotDoneWrSlots = (0 until maxOut).foldLeft[Referable[UInt]](0.U(slotBits + 1))((acc, s) =>
            addW(slotBits + 1, acc, ((sState(s) =/= stIdle) & sIsWr(s) & !sWrDone(s)).?(1.U(slotBits + 1), 0.U(slotBits + 1))))
          DitDahA1Formal.assertActive((wCnt <= maxOut.U(slotBits + 1)) & (wCnt === wNotDoneWrSlots), "rni_wfifo_conservation")

        layer("Cover"):
          val cSawReadOnce = RegInit(false.B)
          val cSawWrFull   = RegInit(false.B)
          val cSawWrPtl    = RegInit(false.B)
          val cSawDbidOnly = RegInit(false.B)
          val cSawDevOrd   = RegInit(false.B)
          val cSawRun      = RegInit(false.B)
          val cSawDeac     = RegInit(false.B)

          val covOutReq = ChiEFlitCodec.unpackReq(p, io.chi.txReq.flit)
          when(io.chi.txReq.flitV & (covOutReq.opcode === ChiEReqOp.ReadOnce.U(7))) { cSawReadOnce := true.B }
          when(io.chi.txReq.flitV & (covOutReq.opcode === ChiEReqOp.WriteUniqueFull.U(7))) { cSawWrFull := true.B }
          when(io.chi.txReq.flitV & (covOutReq.opcode === ChiEReqOp.WriteUniquePtl.U(7))) { cSawWrPtl := true.B }
          when(io.chi.txReq.flitV & (covOutReq.opcode === ChiEReqOp.ReadNoSnp.U(7)) & (covOutReq.order === ChiEOrder.EndpointOrder.U(2))) {
            cSawDevOrd := true.B
          }
          when(rxRspIsDbid) { cSawDbidOnly := true.B }
          when(txStateReg === sRun) { cSawRun := true.B }
          when(cSawRun & (txStateReg === sDeac)) { cSawDeac := true.B }

          DitDahA1Formal.coverActive(cSawReadOnce & axi.r.valid & axi.r.ready & axi.r.bits.last & (axi.r.bits.resp === 0.U(2)), "rni_cover_read_once_complete")
          DitDahA1Formal.coverActive(cSawDevOrd & axi.r.valid & axi.r.ready & axi.r.bits.last & (axi.r.bits.resp === 0.U(2)), "rni_cover_ordered_device_read")
          DitDahA1Formal.coverActive(cSawWrFull & axi.b.valid & axi.b.ready & (axi.b.bits.resp === 0.U(2)), "rni_cover_write_unique_full")
          DitDahA1Formal.coverActive(cSawWrPtl & cSawDbidOnly & axi.b.valid & axi.b.ready & (axi.b.bits.resp === 0.U(2)), "rni_cover_write_split_dbid_comp")
          DitDahA1Formal.coverActive(cSawDeac & (txStateReg === sStop), "rni_cover_link_lifecycle")
