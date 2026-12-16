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

/** Configuration contract for the AMBA 5 CHI Issue E SN-F to AXI4/AXI5 Memory Bridge. */
case class DitDahA1ChiSnfAxiBridgeParameter(
  chi: ChiEParameter = ChiEParameter(),
  axiAddressBits: Int = 48,
  axiDataBits: Int = 128,
  axiIdBits: Int = 4,
  axiRegionBits: Int = 4,
  slots: Int = 4,
  nodeId: Int = 16,
  enableEarlyWriteAck: Boolean = false,
  enableAxi5: Boolean = false,
  enableAxi5Atomic: Boolean = false,
  enableAxi5Wakeup: Boolean = false,
  enableAxi5Poison: Boolean = false,
  directResponder: Boolean = false,
  enableFormalLayers: Boolean = false
) extends Parameter derives ReadWriter:
  chi.validate()
  require(axiAddressBits >= 32 && axiAddressBits <= 64, s"axiAddressBits must be in [32, 64], got $axiAddressBits")
  require(Set(64, 128, 256, 512).contains(axiDataBits), s"axiDataBits must be 64, 128, 256, or 512, got $axiDataBits")
  require(axiIdBits >= 1 && axiIdBits <= 8, s"axiIdBits must be in [1, 8], got $axiIdBits")
  require(axiRegionBits == 0 || axiRegionBits == 4, s"axiRegionBits must be 0 or 4, got $axiRegionBits")
  require(slots >= 2 && slots <= 8, s"SN-F slots must be in [2, 8], got $slots")
  require((1 << axiIdBits) >= slots, s"axiIdBits ($axiIdBits) must accommodate slots ($slots)")
  require(nodeId >= 0 && nodeId < (1 << chi.nodeIdBits), s"SN-F nodeId $nodeId out of range")
  require(
    enableAxi5 || (!enableAxi5Atomic && !enableAxi5Wakeup && !enableAxi5Poison),
    "AXI5 sub-features require enableAxi5 = true"
  )

  def axi5Atomic: Boolean = enableAxi5 && enableAxi5Atomic
  def axi5Wakeup: Boolean = enableAxi5 && enableAxi5Wakeup
  def axi5Poison: Boolean = enableAxi5 && enableAxi5Poison
  def axiPoisonBits: Int  = (axiDataBits + 63) / 64

  def axiParameter: AxiParameter = AxiParameter(
    addressBits = axiAddressBits,
    dataBits = axiDataBits,
    idBits = axiIdBits,
    regionBits = axiRegionBits
  )

  def axi5Parameter: Axi5Parameter = Axi5Parameter(
    addressBits = axiAddressBits,
    dataBits = axiDataBits,
    idBits = axiIdBits,
    regionBits = axiRegionBits,
    atomicTransactions = axi5Atomic,
    wakeup = axi5Wakeup,
    poison = axi5Poison
  )

  def formalEnabled: Boolean = enableFormalLayers || chi.enableFormalLayers

class DitDahA1ChiSnfAxiBridgeLayers(parameter: DitDahA1ChiSnfAxiBridgeParameter) extends LayerInterface(parameter):
  def layers = if parameter.formalEnabled then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiSnfAxiBridgeProbe(parameter: DitDahA1ChiSnfAxiBridgeParameter)
    extends DVBundle[DitDahA1ChiSnfAxiBridgeParameter, DitDahA1ChiSnfAxiBridgeLayers](parameter)

class DitDahA1ChiSnfAxiBridgeIO(parameter: DitDahA1ChiSnfAxiBridgeParameter) extends HWBundle(parameter):
  val clock    = Flipped(new ClockBundle)
  val reset    = Flipped(new ResetBundle)
  val txEnable = Flipped(Bool())
  val chi      = Flipped(new ChiELinkPort(parameter.chi, hasSnp = false))
  val axi      = Option.when(!parameter.enableAxi5)(Aligned(new AxiBundle(parameter.axiParameter)))
  val axi5     = Option.when(parameter.enableAxi5)(Aligned(new Axi5Bundle(parameter.axi5Parameter)))
  val idle     = Aligned(Bool())

/** Multi-slot AMBA 5 CHI Issue E SN-F to AXI4 / AXI5-L1 Master memory bridge (ICN_SNF).
  *
  * Supports 2..8 concurrent non-blocking memory slots with same-64B-line hazard
  * serialization, True DMT (CompData/DataSepResp sent directly to ReturnNID/ReturnTxnID
  * when ReturnNID != SrcID, or back to SrcID/TxnID for non-DMT), ReadNoSnpSep -> DataSepResp,
  * silent PrefetchTgt drop, ReadReceipt on ordered ReadNoSnp, split DBIDResp+Comp (and
  * optional CompDBIDResp when EWA allowed), aligned contiguous partial strobe splitting,
  * AXI SLVERR/DECERR to CHI NDERR mapping, optional AXI5 L1 (AWATOP atomics, AWAKEUP with
  * >=1-cycle pre-wake lead, WPOISON/RPOISON with ErrDERR propagation), and race-free CHI link FSM.
  */
@generator
object DitDahA1ChiSnfAxiBridge
    extends Generator[
      DitDahA1ChiSnfAxiBridgeParameter,
      DitDahA1ChiSnfAxiBridgeLayers,
      DitDahA1ChiSnfAxiBridgeIO,
      DitDahA1ChiSnfAxiBridgeProbe
    ]:
  override def moduleName(parameter: DitDahA1ChiSnfAxiBridgeParameter): String = "DitDahA1ChiSnfAxiBridge"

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

  def architecture(parameter: DitDahA1ChiSnfAxiBridgeParameter) =
    val io = summon[Interface[DitDahA1ChiSnfAxiBridgeIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val p = parameter.chi
    val nSlots = parameter.slots
    val slotBits = math.max(1, 32 - Integer.numberOfLeadingZeros(nSlots - 1))
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiWords = axiBits / 64
    val axiPoisonBits = parameter.axiPoisonBits
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val axiLineBeats = 64 / axiBytes
    val axiBeatBits = math.max(1, Integer.numberOfTrailingZeros(axiLineBeats))
    val atomicMaxRBeats = math.max(1, 16 / axiBytes)
    val chiDataBits = p.dataBits
    val chiDataBytes = chiDataBits / 8
    val chiWordsPerBeat = chiDataBits / 64
    val chiLineBeats = 64 / chiDataBytes
    val chiBeatBits = math.max(1, Integer.numberOfTrailingZeros(chiLineBeats))
    val chiSizeLog = Integer.numberOfTrailingZeros(chiDataBytes)
    val fifoDepth = p.lCreditDepth
    val fifoPtrBits = math.max(1, 32 - Integer.numberOfLeadingZeros(math.max(1, fifoDepth - 1)))
    val maxRxCred = p.lCreditDepth.U(5)
    val maxTxCred = 15.U(5)

    // Unified AXI4 / AXI5 wire handles so datapath stays single-source and zero-overhead
    val axiArReady: Referable[Bool] = io.axi.map(_.ar.ready).getOrElse(io.axi5.get.ar.ready)
    val axiAwReady: Referable[Bool] = io.axi.map(_.aw.ready).getOrElse(io.axi5.get.aw.ready)
    val axiWReady: Referable[Bool]  = io.axi.map(_.w.ready).getOrElse(io.axi5.get.w.ready)
    val axiRValid: Referable[Bool]  = io.axi.map(_.r.valid).getOrElse(io.axi5.get.r.valid)
    val axiRId: Referable[UInt]     = io.axi.map(_.r.bits.id).getOrElse(io.axi5.get.r.bits.id)
    val axiRData: Referable[UInt]   = io.axi.map(_.r.bits.data).getOrElse(io.axi5.get.r.bits.data)
    val axiRResp: Referable[UInt]   = io.axi.map(_.r.bits.resp).getOrElse(io.axi5.get.r.bits.resp)
    val axiRLast: Referable[Bool]   = io.axi.map(_.r.bits.last).getOrElse(io.axi5.get.r.bits.last)
    val axiRPoison: Referable[UInt] =
      if parameter.axi5Poison then io.axi5.get.r.bits.poison.get else 0.U(axiPoisonBits)
    val axiBValid: Referable[Bool]  = io.axi.map(_.b.valid).getOrElse(io.axi5.get.b.valid)
    val axiBId: Referable[UInt]     = io.axi.map(_.b.bits.id).getOrElse(io.axi5.get.b.bits.id)
    val axiBResp: Referable[UInt]   = io.axi.map(_.b.bits.resp).getOrElse(io.axi5.get.b.bits.resp)

    val sStop = ChiELinkState.Stop.U(2)
    val sAct  = ChiELinkState.Activate.U(2)
    val sRun  = ChiELinkState.Run.U(2)
    val sDeac = ChiELinkState.Deactivate.U(2)

    // Unified per-slot states
    val stIdle         = 0.U(4)
    val stRdSendAr     = 1.U(4)
    val stRdWaitR      = 2.U(4)
    val stRdSendDat    = 3.U(4)
    val stRdWaitRr     = 4.U(4)
    val stWrSendDbid   = 5.U(4)
    val stWrWaitDat    = 6.U(4)
    val stWrAxiPrep    = 7.U(4)
    val stWrAxiSend    = 8.U(4)
    val stWrWaitB      = 9.U(4)
    val stWrSendComp   = 10.U(4)
    val stAtomicWaitBR = 11.U(4)

    // Flipped(ChiELinkPort) channel directions for SN-F (ICN_SNF):
    //   RX from ICN: chi.txReq (RX REQ), chi.txDat (RX DAT), chi.txLinkActiveReq, chi.txSActive
    //   TX to   ICN: chi.rxRsp (TX RSP), chi.rxDat (TX DAT), chi.rxLinkActiveReq, chi.rxSActive
    io.chi.txRsp.lcrdv := false.B

    def mapAxiAddr(chiAddr: Referable[UInt])(using Block): Referable[UInt] =
      if parameter.axiAddressBits == p.addrBits then
        chiAddr
      else if parameter.axiAddressBits < p.addrBits then
        chiAddr.asBits.bits(parameter.axiAddressBits - 1, 0).asUInt
      else
        (0.B(parameter.axiAddressBits - p.addrBits) ## chiAddr.asBits).asUInt

    def mapMemAttrToAxiCache(memAttr: Referable[UInt])(using Block): Referable[UInt] =
      val isCache = memAttr.asBits.bit(2)
      val isDev   = memAttr.asBits.bit(1)
      val isEwa   = memAttr.asBits.bit(0)
      isDev.?(
        isEwa.?(1.U(4), 0.U(4)),
        isCache.?(isEwa.?(15.U(4), 14.U(4)), isEwa.?(3.U(4), 2.U(4)))
      )

    def alignToSize(addr: Referable[UInt], sz: Referable[UInt])(using Block): Referable[UInt] =
      val aligned = Wire(UInt(p.addrBits))
      aligned := addr
      for s <- 1 to math.max(axiSizeLog, 4) do
        when(sz === s.U(3)) {
          aligned := (addr.asBits.bits(p.addrBits - 1, s) ## 0.B(s)).asUInt
        }
      aligned

    def singleBeatStrbMask(addr: Referable[UInt], sz: Referable[UInt])(using Block): Referable[UInt] =
      val addrOff = addr.asBits.bits(axiSizeLog - 1, 0).asUInt
      (0 until axiBytes).reverse.map { byteIdx =>
        val inContainer = (0 to axiSizeLog).map { s =>
          val ok =
            if s >= axiSizeLog then true.B
            else (byteIdx >> s).U(axiSizeLog - s) === addrOff.asBits.bits(axiSizeLog - 1, s).asUInt
          (sz === s.U(3)) & ok
        }.reduce(_ | _)
        inContainer.asBits
      }.reduce(_ ## _).asUInt

    // -------------------------------------------------------------------------
    // RX REQ FIFO (depth = lCreditDepth, unpacked active fields only)
    // -------------------------------------------------------------------------
    val rxFifoOp     = Seq.fill(fifoDepth)(RegInit(0.U(7)))
    val rxFifoAddr   = Seq.fill(fifoDepth)(RegInit(0.U(p.addrBits)))
    val rxFifoSize   = Seq.fill(fifoDepth)(RegInit(6.U(3)))
    val rxFifoSrcId  = Seq.fill(fifoDepth)(RegInit(0.U(p.nodeIdBits)))
    val rxFifoTxnId  = Seq.fill(fifoDepth)(RegInit(0.U(p.txnIdBits)))
    val rxFifoRetNid = Seq.fill(fifoDepth)(RegInit(0.U(p.nodeIdBits)))
    val rxFifoRetTxn = Seq.fill(fifoDepth)(RegInit(0.U(p.txnIdBits)))
    val rxFifoOrder  = Seq.fill(fifoDepth)(RegInit(0.U(2)))
    val rxFifoMemAt  = Seq.fill(fifoDepth)(RegInit(0.U(4)))
    val rxFifoNs     = Seq.fill(fifoDepth)(RegInit(false.B))
    val rxFifoQos    = Seq.fill(fifoDepth)(RegInit(0.U(4)))
    val rxFifoTrace  = Seq.fill(fifoDepth)(RegInit(false.B))
    val rxFifoRsvdc  = Option.when(p.reqRsvdcBits > 0)(Seq.fill(fifoDepth)(RegInit(0.U(p.reqRsvdcBits))))
    val rxReqHead    = RegInit(0.U(fifoPtrBits))
    val rxReqTail    = RegInit(0.U(fifoPtrBits))
    val rxReqCnt     = RegInit(0.U(5))

    // -------------------------------------------------------------------------
    // Unified Multi-Slot Transaction Table (2..8 concurrent memory slots)
    // -------------------------------------------------------------------------
    val sState           = Seq.fill(nSlots)(RegInit(stIdle))
    val sIsWr            = Seq.fill(nSlots)(RegInit(false.B))
    val sIsWrFull        = Seq.fill(nSlots)(RegInit(false.B))
    val sIsReadSep       = Seq.fill(nSlots)(RegInit(false.B))
    val sIsAtomic        = Seq.fill(nSlots)(RegInit(false.B))
    val sAtomicHasR      = Seq.fill(nSlots)(RegInit(false.B))
    val sAwAtop          = Seq.fill(nSlots)(RegInit(0.U(6)))
    val sAtomicAwSize    = Seq.fill(nSlots)(RegInit(0.U(3)))
    val sAtomicAwLen     = Seq.fill(nSlots)(RegInit(0.U(8)))
    val sAtomicAwBurst   = Seq.fill(nSlots)(RegInit(1.U(2)))
    val sAddr            = Seq.fill(nSlots)(RegInit(0.U(p.addrBits)))
    val sSize            = Seq.fill(nSlots)(RegInit(6.U(3)))
    val sSrcId           = Seq.fill(nSlots)(RegInit(0.U(p.nodeIdBits)))
    val sTxnId           = Seq.fill(nSlots)(RegInit(0.U(p.txnIdBits)))
    val sReturnNid       = Seq.fill(nSlots)(RegInit(0.U(p.nodeIdBits)))
    val sReturnTxnId     = Seq.fill(nSlots)(RegInit(0.U(p.txnIdBits)))
    val sMemAttr         = Seq.fill(nSlots)(RegInit(0.U(4)))
    val sNs              = Seq.fill(nSlots)(RegInit(false.B))
    val sQos             = Seq.fill(nSlots)(RegInit(0.U(4)))
    val sTraceTag        = Seq.fill(nSlots)(RegInit(false.B))
    val sRsvdc           = Option.when(p.reqRsvdcBits > 0)(Seq.fill(nSlots)(RegInit(0.U(p.reqRsvdcBits))))
    val sNeedReadReceipt = Seq.fill(nSlots)(RegInit(false.B))
    val sBeat0Ready      = Seq.fill(nSlots)(RegInit(false.B))
    val sBeat0Sent       = Seq.fill(nSlots)(RegInit(false.B))
    val sEarlyComp       = Seq.fill(nSlots)(RegInit(false.B))
    val sDbidSent        = Seq.fill(nSlots)(RegInit(false.B))
    val sAxiBDone        = Seq.fill(nSlots)(RegInit(false.B))
    val sAxiRDone        = Seq.fill(nSlots)(RegInit(false.B))
    val sAxiRBeat        = Seq.fill(nSlots)(RegInit(0.U(2)))
    val sErr             = Seq.fill(nSlots)(RegInit(false.B))
    val sPoisonErr       = Seq.fill(nSlots)(RegInit(false.B))
    val sPoisonBuf       = Seq.fill(nSlots)(RegInit(0.B(8)))
    val sWrBeatMask      = Seq.fill(nSlots)(RegInit(0.B(chiLineBeats)))
    val sChiBeat         = Seq.fill(nSlots)(RegInit(0.U(chiBeatBits)))
    val sAxiBeat         = Seq.fill(nSlots)(RegInit(0.U(4)))
    val sAxiStartSlice   = Seq.fill(nSlots)(RegInit(0.U(4)))
    val sWrCursor        = Seq.fill(nSlots)(RegInit(0.U(4)))
    val sRunStart        = Seq.fill(nSlots)(RegInit(0.U(4)))
    val sRunEnd          = Seq.fill(nSlots)(RegInit(0.U(4)))
    val sSingleBeatAxi   = Seq.fill(nSlots)(RegInit(false.B))
    val sAwDone          = Seq.fill(nSlots)(RegInit(false.B))
    val sWDone           = Seq.fill(nSlots)(RegInit(false.B))
    val sLineBuf         = Seq.fill(nSlots)(Seq.fill(8)(RegInit(0.U(64))))
    val sBeBuf           = Seq.fill(nSlots)(Seq.fill(8)(RegInit(0.U(8))))
    // Separate buffer for atomic R beats arriving after AW handshake before WLAST finishes
    val sAtomicRTemp     = Option.when(parameter.axi5Atomic)(
      Seq.fill(nSlots)(Seq.fill(atomicMaxRBeats)(RegInit(0.U(axiBits))))
    )
    val sAtomicRTempMask = Option.when(parameter.axi5Atomic)(
      Seq.fill(nSlots)(RegInit(0.B(atomicMaxRBeats)))
    )

    // -------------------------------------------------------------------------
    // AXI5 AWAKEUP Sideband Controller (registered >=1-cycle pre-wake lead)
    // -------------------------------------------------------------------------
    val wCnt             = RegInit(0.U(4))
    val awakeupReg       = RegInit(false.B)
    val awakeupPrevReg   = RegInit(false.B)
    val axiWantWake      =
      (0 until nSlots).map(s => (sState(s) === stRdSendAr) | (sState(s) === stWrAxiPrep) | (sState(s) === stWrAxiSend)).reduce(_ | _) |
      (wCnt =/= 0.U(4))
    if parameter.axi5Wakeup then
      awakeupReg     := axiWantWake
      awakeupPrevReg := awakeupReg
      io.axi5.get.awakeup.get := awakeupReg
    val wakeupReady: Referable[Bool] = if parameter.axi5Wakeup then (awakeupReg & awakeupPrevReg) else true.B

    // -------------------------------------------------------------------------
    // AMBA 5 CHI-E Link Layer FSM (Race-Free Coordinated TX/RX per CHI-E Sec 13.6.3)
    // -------------------------------------------------------------------------
    val txStateReg    = RegInit(sStop)
    val txReqActReg   = RegInit(false.B)
    val txSActReg     = RegInit(false.B)

    val txRspCredReg  = RegInit(0.U(5))
    val txDatCredReg  = RegInit(0.U(5))
    val txRspFlitVReg = RegInit(false.B)
    val txRspFlitReg  = RegInit(0.U(p.rspFlitBits))
    val txDatFlitVReg = RegInit(false.B)
    val txDatFlitReg  = RegInit(0.U(p.datFlitBits))

    val rxStateReg      = RegInit(sStop)
    val rxAckReg        = RegInit(false.B)
    val rxReqCredOutReg = RegInit(0.U(5))
    val rxDatCredOutReg = RegInit(0.U(5))
    val rxReqLcrdvReg   = RegInit(false.B)
    val rxDatLcrdvReg   = RegInit(false.B)

    val anySlotActive = sState.map(_ =/= stIdle).reduce(_ | _)
    val hasPending    = anySlotActive | (rxReqCnt =/= 0.U(5))
    val allTxCredZero = (txRspCredReg === 0.U(5)) & (txDatCredReg === 0.U(5))
    val anyTxFlitV    = txRspFlitVReg | txDatFlitVReg
    val wakeIdle      = if parameter.axi5Wakeup then !awakeupReg else true.B
    io.idle := !hasPending & !anyTxFlitV & wakeIdle

    val txRspIssueNormal = Wire(Bool())
    val txDatIssueNormal = Wire(Bool())
    val txRspIssueReturn = (txStateReg === sDeac) & io.chi.rxLinkActiveAck & (txRspCredReg =/= 0.U(5))
    val txDatIssueReturn = (txStateReg === sDeac) & io.chi.rxLinkActiveAck & (txDatCredReg =/= 0.U(5))
    val anyTxIssue = txRspIssueNormal | txDatIssueNormal | txRspIssueReturn | txDatIssueReturn

    // Coordinate TX & RX Link FSMs symmetrically to prevent NO_RACE violations
    val rxInActOrRun = (rxStateReg === sAct) | (rxStateReg === sRun)
    val txWantUp     = io.txEnable | hasPending | io.chi.txLinkActiveReq | rxInActOrRun

    // TX Link FSM (SN-F -> ICN: chi.rxLinkActiveReq / chi.rxLinkActiveAck / chi.rxSActive)
    when(txStateReg === sStop) {
      when(txWantUp & !io.chi.rxLinkActiveAck & (rxStateReg =/= sDeac)) {
        txStateReg  := sAct
        txReqActReg := true.B
      }
    }.otherwise {
      when(txStateReg === sAct) {
        when(io.chi.rxLinkActiveAck) {
          txStateReg := sRun
        }
      }.otherwise {
        when(txStateReg === sRun) {
          when(!txWantUp & !anyTxIssue & !anyTxFlitV) {
            txStateReg  := sDeac
            txReqActReg := false.B
          }
        }.otherwise {
          when(!io.chi.rxLinkActiveAck & allTxCredZero & !anyTxFlitV) {
            txStateReg := sStop
          }
        }
      }
    }
    txSActReg := io.txEnable | hasPending | anyTxFlitV | (txStateReg =/= sStop) |
      io.chi.txSActive | io.chi.txReq.flitPend | io.chi.txDat.flitPend

    io.chi.rxLinkActiveReq := txReqActReg
    io.chi.rxSActive       := txSActReg

    // RX Link FSM (ICN -> SN-F: chi.txLinkActiveReq / chi.txLinkActiveAck)
    val rxReqUnpacked   = ChiEFlitCodec.unpackReq(p, io.chi.txReq.flit)
    val rxReqCanConsume = io.chi.txReq.flitV & (rxReqCredOutReg =/= 0.U(5))
    val rxReqIsDrop     = (rxReqUnpacked.opcode === ChiEReqOp.ReqLCrdReturn.U(7)) |
      (rxReqUnpacked.opcode === ChiEReqOp.PrefetchTgt.U(7))
    val rxReqAccepted   = rxReqCanConsume & !rxReqIsDrop
    val rxReqBypass     = Wire(Bool())
    val rxReqPush       = rxReqAccepted & !rxReqBypass
    val rxDatCanConsume = io.chi.txDat.flitV & (rxDatCredOutReg =/= 0.U(5))

    val rxReqPop       = Wire(Bool())
    val rxReqCntAfter  = subW(5, addW(5, rxReqCnt, rxReqPush.?(1.U(5), 0.U(5))), rxReqPop.?(1.U(5), 0.U(5)))
    val rxReqCredAfter = rxReqCanConsume.?(subW(5, rxReqCredOutReg, 1.U(5)), rxReqCredOutReg)
    val rxDatCredAfter = rxDatCanConsume.?(subW(5, rxDatCredOutReg, 1.U(5)), rxDatCredOutReg)
    val rxGrantEnable  = (rxStateReg === sRun) & io.chi.txLinkActiveReq & (txStateReg === sRun)
    val rxReqGrant     = rxGrantEnable & (addW(5, rxReqCredAfter, rxReqCntAfter) < maxRxCred)
    val rxDatGrant     = rxGrantEnable & (rxDatCredAfter < maxRxCred)
    val rxCanActivate  = io.chi.txLinkActiveReq & (txStateReg =/= sDeac) & !((txStateReg === sStop) & io.chi.rxLinkActiveAck)
    val rxCanStop      = (rxReqCredAfter === 0.U(5)) & (rxDatCredAfter === 0.U(5)) &
      !rxReqLcrdvReg & !rxDatLcrdvReg & ((txStateReg === sDeac) | (txStateReg === sStop)) & !io.chi.txLinkActiveReq

    when(rxStateReg === sStop) {
      rxReqLcrdvReg := false.B
      rxDatLcrdvReg := false.B
      when(rxCanActivate) {
        rxStateReg := sAct
        rxAckReg   := true.B
      }
    }.otherwise {
      when(rxStateReg === sAct) {
        rxReqLcrdvReg := false.B
        rxDatLcrdvReg := false.B
        rxStateReg    := io.chi.txLinkActiveReq.?(sRun, sDeac)
      }.otherwise {
        when(rxStateReg === sRun) {
          rxReqLcrdvReg   := rxReqGrant
          rxDatLcrdvReg   := rxDatGrant
          rxReqCredOutReg := rxReqGrant.?(addW(5, rxReqCredAfter, 1.U(5)), rxReqCredAfter)
          rxDatCredOutReg := rxDatGrant.?(addW(5, rxDatCredAfter, 1.U(5)), rxDatCredAfter)
          when(!io.chi.txLinkActiveReq) {
            rxStateReg := sDeac
          }
        }.otherwise {
          rxReqLcrdvReg   := false.B
          rxDatLcrdvReg   := false.B
          rxReqCredOutReg := rxReqCredAfter
          rxDatCredOutReg := rxDatCredAfter
          when(rxCanStop) {
            rxStateReg := sStop
            rxAckReg   := false.B
          }
        }
      }
    }

    io.chi.txLinkActiveAck := rxAckReg
    io.chi.txReq.lcrdv     := rxReqLcrdvReg
    io.chi.txDat.lcrdv     := rxDatLcrdvReg

    // -------------------------------------------------------------------------
    // RX REQ FIFO Push / Pop -> Unified Slot Allocation (with same-64B-line hazard check)
    // -------------------------------------------------------------------------
    val headOp     = Wire(UInt(7)); headOp := rxFifoOp(0)
    val headAddr   = Wire(UInt(p.addrBits)); headAddr := rxFifoAddr(0)
    val headSize   = Wire(UInt(3)); headSize := rxFifoSize(0)
    val headSrcId  = Wire(UInt(p.nodeIdBits)); headSrcId := rxFifoSrcId(0)
    val headTxnId  = Wire(UInt(p.txnIdBits)); headTxnId := rxFifoTxnId(0)
    val headRetNid = Wire(UInt(p.nodeIdBits)); headRetNid := rxFifoRetNid(0)
    val headRetTxn = Wire(UInt(p.txnIdBits)); headRetTxn := rxFifoRetTxn(0)
    val headOrder  = Wire(UInt(2)); headOrder := rxFifoOrder(0)
    val headMemAt  = Wire(UInt(4)); headMemAt := rxFifoMemAt(0)
    val headNs     = Wire(Bool()); headNs := rxFifoNs(0)
    val headQos    = Wire(UInt(4)); headQos := rxFifoQos(0)
    val headTrace  = Wire(Bool()); headTrace := rxFifoTrace(0)
    val headRsvdc  = Option.when(p.reqRsvdcBits > 0) {
      val w = Wire(UInt(p.reqRsvdcBits)); w := rxFifoRsvdc.get(0); w
    }
    for i <- 1 until fifoDepth do
      when(rxReqHead === i.U(fifoPtrBits)) {
        headOp     := rxFifoOp(i)
        headAddr   := rxFifoAddr(i)
        headSize   := rxFifoSize(i)
        headSrcId  := rxFifoSrcId(i)
        headTxnId  := rxFifoTxnId(i)
        headRetNid := rxFifoRetNid(i)
        headRetTxn := rxFifoRetTxn(i)
        headOrder  := rxFifoOrder(i)
        headMemAt  := rxFifoMemAt(i)
        headNs     := rxFifoNs(i)
        headQos    := rxFifoQos(i)
        headTrace  := rxFifoTrace(i)
        headRsvdc.foreach(_ := rxFifoRsvdc.get(i))
      }

    val slotFree    = sState.map(_ === stIdle)
    val anySlotFree = slotFree.reduce(_ | _)
    val freeSlot = slotFree.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(slotBits)) {
      case (pSlot, (f, idx)) => f.?(idx.U(slotBits), pSlot)
    }

    val headLineHazard = (0 until nSlots).map(s =>
      (sState(s) =/= stIdle) & (sAddr(s).asBits.bits(p.addrBits - 1, 6) === headAddr.asBits.bits(p.addrBits - 1, 6))
    ).reduce(_ | _)
    val directLineHazard = (0 until nSlots).map(s =>
      (sState(s) =/= stIdle) & (sAddr(s).asBits.bits(p.addrBits - 1, 6) === rxReqUnpacked.addr.asBits.bits(p.addrBits - 1, 6))
    ).reduce(_ | _)

    rxReqBypass := (rxReqCnt === 0.U(5)) & rxReqAccepted & anySlotFree & !directLineHazard
    rxReqPop    := (rxReqCnt =/= 0.U(5)) & anySlotFree & !headLineHazard

    when(rxReqPush) {
      for i <- 0 until fifoDepth do
        when(rxReqTail === i.U(fifoPtrBits)) {
          rxFifoOp(i)     := rxReqUnpacked.opcode
          rxFifoAddr(i)   := rxReqUnpacked.addr
          rxFifoSize(i)   := rxReqUnpacked.size
          rxFifoSrcId(i)  := rxReqUnpacked.srcId
          rxFifoTxnId(i)  := rxReqUnpacked.txnId
          rxFifoRetNid(i) := rxReqUnpacked.returnNid
          rxFifoRetTxn(i) := rxReqUnpacked.returnTxnId
          rxFifoOrder(i)  := rxReqUnpacked.order
          rxFifoMemAt(i)  := rxReqUnpacked.memAttr
          rxFifoNs(i)     := rxReqUnpacked.ns
          rxFifoQos(i)    := rxReqUnpacked.qos
          rxFifoTrace(i)  := rxReqUnpacked.traceTag
          rxFifoRsvdc.foreach(_(i) := rxReqUnpacked.rsvdc.get)
        }
      rxReqTail := incMod(fifoPtrBits, rxReqTail, fifoDepth)
    }
    when(rxReqPop) {
      rxReqHead := incMod(fifoPtrBits, rxReqHead, fifoDepth)
    }
    rxReqCnt := rxReqCntAfter

    val slotAllocFire = rxReqPop | rxReqBypass
    val allocOp       = rxReqPop.?(headOp, rxReqUnpacked.opcode)
    val allocAddr     = rxReqPop.?(headAddr, rxReqUnpacked.addr)
    val allocSize     = rxReqPop.?(headSize, rxReqUnpacked.size)
    val allocSrcId    = rxReqPop.?(headSrcId, rxReqUnpacked.srcId)
    val allocTxnId    = rxReqPop.?(headTxnId, rxReqUnpacked.txnId)
    val allocRetNid   = rxReqPop.?(headRetNid, rxReqUnpacked.returnNid)
    val allocRetTxn   = rxReqPop.?(headRetTxn, rxReqUnpacked.returnTxnId)
    val allocOrder    = rxReqPop.?(headOrder, rxReqUnpacked.order)
    val allocMemAt    = rxReqPop.?(headMemAt, rxReqUnpacked.memAttr)
    val allocNs       = rxReqPop.?(headNs, rxReqUnpacked.ns)
    val allocQos      = rxReqPop.?(headQos, rxReqUnpacked.qos)
    val allocTrace    = rxReqPop.?(headTrace, rxReqUnpacked.traceTag)
    val allocRsvdc    = Option.when(p.reqRsvdcBits > 0)(rxReqPop.?(headRsvdc.get, rxReqUnpacked.rsvdc.get))

    when(slotAllocFire) {
      val isRdSep  = allocOp === ChiEReqOp.ReadNoSnpSep.U(7)
      val isRd     = (allocOp === ChiEReqOp.ReadNoSnp.U(7)) | isRdSep
      val isWrFull = allocOp === ChiEReqOp.WriteNoSnpFull.U(7)
      val isWrPtl  = allocOp === ChiEReqOp.WriteNoSnpPtl.U(7)
      val isWr     = isWrFull | isWrPtl
      val isAtSt   = if parameter.axi5Atomic then
        (allocOp >= ChiEReqOp.AtomicStoreAdd.U(7)) & (allocOp <= ChiEReqOp.AtomicStoreUMin.U(7)) & (allocSize <= 3.U(3))
      else false.B
      val isAtLd   = if parameter.axi5Atomic then
        (allocOp >= ChiEReqOp.AtomicLoadAdd.U(7)) & (allocOp <= ChiEReqOp.AtomicLoadUMin.U(7)) & (allocSize <= 3.U(3))
      else false.B
      val isAtSwp  = if parameter.axi5Atomic then
        (allocOp === ChiEReqOp.AtomicSwap.U(7)) & (allocSize <= 3.U(3))
      else false.B
      val isAtCmp  = if parameter.axi5Atomic then
        (allocOp === ChiEReqOp.AtomicCompare.U(7)) & (allocSize >= 1.U(3)) & (allocSize <= 5.U(3))
      else false.B
      val isAtomic = isAtSt | isAtLd | isAtSwp | isAtCmp
      val atHasR   = isAtLd | isAtSwp | isAtCmp
      val atAtop: Referable[UInt] =
        isAtSt.?(
          (2.B(3) ## allocOp.asBits.bits(2, 0)).asUInt,
          isAtLd.?(
            (4.B(3) ## allocOp.asBits.bits(2, 0)).asUInt,
            isAtSwp.?(Axi5Atop.Swap.U(6), isAtCmp.?(Axi5Atop.Compare.U(6), 0.U(6)))
          )
        )

      // Compute exact ARM IHI 0022H.c / L AWBURST/AWSIZE/AWLEN for AtomicCompare & St/Ld/Swap:
      // - Single-beat (allocSize <= axiSizeLog): AWLEN=0, AWSIZE=allocSize, AWBURST=cmpUpper ? WRAP : INCR
      // - Multi-beat  (allocSize >  axiSizeLog): full-bus AWSIZE=axiSizeLog, AWLEN=(1<<(allocSize-axiSizeLog))-1
      val cmpUpper = Wire(Bool())
      cmpUpper := false.B
      for sz <- 1 to 5 do
        when(allocSize === sz.U(3)) { cmpUpper := allocAddr.asBits.bit(sz - 1) }
      val cmpSingle = allocSize <= axiSizeLog.U(3)
      val cmpMultiLen = Wire(UInt(8))
      cmpMultiLen := 0.U(8)
      for sz <- (axiSizeLog + 1) to 5 do
        when(allocSize === sz.U(3)) { cmpMultiLen := ((1 << (sz - axiSizeLog)) - 1).U(8) }

      val cmpAwSize  = cmpSingle.?(allocSize, axiSizeLog.U(3))
      val cmpAwLen   = cmpSingle.?(0.U(8), cmpMultiLen)
      val cmpAwBurst = cmpUpper.?(2.U(2), 1.U(2))

      val atAwSize   = isAtCmp.?(cmpAwSize, allocSize)
      val atAwLen    = isAtCmp.?(cmpAwLen, 0.U(8))
      val atAwBurst  = isAtCmp.?(cmpAwBurst, 1.U(2))
      val atRStart   = if axiLineBeats == 1 then 0.U(4) else
        (0.B(4 - axiBeatBits) ## allocAddr.asBits.bits(5, axiSizeLog)).asUInt

      val earlyOk  = parameter.enableEarlyWriteAck.B & allocMemAt.asBits.bit(0)
      for s <- 0 until nSlots do
        when(freeSlot === s.U(slotBits)) {
          sIsWr(s)            := isWr | isAtomic
          sIsWrFull(s)        := isWrFull
          sIsReadSep(s)       := isRdSep
          sIsAtomic(s)        := isAtomic
          sAtomicHasR(s)      := atHasR
          sAwAtop(s)          := atAtop
          sAtomicAwSize(s)    := atAwSize
          sAtomicAwLen(s)     := atAwLen
          sAtomicAwBurst(s)   := atAwBurst
          sAddr(s)            := allocAddr
          sSize(s)            := allocSize
          sSrcId(s)           := allocSrcId
          sTxnId(s)           := allocTxnId
          sReturnNid(s)       := allocRetNid
          sReturnTxnId(s)     := allocRetTxn
          sMemAttr(s)         := allocMemAt
          sNs(s)              := allocNs
          sQos(s)             := allocQos
          sTraceTag(s)        := allocTrace
          sRsvdc.foreach(_(s) := allocRsvdc.get)
          sNeedReadReceipt(s) := isRd & (allocOrder =/= ChiEOrder.NoOrder.U(2))
          sBeat0Ready(s)      := false.B
          sBeat0Sent(s)       := false.B
          sEarlyComp(s)       := isWr & !isAtomic & earlyOk
          sDbidSent(s)        := false.B
          sAxiBDone(s)        := false.B
          sAxiRDone(s)        := false.B
          sAxiRBeat(s)        := 0.U(2)
          sErr(s)             := !(isRd | isWr | isAtomic)
          sPoisonErr(s)       := false.B
          sPoisonBuf(s)       := 0.B(8)
          sWrBeatMask(s)      := 0.B(chiLineBeats)
          sChiBeat(s)         := 0.U(chiBeatBits)
          sAxiBeat(s)         := 0.U(4)
          sAxiStartSlice(s)   := atHasR.?(atRStart, 0.U(4))
          sWrCursor(s)        := 0.U(4)
          sRunStart(s)        := 0.U(4)
          sRunEnd(s)          := 0.U(4)
          sSingleBeatAxi(s)   := false.B
          sAwDone(s)          := false.B
          sWDone(s)           := false.B
          for k <- 0 until 8 do { sLineBuf(s)(k) := 0.U(64); sBeBuf(s)(k) := 0.U(8) }
          sAtomicRTempMask.foreach(_(s) := 0.B(atomicMaxRBeats))
          sState(s) := isRd.?(stRdSendAr, (isWr | isAtomic).?(stWrSendDbid, stWrSendComp))
        }
    }

    // -------------------------------------------------------------------------
    // RX DAT Capture (NonCopyBackWrData 0x03 & WriteDataCancel 0x07 by DBID = slot index)
    // -------------------------------------------------------------------------
    val rxDatUnpacked = ChiEFlitCodec.unpackDat(p, io.chi.txDat.flit)
    val rxDatIsWr     = rxDatCanConsume & (rxDatUnpacked.opcode === ChiEDatOp.NonCopyBackWrData.U(4))
    val rxDatIsCancel = rxDatCanConsume & (rxDatUnpacked.opcode === ChiEDatOp.WriteDataCancel.U(4))
    val rxDatPoison   = rxDatUnpacked.respErr === ChiEResp.ErrDERR.U(2)

    val wrDatNextMask = (0 until nSlots).map { s =>
      val incomingMask = (0 until chiLineBeats).reverse.map(b =>
        (rxDatUnpacked.dataId === dataIdForBeat(b, chiDataBits).U(2)).asBits).reduce(_ ## _)
      sWrBeatMask(s) | incomingMask
    }
    val wrDatExpectedMask = (0 until nSlots).map { s =>
      val isSingleChi = sSize(s) <= chiSizeLog.U(3)
      val singleBit = (0 until chiLineBeats).reverse.map(b =>
        (dataIdForAddr(sAddr(s), chiDataBits) === dataIdForBeat(b, chiDataBits).U(2)).asBits).reduce(_ ## _)
      val isHalf128 = if chiDataBits == 128 then (sSize(s) === 5.U(3)) else false.B
      val halfMask128 = if chiDataBits == 128 then
        sAddr(s).asBits.bit(5).?(0xc.B(4), 0x3.B(4))
      else ((1 << chiLineBeats) - 1).B(chiLineBeats)
      isSingleChi.?(singleBit, isHalf128.?(halfMask128, ((1 << chiLineBeats) - 1).B(chiLineBeats)))
    }
    val wrDatComplete = (0 until nSlots).map { s =>
      (wrDatNextMask(s) & wrDatExpectedMask(s)) === wrDatExpectedMask(s)
    }

    for s <- 0 until nSlots do
      val dbidHit = (rxDatIsWr | rxDatIsCancel) & (rxDatUnpacked.txnId === s.U(p.txnIdBits))
      when((sState(s) === stWrWaitDat) & dbidHit) {
        when(rxDatIsWr) {
          for b <- 0 until chiLineBeats do
            when(rxDatUnpacked.dataId === dataIdForBeat(b, chiDataBits).U(2)) {
              for w <- 0 until chiWordsPerBeat do
                sLineBuf(s)(b * chiWordsPerBeat + w) := rxDatUnpacked.data.asBits.bits(w * 64 + 63, w * 64).asUInt
                sBeBuf(s)(b * chiWordsPerBeat + w)   := rxDatUnpacked.be.asBits.bits(w * 8 + 7, w * 8).asUInt
              if parameter.axi5Poison then
                val beatWordMask = (((1 << chiWordsPerBeat) - 1) << (b * chiWordsPerBeat)).B(8)
                sPoisonBuf(s) := rxDatPoison.?(sPoisonBuf(s) | beatWordMask, sPoisonBuf(s) & ~beatWordMask)
            }
        }
        sWrBeatMask(s) := wrDatNextMask(s)

        when(wrDatComplete(s)) {
          when(rxDatIsCancel) {
            sAxiBDone(s) := true.B
            sAxiRDone(s) := true.B
            sState(s)    := sAtomicHasR(s).?(stRdSendDat, sEarlyComp(s).?(stIdle, stWrSendComp))
          }.otherwise {
            when(sIsAtomic(s)) {
              sRunStart(s)      := 0.U(4)
              sRunEnd(s)        := sAtomicAwLen(s).asBits.bits(3, 0).asUInt
              sAxiBeat(s)       := 0.U(4)
              sSingleBeatAxi(s) := sAtomicAwLen(s) === 0.U(8)
              sAwDone(s)        := false.B
              sWDone(s)         := false.B
              sState(s)         := stWrAxiSend
            }.otherwise {
              when(sIsWrFull(s) & (sSize(s) === 6.U(3))) {
                sRunStart(s)      := 0.U(4)
                sRunEnd(s)        := (axiLineBeats - 1).U(4)
                sAxiBeat(s)       := 0.U(4)
                sSingleBeatAxi(s) := false.B
                sAwDone(s)        := false.B
                sWDone(s)         := false.B
                sState(s)         := stWrAxiSend
              }.otherwise {
                sWrCursor(s) := 0.U(4)
                sState(s)    := stWrAxiPrep
              }
            }
          }
        }
      }

    // -------------------------------------------------------------------------
    // WR_AXI_PREP: Contiguous Strobe Run Splitter for Partial Writes
    // -------------------------------------------------------------------------
    for s <- 0 until nSlots do
      when(sState(s) === stWrAxiPrep) {
        val isSingleAxi = sSize(s) <= axiSizeLog.U(3)
        val addrSlice = if axiLineBeats == 1 then 0.U(4) else
          (0.B(4 - axiBeatBits) ## sAddr(s).asBits.bits(5, axiSizeLog)).asUInt
        val singleMask = singleBeatStrbMask(sAddr(s), sSize(s))

        val beatNonZero = (0 until axiLineBeats).map { b =>
          val rawStrb = (0 until axiWords).reverse.map(w => sBeBuf(s)(b * axiWords + w).asBits).reduce(_ ## _).asUInt
          val effStrb = isSingleAxi.?((rawStrb.asBits & singleMask.asBits).asUInt, rawStrb)
          val strbB = effStrb =/= 0.U(axiBytes)
          val inWin = if axiLineBeats == 1 then true.B else
            val in32 = (sSize(s) === 5.U(3)) &
              (if b < axiLineBeats / 2 then !sAddr(s).asBits.bit(5) else sAddr(s).asBits.bit(5))
            val inSingle = isSingleAxi & (addrSlice === b.U(4))
            (sSize(s) === 6.U(3)) | in32 | inSingle
          strbB & inWin
        }

        val eligMask = (0 until axiLineBeats).map(b => beatNonZero(b) & (b.U(4) >= sWrCursor(s)))
        val anyElig  = eligMask.reduce(_ | _)
        val runStart = eligMask.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(4)) {
          case (acc, (e, idx)) => e.?(idx.U(4), acc)
        }
        val runEnd = Wire(UInt(4)); runEnd := runStart
        for startIdx <- 0 until axiLineBeats do
          when(runStart === startIdx.U(4)) {
            var allPrevActive: Referable[Bool] = true.B
            var endIdx: Referable[UInt] = startIdx.U(4)
            for j <- (startIdx + 1) until axiLineBeats do
              allPrevActive = allPrevActive & beatNonZero(j)
              endIdx = allPrevActive.?(j.U(4), endIdx)
            runEnd := endIdx
          }

        when(!anyElig) {
          sAxiBDone(s) := true.B
          sState(s)    := sEarlyComp(s).?(stIdle, stWrSendComp)
        }.otherwise {
          sSingleBeatAxi(s) := isSingleAxi
          sRunStart(s)      := isSingleAxi.?(addrSlice, runStart)
          sRunEnd(s)        := isSingleAxi.?(addrSlice, runEnd)
          sAxiBeat(s)       := isSingleAxi.?(addrSlice, runStart)
          sAwDone(s)        := false.B
          sWDone(s)         := false.B
          sState(s)         := stWrAxiSend
        }
      }

    // -------------------------------------------------------------------------
    // AXI AR Channel (multi-slot non-blocking concurrent reads, stall-locked)
    // -------------------------------------------------------------------------
    val arLock      = RegInit(false.B)
    val arLockSlot  = RegInit(0.U(slotBits))
    val arRr        = RegInit(0.U(slotBits))
    val arCands     = (0 until nSlots).map(s => sState(s) === stRdSendAr)
    val arLockValid = (0 until nSlots).map(s => (arLockSlot === s.U(slotBits)) & arCands(s)).reduce(_ | _)
    val arSlot      = arLock.?(arLockSlot, DitDahA1MemoryArbiter.select(arCands, arRr))
    val arValid     = wakeupReady & arLock.?(arLockValid, arCands.reduce(_ | _))

    val arAddrChi = Wire(UInt(p.addrBits)); arAddrChi := sAddr(0)
    val arSizeChi = Wire(UInt(3)); arSizeChi := sSize(0)
    val arMemAttr = Wire(UInt(4)); arMemAttr := sMemAttr(0)
    val arNs      = Wire(Bool()); arNs := sNs(0)
    val arQos     = Wire(UInt(4)); arQos := sQos(0)
    val arRsvdc   = Option.when(p.reqRsvdcBits > 0) {
      val w = Wire(UInt(p.reqRsvdcBits)); w := sRsvdc.get(0); w
    }
    for s <- 1 until nSlots do
      when(arSlot === s.U(slotBits)) {
        arAddrChi := sAddr(s)
        arSizeChi := sSize(s)
        arMemAttr := sMemAttr(s)
        arNs      := sNs(s)
        arQos     := sQos(s)
        arRsvdc.foreach(_ := sRsvdc.get(s))
      }

    val arIsSingle = arSizeChi <= axiSizeLog.U(3)
    val arAlignedChi = Wire(UInt(p.addrBits))
    arAlignedChi := (arAddrChi.asBits.bits(p.addrBits - 1, 6) ## 0.B(6)).asUInt
    when(arSizeChi === 5.U(3)) {
      arAlignedChi := (arAddrChi.asBits.bits(p.addrBits - 1, 5) ## 0.B(5)).asUInt
    }
    when(arSizeChi === 4.U(3)) {
      arAlignedChi := (arAddrChi.asBits.bits(p.addrBits - 1, 4) ## 0.B(4)).asUInt
    }
    val arBurstLen = Wire(UInt(8))
    arBurstLen := (axiLineBeats - 1).U(8)
    for sz <- (axiSizeLog + 1) to 6 do
      when(arSizeChi === sz.U(3)) { arBurstLen := ((1 << (sz - axiSizeLog)) - 1).U(8) }

    val arStartSlice = if axiLineBeats == 1 then 0.U(4) else
      val rawSlice = (0.B(4 - axiBeatBits) ## arAddrChi.asBits.bits(5, axiSizeLog)).asUInt
      val alignedSlice = (0.B(4 - axiBeatBits) ## arAlignedChi.asBits.bits(5, axiSizeLog)).asUInt
      arIsSingle.?(rawSlice, alignedSlice)

    val arAddrOut  = mapAxiAddr(arIsSingle.?(arAddrChi, arAlignedChi))
    val arIdOut    =
      if parameter.axiIdBits > slotBits then (0.B(parameter.axiIdBits - slotBits) ## arSlot.asBits).asUInt
      else arSlot.asBits.bits(parameter.axiIdBits - 1, 0).asUInt
    val arLenOut   = arIsSingle.?(0.U(8), arBurstLen)
    val arSizeOut  = arIsSingle.?(arSizeChi, axiSizeLog.U(3))
    val arBurstOut = 1.U(2)
    val arCacheOut = mapMemAttrToAxiCache(arMemAttr)
    val arPrivOut  = arRsvdc.map(_.asBits.bit(0)).getOrElse(false.B)
    val arInstrOut = arRsvdc.map(_.asBits.bit(1)).getOrElse(false.B)
    val arProtOut  = (arInstrOut.asBits ## arNs.asBits ## arPrivOut.asBits).asUInt

    io.axi.foreach { a =>
      a.ar.valid      := arValid
      a.ar.bits.addr  := arAddrOut
      a.ar.bits.id    := arIdOut
      a.ar.bits.len   := arLenOut
      a.ar.bits.size  := arSizeOut
      a.ar.bits.burst := arBurstOut
      a.ar.bits.lock  := false.B
      a.ar.bits.cache := arCacheOut
      a.ar.bits.prot  := arProtOut
      a.ar.bits.qos   := arQos
      a.ar.bits.region.foreach(_ := 0.U(parameter.axiRegionBits))
    }
    io.axi5.foreach { a5 =>
      a5.ar.valid      := arValid
      a5.ar.bits.addr  := arAddrOut
      a5.ar.bits.id    := arIdOut
      a5.ar.bits.len   := arLenOut
      a5.ar.bits.size  := arSizeOut
      a5.ar.bits.burst := arBurstOut
      a5.ar.bits.lock  := false.B
      a5.ar.bits.cache := arCacheOut
      a5.ar.bits.prot  := arProtOut
      a5.ar.bits.qos   := arQos
      a5.ar.bits.region.foreach(_ := 0.U(parameter.axiRegionBits))
    }

    when(arValid) {
      when(axiArReady) {
        arLock := false.B
        arRr   := incMod(slotBits, arSlot, nSlots)
        for s <- 0 until nSlots do
          when(arSlot === s.U(slotBits)) {
            sAxiStartSlice(s) := arStartSlice
            sAxiBeat(s)       := 0.U(4)
            sState(s)         := stRdWaitR
          }
      }.otherwise {
        arLock     := true.B
        arLockSlot := arSlot
      }
    }

    // -------------------------------------------------------------------------
    // AXI R Channel (always-ready Class-2 sink, demuxed by RID; handles reads + atomic R)
    // -------------------------------------------------------------------------
    val earlyBeat0FireVec = Seq.fill(nSlots)(Wire(Bool()))
    for s <- 0 until nSlots do earlyBeat0FireVec(s) := false.B

    io.axi.foreach(_.r.ready := true.B)
    io.axi5.foreach(_.r.ready := true.B)

    val rBeatPoison = if parameter.axi5Poison then (axiRPoison =/= 0.U(axiPoisonBits)) else false.B

    when(axiRValid) {
      for s <- 0 until nSlots do
        val ridMatch = axiRId === s.U(parameter.axiIdBits)
        // Normal read R beat
        when((sState(s) === stRdWaitR) & ridMatch) {
          val targetSlice = addW(4, sAxiStartSlice(s), sAxiBeat(s))
          for b <- 0 until axiLineBeats do
            when(targetSlice === b.U(4)) {
              for w <- 0 until axiWords do
                sLineBuf(s)(b * axiWords + w) := axiRData.asBits.bits(w * 64 + 63, w * 64).asUInt
            }
          sErr(s)       := sErr(s) | axiRResp.asBits.bit(1)
          sPoisonErr(s) := sPoisonErr(s) | rBeatPoison
          if axiBits == 64 && chiDataBits == 256 then
            when(!axiRLast & (sSize(s) === 6.U(3)) & (targetSlice === 3.U(4))) {
              sBeat0Ready(s) := true.B
            }
          when(axiRLast) {
            val beat0Done = sBeat0Sent(s) | earlyBeat0FireVec(s)
            sAxiBeat(s)    := 0.U(4)
            sBeat0Ready(s) := false.B
            sChiBeat(s)    := (if chiLineBeats > 1 then beat0Done.?(1.U(chiBeatBits), 0.U(chiBeatBits)) else 0.U(chiBeatBits))
            sState(s)      := stRdSendDat
          }.otherwise {
            sAxiBeat(s) := addW(4, sAxiBeat(s), 1.U(4))
          }
        }
        // Atomic R beat arriving early (after AW handshake while W is still streaming)
        if parameter.axi5Atomic then
          when((sState(s) === stWrAxiSend) & sAtomicHasR(s) & sAwDone(s) & !sAxiRDone(s) & ridMatch) {
            for rb <- 0 until atomicMaxRBeats do
              when(sAxiRBeat(s) === rb.U(2)) {
                sAtomicRTemp.get(s)(rb) := axiRData
                sAtomicRTempMask.get(s) := sAtomicRTempMask.get(s) | (1 << rb).B(atomicMaxRBeats)
              }
            sErr(s)       := sErr(s) | axiRResp.asBits.bit(1)
            sPoisonErr(s) := sPoisonErr(s) | rBeatPoison
            when(axiRLast) {
              sAxiRDone(s) := true.B
            }.otherwise {
              sAxiRBeat(s) := addW(2, sAxiRBeat(s), 1.U(2))
            }
          }
          // Atomic R beat arriving in stAtomicWaitBR (W already completed; sErr merged with B below)
          when((sState(s) === stAtomicWaitBR) & !sAxiRDone(s) & ridMatch) {
            val targetSlice = addW(4, sAxiStartSlice(s), (0.B(2) ## sAxiRBeat(s).asBits).asUInt)
            for b <- 0 until axiLineBeats do
              when(targetSlice === b.U(4)) {
                for w <- 0 until axiWords do
                  sLineBuf(s)(b * axiWords + w) := axiRData.asBits.bits(w * 64 + 63, w * 64).asUInt
              }
            sPoisonErr(s) := sPoisonErr(s) | rBeatPoison
            when(axiRLast) {
              sAxiRDone(s) := true.B
            }.otherwise {
              sAxiRBeat(s) := addW(2, sAxiRBeat(s), 1.U(2))
            }
          }
    }

    // -------------------------------------------------------------------------
    // AXI AW / W Channels (multi-slot non-blocking writes + atomics + strict AW->W FIFO)
    // -------------------------------------------------------------------------
    val awLock      = RegInit(false.B)
    val awLockSlot  = RegInit(0.U(slotBits))
    val awRr        = RegInit(0.U(slotBits))
    // Drain prior W beats before issuing an atomic AW to avoid overlapping atomic/non-atomic W bursts
    val awCands     = (0 until nSlots).map { s =>
      val atomicDrainOk = if parameter.axi5Atomic then (!sIsAtomic(s) | (wCnt === 0.U(4))) else true.B
      (sState(s) === stWrAxiSend) & !sAwDone(s) & atomicDrainOk
    }
    val awLockValid = (0 until nSlots).map(s => (awLockSlot === s.U(slotBits)) & awCands(s)).reduce(_ | _)
    val awSlot      = awLock.?(awLockSlot, DitDahA1MemoryArbiter.select(awCands, awRr))
    val awValid     = wakeupReady & awLock.?(awLockValid, awCands.reduce(_ | _))

    val awAddrChi   = Wire(UInt(p.addrBits)); awAddrChi := sAddr(0)
    val awSizeChi   = Wire(UInt(3)); awSizeChi := sSize(0)
    val awMemAttr   = Wire(UInt(4)); awMemAttr := sMemAttr(0)
    val awNs        = Wire(Bool()); awNs := sNs(0)
    val awQos       = Wire(UInt(4)); awQos := sQos(0)
    val awRsvdc     = Option.when(p.reqRsvdcBits > 0) {
      val w = Wire(UInt(p.reqRsvdcBits)); w := sRsvdc.get(0); w
    }
    val awSingle    = Wire(Bool()); awSingle := sSingleBeatAxi(0)
    val awRunStart  = Wire(UInt(4)); awRunStart := sRunStart(0)
    val awRunEnd    = Wire(UInt(4)); awRunEnd := sRunEnd(0)
    val awIsAtomic  = Wire(Bool()); awIsAtomic := sIsAtomic(0)
    val awAtopVal   = Wire(UInt(6)); awAtopVal := sAwAtop(0)
    val awAtSize    = Wire(UInt(3)); awAtSize := sAtomicAwSize(0)
    val awAtLen     = Wire(UInt(8)); awAtLen := sAtomicAwLen(0)
    val awAtBurst   = Wire(UInt(2)); awAtBurst := sAtomicAwBurst(0)
    for s <- 1 until nSlots do
      when(awSlot === s.U(slotBits)) {
        awAddrChi  := sAddr(s)
        awSizeChi  := sSize(s)
        awMemAttr  := sMemAttr(s)
        awNs       := sNs(s)
        awQos      := sQos(s)
        awRsvdc.foreach(_ := sRsvdc.get(s))
        awSingle   := sSingleBeatAxi(s)
        awRunStart := sRunStart(s)
        awRunEnd   := sRunEnd(s)
        awIsAtomic := sIsAtomic(s)
        awAtopVal  := sAwAtop(s)
        awAtSize   := sAtomicAwSize(s)
        awAtLen    := sAtomicAwLen(s)
        awAtBurst  := sAtomicAwBurst(s)
      }

    val awSingleAlignedChi = alignToSize(awAddrChi, awSizeChi)
    val awIsCmp            = awAtopVal === Axi5Atop.Compare.U(6)
    val awCmpHalfSize      = subW(3, awSizeChi, 1.U(3))
    val awAtomicAlignedChi = alignToSize(awAddrChi, awIsCmp.?(awCmpHalfSize, awAtSize))
    val awRunAddrChi = if axiLineBeats == 1 then
      (awAddrChi.asBits.bits(p.addrBits - 1, 6) ## 0.B(6)).asUInt
    else
      (awAddrChi.asBits.bits(p.addrBits - 1, 6) ## awRunStart.asBits.bits(axiBeatBits - 1, 0) ## 0.B(axiSizeLog)).asUInt
    val awRunLen = (0.B(4) ## subW(4, awRunEnd, awRunStart).asBits).asUInt

    val awAddrOut  = mapAxiAddr(awIsAtomic.?(awAtomicAlignedChi, awSingle.?(awSingleAlignedChi, awRunAddrChi)))
    val awIdOut    =
      if parameter.axiIdBits > slotBits then (0.B(parameter.axiIdBits - slotBits) ## awSlot.asBits).asUInt
      else awSlot.asBits.bits(parameter.axiIdBits - 1, 0).asUInt
    val awLenOut   = awIsAtomic.?(awAtLen, awSingle.?(0.U(8), awRunLen))
    val awSizeOut  = awIsAtomic.?(awAtSize, awSingle.?(awSizeChi, axiSizeLog.U(3)))
    val awBurstOut = awIsAtomic.?(awAtBurst, 1.U(2))
    val rawAwCache = mapMemAttrToAxiCache(awMemAttr)
    // AXI5 forbids Device Bufferable (4'b0001) on atomic transactions; clamp to Device Non-Bufferable (4'b0000)
    val awCacheOut = (awIsAtomic & (rawAwCache === 1.U(4))).?(0.U(4), rawAwCache)
    val awPrivOut  = awRsvdc.map(_.asBits.bit(0)).getOrElse(false.B)
    val awProtOut  = (0.B(1) ## awNs.asBits ## awPrivOut.asBits).asUInt

    io.axi.foreach { a =>
      a.aw.valid      := awValid
      a.aw.bits.addr  := awAddrOut
      a.aw.bits.id    := awIdOut
      a.aw.bits.len   := awLenOut
      a.aw.bits.size  := awSizeOut
      a.aw.bits.burst := awBurstOut
      a.aw.bits.lock  := false.B
      a.aw.bits.cache := awCacheOut
      a.aw.bits.prot  := awProtOut
      a.aw.bits.qos   := awQos
      a.aw.bits.region.foreach(_ := 0.U(parameter.axiRegionBits))
    }
    io.axi5.foreach { a5 =>
      a5.aw.valid      := awValid
      a5.aw.bits.addr  := awAddrOut
      a5.aw.bits.id    := awIdOut
      a5.aw.bits.len   := awLenOut
      a5.aw.bits.size  := awSizeOut
      a5.aw.bits.burst := awBurstOut
      a5.aw.bits.lock  := false.B
      a5.aw.bits.cache := awCacheOut
      a5.aw.bits.prot  := awProtOut
      a5.aw.bits.qos   := awQos
      a5.aw.bits.region.foreach(_ := 0.U(parameter.axiRegionBits))
      a5.aw.bits.atop.foreach(_ := awAtopVal)
    }

    // Strict AW-ordered W FIFO: AW pushes slot, W streams beats in exact AW order
    val wFifo = Seq.fill(nSlots)(RegInit(0.U(slotBits)))
    val wHead = RegInit(0.U(slotBits))
    val wTail = RegInit(0.U(slotBits))

    val wCurSlot = Wire(UInt(slotBits)); wCurSlot := wFifo(0)
    for i <- 1 until nSlots do when(wHead === i.U(slotBits)) { wCurSlot := wFifo(i) }
    val wValid = wCnt =/= 0.U(4)

    val wCurBeat      = Wire(UInt(4)); wCurBeat := sAxiBeat(0)
    val wCurRunEnd    = Wire(UInt(4)); wCurRunEnd := sRunEnd(0)
    val wCurSingle    = Wire(Bool()); wCurSingle := sSingleBeatAxi(0)
    val wCurIsAtomic  = Wire(Bool()); wCurIsAtomic := sIsAtomic(0)
    val wCurAtSize    = Wire(UInt(3)); wCurAtSize := sAtomicAwSize(0)
    val wCurAtBurst   = Wire(UInt(2)); wCurAtBurst := sAtomicAwBurst(0)
    val wCurAddr      = Wire(UInt(p.addrBits)); wCurAddr := sAddr(0)
    val wCurSize      = Wire(UInt(3)); wCurSize := sSize(0)
    val wCurPoisonBuf = Wire(Bits(8)); wCurPoisonBuf := sPoisonBuf(0)
    val wCurLine = Seq.tabulate(8) { k =>
      val wd = Wire(UInt(64)); wd := sLineBuf(0)(k)
      for s <- 1 until nSlots do when(wCurSlot === s.U(slotBits)) { wd := sLineBuf(s)(k) }
      wd
    }
    val wCurBe = Seq.tabulate(8) { k =>
      val wb = Wire(UInt(8)); wb := sBeBuf(0)(k)
      for s <- 1 until nSlots do when(wCurSlot === s.U(slotBits)) { wb := sBeBuf(s)(k) }
      wb
    }
    for s <- 1 until nSlots do
      when(wCurSlot === s.U(slotBits)) {
        wCurBeat      := sAxiBeat(s)
        wCurRunEnd    := sRunEnd(s)
        wCurSingle    := sSingleBeatAxi(s)
        wCurIsAtomic  := sIsAtomic(s)
        wCurAtSize    := sAtomicAwSize(s)
        wCurAtBurst   := sAtomicAwBurst(s)
        wCurAddr      := sAddr(s)
        wCurSize      := sSize(s)
        wCurPoisonBuf := sPoisonBuf(s)
      }

    // Compute beat byte offset & AXI slice for atomic INCR/WRAP vs normal write beats.
    // Single-beat atomics (including single-beat AtomicCompare WRAP) use the full aligned container on Beat 0.
    val wCurBeat6 = 0.B(2) ## wCurBeat.asBits
    val wAtStepOff = Wire(UInt(6))
    wAtStepOff := wCurBeat6.asUInt
    for sz <- 1 to axiSizeLog do
      when(wCurAtSize === sz.U(3)) {
        val shifted = if sz >= 6 then 0.B(6) else (wCurBeat6.bits(5 - sz, 0) ## 0.B(sz))
        wAtStepOff := shifted.asUInt
      }
    val wAtBaseOff = wCurSingle.?(
      alignToSize(wCurAddr, wCurAtSize).asBits.bits(5, 0).asUInt,
      alignToSize(wCurAddr, subW(3, wCurSize, 1.U(3))).asBits.bits(5, 0).asUInt
    )
    val wAtRawOff  = addW(6, wAtBaseOff, wAtStepOff)
    val wAtWrapOff = Wire(UInt(6))
    wAtWrapOff := wAtRawOff
    for sz <- 1 to 5 do
      when(!wCurSingle & (wCurAtBurst === 2.U(2)) & (wCurSize === sz.U(3))) {
        val hi = wAtBaseOff.asBits.bits(5, sz)
        val lo = wAtRawOff.asBits.bits(sz - 1, 0)
        wAtWrapOff := (hi ## lo).asUInt
      }
    val wAtSlice = if axiLineBeats == 1 then 0.U(4) else
      (0.B(4 - axiBeatBits) ## wAtWrapOff.asBits.bits(5, axiSizeLog)).asUInt
    val wEffSlice = wCurIsAtomic.?(wAtSlice, wCurBeat)

    val wBeatData    = Wire(UInt(axiBits))
    val wBeatRawStrb = Wire(UInt(axiBytes))
    val wBeatPoison  = Wire(UInt(axiPoisonBits))
    wBeatData    := (0 until axiWords).reverse.map(w => wCurLine(w).asBits).reduce(_ ## _).asUInt
    wBeatRawStrb := (0 until axiWords).reverse.map(w => wCurBe(w).asBits).reduce(_ ## _).asUInt
    wBeatPoison  := wCurPoisonBuf.bits(axiPoisonBits - 1, 0).asUInt
    for b <- 1 until axiLineBeats do
      when(wEffSlice === b.U(4)) {
        wBeatData    := (0 until axiWords).reverse.map(w => wCurLine(b * axiWords + w).asBits).reduce(_ ## _).asUInt
        wBeatRawStrb := (0 until axiWords).reverse.map(w => wCurBe(b * axiWords + w).asBits).reduce(_ ## _).asUInt
        wBeatPoison  := wCurPoisonBuf.bits(b * axiWords + axiPoisonBits - 1, b * axiWords).asUInt
      }
    val wSingleMask     = singleBeatStrbMask(wCurAddr, wCurSize)
    val wAtomicExactStrb = singleBeatStrbMask((0.B(p.addrBits - 6) ## wAtWrapOff.asBits).asUInt, wCurAtSize)
    val wBeatStrb       = wCurIsAtomic.?(wAtomicExactStrb, wCurSingle.?((wBeatRawStrb.asBits & wSingleMask.asBits).asUInt, wBeatRawStrb))
    val wBeatLast       = wCurBeat === wCurRunEnd

    io.axi.foreach { a =>
      a.w.valid     := wValid
      a.w.bits.data := wBeatData
      a.w.bits.strb := wBeatStrb
      a.w.bits.last := wBeatLast
    }
    io.axi5.foreach { a5 =>
      a5.w.valid     := wValid
      a5.w.bits.data := wBeatData
      a5.w.bits.strb := wBeatStrb
      a5.w.bits.last := wBeatLast
      a5.w.bits.poison.foreach(_ := wBeatPoison)
    }

    val awFire    = awValid & axiAwReady
    val wFire     = wValid & axiWReady
    val wLastFire = wFire & wBeatLast

    when(awValid) {
      when(axiAwReady) {
        awLock := false.B
        awRr   := incMod(slotBits, awSlot, nSlots)
      }.otherwise {
        awLock     := true.B
        awLockSlot := awSlot
      }
    }

    when(awFire) {
      for i <- 0 until nSlots do when(wTail === i.U(slotBits)) { wFifo(i) := awSlot }
      wTail := incMod(slotBits, wTail, nSlots)
    }
    when(wLastFire) {
      wHead := incMod(slotBits, wHead, nSlots)
    }
    when(awFire & !wLastFire) { wCnt := addW(4, wCnt, 1.U(4)) }
    when(!awFire & wLastFire) { wCnt := subW(4, wCnt, 1.U(4)) }

    for s <- 0 until nSlots do
      val awHitS    = awFire & (awSlot === s.U(slotBits))
      val wHitS     = wFire & (wCurSlot === s.U(slotBits))
      val wLastHitS = wLastFire & (wCurSlot === s.U(slotBits))
      when(awHitS) { sAwDone(s) := true.B }
      when(wHitS) {
        when(wBeatLast) { sWDone(s) := true.B }
          .otherwise { sAxiBeat(s) := addW(4, sAxiBeat(s), 1.U(4)) }
      }
      when((sState(s) === stWrAxiSend) & (sAwDone(s) | awHitS) & (sWDone(s) | wLastHitS)) {
        if parameter.axi5Atomic then
          when(sAtomicHasR(s)) {
            // Copy any R beats that arrived early during stWrAxiSend into sLineBuf now that W is done
            val rHitNow = axiRValid & !sAxiRDone(s) & sAwDone(s) & (axiRId === s.U(parameter.axiIdBits))
            for rb <- 0 until atomicMaxRBeats do
              val fromTemp = sAtomicRTempMask.get(s).bit(rb)
              val fromLive = rHitNow & (sAxiRBeat(s) === rb.U(2))
              when(fromTemp | fromLive) {
                val targetSlice = addW(4, sAxiStartSlice(s), rb.U(4))
                val beatData = fromLive.?(axiRData, sAtomicRTemp.get(s)(rb))
                for b <- 0 until axiLineBeats do
                  when(targetSlice === b.U(4)) {
                    for w <- 0 until axiWords do
                      sLineBuf(s)(b * axiWords + w) := beatData.asBits.bits(w * 64 + 63, w * 64).asUInt
                  }
              }
            sState(s) := stAtomicWaitBR
          }.otherwise {
            sState(s) := stWrWaitB
          }
        else
          sState(s) := stWrWaitB
      }

    // -------------------------------------------------------------------------
    // AXI B Channel (always-ready Class-2 sink, demuxed by BID; handles writes + atomics)
    // -------------------------------------------------------------------------
    io.axi.foreach(_.b.ready := true.B)
    io.axi5.foreach(_.b.ready := true.B)

    when(axiBValid) {
      for s <- 0 until nSlots do
        val bidMatch = axiBId === s.U(parameter.axiIdBits)
        when((sState(s) === stWrWaitB) & bidMatch) {
          sErr(s) := sErr(s) | axiBResp.asBits.bit(1)
          val moreLinesPossible = !sIsAtomic(s) & !sSingleBeatAxi(s) & (sRunEnd(s) < (axiLineBeats - 1).U(4))
          when(moreLinesPossible) {
            sWrCursor(s) := addW(4, sRunEnd(s), 1.U(4))
            sState(s)    := stWrAxiPrep
          }.otherwise {
            sAxiBDone(s) := true.B
            sState(s)    := sEarlyComp(s).?(stIdle, stWrSendComp)
          }
        }
        if parameter.axi5Atomic then
          when((sState(s) === stAtomicWaitBR) & !sAxiBDone(s) & bidMatch) {
            sAxiBDone(s) := true.B
          }
    }

    // Merge R and B errors in one assignment and complete stAtomicWaitBR once both B and R (last) finish
    if parameter.axi5Atomic then
      for s <- 0 until nSlots do
        val rHitNow     = axiRValid & !sAxiRDone(s) & (axiRId === s.U(parameter.axiIdBits))
        val bHitNow     = axiBValid & !sAxiBDone(s) & (axiBId === s.U(parameter.axiIdBits))
        val rLastHitNow = rHitNow & axiRLast
        val rErrHit     = rHitNow & axiRResp.asBits.bit(1)
        val bErrHit     = bHitNow & axiBResp.asBits.bit(1)
        when((sState(s) === stAtomicWaitBR) & (rHitNow | bHitNow)) {
          sErr(s) := sErr(s) | rErrHit | bErrHit
        }
        when((sState(s) === stAtomicWaitBR) & (sAxiBDone(s) | bHitNow) & (sAxiRDone(s) | rLastHitNow)) {
          sChiBeat(s) := 0.U(chiBeatBits)
          sState(s)   := stRdSendDat
        }

    // -------------------------------------------------------------------------
    // CHI-E TX RSP (chi.rxRsp: ReadReceipt, DBIDResp / CompDBIDResp, Comp)
    // -------------------------------------------------------------------------
    val rspRr    = RegInit(0.U(slotBits))
    val rspCands = (0 until nSlots).map(s =>
      sNeedReadReceipt(s) | (sState(s) === stWrSendDbid) | (sState(s) === stWrSendComp))
    val rspAny  = rspCands.reduce(_ | _)
    val rspSlot = DitDahA1MemoryArbiter.select(rspCands, rspRr)
    txRspIssueNormal := (txStateReg === sRun) & io.chi.rxLinkActiveAck & rspAny & (txRspCredReg =/= 0.U(5))

    val rspIsRr      = Wire(Bool()); rspIsRr := sNeedReadReceipt(0)
    val rspIsDbid    = Wire(Bool()); rspIsDbid := sState(0) === stWrSendDbid
    val rspEarlyComp = Wire(Bool()); rspEarlyComp := sEarlyComp(0)
    val rspTgt       = Wire(UInt(p.nodeIdBits)); rspTgt := sSrcId(0)
    val rspTxn       = Wire(UInt(p.txnIdBits)); rspTxn := sTxnId(0)
    val rspErr       = Wire(Bool()); rspErr := sErr(0)
    val rspQos       = Wire(UInt(4)); rspQos := sQos(0)
    val rspTraceTag  = Wire(Bool()); rspTraceTag := sTraceTag(0)
    val rspDbidVal   = Wire(UInt(p.txnIdBits)); rspDbidVal := 0.U(p.txnIdBits)
    for s <- 1 until nSlots do
      when(rspSlot === s.U(slotBits)) {
        rspIsRr      := sNeedReadReceipt(s)
        rspIsDbid    := sState(s) === stWrSendDbid
        rspEarlyComp := sEarlyComp(s)
        rspTgt       := sSrcId(s)
        rspTxn       := sTxnId(s)
        rspErr       := sErr(s)
        rspQos       := sQos(s)
        rspTraceTag  := sTraceTag(s)
        rspDbidVal   := s.U(p.txnIdBits)
      }

    val rspOpcode = rspIsRr.?(
      ChiERspOp.ReadReceipt.U(5),
      rspIsDbid.?(
        rspEarlyComp.?(ChiERspOp.CompDBIDResp.U(5), ChiERspOp.DBIDResp.U(5)),
        ChiERspOp.Comp.U(5)
      )
    )
    val rspFlit = Wire(new ChiERspFlit(p))
    rspFlit.qos      := rspQos
    rspFlit.tgtId    := rspTgt
    rspFlit.srcId    := parameter.nodeId.U(p.nodeIdBits)
    rspFlit.txnId    := rspTxn
    rspFlit.opcode   := rspOpcode
    rspFlit.respErr  := (rspIsRr | rspIsDbid).?(ChiEResp.ErrOK.U(2), rspErr.?(ChiEResp.ErrNDERR.U(2), ChiEResp.ErrOK.U(2)))
    rspFlit.resp     := ChiEResp.CompI.U(3)
    rspFlit.fwdState := 0.U(3)
    rspFlit.cBusy    := 0.U(3)
    rspFlit.dbid     := rspIsRr.?(0.U(p.txnIdBits), rspDbidVal)
    rspFlit.pCrdType := 0.U(4)
    rspFlit.tagOp    := 0.U(2)
    rspFlit.traceTag := rspTraceTag
    val packedRspFlit = ChiEFlitCodec.packRsp(p, rspFlit)

    val txRspTake  = txRspIssueNormal | txRspIssueReturn
    val txRspLcrdv = io.chi.rxRsp.lcrdv
    txRspFlitVReg := txRspTake
    when(txRspIssueNormal) {
      txRspFlitReg := packedRspFlit
    }.otherwise {
      when(txRspIssueReturn) { txRspFlitReg := 0.U(p.rspFlitBits) }
    }
    txRspCredReg := subW(5, addW(5, txRspCredReg, txRspLcrdv.?(1.U(5), 0.U(5))), txRspTake.?(1.U(5), 0.U(5)))

    io.chi.rxRsp.flitPend := txRspTake
    io.chi.rxRsp.flitV    := txRspFlitVReg
    io.chi.rxRsp.flit     := txRspFlitReg

    when(txRspIssueNormal) {
      rspRr := incMod(slotBits, rspSlot, nSlots)
      for s <- 0 until nSlots do
        when(rspSlot === s.U(slotBits)) {
          when(sNeedReadReceipt(s)) {
            sNeedReadReceipt(s) := false.B
            when(sState(s) === stRdWaitRr) { sState(s) := stIdle }
          }.otherwise {
            when(sState(s) === stWrSendDbid) {
              sDbidSent(s) := true.B
              sState(s)    := stWrWaitDat
            }.otherwise {
              sState(s) := stIdle
            }
          }
        }
    }

    // -------------------------------------------------------------------------
    // CHI-E TX DAT (chi.rxDat: True DMT / Non-DMT CompData 0x04 & DataSepResp 0x0b)
    // -------------------------------------------------------------------------
    val datLock      = RegInit(false.B)
    val datLockSlot  = RegInit(0.U(slotBits))
    val datRr        = RegInit(0.U(slotBits))
    val datCands     = (0 until nSlots).map { s =>
      val earlyCand = if axiBits == 64 && chiDataBits == 256 then (sState(s) === stRdWaitR) & sBeat0Ready(s) & !sBeat0Sent(s) else false.B
      (sState(s) === stRdSendDat) | earlyCand
    }
    val datLockValid = (0 until nSlots).map(s => (datLockSlot === s.U(slotBits)) & datCands(s)).reduce(_ | _)
    val datAny       = datLock.?(datLockValid, datCands.reduce(_ | _))
    val datSlot      = datLock.?(datLockSlot, DitDahA1MemoryArbiter.select(datCands, datRr))
    txDatIssueNormal := (txStateReg === sRun) & io.chi.rxLinkActiveAck & datAny & (txDatCredReg =/= 0.U(5))

    val dCurIsEarly   = Wire(Bool()); dCurIsEarly := (sState(0) === stRdWaitR)
    val dCurBeat      = Wire(UInt(chiBeatBits)); dCurBeat := sChiBeat(0)
    val dCurAddr      = Wire(UInt(p.addrBits)); dCurAddr := sAddr(0)
    val dCurSize      = Wire(UInt(3)); dCurSize := sSize(0)
    val dCurIsRdSep   = Wire(Bool()); dCurIsRdSep := sIsReadSep(0)
    val dCurIsAtomic  = Wire(Bool()); dCurIsAtomic := sIsAtomic(0)
    val dCurSrcId     = Wire(UInt(p.nodeIdBits)); dCurSrcId := sSrcId(0)
    val dCurTxnId     = Wire(UInt(p.txnIdBits)); dCurTxnId := sTxnId(0)
    val dCurRetNid    = Wire(UInt(p.nodeIdBits)); dCurRetNid := sReturnNid(0)
    val dCurRetTxnId  = Wire(UInt(p.txnIdBits)); dCurRetTxnId := sReturnTxnId(0)
    val dCurErr       = Wire(Bool()); dCurErr := sErr(0)
    val dCurPoisonErr = Wire(Bool()); dCurPoisonErr := sPoisonErr(0)
    val dCurQos       = Wire(UInt(4)); dCurQos := sQos(0)
    val dCurTraceTag  = Wire(Bool()); dCurTraceTag := sTraceTag(0)
    val dCurLine = Seq.tabulate(8) { k =>
      val wd = Wire(UInt(64)); wd := sLineBuf(0)(k)
      for s <- 1 until nSlots do when(datSlot === s.U(slotBits)) { wd := sLineBuf(s)(k) }
      wd
    }
    for s <- 1 until nSlots do
      when(datSlot === s.U(slotBits)) {
        dCurIsEarly   := sState(s) === stRdWaitR
        dCurBeat      := sChiBeat(s)
        dCurAddr      := sAddr(s)
        dCurSize      := sSize(s)
        dCurIsRdSep   := sIsReadSep(s)
        dCurIsAtomic  := sIsAtomic(s)
        dCurSrcId     := sSrcId(s)
        dCurTxnId     := sTxnId(s)
        dCurRetNid    := sReturnNid(s)
        dCurRetTxnId  := sReturnTxnId(s)
        dCurErr       := sErr(s)
        dCurPoisonErr := sPoisonErr(s)
        dCurQos       := sQos(s)
        dCurTraceTag  := sTraceTag(s)
      }

    val dIsSingleChi = dCurIsAtomic | (dCurSize <= chiSizeLog.U(3))
    val dEffBeat     = dCurIsEarly.?(0.U(chiBeatBits), dIsSingleChi.?(beatIndexFromAddr(dCurAddr, chiDataBits, chiBeatBits), dCurBeat))
    val dIsLastBeat  = !dCurIsEarly & (dIsSingleChi | (dCurBeat === (chiLineBeats - 1).U(chiBeatBits)))
    val dDataId      = Wire(UInt(2))
    dDataId := dataIdForBeat(0, chiDataBits).U(2)
    val dPayload = Wire(UInt(chiDataBits))
    dPayload := (0 until chiWordsPerBeat).reverse.map(w => dCurLine(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until chiLineBeats do
      when(dEffBeat === b.U(chiBeatBits)) {
        dDataId  := dataIdForBeat(b, chiDataBits).U(2)
        dPayload := (0 until chiWordsPerBeat).reverse.map(w => dCurLine(b * chiWordsPerBeat + w).asBits).reduce(_ ## _).asUInt
      }

    val dIsDirectRn  = parameter.directResponder.B | dCurIsAtomic
    val dIsDmt       = p.enableDmt.B & !dIsDirectRn & (dCurRetNid =/= dCurSrcId)
    val dRespIsCompI = dCurIsRdSep | dIsDirectRn | !dIsDmt
    // Prioritize non-data error (NDERR) over data poison error (DERR)
    val dRespErr     = dCurErr.?(ChiEResp.ErrNDERR.U(2), dCurPoisonErr.?(ChiEResp.ErrDERR.U(2), ChiEResp.ErrOK.U(2)))
    val datFlit = Wire(new ChiEDatFlit(p))
    datFlit.qos        := dCurQos
    datFlit.tgtId      := dIsDmt.?(dCurRetNid, dCurSrcId)
    datFlit.srcId      := parameter.nodeId.U(p.nodeIdBits)
    datFlit.txnId      := dIsDmt.?(dCurRetTxnId, dCurTxnId)
    datFlit.homeNid    := dIsDirectRn.?(parameter.nodeId.U(p.nodeIdBits), dCurSrcId)
    datFlit.opcode     := dCurIsRdSep.?(ChiEDatOp.DataSepResp.U(4), ChiEDatOp.CompData.U(4))
    datFlit.respErr    := dRespErr
    datFlit.resp       := dRespIsCompI.?(ChiEResp.CompI.U(3), ChiEResp.CompUC.U(3))
    datFlit.dataSource := 0.U(4)
    datFlit.cBusy      := 0.U(3)
    datFlit.dbid       := dIsDmt.?(dCurTxnId, 0.U(p.txnIdBits))
    datFlit.ccid       := dCurAddr.asBits.bits(5, 4).asUInt
    datFlit.dataId     := dDataId
    datFlit.tagOp      := 0.U(2)
    datFlit.tag        := 0.U(p.tagBits)
    datFlit.tu         := 0.U(p.tuBits)
    datFlit.traceTag   := dCurTraceTag
    datFlit.be         := 0.U(p.beBits)
    datFlit.data       := dPayload
    val packedDatFlit = ChiEFlitCodec.packDat(p, datFlit)

    val txDatTake  = txDatIssueNormal | txDatIssueReturn
    val txDatLcrdv = io.chi.rxDat.lcrdv
    txDatFlitVReg := txDatTake
    when(txDatIssueNormal) {
      txDatFlitReg := packedDatFlit
    }.otherwise {
      when(txDatIssueReturn) { txDatFlitReg := 0.U(p.datFlitBits) }
    }
    txDatCredReg := subW(5, addW(5, txDatCredReg, txDatLcrdv.?(1.U(5), 0.U(5))), txDatTake.?(1.U(5), 0.U(5)))

    io.chi.rxDat.flitPend := txDatTake
    io.chi.rxDat.flitV    := txDatFlitVReg
    io.chi.rxDat.flit     := txDatFlitReg

    for s <- 0 until nSlots do
      earlyBeat0FireVec(s) := txDatIssueNormal & dCurIsEarly & (datSlot === s.U(slotBits))

    when(txDatIssueNormal) {
      when(dCurIsEarly) {
        datRr := incMod(slotBits, datSlot, nSlots)
        for s <- 0 until nSlots do
          when(datSlot === s.U(slotBits)) {
            sBeat0Ready(s) := false.B
            sBeat0Sent(s)  := true.B
          }
      }.otherwise {
        when(dIsLastBeat) {
          datLock := false.B
          datRr   := incMod(slotBits, datSlot, nSlots)
          for s <- 0 until nSlots do
            when(datSlot === s.U(slotBits)) {
              val rrClearingNow = txRspIssueNormal & (rspSlot === s.U(slotBits)) & sNeedReadReceipt(s)
              val stillNeedsRr  = sNeedReadReceipt(s) & !rrClearingNow
              sChiBeat(s)   := 0.U(chiBeatBits)
              sBeat0Sent(s) := false.B
              sState(s)     := stillNeedsRr.?(stRdWaitRr, stIdle)
            }
        }.otherwise {
          datLock     := true.B
          datLockSlot := datSlot
          for s <- 0 until nSlots do
            when(datSlot === s.U(slotBits)) {
              sChiBeat(s) := addW(chiBeatBits, sChiBeat(s), 1.U(chiBeatBits))
            }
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

        val gPrevRspPend = RegInit(false.B)
        val gPrevDatPend = RegInit(false.B)

        val gTxRspPeerCred = RegInit(0.U(5))
        val gTxDatPeerCred = RegInit(0.U(5))

        // Ghost conservation counter for accepted CHI requests vs completed slots
        val gInFlightTxns = RegInit(0.U(5))

        // Ghost trackers for AXI5 AWAKEUP and active ID sets
        val gPrevAwakeup   = RegInit(false.B)
        val gPrevArPending = RegInit(false.B)
        val gPrevAwPending = RegInit(false.B)
        val gPrevWPending  = RegInit(false.B)
        val gActiveArIds     = RegInit(0.B(nSlots))
        val gActiveAwIds     = RegInit(0.B(nSlots))
        val gActiveAtomicIds = RegInit(0.B(nSlots))

        // Latched expectations for registered TX DAT (DMT/Non-DMT, ReadNoSnpSep, Atomics, Poison) & TX RSP
        val gDatIssuedNormal  = RegInit(false.B)
        val gDatExpIsDmt      = RegInit(false.B)
        val gDatExpIsDirectRn = RegInit(false.B)
        val gDatExpIsRdSep    = RegInit(false.B)
        val gDatExpIsAtomic   = RegInit(false.B)
        val gDatExpErr        = RegInit(false.B)
        val gDatExpPoisonErr  = RegInit(false.B)
        val gDatExpAtomicBR   = RegInit(false.B)
        val gAtomicSawErr     = Seq.fill(nSlots)(RegInit(false.B))
        val gDatExpTgt        = RegInit(0.U(p.nodeIdBits))
        val gDatExpTxn        = RegInit(0.U(p.txnIdBits))
        val gDatExpHome       = RegInit(0.U(p.nodeIdBits))
        val gDatExpDbid       = RegInit(0.U(p.txnIdBits))
        val gDatExpDataId     = RegInit(0.U(2))

        val gRspIssuedNormal  = RegInit(false.B)
        val gRspWasRr         = RegInit(false.B)
        val gRspWasComp       = RegInit(false.B)
        val gRspCompHadAxiB   = RegInit(false.B)
        val gRspWasDbid       = RegInit(false.B)
        val gRspExpDbid       = RegInit(0.U(p.txnIdBits))
        val gCancelIncomplete = RegInit(0.B(nSlots))

        gPrevTxAck   := io.chi.rxLinkActiveAck
        gPrevTxReq   := io.chi.rxLinkActiveReq
        gPrevRxReq   := io.chi.txLinkActiveReq
        gPrevRxAck   := io.chi.txLinkActiveAck
        gPrevTxState := txStateReg
        gPrevRxState := rxStateReg
        gHasPrev     := true.B

        gPrevRspPend := io.chi.rxRsp.flitPend
        gPrevDatPend := io.chi.rxDat.flitPend

        gPrevAwakeup   := awakeupReg
        gPrevArPending := arValid & !axiArReady
        gPrevAwPending := awValid & !axiAwReady
        gPrevWPending  := wValid & !axiWReady

        // Update ghost active AXI ID masks (strictly mirroring AXI5 manager-side ID rules)
        val nextActiveAr = (0 until nSlots).reverse.map { s =>
          val setAr = arValid & axiArReady & (arSlot === s.U(slotBits))
          val clrAr = axiRValid & axiRLast & (sState(s) === stRdWaitR) & (axiRId === s.U(parameter.axiIdBits))
          ((gActiveArIds.bit(s) | setAr) & !clrAr).asBits
        }.reduce(_ ## _)
        val nextActiveAw = (0 until nSlots).reverse.map { s =>
          val setAw = awValid & axiAwReady & !awIsAtomic & (awSlot === s.U(slotBits))
          val clrAw = axiBValid & (sState(s) === stWrWaitB) & !sIsAtomic(s) & (axiBId === s.U(parameter.axiIdBits))
          ((gActiveAwIds.bit(s) | setAw) & !clrAw).asBits
        }.reduce(_ ## _)
        val nextActiveAtomic = (0 until nSlots).reverse.map { s =>
          val setAt = awValid & axiAwReady & awIsAtomic & (awSlot === s.U(slotBits))
          val clrAtSt = axiBValid & (sState(s) === stWrWaitB) & sIsAtomic(s) & !sAtomicHasR(s) & (axiBId === s.U(parameter.axiIdBits))
          val bNow = axiBValid & !sAxiBDone(s) & (axiBId === s.U(parameter.axiIdBits))
          val rLastNow = axiRValid & axiRLast & !sAxiRDone(s) & (axiRId === s.U(parameter.axiIdBits))
          val clrAtBR = (sState(s) === stAtomicWaitBR) & (sAxiBDone(s) | bNow) & (sAxiRDone(s) | rLastNow)
          ((gActiveAtomicIds.bit(s) | setAt) & !(clrAtSt | clrAtBR)).asBits
        }.reduce(_ ## _)
        gActiveArIds     := nextActiveAr
        gActiveAwIds     := nextActiveAw
        gActiveAtomicIds := nextActiveAtomic

        gTxRspPeerCred := subW(5, addW(5, gTxRspPeerCred, io.chi.rxRsp.lcrdv.?(1.U(5), 0.U(5))), io.chi.rxRsp.flitV.?(1.U(5), 0.U(5)))
        gTxDatPeerCred := subW(5, addW(5, gTxDatPeerCred, io.chi.rxDat.lcrdv.?(1.U(5), 0.U(5))), io.chi.rxDat.flitV.?(1.U(5), 0.U(5)))

        val slotCompletes = (0 until nSlots).foldLeft[Referable[UInt]](0.U(5)) { (acc, s) =>
          val rdDoneOnDat = txDatIssueNormal & (datSlot === s.U(slotBits)) & dIsLastBeat &
            !(sNeedReadReceipt(s) & !(txRspIssueNormal & (rspSlot === s.U(slotBits)) & sNeedReadReceipt(s)))
          val rdDoneOnRr  = txRspIssueNormal & (rspSlot === s.U(slotBits)) & sNeedReadReceipt(s) & (sState(s) === stRdWaitRr)
          val wrDoneOnComp = txRspIssueNormal & (rspSlot === s.U(slotBits)) & !sNeedReadReceipt(s) & (sState(s) === stWrSendComp)
          val wrDoneEarlyCancel = (sState(s) === stWrWaitDat) & rxDatIsCancel & (rxDatUnpacked.txnId === s.U(p.txnIdBits)) &
            wrDatComplete(s) & !sAtomicHasR(s) & sEarlyComp(s)
          val wrDoneEarlyPrep = (sState(s) === stWrAxiPrep) & sEarlyComp(s) & {
            val isSingleAxi = sSize(s) <= axiSizeLog.U(3)
            val addrSlice = if axiLineBeats == 1 then 0.U(4) else
              (0.B(4 - axiBeatBits) ## sAddr(s).asBits.bits(5, axiSizeLog)).asUInt
            val singleMask = singleBeatStrbMask(sAddr(s), sSize(s))
            val anyElig = (0 until axiLineBeats).map { b =>
              val rawStrb = (0 until axiWords).reverse.map(w => sBeBuf(s)(b * axiWords + w).asBits).reduce(_ ## _).asUInt
              val effStrb = isSingleAxi.?((rawStrb.asBits & singleMask.asBits).asUInt, rawStrb)
              val strbB = effStrb =/= 0.U(axiBytes)
              val inWin = if axiLineBeats == 1 then true.B else
                val in32 = (sSize(s) === 5.U(3)) &
                  (if b < axiLineBeats / 2 then !sAddr(s).asBits.bit(5) else sAddr(s).asBits.bit(5))
                val inSingle = isSingleAxi & (addrSlice === b.U(4))
                (sSize(s) === 6.U(3)) | in32 | inSingle
              strbB & inWin & (b.U(4) >= sWrCursor(s))
            }.reduce(_ | _)
            !anyElig
          }
          val wrDoneEarlyB = axiBValid & (sState(s) === stWrWaitB) & (axiBId === s.U(parameter.axiIdBits)) &
            sEarlyComp(s) & !(!sIsAtomic(s) & !sSingleBeatAxi(s) & (sRunEnd(s) < (axiLineBeats - 1).U(4)))
          val doneS = rdDoneOnDat | rdDoneOnRr | wrDoneOnComp | wrDoneEarlyCancel | wrDoneEarlyPrep | wrDoneEarlyB
          addW(5, acc, doneS.?(1.U(5), 0.U(5)))
        }
        gInFlightTxns := subW(5, addW(5, gInFlightTxns, rxReqAccepted.?(1.U(5), 0.U(5))), slotCompletes)

        for s <- 0 until nSlots do
          val allocS = slotAllocFire & (freeSlot === s.U(slotBits))
          val rErrEarly = axiRValid & (sState(s) === stWrAxiSend) & sAtomicHasR(s) & sAwDone(s) &
            !sAxiRDone(s) & (axiRId === s.U(parameter.axiIdBits)) & axiRResp.asBits.bit(1)
          val rErrWait = axiRValid & (sState(s) === stAtomicWaitBR) & !sAxiRDone(s) &
            (axiRId === s.U(parameter.axiIdBits)) & axiRResp.asBits.bit(1)
          val bErrWait = axiBValid & (sState(s) === stAtomicWaitBR) & !sAxiBDone(s) &
            (axiBId === s.U(parameter.axiIdBits)) & axiBResp.asBits.bit(1)
          when(allocS) {
            gAtomicSawErr(s) := false.B
          }.otherwise {
            when(rErrEarly | rErrWait | bErrWait) { gAtomicSawErr(s) := true.B }
          }

        gDatIssuedNormal := txDatIssueNormal
        when(txDatIssueNormal) {
          gDatExpIsDmt      := dIsDmt
          gDatExpIsDirectRn := dIsDirectRn
          gDatExpIsRdSep    := dCurIsRdSep
          gDatExpIsAtomic  := dCurIsAtomic
          gDatExpErr       := dCurErr
          gDatExpPoisonErr := dCurPoisonErr
          gDatExpAtomicBR  := (0 until nSlots).map(s =>
            (datSlot === s.U(slotBits)) & (!sIsAtomic(s) | (sAxiBDone(s) & sAxiRDone(s)))
          ).reduce(_ | _)
          gDatExpTgt       := dIsDmt.?(dCurRetNid, dCurSrcId)
          gDatExpTxn       := dIsDmt.?(dCurRetTxnId, dCurTxnId)
          gDatExpHome      := dIsDirectRn.?(parameter.nodeId.U(p.nodeIdBits), dCurSrcId)
          gDatExpDbid      := dIsDmt.?(dCurTxnId, 0.U(p.txnIdBits))
          gDatExpDataId    := dDataId
        }

        gRspIssuedNormal := txRspIssueNormal
        gCancelIncomplete := (0 until nSlots).reverse.map(s =>
          ((sState(s) === stWrWaitDat) & rxDatIsCancel & (rxDatUnpacked.txnId === s.U(p.txnIdBits)) & !wrDatComplete(s)).asBits
        ).reduce(_ ## _)
        when(txRspIssueNormal) {
          gRspWasRr       := rspIsRr
          gRspWasComp     := !rspIsRr & !rspIsDbid
          gRspWasDbid     := !rspIsRr & rspIsDbid
          gRspExpDbid     := rspDbidVal
          gRspCompHadAxiB := (0 until nSlots).map(s =>
            (rspSlot === s.U(slotBits)) & (sState(s) === stWrSendComp) & (sAxiBDone(s) | sErr(s)) & !sEarlyComp(s)
          ).reduce(_ | _)
        }

        layer("Assume"):
          // Standard CHI-E 4-phase TX/RX link handshake assumptions
          val txAckRise = !gPrevTxAck & io.chi.rxLinkActiveAck
          val txAckFall = gPrevTxAck & !io.chi.rxLinkActiveAck
          DitDahA1Formal.assumeActive(!txAckRise | gPrevTxReq, "snf_assume_tx_ack_rise")
          DitDahA1Formal.assumeActive(!txAckFall | !gPrevTxReq, "snf_assume_tx_ack_fall")
          DitDahA1Formal.assumeActive(
            !txAckFall | ((gTxRspPeerCred === 0.U(5)) & (gTxDatPeerCred === 0.U(5))),
            "snf_assume_tx_ack_fall_after_cred_return"
          )

          val rxReqRise = !gPrevRxReq & io.chi.txLinkActiveReq
          val rxReqFall = gPrevRxReq & !io.chi.txLinkActiveReq
          DitDahA1Formal.assumeActive(!rxReqRise | !gPrevRxAck, "snf_assume_rx_req_rise")
          DitDahA1Formal.assumeActive(!rxReqFall | gPrevRxAck, "snf_assume_rx_req_fall")

          // Compliant peer TX L-Credit grants (only in RUN, bounded <= 15)
          DitDahA1Formal.assumeActive(!io.chi.rxRsp.lcrdv | ((txStateReg === sRun) & (gTxRspPeerCred < maxTxCred)), "snf_assume_tx_rsp_lcrdv")
          DitDahA1Formal.assumeActive(!io.chi.rxDat.lcrdv | ((txStateReg === sRun) & (gTxDatPeerCred < maxTxCred)), "snf_assume_tx_dat_lcrdv")

          // Compliant peer RX flits (credit-checked, active states only, valid SN-F opcodes)
          val rxActiveSt = (rxStateReg === sRun) | (rxStateReg === sDeac)
          DitDahA1Formal.assumeActive(!io.chi.txReq.flitV | ((rxReqCredOutReg =/= 0.U(5)) & rxActiveSt), "snf_assume_rx_req_credit")
          DitDahA1Formal.assumeActive(!io.chi.txDat.flitV | ((rxDatCredOutReg =/= 0.U(5)) & rxActiveSt), "snf_assume_rx_dat_credit")

          val inOp   = rxReqUnpacked.opcode
          val inSize = rxReqUnpacked.size
          val inAddr = rxReqUnpacked.addr
          val inBaseLegal =
            (inOp === ChiEReqOp.ReqLCrdReturn.U(7)) |
            (inOp === ChiEReqOp.PrefetchTgt.U(7)) |
            (inOp === ChiEReqOp.ReadNoSnp.U(7)) |
            (inOp === ChiEReqOp.ReadNoSnpSep.U(7)) |
            (inOp === ChiEReqOp.WriteNoSnpFull.U(7)) |
            (inOp === ChiEReqOp.WriteNoSnpPtl.U(7))
          val inAtMemAttrOk = !(rxReqUnpacked.memAttr.asBits.bit(1) & rxReqUnpacked.memAttr.asBits.bit(0))
          val inAtStLdSw =
            ((inOp >= ChiEReqOp.AtomicStoreAdd.U(7)) & (inOp <= ChiEReqOp.AtomicSwap.U(7))) &
            inAtMemAttrOk &
            (inSize <= 3.U(3)) &
            (!(inSize === 1.U(3)) | !inAddr.asBits.bit(0)) &
            (!(inSize === 2.U(3)) | (inAddr.asBits.bits(1, 0) === 0.B(2))) &
            (!(inSize === 3.U(3)) | (inAddr.asBits.bits(2, 0) === 0.B(3)))
          val inAtCmp =
            (inOp === ChiEReqOp.AtomicCompare.U(7)) &
            inAtMemAttrOk &
            (inSize >= 1.U(3)) & (inSize <= 5.U(3)) &
            (!(inSize === 2.U(3)) | !inAddr.asBits.bit(0)) &
            (!(inSize === 3.U(3)) | (inAddr.asBits.bits(1, 0) === 0.B(2))) &
            (!(inSize === 4.U(3)) | (inAddr.asBits.bits(2, 0) === 0.B(3))) &
            (!(inSize === 5.U(3)) | (inAddr.asBits.bits(3, 0) === 0.B(4)))
          val legalInReqOp = if parameter.axi5Atomic then (inBaseLegal | inAtStLdSw | inAtCmp) else inBaseLegal
          DitDahA1Formal.assumeActive(
            !io.chi.txReq.flitV | (legalInReqOp & (rxReqIsDrop | ((inSize <= 6.U(3)) & !rxReqUnpacked.expCompAck))),
            "snf_assume_rx_req_legal"
          )

          val legalInDatOp =
            (rxDatUnpacked.opcode === ChiEDatOp.DataLCrdReturn.U(4)) |
            (rxDatUnpacked.opcode === ChiEDatOp.NonCopyBackWrData.U(4)) |
            (rxDatUnpacked.opcode === ChiEDatOp.WriteDataCancel.U(4))
          val inDatMatchesWaitSlot = (0 until nSlots).map(s =>
            (sState(s) === stWrWaitDat) & sDbidSent(s) & (rxDatUnpacked.txnId === s.U(p.txnIdBits))
          ).reduce(_ | _)
          DitDahA1Formal.assumeActive(
            !io.chi.txDat.flitV | (legalInDatOp & ((rxDatUnpacked.opcode === ChiEDatOp.DataLCrdReturn.U(4)) | inDatMatchesWaitSlot)),
            "snf_assume_rx_dat_legal"
          )

        layer("Safety"):
          // 1. Legal CHI Link FSM transitions & coordinated NO_RACE invariants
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

          DitDahA1Formal.assertActive(!gHasPrev | txLegalStep, "snf_tx_legal_transitions")
          DitDahA1Formal.assertActive(!gHasPrev | rxLegalStep, "snf_rx_legal_transitions")
          DitDahA1Formal.assertActive(io.chi.rxLinkActiveReq === ((txStateReg === sAct) | (txStateReg === sRun)), "snf_tx_req_matches_state")
          DitDahA1Formal.assertActive(io.chi.txLinkActiveAck === (rxStateReg =/= sStop), "snf_rx_ack_matches_state")
          DitDahA1Formal.assertActive(
            (!(txStateReg === sDeac) | ((rxStateReg =/= sRun) & (rxStateReg =/= sAct))) &
            (!(txStateReg === sStop) | ((rxStateReg =/= sRun) & (rxStateReg =/= sAct))) &
            (!((rxStateReg === sStop) | (rxStateReg === sAct)) | (!rxReqLcrdvReg & !rxDatLcrdvReg)),
            "chi_snf_link_no_race"
          )

          // 2. No flit outside RUN/DEACTIVATE, FLITPEND-before-FLITV, no LCRDV outside RUN
          val txInStopOrAct = (txStateReg === sStop) | (txStateReg === sAct)
          DitDahA1Formal.assertActive(
            !txInStopOrAct | (!io.chi.rxRsp.flitV & !io.chi.rxDat.flitV & !io.chi.rxRsp.flitPend & !io.chi.rxDat.flitPend),
            "snf_no_flit_outside_run"
          )
          DitDahA1Formal.assertActive(!io.chi.rxRsp.flitV | gPrevRspPend, "snf_tx_rsp_pend_before_v")
          DitDahA1Formal.assertActive(!io.chi.rxDat.flitV | gPrevDatPend, "snf_tx_dat_pend_before_v")
          DitDahA1Formal.assertActive(!io.chi.txReq.lcrdv | (rxStateReg === sRun), "snf_rx_req_no_lcrdv_outside_run")
          DitDahA1Formal.assertActive(!io.chi.txDat.lcrdv | (rxStateReg === sRun), "snf_rx_dat_no_lcrdv_outside_run")

          // 3. L-Credit bounds and exact credit conservation
          DitDahA1Formal.assertActive(
            gTxRspPeerCred === addW(5, txRspCredReg, txRspFlitVReg.?(1.U(5), 0.U(5))),
            "snf_tx_rsp_credit_conserved"
          )
          DitDahA1Formal.assertActive(
            gTxDatPeerCred === addW(5, txDatCredReg, txDatFlitVReg.?(1.U(5), 0.U(5))),
            "snf_tx_dat_credit_conserved"
          )
          DitDahA1Formal.assertActive((txRspCredReg <= maxTxCred) & (txDatCredReg <= maxTxCred), "snf_tx_credits_bounded")
          DitDahA1Formal.assertActive(
            (rxReqCredOutReg <= maxRxCred) & (rxReqCnt <= maxRxCred) & (addW(5, rxReqCredOutReg, rxReqCnt) <= maxRxCred),
            "snf_rx_req_credits_and_fifo_bounded"
          )
          DitDahA1Formal.assertActive(rxDatCredOutReg <= maxRxCred, "snf_rx_dat_credits_bounded")
          DitDahA1Formal.assertActive(
            !(rxStateReg === sStop) | ((rxReqCredOutReg === 0.U(5)) & (rxDatCredOutReg === 0.U(5))),
            "snf_rx_credits_zero_in_stop"
          )
          DitDahA1Formal.assertActive(
            !(txStateReg === sStop) | (allTxCredZero & !anyTxFlitV),
            "snf_tx_credits_zero_in_stop"
          )

          // 4. PrefetchTgt silently dropped
          DitDahA1Formal.assertActive(
            !(rxReqCanConsume & (rxReqUnpacked.opcode === ChiEReqOp.PrefetchTgt.U(7))) | !rxReqPush,
            "chi_snf_prefetchtgt_no_resp"
          )

          // 5. True DMT vs Non-DMT TxnID/TgtID routing, ReadNoSnpSep -> DataSepResp, RPOISON -> ErrDERR
          val outDat = ChiEFlitCodec.unpackDat(p, io.chi.rxDat.flit)
          val validDataId = if chiDataBits == 256 then
            (outDat.dataId === 0.U(2)) | (outDat.dataId === 2.U(2))
          else if chiDataBits == 512 then
            outDat.dataId === 0.U(2)
          else true.B
          DitDahA1Formal.assertActive(
            !(io.chi.rxDat.flitV & gDatIssuedNormal) |
              ((outDat.tgtId === gDatExpTgt) &
                (outDat.txnId === gDatExpTxn) &
                (outDat.homeNid === gDatExpHome) &
                (outDat.dbid === gDatExpDbid) &
                (gDatExpIsDmt | (
                  (outDat.dbid === 0.U(p.txnIdBits)) &
                    gDatExpIsDirectRn.?(
                      outDat.homeNid === parameter.nodeId.U(p.nodeIdBits),
                      outDat.tgtId === outDat.homeNid
                    )
                )) &
                (outDat.srcId === parameter.nodeId.U(p.nodeIdBits)) &
                (outDat.be === 0.U(p.beBits)) &
                (outDat.dataId === gDatExpDataId) &
                validDataId),
            "chi_snf_dmt_vs_nondmt_txnid"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.rxDat.flitV & gDatIssuedNormal) |
              (gDatExpIsRdSep.?(
                (outDat.opcode === ChiEDatOp.DataSepResp.U(4)) & (outDat.resp === ChiEResp.CompI.U(3)),
                (outDat.opcode === ChiEDatOp.CompData.U(4)) &
                  (outDat.resp === (gDatExpIsDmt & !gDatExpIsAtomic).?(ChiEResp.CompUC.U(3), ChiEResp.CompI.U(3)))
              )),
            "chi_snf_dmt_compdata_uc_nondmt_compi"
          )
          if parameter.axi5Atomic then
            DitDahA1Formal.assertActive(
              !(io.chi.rxDat.flitV & gDatIssuedNormal & gDatExpIsAtomic) | gDatExpAtomicBR,
              "snf_axi5_atomic_compdata_after_b_and_r"
            )
          DitDahA1Formal.assertActive(
            !(io.chi.rxDat.flitV & gDatIssuedNormal & gDatExpErr) | (outDat.respErr === ChiEResp.ErrNDERR.U(2)),
            "snf_err_propagates_nderr"
          )
          if parameter.axi5Poison then
            DitDahA1Formal.assertActive(
              !(io.chi.rxDat.flitV & gDatIssuedNormal & !gDatExpErr & gDatExpPoisonErr) | (outDat.respErr === ChiEResp.ErrDERR.U(2)),
              "snf_axi5_rpoison_propagates_derr"
            )
          DitDahA1Formal.assertActive(
            !(io.chi.rxDat.flitV & !gDatIssuedNormal) | (outDat.opcode === ChiEDatOp.DataLCrdReturn.U(4)),
            "snf_dat_deac_lcrd_return_only"
          )

          // 6. Split DBIDResp / Comp ordering & legal RSP opcodes
          val outRsp = ChiEFlitCodec.unpackRsp(p, io.chi.rxRsp.flit)
          val legalOutRspOp =
            (outRsp.opcode === ChiERspOp.ReadReceipt.U(5)) |
            (outRsp.opcode === ChiERspOp.DBIDResp.U(5)) |
            (outRsp.opcode === ChiERspOp.CompDBIDResp.U(5)) |
            (outRsp.opcode === ChiERspOp.Comp.U(5))
          DitDahA1Formal.assertActive(
            !(io.chi.rxRsp.flitV & gRspIssuedNormal) |
              (legalOutRspOp & (outRsp.srcId === parameter.nodeId.U(p.nodeIdBits))),
            "snf_rsp_flit_legal"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.rxRsp.flitV & gRspIssuedNormal & gRspWasDbid) | (outRsp.dbid === gRspExpDbid),
            "snf_dbid_resp_matches_slot"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.rxRsp.flitV & gRspIssuedNormal & gRspWasComp) |
              ((outRsp.opcode === ChiERspOp.Comp.U(5)) & gRspCompHadAxiB),
            "snf_comp_strictly_after_axi_b"
          )
          DitDahA1Formal.assertActive(
            !(io.chi.rxRsp.flitV & gRspIssuedNormal) |
              (gRspWasRr.?(outRsp.dbid === 0.U(p.txnIdBits), outRsp.dbid === gRspExpDbid)),
            "chi_snf_comp_preserves_dbid"
          )
          val cancelStayedInWaitDat = (0 until nSlots).map(s =>
            !gCancelIncomplete.bit(s) | (sState(s) === stWrWaitDat)
          ).reduce(_ & _)
          DitDahA1Formal.assertActive(cancelStayedInWaitDat, "chi_snf_cancel_waits_all_beats")
          DitDahA1Formal.assertActive(
            !(io.chi.rxRsp.flitV & !gRspIssuedNormal) | (outRsp.opcode === ChiERspOp.RespLCrdReturn.U(5)),
            "snf_rsp_deac_lcrd_return_only"
          )

          // 7. AXI4 / AXI5 L1 master channel stability, WSTRB alignment, AWATOP, AWAKEUP, POISON
          val arPack = arIdOut.asBits ## arAddrOut.asBits ## arLenOut.asBits ##
            arSizeOut.asBits ## arBurstOut.asBits ## arCacheOut.asBits ##
            arProtOut.asBits ## arQos.asBits
          val arW = parameter.axiIdBits + parameter.axiAddressBits + 8 + 3 + 2 + 4 + 3 + 4
          DitDahA1Formal.assertDecoupledStable(arValid, axiArReady, arPack, arW, "snf_axi_ar_stable")

          val awPack = awIdOut.asBits ## awAddrOut.asBits ## awLenOut.asBits ##
            awSizeOut.asBits ## awBurstOut.asBits ## awCacheOut.asBits ##
            awProtOut.asBits ## awQos.asBits ## awAtopVal.asBits
          DitDahA1Formal.assertDecoupledStable(awValid, axiAwReady, awPack, arW + 6, "snf_axi_aw_stable")

          val wPack = wBeatData.asBits ## wBeatStrb.asBits ## wBeatLast.asBits ## wBeatPoison.asBits
          DitDahA1Formal.assertDecoupledStable(wValid, axiWReady, wPack, axiBits + axiBytes + 1 + axiPoisonBits, "snf_axi_w_stable")

          val awAddrSizeAligned = (1 to axiSizeLog).map { sz =>
            !(awSizeOut === sz.U(3)) | (awAddrOut.asBits.bits(sz - 1, 0) === 0.B(sz))
          }.reduce(_ & _)
          val awCmpHalfAligned = (2 to 5).map { sz =>
            !(awSizeChi === sz.U(3)) | (awAddrOut.asBits.bits(sz - 2, 0) === 0.B(sz - 1))
          }.reduce(_ & _)
          val awAddrAligned = awIsCmp.?(awCmpHalfAligned, awAddrSizeAligned)
          val wStrbInContainer = !wCurSingle | wCurIsAtomic | ((wBeatStrb.asBits & ~wSingleMask.asBits) === 0.B(axiBytes))
          DitDahA1Formal.assertActive(
            (!awValid | awAddrAligned) & (!wValid | wStrbInContainer),
            "chi_snf_axi_wstrb_aligned"
          )

          // AXI5 L1 AWATOP rules (ARM IHI 0022H.c / Issue L sec. E1.1.3 & E1.3.1)
          if parameter.axi5Atomic then
            val atopIsZero   = awAtopVal === 0.U(6)
            val atopIsStore  = (awAtopVal >= 0x10.U(6)) & (awAtopVal <= 0x1f.U(6))
            val atopIsLoad   = (awAtopVal >= 0x20.U(6)) & (awAtopVal <= 0x2f.U(6))
            val atopIsSwap   = awAtopVal === Axi5Atop.Swap.U(6)
            val atopIsCmp    = awAtopVal === Axi5Atop.Compare.U(6)
            val atopLegal    = atopIsZero | atopIsStore | atopIsLoad | atopIsSwap | atopIsCmp
            val atopStLdSw   = atopIsStore | atopIsLoad | atopIsSwap

            DitDahA1Formal.assertActive(!awValid | atopLegal, "snf_axi5_atomic_awatop_legal")
            DitDahA1Formal.assertActive(!awValid | (atopIsZero === !awIsAtomic), "snf_axi5_atomic_flag_consistent")
            DitDahA1Formal.assertActive(!awValid | atopIsZero | !io.axi5.get.aw.bits.lock, "snf_axi5_atomic_awlock_normal")
            DitDahA1Formal.assertActive(!awValid | atopIsZero | (awCacheOut =/= 1.U(4)), "snf_axi5_atomic_awcache_legal")
            DitDahA1Formal.assertActive(!awValid | atopIsZero | (wCnt === 0.U(4)), "snf_axi5_atomic_aw_wcnt_drained")

            // Atomic AWID disjoint from all active ARID/AWID/Atomic AWIDs, and non-atomic IDs disjoint from active Atomic AWIDs
            val awIdInAr     = (0 until nSlots).map(s => (awSlot === s.U(slotBits)) & gActiveArIds.bit(s)).reduce(_ | _)
            val awIdInAw     = (0 until nSlots).map(s => (awSlot === s.U(slotBits)) & gActiveAwIds.bit(s)).reduce(_ | _)
            val awIdInAtomic = (0 until nSlots).map(s => (awSlot === s.U(slotBits)) & gActiveAtomicIds.bit(s)).reduce(_ | _)
            val arIdInAtomic = (0 until nSlots).map(s => (arSlot === s.U(slotBits)) & gActiveAtomicIds.bit(s)).reduce(_ | _)
            val sameCycleArAwId = arValid & awValid & (arIdOut === awIdOut)
            DitDahA1Formal.assertActive(
              !(awValid & !atopIsZero) | (!awIdInAr & !awIdInAw & !awIdInAtomic & !sameCycleArAwId),
              "snf_axi5_atomic_awid_unique"
            )
            DitDahA1Formal.assertActive(!(awValid & atopIsZero) | !awIdInAtomic, "snf_axi5_awid_non_atomic")
            DitDahA1Formal.assertActive(!arValid | !arIdInAtomic, "snf_axi5_arid_non_atomic")

            // 1. Multi-beat atomics (AWLEN > 0) MUST use full data-bus width (AWSIZE == axiSizeLog)
            DitDahA1Formal.assertActive(
              !(awValid & !atopIsZero & (awLenOut =/= 0.U(8))) | (awSizeOut === axiSizeLog.U(3)),
              "snf_axi5_atomic_multibeat_fullwidth"
            )

            // AtomicStore/Load/Swap: 1 beat (len=0), size<=3, INCR, addr aligned to 2^size
            DitDahA1Formal.assertActive(
              !(awValid & atopStLdSw) | ((awLenOut === 0.U(8)) & (awSizeOut <= 3.U(3)) & (awBurstOut === 1.U(2)) & awAddrSizeAligned),
              "snf_axi5_atomic_stldsw_rules"
            )

            // 2. Single-beat AtomicCompare (sSize <= axiSizeLog) uses AWLEN == 0 & AWSIZE == sSize
            DitDahA1Formal.assertActive(
              !(awValid & atopIsCmp & (awSizeChi <= axiSizeLog.U(3))) |
                ((awLenOut === 0.U(8)) & (awSizeOut === awSizeChi)),
              "snf_axi5_atomic_cmp_narrow_singlebeat"
            )

            // 3. AtomicCompare half-size alignment and exact lower->INCR / upper->WRAP burst rule
            val awCmpUpper = Wire(Bool()); awCmpUpper := false.B
            for sz <- 1 to 5 do
              when(awSizeChi === sz.U(3)) { awCmpUpper := awAddrOut.asBits.bit(sz - 1) }
            val awCmpMultiLen = Wire(UInt(8)); awCmpMultiLen := 0.U(8)
            for sz <- (axiSizeLog + 1) to 5 do
              when(awSizeChi === sz.U(3)) { awCmpMultiLen := ((1 << (sz - axiSizeLog)) - 1).U(8) }
            val cmpTotalBytesOk = (awSizeChi >= 1.U(3)) & (awSizeChi <= 5.U(3))
            val cmpLenSizeOk = (awSizeChi <= axiSizeLog.U(3)).?(
              (awLenOut === 0.U(8)) & (awSizeOut === awSizeChi),
              (awLenOut === awCmpMultiLen) & (awSizeOut === axiSizeLog.U(3))
            )
            val cmpBurstExact = awBurstOut === awCmpUpper.?(2.U(2), 1.U(2))
            DitDahA1Formal.assertActive(
              !(awValid & atopIsCmp) | (cmpTotalBytesOk & awCmpHalfAligned & cmpBurstExact & cmpLenSizeOk),
              "snf_axi5_atomic_cmp_rules"
            )

            // 4. Exact full-container WSTRB on every atomic W beat (full container on single-beat, all lanes on multi-beat)
            val expAtomicWStrb = wCurSingle.?(
              singleBeatStrbMask(alignToSize(wCurAddr, wCurAtSize), wCurAtSize),
              ((BigInt(1) << axiBytes) - 1).U(axiBytes)
            )
            DitDahA1Formal.assertActive(
              !(wValid & wCurIsAtomic) | ((wBeatStrb === expAtomicWStrb) & (wBeatStrb =/= 0.U(axiBytes))),
              "snf_axi5_atomic_wstrb_exact"
            )

          // AXI5 L1 AWAKEUP rules (>=1-cycle pre-wake lead and held high through handshakes)
          if parameter.axi5Wakeup then
            val anyAxiValid = arValid | awValid | wValid
            DitDahA1Formal.assertActive(
              !anyAxiValid | (awakeupReg & gPrevAwakeup),
              "snf_axi5_awakeup_rise_prewake"
            )
            DitDahA1Formal.assertActive(
              !((gPrevArPending | gPrevAwPending | gPrevWPending) & gPrevAwakeup) | awakeupReg,
              "snf_axi5_awakeup_no_fall_during_stall"
            )

          // 8. Zero slot leak / exact request conservation & inductive slot invariants
          val activeSlotCnt = (0 until nSlots).foldLeft[Referable[UInt]](0.U(5))((acc, s) =>
            addW(5, acc, (sState(s) =/= stIdle).?(1.U(5), 0.U(5))))
          DitDahA1Formal.assertActive(
            (gInFlightTxns <= (nSlots + fifoDepth).U(5)) & (addW(5, activeSlotCnt, rxReqCnt) === gInFlightTxns),
            "snf_slot_conservation_no_leak"
          )
          val rxHead5 = (0.B(5 - fifoPtrBits) ## rxReqHead.asBits).asUInt
          val rxTail5 = (0.B(5 - fifoPtrBits) ## rxReqTail.asBits).asUInt
          val rxHeadPlusCnt = addW(5, rxHead5, rxReqCnt)
          val expRxTail5 = (rxHeadPlusCnt >= fifoDepth.U(5)).?(subW(5, rxHeadPlusCnt, fifoDepth.U(5)), rxHeadPlusCnt)
          DitDahA1Formal.assertActive(
            (rxHead5 < fifoDepth.U(5)) & (rxTail5 < fifoDepth.U(5)) & (rxTail5 === expRxTail5),
            "snf_rxfifo_ptrs_consistent"
          )
          if parameter.axi5Atomic then
            for i <- 0 until fifoDepth do
              val i5 = i.U(5)
              val dist = (i5 >= rxHead5).?(subW(5, i5, rxHead5), subW(5, addW(5, i5, fifoDepth.U(5)), rxHead5))
              val inRxFifo = dist < rxReqCnt
              val fOp = rxFifoOp(i)
              val fSz = rxFifoSize(i)
              val fAd = rxFifoAddr(i)
              val fCmpAligned = !(fOp === ChiEReqOp.AtomicCompare.U(7)) |
                ((fSz >= 1.U(3)) & (fSz <= 5.U(3)) &
                  (!(fSz === 2.U(3)) | !fAd.asBits.bit(0)) &
                  (!(fSz === 3.U(3)) | (fAd.asBits.bits(1, 0) === 0.B(2))) &
                  (!(fSz === 4.U(3)) | (fAd.asBits.bits(2, 0) === 0.B(3))) &
                  (!(fSz === 5.U(3)) | (fAd.asBits.bits(3, 0) === 0.B(4))))
              DitDahA1Formal.assertActive(!inRxFifo | fCmpAligned, s"snf_rxfifo_cmp_aligned_$i")

          for s <- 0 until nSlots do
            val isRdSt = (sState(s) === stRdSendAr) | (sState(s) === stRdWaitR) | (sState(s) === stRdSendDat) | (sState(s) === stRdWaitRr)
            val isWrPostDbid = (sState(s) === stWrWaitDat) | (sState(s) === stWrAxiPrep) |
              (sState(s) === stWrAxiSend) | (sState(s) === stWrWaitB) | (sState(s) === stWrSendComp) | (sState(s) === stAtomicWaitBR)
            val isAtWait = sState(s) === stAtomicWaitBR
            DitDahA1Formal.assertActive(sState(s) <= stAtomicWaitBR, s"snf_slot_state_legal_$s")
            DitDahA1Formal.assertActive(!sNeedReadReceipt(s) | (isRdSt & !sIsAtomic(s)), s"snf_rr_only_on_read_$s")
            DitDahA1Formal.assertActive(!(sState(s) === stRdWaitRr) | sNeedReadReceipt(s), s"snf_rd_wait_rr_flag_$s")
            DitDahA1Formal.assertActive(!isWrPostDbid | (sDbidSent(s) | sErr(s)), s"snf_dbid_before_wr_data_$s")
            DitDahA1Formal.assertActive(!(sState(s) === stWrSendComp) | ((sAxiBDone(s) | sErr(s)) & !sEarlyComp(s)), s"snf_comp_requires_axi_b_$s")
            DitDahA1Formal.assertActive(!isAtWait | (sIsAtomic(s) & sAtomicHasR(s)), s"snf_atomic_wait_br_flag_$s")
            DitDahA1Formal.assertActive(!(sState(s) === stWrAxiSend) | !sWDone(s), s"snf_axi_send_w_not_done_$s")
            DitDahA1Formal.assertActive(!(sState(s) === stWrAxiSend) | (sAxiBeat(s) <= sRunEnd(s)), s"snf_axi_beat_in_run_$s")
            // Inductive consistency of ghost active ID masks with slot states
            DitDahA1Formal.assertActive(gActiveArIds.bit(s) === (sState(s) === stRdWaitR), s"snf_ghost_ar_id_sync_$s")
            DitDahA1Formal.assertActive(
              gActiveAwIds.bit(s) === (!sIsAtomic(s) & (((sState(s) === stWrAxiSend) & sAwDone(s)) | (sState(s) === stWrWaitB))),
              s"snf_ghost_aw_id_sync_$s"
            )
            DitDahA1Formal.assertActive(
              gActiveAtomicIds.bit(s) === (sIsAtomic(s) & (((sState(s) === stWrAxiSend) & sAwDone(s)) | (sState(s) === stWrWaitB) | (sState(s) === stAtomicWaitBR))),
              s"snf_ghost_atomic_id_sync_$s"
            )
            if parameter.axi5Atomic then
              val atopIsStoreS = (sAwAtop(s) >= 0x10.U(6)) & (sAwAtop(s) <= 0x1f.U(6))
              val atopIsLoadS  = (sAwAtop(s) >= 0x20.U(6)) & (sAwAtop(s) <= 0x2f.U(6))
              val atopIsSwapS  = sAwAtop(s) === Axi5Atop.Swap.U(6)
              val atopIsCmpS   = sAwAtop(s) === Axi5Atop.Compare.U(6)
              val sCmpHalfAligned = (2 to 5).map { sz =>
                !(sSize(s) === sz.U(3)) | (sAddr(s).asBits.bits(sz - 2, 0) === 0.B(sz - 1))
              }.reduce(_ & _)
              val sCmpUpper = Wire(Bool()); sCmpUpper := false.B
              for sz <- 1 to 5 do
                when(sSize(s) === sz.U(3)) { sCmpUpper := sAddr(s).asBits.bit(sz - 1) }
              val sCmpSingle = sSize(s) <= axiSizeLog.U(3)
              val sCmpMultiLenExp = Wire(UInt(8)); sCmpMultiLenExp := 0.U(8)
              for sz <- (axiSizeLog + 1) to 5 do
                when(sSize(s) === sz.U(3)) { sCmpMultiLenExp := ((1 << (sz - axiSizeLog)) - 1).U(8) }
              val sAtActive = (sState(s) =/= stIdle) & sIsAtomic(s)
              val sStLdSwOk = !(atopIsStoreS | atopIsLoadS | atopIsSwapS) |
                ((sAtomicAwLen(s) === 0.U(8)) & (sAtomicAwSize(s) <= 3.U(3)) & (sAtomicAwBurst(s) === 1.U(2)))
              val sCmpOk = !atopIsCmpS |
                ((sSize(s) >= 1.U(3)) & (sSize(s) <= 5.U(3)) & sCmpHalfAligned &
                  (sAtomicAwBurst(s) === sCmpUpper.?(2.U(2), 1.U(2))) &
                  sCmpSingle.?(
                    (sAtomicAwLen(s) === 0.U(8)) & (sAtomicAwSize(s) === sSize(s)),
                    (sAtomicAwLen(s) === sCmpMultiLenExp) & (sAtomicAwSize(s) === axiSizeLog.U(3))
                  ))
              val sSingleSyncOk = !(sState(s) === stWrAxiSend) |
                ((sSingleBeatAxi(s) === (sAtomicAwLen(s) === 0.U(8))) &
                  (sRunEnd(s) === sAtomicAwLen(s).asBits.bits(3, 0).asUInt))
              DitDahA1Formal.assertActive(
                !sAtActive | ((atopIsStoreS | atopIsLoadS | atopIsSwapS | atopIsCmpS) &
                  (sAtomicAwSize(s) <= axiSizeLog.U(3)) & sStLdSwOk & sCmpOk & sSingleSyncOk &
                  (sAtomicHasR(s) === (atopIsLoadS | atopIsSwapS | atopIsCmpS))),
                s"snf_slot_atomic_inv_$s"
              )
              DitDahA1Formal.assertActive(
                !((sState(s) =/= stIdle) & sIsAtomic(s) & gAtomicSawErr(s)) | sErr(s),
                s"snf_slot_atomic_err_sticky_$s"
              )
              DitDahA1Formal.assertActive(
                !((sState(s) =/= stIdle) & !sIsAtomic(s)) | ((sAwAtop(s) === 0.U(6)) & !sAtomicHasR(s)),
                s"snf_slot_nonatomic_inv_$s"
              )
              DitDahA1Formal.assertActive(
                !((sState(s) === stRdSendAr) | (sState(s) === stRdWaitR) | (sState(s) === stWrAxiPrep)) | !sIsAtomic(s),
                s"snf_slot_non_atomic_states_$s"
              )
              DitDahA1Formal.assertActive(
                !(sState(s) === stWrWaitB) | !sAtomicHasR(s),
                s"snf_wrwaitb_no_atomic_r_$s"
              )
              DitDahA1Formal.assertActive(
                !((sState(s) === stRdSendDat) & sIsAtomic(s)) | (sAxiBDone(s) & sAxiRDone(s)),
                s"snf_slot_atomic_senddat_br_$s"
              )

          val pendingWSlots = (0 until nSlots).foldLeft[Referable[UInt]](0.U(4))((acc, s) =>
            addW(4, acc, ((sState(s) === stWrAxiSend) & sAwDone(s) & !sWDone(s)).?(1.U(4), 0.U(4))))
          DitDahA1Formal.assertActive((wCnt <= nSlots.U(4)) & (wCnt === pendingWSlots), "snf_aw_w_fifo_conservation")
          val wHead4 = (0.B(4 - slotBits) ## wHead.asBits).asUInt
          val wTail4 = (0.B(4 - slotBits) ## wTail.asBits).asUInt
          val wHeadPlusCnt = addW(4, wHead4, wCnt)
          val expWTail4 = (wHeadPlusCnt >= nSlots.U(4)).?(subW(4, wHeadPlusCnt, nSlots.U(4)), wHeadPlusCnt)
          DitDahA1Formal.assertActive((wHead4 < nSlots.U(4)) & (wTail4 < nSlots.U(4)) & (wTail4 === expWTail4), "snf_wfifo_ptrs_consistent")
          val wInFifo = (0 until nSlots).map { i =>
            val i4 = i.U(4)
            val dist = (i4 >= wHead4).?(subW(4, i4, wHead4), subW(4, addW(4, i4, nSlots.U(4)), wHead4))
            dist < wCnt
          }
          for i <- 0 until nSlots do
            val entryValid = (0 until nSlots).map(s =>
              (wFifo(i) === s.U(slotBits)) & (sState(s) === stWrAxiSend) & sAwDone(s) & !sWDone(s)
            ).reduce(_ | _)
            DitDahA1Formal.assertActive(!wInFifo(i) | entryValid, s"snf_wfifo_entry_active_$i")
          for i <- 0 until nSlots; j <- (i + 1) until nSlots do
            DitDahA1Formal.assertActive(!(wInFifo(i) & wInFifo(j)) | (wFifo(i) =/= wFifo(j)), s"snf_wfifo_distinct_${i}_${j}")
          DitDahA1Formal.assertActive(
            !(wCnt =/= 0.U(4)) |
              (0 until nSlots).map(s => (wCurSlot === s.U(slotBits)) & (sState(s) === stWrAxiSend) & sAwDone(s) & !sWDone(s)).reduce(_ | _),
            "snf_whead_points_to_active_wr_slot"
          )
          DitDahA1Formal.assertActive(!arLock | arLockValid, "snf_arlock_valid")
          DitDahA1Formal.assertActive(!awLock | awLockValid, "snf_awlock_valid")
          DitDahA1Formal.assertActive(!datLock | datLockValid, "snf_datlock_valid")
          DitDahA1Formal.assertActive(
            !datLock | (0 until nSlots).map(s => (datLockSlot === s.U(slotBits)) & (sState(s) === stRdSendDat)).reduce(_ | _),
            "snf_datlock_in_senddat"
          )
          if parameter.axi5Wakeup then
            DitDahA1Formal.assertActive(gPrevAwakeup === awakeupPrevReg, "snf_ghost_awakeup_sync")
            DitDahA1Formal.assertActive(!arLock | (awakeupReg & awakeupPrevReg), "snf_arlock_awakeup_inv")
            DitDahA1Formal.assertActive(!awLock | (awakeupReg & awakeupPrevReg), "snf_awlock_awakeup_inv")
            DitDahA1Formal.assertActive(!(wCnt =/= 0.U(4)) | (awakeupReg & awakeupPrevReg), "snf_wcnt_awakeup_inv")

        layer("Cover"):
          val cSawDmtDat    = RegInit(false.B)
          val cSawNonDmtDat = RegInit(false.B)
          val cSawDataSep   = RegInit(false.B)
          val cSawRr        = RegInit(false.B)
          val cSawDbid      = RegInit(false.B)
          val cSawComp      = RegInit(false.B)
          val cSawRun       = RegInit(false.B)
          val cSawDeac      = RegInit(false.B)
          val cSawAtStore   = RegInit(false.B)
          val cSawAtLoad    = RegInit(false.B)
          val cSawAtSwap    = RegInit(false.B)
          val cSawAtCmpIncr = RegInit(false.B)
          val cSawAtCmpWrap = RegInit(false.B)
          val cSawAtCompDat = RegInit(false.B)
          val cSawWakeRise  = RegInit(false.B)
          val cSawWakeFall  = RegInit(false.B)
          val cSawWPoison   = RegInit(false.B)
          val cSawRPoison   = RegInit(false.B)

          val covDat = ChiEFlitCodec.unpackDat(p, io.chi.rxDat.flit)
          val covRsp = ChiEFlitCodec.unpackRsp(p, io.chi.rxRsp.flit)
          when(io.chi.rxDat.flitV & (covDat.opcode === ChiEDatOp.CompData.U(4)) & (covDat.tgtId =/= covDat.homeNid)) {
            cSawDmtDat := true.B
          }
          when(io.chi.rxDat.flitV & (covDat.opcode === ChiEDatOp.CompData.U(4)) & (covDat.tgtId === covDat.homeNid)) {
            cSawNonDmtDat := true.B
          }
          when(io.chi.rxDat.flitV & (covDat.opcode === ChiEDatOp.DataSepResp.U(4))) { cSawDataSep := true.B }
          when(io.chi.rxRsp.flitV & (covRsp.opcode === ChiERspOp.ReadReceipt.U(5))) { cSawRr := true.B }
          when(io.chi.rxRsp.flitV & (covRsp.opcode === ChiERspOp.DBIDResp.U(5))) { cSawDbid := true.B }
          when(io.chi.rxRsp.flitV & (covRsp.opcode === ChiERspOp.Comp.U(5))) { cSawComp := true.B }
          when(txStateReg === sRun) { cSawRun := true.B }
          when(cSawRun & (txStateReg === sDeac)) { cSawDeac := true.B }

          if parameter.axi5Atomic then
            when(awValid & axiAwReady & (awAtopVal >= 0x10.U(6)) & (awAtopVal <= 0x1f.U(6))) { cSawAtStore := true.B }
            when(awValid & axiAwReady & (awAtopVal >= 0x20.U(6)) & (awAtopVal <= 0x2f.U(6))) { cSawAtLoad := true.B }
            when(awValid & axiAwReady & (awAtopVal === Axi5Atop.Swap.U(6))) { cSawAtSwap := true.B }
            when(awValid & axiAwReady & (awAtopVal === Axi5Atop.Compare.U(6)) & (awBurstOut === 1.U(2))) { cSawAtCmpIncr := true.B }
            when(awValid & axiAwReady & (awAtopVal === Axi5Atop.Compare.U(6)) & (awBurstOut === 2.U(2))) { cSawAtCmpWrap := true.B }
            when(io.chi.rxDat.flitV & gDatIssuedNormal & gDatExpIsAtomic) { cSawAtCompDat := true.B }
          if parameter.axi5Wakeup then
            when(!gPrevAwakeup & awakeupReg) { cSawWakeRise := true.B }
            when(cSawWakeRise & gPrevAwakeup & !awakeupReg) { cSawWakeFall := true.B }
          if parameter.axi5Poison then
            when(wValid & axiWReady & (wBeatPoison =/= 0.U(axiPoisonBits))) { cSawWPoison := true.B }
            when(io.chi.rxDat.flitV & gDatIssuedNormal & (covDat.respErr === ChiEResp.ErrDERR.U(2))) { cSawRPoison := true.B }

          DitDahA1Formal.coverActive(cSawDmtDat, "snf_cover_true_dmt_compdata")
          DitDahA1Formal.coverActive(cSawNonDmtDat, "snf_cover_nondmt_compdata")
          DitDahA1Formal.coverActive(cSawDataSep, "snf_cover_readnosnpsep_datasepresp")
          DitDahA1Formal.coverActive(cSawRr & cSawDmtDat, "snf_cover_ordered_read_receipt_and_dmt")
          DitDahA1Formal.coverActive(cSawDbid & cSawComp, "snf_cover_split_dbid_and_comp")
          DitDahA1Formal.coverActive(cSawDeac & (txStateReg === sStop), "snf_cover_link_lifecycle")
          if parameter.axi5Atomic then
            DitDahA1Formal.coverActive(cSawAtStore & cSawComp, "snf_cover_axi5_atomic_store")
            DitDahA1Formal.coverActive(cSawAtLoad & cSawAtCompDat, "snf_cover_axi5_atomic_load")
            DitDahA1Formal.coverActive(cSawAtSwap & cSawAtCompDat, "snf_cover_axi5_atomic_swap")
            DitDahA1Formal.coverActive(cSawAtCmpIncr & cSawAtCompDat, "snf_cover_axi5_atomic_cmp_incr")
            DitDahA1Formal.coverActive(cSawAtCmpWrap & cSawAtCompDat, "snf_cover_axi5_atomic_cmp_wrap")
          if parameter.axi5Wakeup then
            DitDahA1Formal.coverActive(cSawWakeRise & cSawWakeFall, "snf_cover_axi5_awakeup_lifecycle")
          if parameter.axi5Poison then
            DitDahA1Formal.coverActive(cSawWPoison, "snf_cover_axi5_wpoison")
            DitDahA1Formal.coverActive(cSawRPoison, "snf_cover_axi5_rpoison_derr")
