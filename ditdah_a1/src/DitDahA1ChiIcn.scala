// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.*
import com.vowstar.ditdah.protocol.given
import java.lang.foreign.Arena
import java.nio.file.{Files, Path}
import me.jiuyang.syntheke.{generator as synGenerator, *}
import me.jiuyang.syntheke.circt.Elaborator
import me.jiuyang.syntheke.zaozi.zaozi
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}
import upickle.default.{ReadWriter, writeJs}

// -----------------------------------------------------------------------------
// DitDahA1ChiIcn: Configurable Crossbar / Ring CHI-E Interconnect with L-Credit Slices
// -----------------------------------------------------------------------------

case class DitDahA1ChiIcnParameter(
  chi: ChiEParameter = ChiEParameter(),
  topology: String = "Crossbar",
  rnfNodeIds: Vector[Int] = Vector(0, 1),
  rniNodeIds: Vector[Int] = Vector(8),
  hnfNodeIds: Vector[Int] = Vector(16),
  snfNodeIds: Vector[Int] = Vector(32),
  samRanges: Vector[AddressRange] = Vector(
    AddressRange("hnf0", BigInt("000080000000", 16), BigInt("000080000000", 16))
  ),
  samHnfIndex: Vector[Int] = Vector(0),
  enableFormalLayers: Boolean = false,
  exportIdle: Boolean = false
) extends Parameter derives ReadWriter:
  chi.validate()
  require(topology == "Crossbar" || topology == "Ring", s"Unsupported CHI ICN topology: $topology")
  require(rnfNodeIds.nonEmpty && rnfNodeIds.size <= 4, s"CHI ICN requires 1..4 RN-Fs, got ${rnfNodeIds.size}")
  require(rniNodeIds.size <= 2, s"CHI ICN supports 0..2 RN-Is, got ${rniNodeIds.size}")
  require(hnfNodeIds.nonEmpty && hnfNodeIds.size <= 2, s"CHI ICN requires 1..2 HN-Fs, got ${hnfNodeIds.size}")
  require(snfNodeIds.nonEmpty && snfNodeIds.size <= 2, s"CHI ICN requires 1..2 SN-Fs, got ${snfNodeIds.size}")
  require(samRanges.nonEmpty && samRanges.size == samHnfIndex.size, "CHI ICN requires matching non-empty samRanges and samHnfIndex")
  private val maxNode = (1 << chi.nodeIdBits) - 1
  private val allIds = rnfNodeIds ++ rniNodeIds ++ hnfNodeIds ++ snfNodeIds
  require(allIds.forall(id => id >= 0 && id <= maxNode), s"CHI node IDs out of [0, $maxNode]: $allIds")
  require(allIds.distinct.size == allIds.size, s"Duplicate CHI node IDs in ICN config: $allIds")
  private val addrLimit = BigInt(1) << chi.addrBits
  for (r, hIdx) <- samRanges.zip(samHnfIndex) do
    require(r.size > 0 && r.base >= 0 && r.end <= addrLimit, s"CHI SAM range '${r.name}' out of ${chi.addrBits}-bit space")
    require(hIdx >= 0 && hIdx < hnfNodeIds.size, s"CHI SAM range '${r.name}' maps to invalid HN-F index $hIdx")
  for i <- samRanges.indices; j <- (i + 1) until samRanges.size do
    require(!samRanges(i).overlaps(samRanges(j)), s"Overlapping CHI SAM ranges: ${samRanges(i).name} and ${samRanges(j).name}")

  def numRnf: Int = rnfNodeIds.size
  def numRni: Int = rniNodeIds.size
  def numHnf: Int = hnfNodeIds.size
  def numSnf: Int = snfNodeIds.size
  def isRing: Boolean = topology == "Ring"

class DitDahA1ChiIcnLayers(parameter: DitDahA1ChiIcnParameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiIcnProbe(parameter: DitDahA1ChiIcnParameter)
    extends DVBundle[DitDahA1ChiIcnParameter, DitDahA1ChiIcnLayers](parameter)

class DitDahA1ChiIcnIO(parameter: DitDahA1ChiIcnParameter) extends HWBundle(parameter):
  private val p = parameter.chi
  val clock      = Flipped(new ClockBundle)
  val reset      = Flipped(new ResetBundle)
  val rnf0       = Flipped(new ChiELinkPort(p, hasSnp = true))
  val rnf1       = Option.when(parameter.numRnf > 1)(Flipped(new ChiELinkPort(p, hasSnp = true)))
  val rnf2       = Option.when(parameter.numRnf > 2)(Flipped(new ChiELinkPort(p, hasSnp = true)))
  val rnf3       = Option.when(parameter.numRnf > 3)(Flipped(new ChiELinkPort(p, hasSnp = true)))
  val rni0       = Option.when(parameter.numRni > 0)(Flipped(new ChiELinkPort(p, hasSnp = false)))
  val rni1       = Option.when(parameter.numRni > 1)(Flipped(new ChiELinkPort(p, hasSnp = false)))
  val hnf0       = Aligned(new ChiELinkPort(p, hasSnp = true))
  val hnf1       = Option.when(parameter.numHnf > 1)(Aligned(new ChiELinkPort(p, hasSnp = true)))
  val hnfSnpTgt0 = Flipped(new ChiSnpTargetBundle(p.nodeIdBits))
  val hnfSnpTgt1 = Option.when(parameter.numHnf > 1)(Flipped(new ChiSnpTargetBundle(p.nodeIdBits)))
  val hnfMem0    = Flipped(new ChiELinkPort(p, hasSnp = false))
  val hnfMem1    = Option.when(parameter.numHnf > 1)(Flipped(new ChiELinkPort(p, hasSnp = false)))
  val snf0       = Aligned(new ChiELinkPort(p, hasSnp = false))
  val snf1       = Option.when(parameter.numSnf > 1)(Aligned(new ChiELinkPort(p, hasSnp = false)))
  val status     = Aligned(new PulseBundle)
  val idle       = Option.when(parameter.exportIdle)(Aligned(Bool()))

@generator
object DitDahA1ChiIcn
    extends Generator[DitDahA1ChiIcnParameter, DitDahA1ChiIcnLayers, DitDahA1ChiIcnIO, DitDahA1ChiIcnProbe]:
  override def moduleName(parameter: DitDahA1ChiIcnParameter): String = "DitDahA1ChiIcn"

  def architecture(parameter: DitDahA1ChiIcnParameter) =
    import ChiEChannelHelpers.*

    val io = summon[Interface[DitDahA1ChiIcnIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val p       = parameter.chi
    val stages  = p.pipelineStages
    val numRnf  = parameter.numRnf
    val numRni  = parameter.numRni
    val numHnf  = parameter.numHnf
    val numSnf  = parameter.numSnf

    val reqLayout = ChiEFlitCodec.reqLayout(p)
    val snpLayout = ChiEFlitCodec.snpLayout(p)
    val rspLayout = ChiEFlitCodec.rspLayout(p)
    val datLayout = ChiEFlitCodec.datLayout(p)

    val sStop = ChiELinkState.Stop.U(2)
    val sAct  = ChiELinkState.Activate.U(2)
    val sRun  = ChiELinkState.Run.U(2)
    val sDeac = ChiELinkState.Deactivate.U(2)

    val rnfPorts: Seq[Ref[ChiELinkPort]]         = Seq(io.rnf0) ++ io.rnf1 ++ io.rnf2 ++ io.rnf3
    val rniPorts: Seq[Ref[ChiELinkPort]]         = io.rni0.toSeq ++ io.rni1.toSeq
    val hnfPorts: Seq[Ref[ChiELinkPort]]         = Seq(io.hnf0) ++ io.hnf1
    val hnfSnpTgts: Seq[Ref[ChiSnpTargetBundle]] = Seq(io.hnfSnpTgt0) ++ io.hnfSnpTgt1
    val hnfMemPorts: Seq[Ref[ChiELinkPort]]      = Seq(io.hnfMem0) ++ io.hnfMem1
    val snfPorts: Seq[Ref[ChiELinkPort]]         = Seq(io.snf0) ++ io.snf1

    final case class SlicedRxHandle(
      rx: RxFifoHandle,
      drained: Referable[Bool],
      anyAct: Referable[Bool],
      flitBusy: Referable[Bool],
      lcrdvClearInStopAct: Referable[Bool],
      obsBit: Referable[Bool]
    )

    final case class SlicedTxHandle(
      tx: TxHandle,
      allRet: Referable[Bool],
      anyAct: Referable[Bool],
      flitBusy: Referable[Bool],
      obsBit: Referable[Bool]
    )

    // Helper: instantiate DitDahA1ChiLinkSlice on a single channel with exact pipeline flush tracking
    def sliceChannelIn(
      ext: Ref[ChiEChannel],
      flitBits: Int,
      rxState: Referable[UInt],
      txInRun: Referable[Bool],
      rxLinkActiveReq: Referable[Bool],
      isLCrdReturn: Referable[UInt] => Referable[Bool],
      deqReady: Referable[Bool]
    )(using Block): SlicedRxHandle =
      if stages == 0 then
        val rx = makeRxEndpoint(ext, flitBits, p.lCreditDepth, rxState, txInRun, rxLinkActiveReq, isLCrdReturn, deqReady, cutThrough = !parameter.isRing)
        val drained = rx.credEmptyNext & !ext.flitV & !ext.flitPend
        val anyAct  = ext.flitV | ext.flitPend | rx.lcrdvOut | rx.deqValid | (rx.creditsOut =/= 0.U(5))
        val flitBusy = ext.flitV | rx.deqValid | (rx.fifoUsed =/= 0.U(5))
        val clr     = !rx.lcrdvOut
        val obs     = ext.flitPend ^ rx.creditsOutNext.asBits.xorR
        SlicedRxHandle(rx, drained, anyAct, flitBusy, clr, obs)
      else
        val sl = DitDahA1ChiLinkSlice.instantiate(
          DitDahA1ChiLinkSliceParameter(
            flitBits = flitBits,
            lCreditDepth = p.lCreditDepth,
            pipelineStages = stages,
            enableFormalLayers = false,
            moduleNameOverride = s"DitDahA1ChiLinkSlice_w${flitBits}_s${stages}"
          )
        )
        sl.io.clock.clock := io.clock.clock
        sl.io.reset.reset := io.reset.reset
        sl.io.linkState   := rxState
        sl.io.in.flitPend := ext.flitPend
        sl.io.in.flitV    := ext.flitV
        sl.io.in.flit     := ext.flit
        ext.lcrdv         := sl.io.in.lcrdv
        val rx = makeRxEndpoint(sl.io.out, flitBits, p.lCreditDepth, rxState, txInRun, rxLinkActiveReq, isLCrdReturn, deqReady, cutThrough = !parameter.isRing)
        val inStop = rxState === sStop
        val lcrdvTrack = Seq.fill(stages)(RegInit(false.B))
        val fwdVTrack  = Seq.fill(stages)(RegInit(false.B))
        val fwdPTrack  = Seq.fill(stages)(RegInit(false.B))
        lcrdvTrack(0) := !inStop & rx.lcrdvOut
        fwdVTrack(0)  := !inStop & ext.flitV
        fwdPTrack(0)  := !inStop & ext.flitPend
        for k <- 1 until stages do
          lcrdvTrack(k) := lcrdvTrack(k - 1)
          fwdVTrack(k)  := fwdVTrack(k - 1)
          fwdPTrack(k)  := fwdPTrack(k - 1)
        val lcrdvTrackAny = lcrdvTrack.foldLeft[Referable[Bool]](false.B)(_ | _)
        val fwdVTrackAny  = fwdVTrack.foldLeft[Referable[Bool]](false.B)(_ | _)
        val fwdTrackAny   = (fwdVTrack ++ fwdPTrack).foldLeft[Referable[Bool]](false.B)(_ | _)
        val drained = rx.credEmptyNext & !sl.io.in.lcrdv & !lcrdvTrackAny & !fwdTrackAny &
          !sl.io.out.flitV & !sl.io.out.flitPend & !ext.flitV & !ext.flitPend
        val anyAct  = ext.flitV | ext.flitPend | sl.io.out.flitV | sl.io.out.flitPend |
          sl.io.in.lcrdv | rx.lcrdvOut | lcrdvTrackAny | fwdTrackAny | rx.deqValid | (rx.creditsOut =/= 0.U(5))
        val flitBusy = ext.flitV | sl.io.out.flitV | fwdVTrackAny | rx.deqValid | (rx.fifoUsed =/= 0.U(5))
        val clr     = !rx.lcrdvOut & !lcrdvTrackAny & !sl.io.in.lcrdv
        val obs     = sl.io.out.flitPend ^ rx.creditsOutNext.asBits.xorR ^
          lcrdvTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
          fwdVTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
          fwdPTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _)
        SlicedRxHandle(rx, drained, anyAct, flitBusy, clr, obs)

    def sliceChannelOut(
      ext: Ref[ChiEChannel],
      flitBits: Int,
      txState: Referable[UInt],
      enqValid: Referable[Bool],
      enqFlit: Referable[UInt]
    )(using Block): SlicedTxHandle =
      // makeTxEndpoint already registers FLITPEND/FLITV/FLIT on every ICN output port,
      // and sliceChannelIn registers every input port, so outStages = max(0, stages - 1)
      // preserves zero combinational input->output paths at stages >= 1 while saving 1 cycle/hop.
      val outStages = math.max(0, stages - 1)
      if outStages == 0 then
        val tx = makeTxEndpoint(ext, flitBits, p.lCreditDepth, txState, enqValid, enqFlit)
        val allRet = tx.allReturned & !ext.lcrdv
        val anyAct = tx.flitPendOut | tx.flitVOut | ext.lcrdv | (tx.credits =/= 0.U(5))
        val flitBusy = tx.flitVOut
        SlicedTxHandle(tx, allRet, anyAct, flitBusy, tx.flitPendOut)
      else
        val sl = DitDahA1ChiLinkSlice.instantiate(
          DitDahA1ChiLinkSliceParameter(
            flitBits = flitBits,
            lCreditDepth = p.lCreditDepth,
            pipelineStages = outStages,
            enableFormalLayers = false,
            moduleNameOverride = s"DitDahA1ChiLinkSlice_w${flitBits}_s${outStages}"
          )
        )
        sl.io.clock.clock := io.clock.clock
        sl.io.reset.reset := io.reset.reset
        sl.io.linkState   := txState
        val tx = makeTxEndpoint(sl.io.in, flitBits, p.lCreditDepth, txState, enqValid, enqFlit)
        ext.flitPend      := sl.io.out.flitPend
        ext.flitV         := sl.io.out.flitV
        ext.flit          := sl.io.out.flit
        sl.io.out.lcrdv   := ext.lcrdv
        val inStop = txState === sStop
        val fwdVTrack = Seq.fill(outStages)(RegInit(false.B))
        val fwdPTrack = Seq.fill(outStages)(RegInit(false.B))
        val bwdLTrack = Seq.fill(outStages)(RegInit(false.B))
        fwdVTrack(0) := !inStop & tx.flitVOut
        fwdPTrack(0) := !inStop & tx.flitPendOut
        bwdLTrack(0) := !inStop & ext.lcrdv
        for k <- 1 until outStages do
          fwdVTrack(k) := fwdVTrack(k - 1)
          fwdPTrack(k) := fwdPTrack(k - 1)
          bwdLTrack(k) := bwdLTrack(k - 1)
        val fwdVTrackAny = fwdVTrack.foldLeft[Referable[Bool]](false.B)(_ | _)
        val txPipeAny = (fwdVTrack ++ fwdPTrack ++ bwdLTrack).foldLeft[Referable[Bool]](false.B)(_ | _)
        val allRet    = tx.allReturned & !sl.io.out.flitV & !sl.io.out.flitPend & !sl.io.in.lcrdv & !ext.lcrdv & !txPipeAny
        val anyAct    = tx.flitPendOut | tx.flitVOut | sl.io.out.flitPend | sl.io.out.flitV | sl.io.in.lcrdv | ext.lcrdv | txPipeAny | (tx.credits =/= 0.U(5))
        val flitBusy  = tx.flitVOut | sl.io.out.flitV | fwdVTrackAny
        val obs       = tx.flitPendOut ^
          fwdVTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
          fwdPTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
          bwdLTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _)
        SlicedTxHandle(tx, allRet, anyAct, flitBusy, obs)

    def delayUInt(src: Referable[UInt], width: Int)(using Block): Referable[UInt] =
      if stages == 0 then src
      else
        val regs = Seq.fill(stages)(RegInit(0.U(width)))
        regs(0) := src
        for k <- 1 until stages do regs(k) := regs(k - 1)
        regs(stages - 1)

    // Helper: attach Coupled Symmetric Link Activation FSM to a Flipped (RN/HN-F mem) or Aligned (HN-F/SN-F) port
    final case class LinkFsmWrap(
      txState: Referable[UInt],
      rxState: Referable[UInt],
      txInRun: Referable[Bool],
      rxActOrRun: Referable[Bool],
      rxActiveReq: Referable[Bool],
      txActiveAck: Referable[Bool],
      txActiveReqOut: Referable[Bool],
      rxActiveAckOut: Referable[Bool],
      txSActiveOut: Referable[Bool],
      rxSendLcrdv: Referable[Bool],
      rxCreditsOut: Referable[UInt],
      txEnable: Wire[Bool],
      txHasPend: Wire[Bool],
      txAllRet: Wire[Bool],
      rxCanDeac: Wire[Bool],
      txSActiveExtra: Wire[Bool],
      obsBit: Referable[Bool]
    )

    def makeFlippedPortFsm(port: Ref[ChiELinkPort])(using Block): LinkFsmWrap =
      val fsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
      val txEnable       = Wire(Bool())
      val txHasPend      = Wire(Bool())
      val txAllRet       = Wire(Bool())
      val rxCanDeac      = Wire(Bool())
      val txSActiveExtra = Wire(Bool())
      fsm.io.clock.clock          := io.clock.clock
      fsm.io.reset.reset          := io.reset.reset
      fsm.io.txEnable             := txEnable
      fsm.io.txHasPending         := txHasPend
      fsm.io.txAllCreditsReturned := txAllRet
      fsm.io.txLinkActiveAck      := port.rxLinkActiveAck
      fsm.io.rxLinkActiveReq      := port.txLinkActiveReq
      fsm.io.rxSActive            := port.txSActive
      fsm.io.rxReady              := (fsm.io.txState =/= sDeac) & !((fsm.io.txState === sStop) & port.rxLinkActiveAck)
      fsm.io.rxCreditFree         := false.B
      fsm.io.rxFlitV              := false.B
      fsm.io.rxCanDeactivate      := rxCanDeac
      val sActComb = fsm.io.txSActive | (fsm.io.txState =/= sStop) | (fsm.io.rxState =/= sStop) |
        fsm.io.txLinkActiveReq | fsm.io.rxLinkActiveAck | txSActiveExtra
      port.rxLinkActiveReq        := fsm.io.txLinkActiveReq
      port.rxSActive              := sActComb
      port.txLinkActiveAck        := fsm.io.rxLinkActiveAck
      val obs = fsm.io.txCanSendFlit ^ fsm.io.txReturnCredits ^ fsm.io.rxSendLcrdv ^ fsm.io.rxActive ^ fsm.io.rxCreditsOut.asBits.xorR
      LinkFsmWrap(
        txState = fsm.io.txState,
        rxState = fsm.io.rxState,
        txInRun = fsm.io.txCanSendFlit,
        rxActOrRun = (fsm.io.rxState === sAct) | (fsm.io.rxState === sRun),
        rxActiveReq = port.txLinkActiveReq,
        txActiveAck = port.rxLinkActiveAck,
        txActiveReqOut = fsm.io.txLinkActiveReq,
        rxActiveAckOut = fsm.io.rxLinkActiveAck,
        txSActiveOut = sActComb,
        rxSendLcrdv = fsm.io.rxSendLcrdv,
        rxCreditsOut = fsm.io.rxCreditsOut,
        txEnable = txEnable,
        txHasPend = txHasPend,
        txAllRet = txAllRet,
        rxCanDeac = rxCanDeac,
        txSActiveExtra = txSActiveExtra,
        obsBit = obs
      )

    def makeAlignedPortFsm(port: Ref[ChiELinkPort])(using Block): LinkFsmWrap =
      val fsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
      val txEnable       = Wire(Bool())
      val txHasPend      = Wire(Bool())
      val txAllRet       = Wire(Bool())
      val rxCanDeac      = Wire(Bool())
      val txSActiveExtra = Wire(Bool())
      fsm.io.clock.clock          := io.clock.clock
      fsm.io.reset.reset          := io.reset.reset
      fsm.io.txEnable             := txEnable
      fsm.io.txHasPending         := txHasPend
      fsm.io.txAllCreditsReturned := txAllRet
      fsm.io.txLinkActiveAck      := port.txLinkActiveAck
      fsm.io.rxLinkActiveReq      := port.rxLinkActiveReq
      fsm.io.rxSActive            := port.rxSActive
      fsm.io.rxReady              := (fsm.io.txState =/= sDeac) & !((fsm.io.txState === sStop) & port.txLinkActiveAck)
      fsm.io.rxCreditFree         := false.B
      fsm.io.rxFlitV              := false.B
      fsm.io.rxCanDeactivate      := rxCanDeac
      val sActComb = fsm.io.txSActive | (fsm.io.txState =/= sStop) | (fsm.io.rxState =/= sStop) |
        fsm.io.txLinkActiveReq | fsm.io.rxLinkActiveAck | txSActiveExtra
      port.txLinkActiveReq        := fsm.io.txLinkActiveReq
      port.txSActive              := sActComb
      port.rxLinkActiveAck        := fsm.io.rxLinkActiveAck
      val obs = fsm.io.txCanSendFlit ^ fsm.io.txReturnCredits ^ fsm.io.rxSendLcrdv ^ fsm.io.rxActive ^ fsm.io.rxCreditsOut.asBits.xorR
      LinkFsmWrap(
        txState = fsm.io.txState,
        rxState = fsm.io.rxState,
        txInRun = fsm.io.txCanSendFlit,
        rxActOrRun = (fsm.io.rxState === sAct) | (fsm.io.rxState === sRun),
        rxActiveReq = port.rxLinkActiveReq,
        txActiveAck = port.txLinkActiveAck,
        txActiveReqOut = fsm.io.txLinkActiveReq,
        rxActiveAckOut = fsm.io.rxLinkActiveAck,
        txSActiveOut = sActComb,
        rxSendLcrdv = fsm.io.rxSendLcrdv,
        rxCreditsOut = fsm.io.rxCreditsOut,
        txEnable = txEnable,
        txHasPend = txHasPend,
        txAllRet = txAllRet,
        rxCanDeac = rxCanDeac,
        txSActiveExtra = txSActiveExtra,
        obsBit = obs
      )

    // -------------------------------------------------------------------------
    // 1. Instantiate Link FSMs + Sliced L-Credit RX/TX Endpoints for Every Port
    // -------------------------------------------------------------------------
    val rnfFsms    = rnfPorts.map(makeFlippedPortFsm)
    val rniFsms    = rniPorts.map(makeFlippedPortFsm)
    val hnfFsms    = hnfPorts.map(makeAlignedPortFsm)
    val hnfMemFsms = hnfMemPorts.map(makeFlippedPortFsm)
    val snfFsms    = snfPorts.map(makeAlignedPortFsm)

    // Ready wires for RX endpoints and Valid/Flit wires for TX endpoints
    val rnfReqDeqReady    = Seq.fill(numRnf)(Wire(Bool()))
    val rnfRspDeqReady    = Seq.fill(numRnf)(Wire(Bool()))
    val rnfDatDeqReady    = Seq.fill(numRnf)(Wire(Bool()))
    val rnfSnpEnqValid    = Seq.fill(numRnf)(Wire(Bool()))
    val rnfSnpEnqFlit     = Seq.fill(numRnf)(Wire(UInt(p.snpFlitBits)))
    val rnfRspEnqValid    = Seq.fill(numRnf)(Wire(Bool()))
    val rnfRspEnqFlit     = Seq.fill(numRnf)(Wire(UInt(p.rspFlitBits)))
    val rnfDatEnqValid    = Seq.fill(numRnf)(Wire(Bool()))
    val rnfDatEnqFlit     = Seq.fill(numRnf)(Wire(UInt(p.datFlitBits)))

    val rniReqDeqReady    = Seq.fill(numRni)(Wire(Bool()))
    val rniRspDeqReady    = Seq.fill(numRni)(Wire(Bool()))
    val rniDatDeqReady    = Seq.fill(numRni)(Wire(Bool()))
    val rniRspEnqValid    = Seq.fill(numRni)(Wire(Bool()))
    val rniRspEnqFlit     = Seq.fill(numRni)(Wire(UInt(p.rspFlitBits)))
    val rniDatEnqValid    = Seq.fill(numRni)(Wire(Bool()))
    val rniDatEnqFlit     = Seq.fill(numRni)(Wire(UInt(p.datFlitBits)))

    val hnfReqEnqValid    = Seq.fill(numHnf)(Wire(Bool()))
    val hnfReqEnqFlit     = Seq.fill(numHnf)(Wire(UInt(p.reqFlitBits)))
    val hnfRspEnqValid    = Seq.fill(numHnf)(Wire(Bool()))
    val hnfRspEnqFlit     = Seq.fill(numHnf)(Wire(UInt(p.rspFlitBits)))
    val hnfDatEnqValid    = Seq.fill(numHnf)(Wire(Bool()))
    val hnfDatEnqFlit     = Seq.fill(numHnf)(Wire(UInt(p.datFlitBits)))
    val hnfSnpDeqReady    = Seq.fill(numHnf)(Wire(Bool()))
    val hnfRspDeqReady    = Seq.fill(numHnf)(Wire(Bool()))
    val hnfDatDeqReady    = Seq.fill(numHnf)(Wire(Bool()))

    val hnfMemReqDeqReady = Seq.fill(numHnf)(Wire(Bool()))
    val hnfMemRspDeqReady = Seq.fill(numHnf)(Wire(Bool()))
    val hnfMemDatDeqReady = Seq.fill(numHnf)(Wire(Bool()))
    val hnfMemRspEnqValid = Seq.fill(numHnf)(Wire(Bool()))
    val hnfMemRspEnqFlit  = Seq.fill(numHnf)(Wire(UInt(p.rspFlitBits)))
    val hnfMemDatEnqValid = Seq.fill(numHnf)(Wire(Bool()))
    val hnfMemDatEnqFlit  = Seq.fill(numHnf)(Wire(UInt(p.datFlitBits)))

    val snfReqEnqValid    = Seq.fill(numSnf)(Wire(Bool()))
    val snfReqEnqFlit     = Seq.fill(numSnf)(Wire(UInt(p.reqFlitBits)))
    val snfRspEnqValid    = Seq.fill(numSnf)(Wire(Bool()))
    val snfRspEnqFlit     = Seq.fill(numSnf)(Wire(UInt(p.rspFlitBits)))
    val snfDatEnqValid    = Seq.fill(numSnf)(Wire(Bool()))
    val snfDatEnqFlit     = Seq.fill(numSnf)(Wire(UInt(p.datFlitBits)))
    val snfRspDeqReady    = Seq.fill(numSnf)(Wire(Bool()))
    val snfDatDeqReady    = Seq.fill(numSnf)(Wire(Bool()))

    val isReqRet: Referable[UInt] => Referable[Bool] = raw => fieldU(raw, reqLayout, "opcode") === ChiEReqOp.ReqLCrdReturn.U(7)
    val isSnpRet: Referable[UInt] => Referable[Bool] = raw => fieldU(raw, snpLayout, "opcode") === ChiESnpOp.SnpLCrdReturn.U(5)
    val isRspRet: Referable[UInt] => Referable[Bool] = raw => fieldU(raw, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5)
    val isDatRet: Referable[UInt] => Referable[Bool] = raw => fieldU(raw, datLayout, "opcode") === ChiEDatOp.DataLCrdReturn.U(4)

    val rnfReqRxSl = Seq.tabulate(numRnf)(i => sliceChannelIn(rnfPorts(i).txReq, p.reqFlitBits, rnfFsms(i).rxState, rnfFsms(i).txInRun, rnfFsms(i).rxActiveReq, isReqRet, rnfReqDeqReady(i)))
    val rnfRspRxSl = Seq.tabulate(numRnf)(i => sliceChannelIn(rnfPorts(i).txRsp, p.rspFlitBits, rnfFsms(i).rxState, rnfFsms(i).txInRun, rnfFsms(i).rxActiveReq, isRspRet, rnfRspDeqReady(i)))
    val rnfDatRxSl = Seq.tabulate(numRnf)(i => sliceChannelIn(rnfPorts(i).txDat, p.datFlitBits, rnfFsms(i).rxState, rnfFsms(i).txInRun, rnfFsms(i).rxActiveReq, isDatRet, rnfDatDeqReady(i)))
    val rnfReqRx = rnfReqRxSl.map(_.rx)
    val rnfRspRx = rnfRspRxSl.map(_.rx)
    val rnfDatRx = rnfDatRxSl.map(_.rx)
    val rnfSnpTxSl = Seq.tabulate(numRnf)(i => sliceChannelOut(rnfPorts(i).rxSnp.get, p.snpFlitBits, rnfFsms(i).txState, rnfSnpEnqValid(i), rnfSnpEnqFlit(i)))
    val rnfRspTxSl = Seq.tabulate(numRnf)(i => sliceChannelOut(rnfPorts(i).rxRsp, p.rspFlitBits, rnfFsms(i).txState, rnfRspEnqValid(i), rnfRspEnqFlit(i)))
    val rnfDatTxSl = Seq.tabulate(numRnf)(i => sliceChannelOut(rnfPorts(i).rxDat, p.datFlitBits, rnfFsms(i).txState, rnfDatEnqValid(i), rnfDatEnqFlit(i)))
    val rnfSnpTx = rnfSnpTxSl.map(_.tx)
    val rnfRspTx = rnfRspTxSl.map(_.tx)
    val rnfDatTx = rnfDatTxSl.map(_.tx)

    val rniReqRxSl = Seq.tabulate(numRni)(i => sliceChannelIn(rniPorts(i).txReq, p.reqFlitBits, rniFsms(i).rxState, rniFsms(i).txInRun, rniFsms(i).rxActiveReq, isReqRet, rniReqDeqReady(i)))
    val rniRspRxSl = Seq.tabulate(numRni)(i => sliceChannelIn(rniPorts(i).txRsp, p.rspFlitBits, rniFsms(i).rxState, rniFsms(i).txInRun, rniFsms(i).rxActiveReq, isRspRet, rniRspDeqReady(i)))
    val rniDatRxSl = Seq.tabulate(numRni)(i => sliceChannelIn(rniPorts(i).txDat, p.datFlitBits, rniFsms(i).rxState, rniFsms(i).txInRun, rniFsms(i).rxActiveReq, isDatRet, rniDatDeqReady(i)))
    val rniReqRx = rniReqRxSl.map(_.rx)
    val rniRspRx = rniRspRxSl.map(_.rx)
    val rniDatRx = rniDatRxSl.map(_.rx)
    val rniRspTxSl = Seq.tabulate(numRni)(i => sliceChannelOut(rniPorts(i).rxRsp, p.rspFlitBits, rniFsms(i).txState, rniRspEnqValid(i), rniRspEnqFlit(i)))
    val rniDatTxSl = Seq.tabulate(numRni)(i => sliceChannelOut(rniPorts(i).rxDat, p.datFlitBits, rniFsms(i).txState, rniDatEnqValid(i), rniDatEnqFlit(i)))
    val rniRspTx = rniRspTxSl.map(_.tx)
    val rniDatTx = rniDatTxSl.map(_.tx)

    // For HN-F SNP, pack (snpTgtId ## snpFlit) through a dedicated sliced RX FIFO so target routing stays 100% cycle-aligned
    val snpTaggedW = p.snpFlitBits + p.nodeIdBits
    val hnfSnpRxSl = Seq.tabulate(numHnf) { h =>
      val ext = hnfPorts(h).rxSnp.get
      if stages == 0 then
        val rx = makeRxEndpointRaw(
          ext.flitV,
          (hnfSnpTgts(h).nodeId.asBits ## ext.flit.asBits).asUInt,
          snpTaggedW, p.lCreditDepth, hnfFsms(h).rxState, hnfFsms(h).txInRun, hnfFsms(h).rxActiveReq,
          raw => isSnpRet(raw.asBits.bits(p.snpFlitBits - 1, 0).asUInt),
          hnfSnpDeqReady(h),
          cutThrough = !parameter.isRing
        )
        ext.lcrdv := rx.lcrdvOut
        val drained = rx.credEmptyNext & !ext.flitV & !ext.flitPend
        val anyAct  = ext.flitV | ext.flitPend | rx.lcrdvOut | rx.deqValid | (rx.creditsOut =/= 0.U(5))
        val flitBusy = ext.flitV | rx.deqValid | (rx.fifoUsed =/= 0.U(5))
        val clr     = !rx.lcrdvOut
        val obs     = ext.flitPend ^ rx.creditsOutNext.asBits.xorR
        SlicedRxHandle(rx, drained, anyAct, flitBusy, clr, obs)
      else
        val sl = DitDahA1ChiLinkSlice.instantiate(
          DitDahA1ChiLinkSliceParameter(
            flitBits = p.snpFlitBits,
            lCreditDepth = p.lCreditDepth,
            pipelineStages = stages,
            enableFormalLayers = false,
            moduleNameOverride = s"DitDahA1ChiLinkSlice_w${p.snpFlitBits}_s${stages}"
          )
        )
        sl.io.clock.clock := io.clock.clock
        sl.io.reset.reset := io.reset.reset
        sl.io.linkState   := hnfFsms(h).rxState
        sl.io.in.flitPend := ext.flitPend
        sl.io.in.flitV    := ext.flitV
        sl.io.in.flit     := ext.flit
        ext.lcrdv         := sl.io.in.lcrdv
        val dTgt = delayUInt(hnfSnpTgts(h).nodeId, p.nodeIdBits)
        val rx = makeRxEndpointRaw(
          sl.io.out.flitV,
          (dTgt.asBits ## sl.io.out.flit.asBits).asUInt,
          snpTaggedW, p.lCreditDepth, hnfFsms(h).rxState, hnfFsms(h).txInRun, hnfFsms(h).rxActiveReq,
          raw => isSnpRet(raw.asBits.bits(p.snpFlitBits - 1, 0).asUInt),
          hnfSnpDeqReady(h),
          cutThrough = !parameter.isRing
        )
        sl.io.out.lcrdv := rx.lcrdvOut
        val inStop = hnfFsms(h).rxState === sStop
        val lcrdvTrack = Seq.fill(stages)(RegInit(false.B))
        val fwdVTrack  = Seq.fill(stages)(RegInit(false.B))
        val fwdPTrack  = Seq.fill(stages)(RegInit(false.B))
        lcrdvTrack(0) := !inStop & rx.lcrdvOut
        fwdVTrack(0)  := !inStop & ext.flitV
        fwdPTrack(0)  := !inStop & ext.flitPend
        for k <- 1 until stages do
          lcrdvTrack(k) := lcrdvTrack(k - 1)
          fwdVTrack(k)  := fwdVTrack(k - 1)
          fwdPTrack(k)  := fwdPTrack(k - 1)
        val lcrdvTrackAny = lcrdvTrack.foldLeft[Referable[Bool]](false.B)(_ | _)
        val fwdVTrackAny  = fwdVTrack.foldLeft[Referable[Bool]](false.B)(_ | _)
        val fwdTrackAny   = (fwdVTrack ++ fwdPTrack).foldLeft[Referable[Bool]](false.B)(_ | _)
        val drained = rx.credEmptyNext & !sl.io.in.lcrdv & !lcrdvTrackAny & !fwdTrackAny &
          !sl.io.out.flitV & !sl.io.out.flitPend & !ext.flitV & !ext.flitPend
        val anyAct  = ext.flitV | ext.flitPend | sl.io.out.flitV | sl.io.out.flitPend |
          sl.io.in.lcrdv | rx.lcrdvOut | lcrdvTrackAny | fwdTrackAny | rx.deqValid | (rx.creditsOut =/= 0.U(5))
        val flitBusy = ext.flitV | sl.io.out.flitV | fwdVTrackAny | rx.deqValid | (rx.fifoUsed =/= 0.U(5))
        val clr     = !rx.lcrdvOut & !lcrdvTrackAny & !sl.io.in.lcrdv
        val obs     = sl.io.out.flitPend ^ rx.creditsOutNext.asBits.xorR ^
          lcrdvTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
          fwdVTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _) ^
          fwdPTrack.foldLeft[Referable[Bool]](false.B)(_ ^ _)
        SlicedRxHandle(rx, drained, anyAct, flitBusy, clr, obs)
    }
    val hnfSnpRx = hnfSnpRxSl.map(_.rx)
    val hnfRspRxSl = Seq.tabulate(numHnf)(h => sliceChannelIn(hnfPorts(h).rxRsp, p.rspFlitBits, hnfFsms(h).rxState, hnfFsms(h).txInRun, hnfFsms(h).rxActiveReq, isRspRet, hnfRspDeqReady(h)))
    val hnfDatRxSl = Seq.tabulate(numHnf)(h => sliceChannelIn(hnfPorts(h).rxDat, p.datFlitBits, hnfFsms(h).rxState, hnfFsms(h).txInRun, hnfFsms(h).rxActiveReq, isDatRet, hnfDatDeqReady(h)))
    val hnfRspRx = hnfRspRxSl.map(_.rx)
    val hnfDatRx = hnfDatRxSl.map(_.rx)
    val hnfReqTxSl = Seq.tabulate(numHnf)(h => sliceChannelOut(hnfPorts(h).txReq, p.reqFlitBits, hnfFsms(h).txState, hnfReqEnqValid(h), hnfReqEnqFlit(h)))
    val hnfRspTxSl = Seq.tabulate(numHnf)(h => sliceChannelOut(hnfPorts(h).txRsp, p.rspFlitBits, hnfFsms(h).txState, hnfRspEnqValid(h), hnfRspEnqFlit(h)))
    val hnfDatTxSl = Seq.tabulate(numHnf)(h => sliceChannelOut(hnfPorts(h).txDat, p.datFlitBits, hnfFsms(h).txState, hnfDatEnqValid(h), hnfDatEnqFlit(h)))
    val hnfReqTx = hnfReqTxSl.map(_.tx)
    val hnfRspTx = hnfRspTxSl.map(_.tx)
    val hnfDatTx = hnfDatTxSl.map(_.tx)

    val hnfMemReqRxSl = Seq.tabulate(numHnf)(h => sliceChannelIn(hnfMemPorts(h).txReq, p.reqFlitBits, hnfMemFsms(h).rxState, hnfMemFsms(h).txInRun, hnfMemFsms(h).rxActiveReq, isReqRet, hnfMemReqDeqReady(h)))
    val hnfMemRspRxSl = Seq.tabulate(numHnf)(h => sliceChannelIn(hnfMemPorts(h).txRsp, p.rspFlitBits, hnfMemFsms(h).rxState, hnfMemFsms(h).txInRun, hnfMemFsms(h).rxActiveReq, isRspRet, hnfMemRspDeqReady(h)))
    val hnfMemDatRxSl = Seq.tabulate(numHnf)(h => sliceChannelIn(hnfMemPorts(h).txDat, p.datFlitBits, hnfMemFsms(h).rxState, hnfMemFsms(h).txInRun, hnfMemFsms(h).rxActiveReq, isDatRet, hnfMemDatDeqReady(h)))
    val hnfMemReqRx = hnfMemReqRxSl.map(_.rx)
    val hnfMemRspRx = hnfMemRspRxSl.map(_.rx)
    val hnfMemDatRx = hnfMemDatRxSl.map(_.rx)
    val hnfMemRspTxSl = Seq.tabulate(numHnf)(h => sliceChannelOut(hnfMemPorts(h).rxRsp, p.rspFlitBits, hnfMemFsms(h).txState, hnfMemRspEnqValid(h), hnfMemRspEnqFlit(h)))
    val hnfMemDatTxSl = Seq.tabulate(numHnf)(h => sliceChannelOut(hnfMemPorts(h).rxDat, p.datFlitBits, hnfMemFsms(h).txState, hnfMemDatEnqValid(h), hnfMemDatEnqFlit(h)))
    val hnfMemRspTx = hnfMemRspTxSl.map(_.tx)
    val hnfMemDatTx = hnfMemDatTxSl.map(_.tx)

    val snfRspRxSl = Seq.tabulate(numSnf)(s => sliceChannelIn(snfPorts(s).rxRsp, p.rspFlitBits, snfFsms(s).rxState, snfFsms(s).txInRun, snfFsms(s).rxActiveReq, isRspRet, snfRspDeqReady(s)))
    val snfDatRxSl = Seq.tabulate(numSnf)(s => sliceChannelIn(snfPorts(s).rxDat, p.datFlitBits, snfFsms(s).rxState, snfFsms(s).txInRun, snfFsms(s).rxActiveReq, isDatRet, snfDatDeqReady(s)))
    val snfRspRx = snfRspRxSl.map(_.rx)
    val snfDatRx = snfDatRxSl.map(_.rx)
    val snfReqTxSl = Seq.tabulate(numSnf)(s => sliceChannelOut(snfPorts(s).txReq, p.reqFlitBits, snfFsms(s).txState, snfReqEnqValid(s), snfReqEnqFlit(s)))
    val snfRspTxSl = Seq.tabulate(numSnf)(s => sliceChannelOut(snfPorts(s).txRsp, p.rspFlitBits, snfFsms(s).txState, snfRspEnqValid(s), snfRspEnqFlit(s)))
    val snfDatTxSl = Seq.tabulate(numSnf)(s => sliceChannelOut(snfPorts(s).txDat, p.datFlitBits, snfFsms(s).txState, snfDatEnqValid(s), snfDatEnqFlit(s)))
    val snfReqTx = snfReqTxSl.map(_.tx)
    val snfRspTx = snfRspTxSl.map(_.tx)
    val snfDatTx = snfDatTxSl.map(_.tx)

    val allRxSlices: Seq[SlicedRxHandle] =
      rnfReqRxSl ++ rnfRspRxSl ++ rnfDatRxSl ++ rniReqRxSl ++ rniRspRxSl ++ rniDatRxSl ++
      hnfSnpRxSl ++ hnfRspRxSl ++ hnfDatRxSl ++ hnfMemReqRxSl ++ hnfMemRspRxSl ++ hnfMemDatRxSl ++
      snfRspRxSl ++ snfDatRxSl
    val allTxSlices: Seq[SlicedTxHandle] =
      rnfSnpTxSl ++ rnfRspTxSl ++ rnfDatTxSl ++ rniRspTxSl ++ rniDatTxSl ++
      hnfReqTxSl ++ hnfRspTxSl ++ hnfDatTxSl ++ hnfMemRspTxSl ++ hnfMemDatTxSl ++
      snfReqTxSl ++ snfRspTxSl ++ snfDatTxSl
    val allSliceObs: Seq[Referable[Bool]] = allRxSlices.map(_.obsBit) ++ allTxSlices.map(_.obsBit)

    // Connect Coupled Symmetric Link FSM controls & zero-lag TXSACTIVE
    val anyRnActive =
      ((0 until numRnf).map(i => rnfFsms(i).rxActiveReq | rnfFsms(i).rxActOrRun) ++
       (0 until numRni).map(i => rniFsms(i).rxActiveReq | rniFsms(i).rxActOrRun)).reduce(_ | _)
    val anyHnfMemActive = (0 until numHnf).map(h => hnfMemFsms(h).rxActiveReq | hnfMemFsms(h).rxActOrRun).reduce(_ | _)

    val anyHnfSnpBusy = hnfSnpRxSl.map(_.flitBusy).reduce(_ | _)
    val snpRingBusy = Wire(Bool()); snpRingBusy := false.B
    val anyRnfSyscoReq: Referable[Bool] =
      if p.enableSysco then
        (0 until numRnf).map(i => rnfPorts(i).txSyscoReq.get).reduce(_ | _)
      else false.B
    val allHnfSyscoAck: Referable[Bool] =
      if p.enableSysco then
        (0 until numHnf).map(h => hnfPorts(h).txSyscoAck.get).reduce(_ & _)
      else true.B
    val anyHnfSyscoAck: Referable[Bool] =
      if p.enableSysco then
        (0 until numHnf).map(h => hnfPorts(h).txSyscoAck.get).reduce(_ | _)
      else false.B
    val rnfSyscoAckRegs = Option.when(p.enableSysco)(Seq.fill(numRnf)(RegInit(false.B)))
    val rnfSyscoDisconn: Seq[Referable[Bool]] = (0 until numRnf).map { i =>
      if p.enableSysco then !rnfPorts(i).txSyscoReq.get & !rnfSyscoAckRegs.get(i) else false.B
    }

    for i <- 0 until numRnf do
      val f = rnfFsms(i)
      val txPendLocal = rnfSnpEnqValid(i) | rnfRspEnqValid(i) | rnfDatEnqValid(i)
      f.txEnable  := (f.rxActiveReq | f.rxActOrRun) & (f.rxState =/= sDeac)
      f.txHasPend := txPendLocal | f.rxActiveReq | f.rxActOrRun |
        rnfPorts(i).txReq.flitV | rnfPorts(i).txRsp.flitV | rnfPorts(i).txDat.flitV
      f.txAllRet  := rnfSnpTxSl(i).allRet & rnfRspTxSl(i).allRet & rnfDatTxSl(i).allRet
      f.rxCanDeac := rnfReqRxSl(i).drained & rnfRspRxSl(i).drained & rnfDatRxSl(i).drained &
        !f.rxSendLcrdv & (f.rxCreditsOut === 0.U(5)) & ((f.txState === sDeac) | (f.txState === sStop))
      f.txSActiveExtra := txPendLocal | rnfSnpTxSl(i).anyAct | rnfRspTxSl(i).anyAct | rnfDatTxSl(i).anyAct |
        rnfReqRxSl(i).anyAct | rnfRspRxSl(i).anyAct | rnfDatRxSl(i).anyAct
      if p.enableSysco then
        val syscoAckReg = rnfSyscoAckRegs.get(i)
        val rnfQuiesced = !txPendLocal & !anyHnfSnpBusy & !snpRingBusy &
          !rnfSnpTxSl(i).flitBusy & !rnfRspTxSl(i).flitBusy & !rnfDatTxSl(i).flitBusy &
          !rnfReqRxSl(i).flitBusy & !rnfRspRxSl(i).flitBusy & !rnfDatRxSl(i).flitBusy
        val canDropAck = rnfQuiesced & (anyRnfSyscoReq | !anyHnfSyscoAck)
        syscoAckReg := rnfPorts(i).txSyscoReq.get.?(
          allHnfSyscoAck.?(true.B, syscoAckReg),
          canDropAck.?(false.B, syscoAckReg)
        )
        rnfPorts(i).txSyscoAck.get := syscoAckReg
        rnfPorts(i).rxSyscoReq.get := false.B
    for i <- 0 until numRni do
      val f = rniFsms(i)
      val txPendLocal = rniRspEnqValid(i) | rniDatEnqValid(i)
      f.txEnable  := (f.rxActiveReq | f.rxActOrRun) & (f.rxState =/= sDeac)
      f.txHasPend := txPendLocal | f.rxActiveReq | f.rxActOrRun |
        rniPorts(i).txReq.flitV | rniPorts(i).txRsp.flitV | rniPorts(i).txDat.flitV
      f.txAllRet  := rniRspTxSl(i).allRet & rniDatTxSl(i).allRet
      f.rxCanDeac := rniReqRxSl(i).drained & rniRspRxSl(i).drained & rniDatRxSl(i).drained &
        !f.rxSendLcrdv & (f.rxCreditsOut === 0.U(5)) & ((f.txState === sDeac) | (f.txState === sStop))
      f.txSActiveExtra := txPendLocal | rniRspTxSl(i).anyAct | rniDatTxSl(i).anyAct |
        rniReqRxSl(i).anyAct | rniRspRxSl(i).anyAct | rniDatRxSl(i).anyAct
    for h <- 0 until numHnf do
      val f = hnfFsms(h)
      val txPendLocal = hnfReqEnqValid(h) | hnfRspEnqValid(h) | hnfDatEnqValid(h)
      f.txEnable  := (f.rxActiveReq | f.rxActOrRun | anyRnActive | txPendLocal) & (f.rxState =/= sDeac)
      f.txHasPend := txPendLocal | f.rxActiveReq | f.rxActOrRun |
        hnfPorts(h).rxSnp.get.flitV | hnfPorts(h).rxRsp.flitV | hnfPorts(h).rxDat.flitV
      f.txAllRet  := hnfReqTxSl(h).allRet & hnfRspTxSl(h).allRet & hnfDatTxSl(h).allRet
      f.rxCanDeac := hnfSnpRxSl(h).drained & hnfRspRxSl(h).drained & hnfDatRxSl(h).drained &
        !f.rxSendLcrdv & (f.rxCreditsOut === 0.U(5)) & ((f.txState === sDeac) | (f.txState === sStop))
      f.txSActiveExtra := txPendLocal | hnfReqTxSl(h).anyAct | hnfRspTxSl(h).anyAct | hnfDatTxSl(h).anyAct |
        hnfSnpRxSl(h).anyAct | hnfRspRxSl(h).anyAct | hnfDatRxSl(h).anyAct
      if p.enableSysco then
        hnfPorts(h).txSyscoReq.get := anyRnfSyscoReq
        hnfPorts(h).rxSyscoAck.get := false.B

      val mf = hnfMemFsms(h)
      val memPendLocal = hnfMemRspEnqValid(h) | hnfMemDatEnqValid(h)
      mf.txEnable  := (mf.rxActiveReq | mf.rxActOrRun) & (mf.rxState =/= sDeac)
      mf.txHasPend := memPendLocal | mf.rxActiveReq | mf.rxActOrRun |
        hnfMemPorts(h).txReq.flitV | hnfMemPorts(h).txRsp.flitV | hnfMemPorts(h).txDat.flitV
      mf.txAllRet  := hnfMemRspTxSl(h).allRet & hnfMemDatTxSl(h).allRet
      mf.rxCanDeac := hnfMemReqRxSl(h).drained & hnfMemRspRxSl(h).drained & hnfMemDatRxSl(h).drained &
        !mf.rxSendLcrdv & (mf.rxCreditsOut === 0.U(5)) & ((mf.txState === sDeac) | (mf.txState === sStop))
      mf.txSActiveExtra := memPendLocal | hnfMemRspTxSl(h).anyAct | hnfMemDatTxSl(h).anyAct |
        hnfMemReqRxSl(h).anyAct | hnfMemRspRxSl(h).anyAct | hnfMemDatRxSl(h).anyAct
    for s <- 0 until numSnf do
      val f = snfFsms(s)
      val txPendLocal = snfReqEnqValid(s) | snfRspEnqValid(s) | snfDatEnqValid(s)
      f.txEnable  := (f.rxActiveReq | f.rxActOrRun | anyRnActive | anyHnfMemActive | txPendLocal) & (f.rxState =/= sDeac)
      f.txHasPend := txPendLocal | f.rxActiveReq | f.rxActOrRun |
        snfPorts(s).rxRsp.flitV | snfPorts(s).rxDat.flitV
      f.txAllRet  := snfReqTxSl(s).allRet & snfRspTxSl(s).allRet & snfDatTxSl(s).allRet
      f.rxCanDeac := snfRspRxSl(s).drained & snfDatRxSl(s).drained &
        !f.rxSendLcrdv & (f.rxCreditsOut === 0.U(5)) & ((f.txState === sDeac) | (f.txState === sStop))
      f.txSActiveExtra := txPendLocal | snfReqTxSl(s).anyAct | snfRspTxSl(s).anyAct | snfDatTxSl(s).anyAct |
        snfRspRxSl(s).anyAct | snfDatRxSl(s).anyAct

    // -------------------------------------------------------------------------
    // 2. SAM Address Range & TgtID Routing Decoders
    // -------------------------------------------------------------------------
    val rnReqDstW  = log2Ceil(numHnf)
    val memReqDstW = log2Ceil(numSnf)
    val snpDstW    = log2Ceil(numRnf)
    val rspDatDstCount = numRnf + numRni + numHnf + numHnf + numSnf // [rnf..., rni..., hnf..., hnfMem..., snf...]
    val rspDatDstW     = log2Ceil(rspDatDstCount)

    def routeSamToHnf(addr: Referable[UInt])(using Block): Referable[UInt] =
      if numHnf == 1 then 0.U(rnReqDstW)
      else
        val out = Wire(UInt(rnReqDstW))
        out := 0.U(rnReqDstW)
        for (r, hIdx) <- parameter.samRanges.zip(parameter.samHnfIndex) do
          val inRange = (addr >= r.base.U(p.addrBits)) & (addr <= (r.end - 1).U(p.addrBits))
          when(inRange) { out := hIdx.U(rnReqDstW) }
        out

    def routeTgtToSnf(tgtId: Referable[UInt])(using Block): Referable[UInt] =
      if numSnf == 1 then 0.U(memReqDstW)
      else
        val out = Wire(UInt(memReqDstW))
        out := 0.U(memReqDstW)
        for s <- 0 until numSnf do
          when(tgtId === parameter.snfNodeIds(s).U(p.nodeIdBits)) { out := s.U(memReqDstW) }
        out

    def routeSnpToRnf(tgtId: Referable[UInt])(using Block): Referable[UInt] =
      if numRnf == 1 then 0.U(snpDstW)
      else
        val out = Wire(UInt(snpDstW))
        out := 0.U(snpDstW)
        for r <- 0 until numRnf do
          when(tgtId === parameter.rnfNodeIds(r).U(p.nodeIdBits)) { out := r.U(snpDstW) }
        out

    def routeRspDatDst(tgtId: Referable[UInt], fromSnf: Boolean)(using Block): Referable[UInt] =
      val out = Wire(UInt(rspDatDstW))
      out := 0.U(rspDatDstW)
      for r <- 0 until numRnf do
        when(tgtId === parameter.rnfNodeIds(r).U(p.nodeIdBits)) { out := r.U(rspDatDstW) }
      for i <- 0 until numRni do
        when(tgtId === parameter.rniNodeIds(i).U(p.nodeIdBits)) { out := (numRnf + i).U(rspDatDstW) }
      for h <- 0 until numHnf do
        val hnfPortIdx = if fromSnf then (numRnf + numRni + numHnf + h) else (numRnf + numRni + h)
        when(tgtId === parameter.hnfNodeIds(h).U(p.nodeIdBits)) { out := hnfPortIdx.U(rspDatDstW) }
      for s <- 0 until numSnf do
        when(tgtId === parameter.snfNodeIds(s).U(p.nodeIdBits)) { out := (numRnf + numRni + 2 * numHnf + s).U(rspDatDstW) }
      out

    // -------------------------------------------------------------------------
    // 3. Independent Deadlock-Free Channel Fabrics (Crossbar OR Bubble-Safe Ring)
    // -------------------------------------------------------------------------
    final case class FabricSrc(
      valid: Referable[Bool],
      flit: Referable[UInt],
      dstIdx: Referable[UInt],
      ready: Wire[Bool],
      stopIdx: Int,
      isUpstream: Referable[Bool] = false.B
    )
    final case class FabricDst(
      enqValid: Wire[Bool],
      enqFlit: Wire[UInt],
      enqReady: Referable[Bool],
      stopIdx: Int
    )
    final case class FabricMetrics(
      inCount: Referable[UInt],
      outCount: Referable[UInt],
      inFlight: Referable[UInt],
      upInjCount: Referable[UInt] = 0.U(6),
      ringCapacity: Int = 0,
      ringSlots: Seq[(Referable[Bool], Referable[UInt], Referable[UInt])] = Seq.empty
    )

    val numStops = numRnf + numRni + numHnf + numSnf

    def buildChannelFabric(
      flitBits: Int,
      dstW: Int,
      srcs: Seq[FabricSrc],
      dsts: Seq[FabricDst]
    )(using Block): FabricMetrics =
      val nSrc = srcs.size
      val nDst = dsts.size
      val srcIdxW = log2Ceil(nSrc)

      if !parameter.isRing then
        // Non-blocking per-destination Round-Robin Crossbar
        val winMatrix = Seq.fill(nDst, nSrc)(Wire(Bool()))
        for d <- 0 until nDst do
          val rr = RegInit(0.U(srcIdxW))
          val cands = (0 until nSrc).map(s => srcs(s).valid & (srcs(s).dstIdx === d.U(dstW)))
          val (anyV, sel) = rrSelect(cands, rr, srcIdxW)
          dsts(d).enqValid := anyV
          dsts(d).enqFlit  := srcs.head.flit
          for s <- 1 until nSrc do
            when(sel === s.U(srcIdxW)) { dsts(d).enqFlit := srcs(s).flit }
          for s <- 0 until nSrc do
            winMatrix(d)(s) := anyV & (sel === s.U(srcIdxW)) & dsts(d).enqReady
          when(anyV & dsts(d).enqReady) {
            if nSrc > 1 then
              rr := (sel === (nSrc - 1).U(srcIdxW)).?(0.U(srcIdxW), addW(sel, 1.U(srcIdxW), srcIdxW))
          }
        for s <- 0 until nSrc do
          srcs(s).ready := (0 until nDst).map[Referable[Bool]](d => winMatrix(d)(s)).reduce(_ | _)

        val inCnt = (0 until nSrc).map(s => boolU(srcs(s).valid & srcs(s).ready, 6)).foldLeft[Referable[UInt]](0.U(6))((a, b) => addW(a, b, 6))
        val outCnt = (0 until nDst).map(d => boolU(dsts(d).enqValid & dsts(d).enqReady, 6)).foldLeft[Referable[UInt]](0.U(6))((a, b) => addW(a, b, 6))
        FabricMetrics(inCnt, outCnt, 0.U(6))
      else
        // Lossless Deflection / Bubble-Flow-Controlled Pipelined Ring (zero drop, zero duplication, zero circular deadlock!)
        // Upstream/request-side sources reserve >= 1 empty bubble slot (upUsed < ringCap - 1) so progress/completion
        // sources can ALWAYS enter and drain without starvation even under heavy congestion.
        val hopStages = math.max(1, stages)
        val ringCap   = numStops * hopStages
        val maxUpOcc  = math.max(1, ringCap - 1)
        val rValid = Seq.fill(numStops)(Seq.fill(hopStages)(RegInit(false.B)))
        val rFlit  = Seq.fill(numStops)(Seq.fill(hopStages)(RegInit(0.U(flitBits))))
        val rDst   = Seq.fill(numStops)(Seq.fill(hopStages)(RegInit(0.U(dstW))))

        val curOcc = (for k <- 0 until numStops; st <- 0 until hopStages yield boolU(rValid(k)(st), 6))
          .foldLeft[Referable[UInt]](0.U(6))((a, b) => addW(a, b, 6))

        for s <- 0 until nSrc do srcs(s).ready := false.B
        for d <- 0 until nDst do
          dsts(d).enqValid := false.B
          dsts(d).enqFlit  := 0.U(flitBits)

        var upUsedRunning: Referable[UInt] = curOcc
        val upInjFires = scala.collection.mutable.ArrayBuffer.empty[Referable[Bool]]

        for k <- 0 until numStops do
          val prevStop = (k + numStops - 1) % numStops
          val inV      = rValid(prevStop)(hopStages - 1)
          val inFlit   = rFlit(prevStop)(hopStages - 1)
          val inDst    = rDst(prevStop)(hopStages - 1)

          val localDsts = dsts.indices.filter(d => dsts(d).stopIdx == k)
          val localSrcs = srcs.indices.filter(s => srcs(s).stopIdx == k)

          val ejectFires = localDsts.map { d =>
            val matchD = inV & (inDst === d.U(dstW))
            dsts(d).enqValid := matchD
            dsts(d).enqFlit  := inFlit
            matchD & dsts(d).enqReady
          }
          val anyEject = if ejectFires.isEmpty then false.B else ejectFires.reduce(_ | _)
          val slotFree = !inV | anyEject

          val injValid = Wire(Bool());          injValid := false.B
          val injFlit  = Wire(UInt(flitBits));  injFlit  := 0.U(flitBits)
          val injDst   = Wire(UInt(dstW));      injDst   := 0.U(dstW)

          if localSrcs.nonEmpty then
            val lIdxW    = log2Ceil(localSrcs.size)
            val lRr      = RegInit(0.U(lIdxW))
            val canUpInj = upUsedRunning < maxUpOcc.U(6)
            val lCands   = localSrcs.map(s => srcs(s).valid & (!srcs(s).isUpstream | canUpInj))
            val (lAny, lSel) = rrSelect(lCands, lRr, lIdxW)
            val doInj = slotFree & lAny
            injValid := doInj
            injFlit  := srcs(localSrcs.head).flit
            injDst   := srcs(localSrcs.head).dstIdx
            val chosenIsUp = Wire(Bool()); chosenIsUp := srcs(localSrcs.head).isUpstream
            for (s, li) <- localSrcs.zipWithIndex do
              when(lSel === li.U(lIdxW)) {
                injFlit    := srcs(s).flit
                injDst     := srcs(s).dstIdx
                chosenIsUp := srcs(s).isUpstream
              }
              srcs(s).ready := doInj & (lSel === li.U(lIdxW))
            val stopUpInj = doInj & chosenIsUp
            upInjFires += stopUpInj
            upUsedRunning = addW(upUsedRunning, boolU(stopUpInj, 6), 6)
            when(doInj) {
              if localSrcs.size > 1 then
                lRr := (lSel === (localSrcs.size - 1).U(lIdxW)).?(0.U(lIdxW), addW(lSel, 1.U(lIdxW), lIdxW))
            }

          when(injValid) {
            rValid(k)(0) := true.B
            rFlit(k)(0)  := injFlit
            rDst(k)(0)   := injDst
          }.otherwise {
            when(inV & !anyEject) {
              rValid(k)(0) := true.B
              rFlit(k)(0)  := inFlit
              rDst(k)(0)   := inDst
            }.otherwise {
              rValid(k)(0) := false.B
            }
          }
          for st <- 1 until hopStages do
            rValid(k)(st) := rValid(k)(st - 1)
            when(rValid(k)(st - 1)) {
              rFlit(k)(st) := rFlit(k)(st - 1)
              rDst(k)(st)  := rDst(k)(st - 1)
            }

        val inCnt = (0 until nSrc).map(s => boolU(srcs(s).valid & srcs(s).ready, 6)).foldLeft[Referable[UInt]](0.U(6))((a, b) => addW(a, b, 6))
        val outCnt = (0 until nDst).map(d => boolU(dsts(d).enqValid & dsts(d).enqReady, 6)).foldLeft[Referable[UInt]](0.U(6))((a, b) => addW(a, b, 6))
        val upCnt = upInjFires.map(b => boolU(b, 6)).foldLeft[Referable[UInt]](0.U(6))((a, b) => addW(a, b, 6))
        val slots = for k <- 0 until numStops; st <- 0 until hopStages yield (rValid(k)(st), rFlit(k)(st), rDst(k)(st))
        FabricMetrics(inCnt, outCnt, curOcc, upCnt, ringCap, slots)

    // -------------------------------------------------------------------------
    // 4. Wire All Independent CHI-E Channel Fabrics (RN-REQ, MEM-REQ, SNP, RSP, DAT)
    // -------------------------------------------------------------------------
    // Stop indices: [0..numRnf-1]=RNF, [numRnf..numRnf+numRni-1]=RNI, [...]=HNF, [...]=SNF
    def rnfStop(i: Int): Int = i
    def rniStop(i: Int): Int = numRnf + i
    def hnfStop(h: Int): Int = numRnf + numRni + h
    def snfStop(s: Int): Int = numRnf + numRni + numHnf + s

    // 4a-1. Upstream RN REQ Fabric (RN-F/RN-I -> HN-F via SAM; strictly isolated from HN-F_MEM -> SN-F!)
    val rnReqSrcs =
      (0 until numRnf).map { i =>
        val isRet = fieldU(rnfReqRx(i).deqFlit, reqLayout, "opcode") === ChiEReqOp.ReqLCrdReturn.U(7)
        val dst = routeSamToHnf(fieldU(rnfReqRx(i).deqFlit, reqLayout, "addr"))
        val rdy = Wire(Bool())
        rnfReqDeqReady(i) := isRet | rdy
        FabricSrc(rnfReqRx(i).deqValid & !isRet, rnfReqRx(i).deqFlit, dst, rdy, rnfStop(i), isUpstream = true.B)
      } ++
      (0 until numRni).map { i =>
        val isRet = fieldU(rniReqRx(i).deqFlit, reqLayout, "opcode") === ChiEReqOp.ReqLCrdReturn.U(7)
        val dst = routeSamToHnf(fieldU(rniReqRx(i).deqFlit, reqLayout, "addr"))
        val rdy = Wire(Bool())
        rniReqDeqReady(i) := isRet | rdy
        FabricSrc(rniReqRx(i).deqValid & !isRet, rniReqRx(i).deqFlit, dst, rdy, rniStop(i), isUpstream = true.B)
      }
    val rnReqDsts = (0 until numHnf).map(h => FabricDst(hnfReqEnqValid(h), hnfReqEnqFlit(h), hnfReqTx(h).enqReady, hnfStop(h)))
    val rnReqMetrics = buildChannelFabric(p.reqFlitBits, rnReqDstW, rnReqSrcs, rnReqDsts)

    // 4a-2. Dedicated Downstream MEM REQ Fabric (HN-F_MEM -> SN-F via TgtID; zero RN->HN-F head-of-line or ring contention!)
    val memReqSrcs = (0 until numHnf).map { h =>
      val isRet = fieldU(hnfMemReqRx(h).deqFlit, reqLayout, "opcode") === ChiEReqOp.ReqLCrdReturn.U(7)
      val dst = routeTgtToSnf(fieldU(hnfMemReqRx(h).deqFlit, reqLayout, "tgtId"))
      val rdy = Wire(Bool())
      hnfMemReqDeqReady(h) := isRet | rdy
      FabricSrc(hnfMemReqRx(h).deqValid & !isRet, hnfMemReqRx(h).deqFlit, dst, rdy, hnfStop(h), isUpstream = false.B)
    }
    val memReqDsts = (0 until numSnf).map(s => FabricDst(snfReqEnqValid(s), snfReqEnqFlit(s), snfReqTx(s).enqReady, snfStop(s)))
    val memReqMetrics = buildChannelFabric(p.reqFlitBits, memReqDstW, memReqSrcs, memReqDsts)

    // 4b. SNP Fabric (HN-F -> RN-F via hnfSnpTgt sideband NodeID)
    // Snoops targeting a SYSCOREQ-disconnected RN-F are answered locally with a clean-miss SnpResp(SnpI).
    val syscoProxyRspSrcs = scala.collection.mutable.ArrayBuffer.empty[FabricSrc]
    val snpSrcs = (0 until numHnf).map { h =>
      val rawFlit = hnfSnpRx(h).deqFlit.asBits.bits(p.snpFlitBits - 1, 0).asUInt
      val tgtId   = hnfSnpRx(h).deqFlit.asBits.bits(snpTaggedW - 1, p.snpFlitBits).asUInt
      val isRet   = fieldU(rawFlit, snpLayout, "opcode") === ChiESnpOp.SnpLCrdReturn.U(5)
      val dst     = routeSnpToRnf(tgtId)
      val tgtDisconn: Referable[Bool] =
        if p.enableSysco then (0 until numRnf).map(i => (dst === i.U(snpDstW)) & rnfSyscoDisconn(i)).reduce(_ | _)
        else false.B
      val snpRdy = Wire(Bool())
      if p.enableSysco then
        val proxyRdy = Wire(Bool())
        val proxyW = Wire(new ChiERspFlit(p))
        proxyW.qos      := fieldU(rawFlit, snpLayout, "qos")
        proxyW.tgtId    := parameter.hnfNodeIds(h).U(p.nodeIdBits)
        proxyW.srcId    := tgtId
        proxyW.txnId    := fieldU(rawFlit, snpLayout, "txnId")
        proxyW.opcode   := ChiERspOp.SnpResp.U(5)
        proxyW.respErr  := ChiEResp.ErrOK.U(2)
        proxyW.resp     := ChiEResp.SnpI.U(3)
        proxyW.fwdState := ChiEResp.CompI.U(3)
        proxyW.cBusy    := 0.U(3)
        proxyW.dbid     := 0.U(p.txnIdBits)
        proxyW.pCrdType := 0.U(4)
        proxyW.tagOp    := 0.U(2)
        proxyW.traceTag := fieldB(rawFlit, snpLayout, "traceTag")
        val proxyDst = (numRnf + numRni + h).U(rspDatDstW)
        syscoProxyRspSrcs += FabricSrc(hnfSnpRx(h).deqValid & !isRet & tgtDisconn, ChiEFlitCodec.packRsp(p, proxyW), proxyDst, proxyRdy, hnfStop(h), isUpstream = false.B)
        hnfSnpDeqReady(h) := isRet | tgtDisconn.?(proxyRdy, snpRdy)
      else
        hnfSnpDeqReady(h) := isRet | snpRdy
      FabricSrc(hnfSnpRx(h).deqValid & !isRet & !tgtDisconn, rawFlit, dst, snpRdy, hnfStop(h), isUpstream = false.B)
    }
    val snpDsts = (0 until numRnf).map(i => FabricDst(rnfSnpEnqValid(i), rnfSnpEnqFlit(i), rnfSnpTx(i).enqReady, rnfStop(i)))
    val snpMetrics = buildChannelFabric(p.snpFlitBits, snpDstW, snpSrcs, snpDsts)
    snpRingBusy := snpMetrics.inFlight =/= 0.U(6)

    // 4c. RSP Fabric (All-to-All by TgtID with bubble reservation for HN-F/SN-F progress completions)
    val rspSrcs =
      (0 until numRnf).map { i =>
        val isRet = fieldU(rnfRspRx(i).deqFlit, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5)
        val dst = routeRspDatDst(fieldU(rnfRspRx(i).deqFlit, rspLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        rnfRspDeqReady(i) := isRet | rdy
        FabricSrc(rnfRspRx(i).deqValid & !isRet, rnfRspRx(i).deqFlit, dst, rdy, rnfStop(i), isUpstream = true.B)
      } ++
      (0 until numRni).map { i =>
        val isRet = fieldU(rniRspRx(i).deqFlit, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5)
        val dst = routeRspDatDst(fieldU(rniRspRx(i).deqFlit, rspLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        rniRspDeqReady(i) := isRet | rdy
        FabricSrc(rniRspRx(i).deqValid & !isRet, rniRspRx(i).deqFlit, dst, rdy, rniStop(i), isUpstream = true.B)
      } ++
      (0 until numHnf).map { h =>
        val isRet = fieldU(hnfRspRx(h).deqFlit, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5)
        val dst = routeRspDatDst(fieldU(hnfRspRx(h).deqFlit, rspLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        hnfRspDeqReady(h) := isRet | rdy
        FabricSrc(hnfRspRx(h).deqValid & !isRet, hnfRspRx(h).deqFlit, dst, rdy, hnfStop(h), isUpstream = false.B)
      } ++
      (0 until numHnf).map { h =>
        val isRet = fieldU(hnfMemRspRx(h).deqFlit, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5)
        val dst = routeRspDatDst(fieldU(hnfMemRspRx(h).deqFlit, rspLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        hnfMemRspDeqReady(h) := isRet | rdy
        FabricSrc(hnfMemRspRx(h).deqValid & !isRet, hnfMemRspRx(h).deqFlit, dst, rdy, hnfStop(h), isUpstream = false.B)
      } ++
      (0 until numSnf).map { s =>
        val isRet = fieldU(snfRspRx(s).deqFlit, rspLayout, "opcode") === ChiERspOp.RespLCrdReturn.U(5)
        val dst = routeRspDatDst(fieldU(snfRspRx(s).deqFlit, rspLayout, "tgtId"), fromSnf = true)
        val rdy = Wire(Bool())
        snfRspDeqReady(s) := isRet | rdy
        FabricSrc(snfRspRx(s).deqValid & !isRet, snfRspRx(s).deqFlit, dst, rdy, snfStop(s), isUpstream = false.B)
      } ++ syscoProxyRspSrcs.toSeq
    val rspDsts =
      (0 until numRnf).map(i => FabricDst(rnfRspEnqValid(i), rnfRspEnqFlit(i), rnfRspTx(i).enqReady, rnfStop(i))) ++
      (0 until numRni).map(i => FabricDst(rniRspEnqValid(i), rniRspEnqFlit(i), rniRspTx(i).enqReady, rniStop(i))) ++
      (0 until numHnf).map(h => FabricDst(hnfRspEnqValid(h), hnfRspEnqFlit(h), hnfRspTx(h).enqReady, hnfStop(h))) ++
      (0 until numHnf).map(h => FabricDst(hnfMemRspEnqValid(h), hnfMemRspEnqFlit(h), hnfMemRspTx(h).enqReady, hnfStop(h))) ++
      (0 until numSnf).map(s => FabricDst(snfRspEnqValid(s), snfRspEnqFlit(s), snfRspTx(s).enqReady, snfStop(s)))
    val rspMetrics = buildChannelFabric(p.rspFlitBits, rspDatDstW, rspSrcs, rspDsts)

    // 4d. DAT Fabric (All-to-All by TgtID: Direct RN-F->RN-F DCT + Direct SN-F->RN-F DMT + bubble reservation for progress data!)
    def isUpstreamWriteDat(op: Referable[UInt])(using Block): Referable[Bool] =
      (op === ChiEDatOp.CopyBackWrData.U(4)) |
      (op === ChiEDatOp.NonCopyBackWrData.U(4)) |
      (op === ChiEDatOp.NCBWrDataCompAck.U(4))

    val datSrcs =
      (0 until numRnf).map { i =>
        val datOp = fieldU(rnfDatRx(i).deqFlit, datLayout, "opcode")
        val isRet = datOp === ChiEDatOp.DataLCrdReturn.U(4)
        val dst = routeRspDatDst(fieldU(rnfDatRx(i).deqFlit, datLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        rnfDatDeqReady(i) := isRet | rdy
        FabricSrc(rnfDatRx(i).deqValid & !isRet, rnfDatRx(i).deqFlit, dst, rdy, rnfStop(i), isUpstream = isUpstreamWriteDat(datOp))
      } ++
      (0 until numRni).map { i =>
        val datOp = fieldU(rniDatRx(i).deqFlit, datLayout, "opcode")
        val isRet = datOp === ChiEDatOp.DataLCrdReturn.U(4)
        val dst = routeRspDatDst(fieldU(rniDatRx(i).deqFlit, datLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        rniDatDeqReady(i) := isRet | rdy
        FabricSrc(rniDatRx(i).deqValid & !isRet, rniDatRx(i).deqFlit, dst, rdy, rniStop(i), isUpstream = isUpstreamWriteDat(datOp))
      } ++
      (0 until numHnf).map { h =>
        val isRet = fieldU(hnfDatRx(h).deqFlit, datLayout, "opcode") === ChiEDatOp.DataLCrdReturn.U(4)
        val dst = routeRspDatDst(fieldU(hnfDatRx(h).deqFlit, datLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        hnfDatDeqReady(h) := isRet | rdy
        FabricSrc(hnfDatRx(h).deqValid & !isRet, hnfDatRx(h).deqFlit, dst, rdy, hnfStop(h), isUpstream = false.B)
      } ++
      (0 until numHnf).map { h =>
        val isRet = fieldU(hnfMemDatRx(h).deqFlit, datLayout, "opcode") === ChiEDatOp.DataLCrdReturn.U(4)
        val dst = routeRspDatDst(fieldU(hnfMemDatRx(h).deqFlit, datLayout, "tgtId"), fromSnf = false)
        val rdy = Wire(Bool())
        hnfMemDatDeqReady(h) := isRet | rdy
        FabricSrc(hnfMemDatRx(h).deqValid & !isRet, hnfMemDatRx(h).deqFlit, dst, rdy, hnfStop(h), isUpstream = false.B)
      } ++
      (0 until numSnf).map { s =>
        val isRet = fieldU(snfDatRx(s).deqFlit, datLayout, "opcode") === ChiEDatOp.DataLCrdReturn.U(4)
        val dst = routeRspDatDst(fieldU(snfDatRx(s).deqFlit, datLayout, "tgtId"), fromSnf = true)
        val rdy = Wire(Bool())
        snfDatDeqReady(s) := isRet | rdy
        FabricSrc(snfDatRx(s).deqValid & !isRet, snfDatRx(s).deqFlit, dst, rdy, snfStop(s), isUpstream = false.B)
      }
    val datDsts =
      (0 until numRnf).map(i => FabricDst(rnfDatEnqValid(i), rnfDatEnqFlit(i), rnfDatTx(i).enqReady, rnfStop(i))) ++
      (0 until numRni).map(i => FabricDst(rniDatEnqValid(i), rniDatEnqFlit(i), rniDatTx(i).enqReady, rniStop(i))) ++
      (0 until numHnf).map(h => FabricDst(hnfDatEnqValid(h), hnfDatEnqFlit(h), hnfDatTx(h).enqReady, hnfStop(h))) ++
      (0 until numHnf).map(h => FabricDst(hnfMemDatEnqValid(h), hnfMemDatEnqFlit(h), hnfMemDatTx(h).enqReady, hnfStop(h))) ++
      (0 until numSnf).map(s => FabricDst(snfDatEnqValid(s), snfDatEnqFlit(s), snfDatTx(s).enqReady, snfStop(s)))
    val datMetrics = buildChannelFabric(p.datFlitBits, rspDatDstW, datSrcs, datDsts)

    // Observe auxiliary FSM/counter telemetry cleanly for -Wall
    val allFsms = rnfFsms ++ rniFsms ++ hnfFsms ++ hnfMemFsms ++ snfFsms
    val allRx = rnfReqRx ++ rnfRspRx ++ rnfDatRx ++ rniReqRx ++ rniRspRx ++ rniDatRx ++
      hnfSnpRx ++ hnfRspRx ++ hnfDatRx ++ hnfMemReqRx ++ hnfMemRspRx ++ hnfMemDatRx ++ snfRspRx ++ snfDatRx
    val allTx = rnfSnpTx ++ rnfRspTx ++ rnfDatTx ++ rniRspTx ++ rniDatTx ++
      hnfReqTx ++ hnfRspTx ++ hnfDatTx ++ hnfMemRspTx ++ hnfMemDatTx ++ snfReqTx ++ snfRspTx ++ snfDatTx

    val obsBit =
      allFsms.map(_.obsBit).reduce(_ ^ _) ^
      allSliceObs.reduce(_ ^ _) ^
      allRx.map(r => r.fifoUsed.asBits.xorR ^ r.lcrdvOut ^ r.enqFire ^ r.deqFlit.asBits.xorR).reduce(_ ^ _) ^
      allTx.map(t => t.credits.asBits.xorR ^ t.flitVOut ^ t.flitOut.asBits.xorR ^ t.txFire).reduce(_ ^ _) ^
      rnReqMetrics.inCount.asBits.xorR ^ rnReqMetrics.outCount.asBits.xorR ^ rnReqMetrics.inFlight.asBits.xorR ^ rnReqMetrics.upInjCount.asBits.xorR ^
      memReqMetrics.inCount.asBits.xorR ^ memReqMetrics.outCount.asBits.xorR ^ memReqMetrics.inFlight.asBits.xorR ^ memReqMetrics.upInjCount.asBits.xorR ^
      snpMetrics.inCount.asBits.xorR ^ snpMetrics.outCount.asBits.xorR ^ snpMetrics.inFlight.asBits.xorR ^ snpMetrics.upInjCount.asBits.xorR ^
      rspMetrics.inCount.asBits.xorR ^ rspMetrics.outCount.asBits.xorR ^ rspMetrics.inFlight.asBits.xorR ^ rspMetrics.upInjCount.asBits.xorR ^
      datMetrics.inCount.asBits.xorR ^ datMetrics.outCount.asBits.xorR ^ datMetrics.inFlight.asBits.xorR ^ datMetrics.upInjCount.asBits.xorR
    val obsReg = RegInit(false.B)
    obsReg := obsBit
    io.status.tick := obsReg
    val anyFlitInSlices = (allRxSlices.map(_.flitBusy) ++ allTxSlices.map(_.flitBusy)).reduce(_ | _)
    val allRingsIdle = (rnReqMetrics.inFlight === 0.U(6)) & (memReqMetrics.inFlight === 0.U(6)) &
      (snpMetrics.inFlight === 0.U(6)) & (rspMetrics.inFlight === 0.U(6)) & (datMetrics.inFlight === 0.U(6))
    io.idle.foreach(_ := !anyFlitInSlices & allRingsIdle)

    // -------------------------------------------------------------------------
    // 5. DV Formal Layers (Formal/{Assume, Safety, Cover})
    // -------------------------------------------------------------------------
    if parameter.enableFormalLayers then
      val maxCred = p.lCreditDepth.U(5)

      layer("Formal"):
        given ClockScope = ClockScope.posedge(io.clock.clock)
        given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

        val fPrevRnReqInFl  = RegInit(0.U(6))
        val fPrevMemReqInFl = RegInit(0.U(6))
        val fPrevSnpInFl    = RegInit(0.U(6))
        val fPrevRspInFl    = RegInit(0.U(6))
        val fPrevDatInFl    = RegInit(0.U(6))
        val fPrevRnReqIn    = RegInit(0.U(6))
        val fPrevRnReqOut   = RegInit(0.U(6))
        val fPrevMemReqIn   = RegInit(0.U(6))
        val fPrevMemReqOut  = RegInit(0.U(6))
        val fPrevSnpIn      = RegInit(0.U(6))
        val fPrevSnpOut     = RegInit(0.U(6))
        val fPrevRspIn      = RegInit(0.U(6))
        val fPrevRspOut     = RegInit(0.U(6))
        val fPrevDatIn      = RegInit(0.U(6))
        val fPrevDatOut     = RegInit(0.U(6))
        val fHasPrev        = RegInit(false.B)

        fPrevRnReqInFl  := rnReqMetrics.inFlight
        fPrevMemReqInFl := memReqMetrics.inFlight
        fPrevSnpInFl    := snpMetrics.inFlight
        fPrevRspInFl    := rspMetrics.inFlight
        fPrevDatInFl    := datMetrics.inFlight
        fPrevRnReqIn    := rnReqMetrics.inCount
        fPrevRnReqOut   := rnReqMetrics.outCount
        fPrevMemReqIn   := memReqMetrics.inCount
        fPrevMemReqOut  := memReqMetrics.outCount
        fPrevSnpIn      := snpMetrics.inCount
        fPrevSnpOut     := snpMetrics.outCount
        fPrevRspIn      := rspMetrics.inCount
        fPrevRspOut     := rspMetrics.outCount
        fPrevDatIn      := datMetrics.inCount
        fPrevDatOut     := datMetrics.outCount
        fHasPrev        := true.B

        // Known valid target NodeID predicate for RSP/DAT ingress assumptions
        val allNodeIds = parameter.rnfNodeIds ++ parameter.rniNodeIds ++ parameter.hnfNodeIds ++ parameter.snfNodeIds
        def isKnownNodeId(id: Referable[UInt])(using Block): Referable[Bool] =
          allNodeIds.map(nid => id === nid.U(p.nodeIdBits)).reduce(_ | _)
        def isKnownSnfId(id: Referable[UInt])(using Block): Referable[Bool] =
          parameter.snfNodeIds.map(nid => id === nid.U(p.nodeIdBits)).reduce(_ | _)
        def isKnownRnfId(id: Referable[UInt])(using Block): Referable[Bool] =
          parameter.rnfNodeIds.map(nid => id === nid.U(p.nodeIdBits)).reduce(_ | _)
        def inAnySamRange(addr: Referable[UInt])(using Block): Referable[Bool] =
          parameter.samRanges.map(r => (addr >= r.base.U(p.addrBits)) & (addr <= (r.end - 1).U(p.addrBits))).reduce(_ | _)

        layer("Assume"):
          // Assume valid target NodeIDs on active routed RSP/DAT/SNP/MEM-REQ flits
          for i <- 0 until numRnf do
            DitDahA1Formal.assumeActive(!rnfReqRx(i).deqValid | inAnySamRange(fieldU(rnfReqRx(i).deqFlit, reqLayout, "addr")), s"icn_assume_rnf_req_sam_$i")
            DitDahA1Formal.assumeActive(!rnfRspRx(i).deqValid | isKnownNodeId(fieldU(rnfRspRx(i).deqFlit, rspLayout, "tgtId")), s"icn_assume_rnf_rsp_tgt_$i")
            DitDahA1Formal.assumeActive(!rnfDatRx(i).deqValid | isKnownNodeId(fieldU(rnfDatRx(i).deqFlit, datLayout, "tgtId")), s"icn_assume_rnf_dat_tgt_$i")
          for i <- 0 until numRni do
            DitDahA1Formal.assumeActive(!rniReqRx(i).deqValid | inAnySamRange(fieldU(rniReqRx(i).deqFlit, reqLayout, "addr")), s"icn_assume_rni_req_sam_$i")
            DitDahA1Formal.assumeActive(!rniRspRx(i).deqValid | isKnownNodeId(fieldU(rniRspRx(i).deqFlit, rspLayout, "tgtId")), s"icn_assume_rni_rsp_tgt_$i")
            DitDahA1Formal.assumeActive(!rniDatRx(i).deqValid | isKnownNodeId(fieldU(rniDatRx(i).deqFlit, datLayout, "tgtId")), s"icn_assume_rni_dat_tgt_$i")
          for h <- 0 until numHnf do
            val snpTgt = hnfSnpRx(h).deqFlit.asBits.bits(snpTaggedW - 1, p.snpFlitBits).asUInt
            DitDahA1Formal.assumeActive(!hnfSnpRx(h).deqValid | isKnownRnfId(snpTgt), s"icn_assume_hnf_snp_tgt_$h")
            DitDahA1Formal.assumeActive(!hnfRspRx(h).deqValid | isKnownNodeId(fieldU(hnfRspRx(h).deqFlit, rspLayout, "tgtId")), s"icn_assume_hnf_rsp_tgt_$h")
            DitDahA1Formal.assumeActive(!hnfDatRx(h).deqValid | isKnownNodeId(fieldU(hnfDatRx(h).deqFlit, datLayout, "tgtId")), s"icn_assume_hnf_dat_tgt_$h")
            DitDahA1Formal.assumeActive(!hnfMemReqRx(h).deqValid | isKnownSnfId(fieldU(hnfMemReqRx(h).deqFlit, reqLayout, "tgtId")), s"icn_assume_hnf_mem_req_tgt_$h")
            DitDahA1Formal.assumeActive(!hnfMemRspRx(h).deqValid | isKnownNodeId(fieldU(hnfMemRspRx(h).deqFlit, rspLayout, "tgtId")), s"icn_assume_hnf_mem_rsp_tgt_$h")
            DitDahA1Formal.assumeActive(!hnfMemDatRx(h).deqValid | isKnownNodeId(fieldU(hnfMemDatRx(h).deqFlit, datLayout, "tgtId")), s"icn_assume_hnf_mem_dat_tgt_$h")
          for s <- 0 until numSnf do
            DitDahA1Formal.assumeActive(!snfRspRx(s).deqValid | isKnownNodeId(fieldU(snfRspRx(s).deqFlit, rspLayout, "tgtId")), s"icn_assume_snf_rsp_tgt_$s")
            DitDahA1Formal.assumeActive(!snfDatRx(s).deqValid | isKnownNodeId(fieldU(snfDatRx(s).deqFlit, datLayout, "tgtId")), s"icn_assume_snf_dat_tgt_$s")

          // Compliant peer TX credit bounds (peer lcrdv never overflows TX credit count)
          for (t, idx) <- allTx.zipWithIndex do
            DitDahA1Formal.assumeActive(t.credits <= maxCred, s"icn_assume_tx_cred_bound_$idx")

          // Compliant CHI peer 4-phase link handshakes on every external port
          for (f, idx) <- allFsms.zipWithIndex do
            val prevTxAck = RegInit(false.B)
            val prevRxReq = RegInit(false.B)
            prevTxAck := f.txActiveAck
            prevRxReq := f.rxActiveReq
            DitDahA1Formal.assumeActive(!(!prevTxAck & f.txActiveAck) | f.txActiveReqOut, s"icn_assume_tx_ack_rise_$idx")
            DitDahA1Formal.assumeActive(!(prevTxAck & !f.txActiveAck) | !f.txActiveReqOut, s"icn_assume_tx_ack_fall_$idx")
            DitDahA1Formal.assumeActive(!(!prevRxReq & f.rxActiveReq) | !f.rxActiveAckOut, s"icn_assume_rx_req_rise_$idx")
            DitDahA1Formal.assumeActive(!(prevRxReq & !f.rxActiveReq) | f.rxActiveAckOut, s"icn_assume_rx_req_fall_$idx")

          // Compliant 4-phase SYSCOREQ/SYSCOACK handshakes on every RN-F and HN-F port
          if p.enableSysco then
            for i <- 0 until numRnf do
              val prevSyscoReq = RegInit(false.B)
              val prevSyscoAck = RegInit(false.B)
              prevSyscoReq := rnfPorts(i).txSyscoReq.get
              prevSyscoAck := rnfSyscoAckRegs.get(i)
              val reqRise = !prevSyscoReq & rnfPorts(i).txSyscoReq.get
              val reqFall = prevSyscoReq & !rnfPorts(i).txSyscoReq.get
              DitDahA1Formal.assumeActive(!reqRise | !prevSyscoAck, s"icn_assume_rnf_sysco_req_rise_$i")
              DitDahA1Formal.assumeActive(!reqFall | prevSyscoAck, s"icn_assume_rnf_sysco_req_fall_$i")
            for h <- 0 until numHnf do
              val prevHnfReq = RegInit(false.B)
              val prevHnfAck = RegInit(false.B)
              prevHnfReq := anyRnfSyscoReq
              prevHnfAck := hnfPorts(h).txSyscoAck.get
              val ackRise = !prevHnfAck & hnfPorts(h).txSyscoAck.get
              val ackFall = prevHnfAck & !hnfPorts(h).txSyscoAck.get
              DitDahA1Formal.assumeActive(!ackRise | prevHnfReq, s"icn_assume_hnf_sysco_ack_rise_$h")
              DitDahA1Formal.assumeActive(!ackFall | !prevHnfReq, s"icn_assume_hnf_sysco_ack_fall_$h")

        layer("Safety"):
          // 1. Exact flit conservation (zero drop, zero duplication) across all 5 independent channel fabrics
          if !parameter.isRing then
            DitDahA1Formal.assertActive(rnReqMetrics.inCount === rnReqMetrics.outCount, "icn_xbar_rn_req_flit_conserved")
            DitDahA1Formal.assertActive(memReqMetrics.inCount === memReqMetrics.outCount, "icn_xbar_mem_req_flit_conserved")
            DitDahA1Formal.assertActive(snpMetrics.inCount === snpMetrics.outCount, "icn_xbar_snp_flit_conserved")
            DitDahA1Formal.assertActive(rspMetrics.inCount === rspMetrics.outCount, "icn_xbar_rsp_flit_conserved")
            DitDahA1Formal.assertActive(datMetrics.inCount === datMetrics.outCount, "icn_xbar_dat_flit_conserved")
          else
            DitDahA1Formal.assertActive(
              !fHasPrev | (rnReqMetrics.inFlight === subW(addW(fPrevRnReqInFl, fPrevRnReqIn, 6), fPrevRnReqOut, 6)),
              "icn_ring_rn_req_flit_conserved"
            )
            DitDahA1Formal.assertActive(
              !fHasPrev | (memReqMetrics.inFlight === subW(addW(fPrevMemReqInFl, fPrevMemReqIn, 6), fPrevMemReqOut, 6)),
              "icn_ring_mem_req_flit_conserved"
            )
            DitDahA1Formal.assertActive(
              !fHasPrev | (snpMetrics.inFlight === subW(addW(fPrevSnpInFl, fPrevSnpIn, 6), fPrevSnpOut, 6)),
              "icn_ring_snp_flit_conserved"
            )
            DitDahA1Formal.assertActive(
              !fHasPrev | (rspMetrics.inFlight === subW(addW(fPrevRspInFl, fPrevRspIn, 6), fPrevRspOut, 6)),
              "icn_ring_rsp_flit_conserved"
            )
            DitDahA1Formal.assertActive(
              !fHasPrev | (datMetrics.inFlight === subW(addW(fPrevDatInFl, fPrevDatIn, 6), fPrevDatOut, 6)),
              "icn_ring_dat_flit_conserved"
            )

            // Bubble flow control & HN-F_MEM -> SN-F isolation invariants (deadlock freedom under flood!)
            val maxUpReq = math.max(1, rnReqMetrics.ringCapacity - 1).U(6)
            val maxUpRsp = math.max(1, rspMetrics.ringCapacity - 1).U(6)
            val maxUpDat = math.max(1, datMetrics.ringCapacity - 1).U(6)
            DitDahA1Formal.assertActive(
              !(rnReqMetrics.upInjCount =/= 0.U(6)) | (addW(rnReqMetrics.inFlight, rnReqMetrics.upInjCount, 6) <= maxUpReq),
              "chi_icn_ring_bubble_reserved_req"
            )
            DitDahA1Formal.assertActive(
              !(rspMetrics.upInjCount =/= 0.U(6)) | (addW(rspMetrics.inFlight, rspMetrics.upInjCount, 6) <= maxUpRsp),
              "chi_icn_ring_bubble_reserved_rsp"
            )
            DitDahA1Formal.assertActive(
              !(datMetrics.upInjCount =/= 0.U(6)) | (addW(datMetrics.inFlight, datMetrics.upInjCount, 6) <= maxUpDat),
              "chi_icn_ring_bubble_reserved_dat"
            )
            // HN-F_MEM -> SN-F REQ injection never blocked by RN -> HN-F REQ ring occupancy
            for h <- 0 until numHnf do
              DitDahA1Formal.assertActive(
                !(memReqSrcs(h).valid & (memReqMetrics.inFlight === 0.U(6))) | memReqSrcs(h).ready,
                s"chi_icn_ring_memreq_isolated_$h"
              )

            // Inductive ring-stage route-tag integrity invariants
            val rspDatNodeIds = parameter.rnfNodeIds ++ parameter.rniNodeIds ++ parameter.hnfNodeIds ++ parameter.hnfNodeIds ++ parameter.snfNodeIds
            for ((v, flit, dst), idx) <- rspMetrics.ringSlots.zipWithIndex do
              val tgt = fieldU(flit, rspLayout, "tgtId")
              val ok = rspDatNodeIds.zipWithIndex.map { case (nid, d) => (dst === d.U(rspDatDstW)) & (tgt === nid.U(p.nodeIdBits)) }.reduce(_ | _)
              DitDahA1Formal.assertActive(!v | ok, s"icn_ring_rsp_slot_route_$idx")
            for ((v, flit, dst), idx) <- datMetrics.ringSlots.zipWithIndex do
              val tgt = fieldU(flit, datLayout, "tgtId")
              val ok = rspDatNodeIds.zipWithIndex.map { case (nid, d) => (dst === d.U(rspDatDstW)) & (tgt === nid.U(p.nodeIdBits)) }.reduce(_ | _)
              DitDahA1Formal.assertActive(!v | ok, s"icn_ring_dat_slot_route_$idx")
            for ((v, flit, dst), idx) <- rnReqMetrics.ringSlots.zipWithIndex do
              val addr = fieldU(flit, reqLayout, "addr")
              val hnfOks = (0 until numHnf).map { h =>
                val samH = parameter.samRanges.zip(parameter.samHnfIndex).filter(_._2 == h).map { case (r, _) =>
                  (addr >= r.base.U(p.addrBits)) & (addr <= (r.end - 1).U(p.addrBits))
                }.reduceOption(_ | _).getOrElse(true.B)
                (dst === h.U(rnReqDstW)) & samH
              }
              DitDahA1Formal.assertActive(!v | hnfOks.reduce(_ | _), s"icn_ring_rn_req_slot_route_$idx")
            for ((v, flit, dst), idx) <- memReqMetrics.ringSlots.zipWithIndex do
              val tgt = fieldU(flit, reqLayout, "tgtId")
              val snfOks = (0 until numSnf).map(s => (dst === s.U(memReqDstW)) & (tgt === parameter.snfNodeIds(s).U(p.nodeIdBits)))
              DitDahA1Formal.assertActive(!v | snfOks.reduce(_ | _), s"icn_ring_mem_req_slot_route_$idx")

          // 2. Route integrity: every delivered RSP/DAT flit carries the exact destination NodeID;
          //    every delivered SN-F REQ carries the exact SN-F NodeID; every HN-F REQ matches SAM!
          for i <- 0 until numRnf do
            val rId = parameter.rnfNodeIds(i).U(p.nodeIdBits)
            DitDahA1Formal.assertActive(!rnfRspEnqValid(i) | (fieldU(rnfRspEnqFlit(i), rspLayout, "tgtId") === rId), s"icn_route_rnf_rsp_tgt_$i")
            DitDahA1Formal.assertActive(!rnfDatEnqValid(i) | (fieldU(rnfDatEnqFlit(i), datLayout, "tgtId") === rId), s"icn_route_rnf_dat_tgt_$i")
            if p.enableSysco then
              val outSnpReal = rnfPorts(i).rxSnp.get.flitV & (fieldU(rnfPorts(i).rxSnp.get.flit, snpLayout, "opcode") =/= ChiESnpOp.SnpLCrdReturn.U(5))
              DitDahA1Formal.assertActive(!rnfSyscoDisconn(i) | !rnfSnpEnqValid(i), s"icn_sysco_no_snp_enq_to_disconnected_rnf_$i")
              DitDahA1Formal.assertActive(!rnfSyscoDisconn(i) | !outSnpReal, s"icn_sysco_no_snp_to_disconnected_rnf_$i")
          for i <- 0 until numRni do
            val rId = parameter.rniNodeIds(i).U(p.nodeIdBits)
            DitDahA1Formal.assertActive(!rniRspEnqValid(i) | (fieldU(rniRspEnqFlit(i), rspLayout, "tgtId") === rId), s"icn_route_rni_rsp_tgt_$i")
            DitDahA1Formal.assertActive(!rniDatEnqValid(i) | (fieldU(rniDatEnqFlit(i), datLayout, "tgtId") === rId), s"icn_route_rni_dat_tgt_$i")
          for h <- 0 until numHnf do
            val hId = parameter.hnfNodeIds(h).U(p.nodeIdBits)
            DitDahA1Formal.assertActive(!hnfRspEnqValid(h) | (fieldU(hnfRspEnqFlit(h), rspLayout, "tgtId") === hId), s"icn_route_hnf_rsp_tgt_$h")
            DitDahA1Formal.assertActive(!hnfDatEnqValid(h) | (fieldU(hnfDatEnqFlit(h), datLayout, "tgtId") === hId), s"icn_route_hnf_dat_tgt_$h")
            DitDahA1Formal.assertActive(!hnfMemRspEnqValid(h) | (fieldU(hnfMemRspEnqFlit(h), rspLayout, "tgtId") === hId), s"icn_route_hnf_mem_rsp_tgt_$h")
            DitDahA1Formal.assertActive(!hnfMemDatEnqValid(h) | (fieldU(hnfMemDatEnqFlit(h), datLayout, "tgtId") === hId), s"icn_route_hnf_mem_dat_tgt_$h")
            val samMatchesH = parameter.samRanges.zip(parameter.samHnfIndex).filter(_._2 == h).map { case (r, _) =>
              val a = fieldU(hnfReqEnqFlit(h), reqLayout, "addr")
              (a >= r.base.U(p.addrBits)) & (a <= (r.end - 1).U(p.addrBits))
            }.reduceOption(_ | _).getOrElse(true.B)
            DitDahA1Formal.assertActive(!hnfReqEnqValid(h) | samMatchesH, s"icn_route_hnf_req_sam_$h")
          for s <- 0 until numSnf do
            val sId = parameter.snfNodeIds(s).U(p.nodeIdBits)
            DitDahA1Formal.assertActive(!snfReqEnqValid(s) | (fieldU(snfReqEnqFlit(s), reqLayout, "tgtId") === sId), s"icn_route_snf_req_tgt_$s")
            DitDahA1Formal.assertActive(!snfRspEnqValid(s) | (fieldU(snfRspEnqFlit(s), rspLayout, "tgtId") === sId), s"icn_route_snf_rsp_tgt_$s")
            DitDahA1Formal.assertActive(!snfDatEnqValid(s) | (fieldU(snfDatEnqFlit(s), datLayout, "tgtId") === sId), s"icn_route_snf_dat_tgt_$s")

          // 3. L-Credit bounds on every RX & TX endpoint across the entire interconnect
          for (r, idx) <- allRx.zipWithIndex do
            DitDahA1Formal.assertActive(
              (r.fifoUsed <= maxCred) & (r.creditsOut <= maxCred) & (addW(r.fifoUsed, r.creditsOut, 5) <= maxCred),
              s"icn_lcred_rx_bound_$idx"
            )
          for (t, idx) <- allTx.zipWithIndex do
            DitDahA1Formal.assertActive(t.credits <= maxCred, s"icn_lcred_tx_bound_$idx")

          // 4. Coupled TX/RX link activation NO_RACE, zero LCRDV in STOP/ACTIVATE, and zero-lag TXSACTIVE on every port
          def assertPortLinkSafety(
            tag: String,
            f: LinkFsmWrap,
            rxSlices: Seq[SlicedRxHandle],
            txSlices: Seq[SlicedTxHandle],
            extLcrdvs: Seq[Referable[Bool]],
            slaveFollowing: Boolean
          )(using Block): Unit =
            val rxStopOrAct = (f.rxState === sStop) | (f.rxState === sAct)
            val rxLcrdvClr  = rxSlices.map(_.lcrdvClearInStopAct).reduce(_ & _)
            val extNoLcrdv  = extLcrdvs.map(!_).reduce(_ & _)
            val noTxStopRx  = !(f.txState === sStop) | ((f.rxState =/= sRun) & (f.rxState =/= sAct))
            val noTxDeacRx  = !(f.txState === sDeac) | ((f.rxState =/= sRun) & (f.rxState =/= sAct))
            val noTxRunRxSt = if slaveFollowing then !((f.txState === sAct) | (f.txState === sRun)) | (f.rxState =/= sStop) else true.B
            DitDahA1Formal.assertActive(
              noTxStopRx & noTxDeacRx & noTxRunRxSt & (!rxStopOrAct | (rxLcrdvClr & extNoLcrdv)),
              s"chi_icn_link_no_race_$tag"
            )
            val anyPortAct = (f.txState =/= sStop) | (f.rxState =/= sStop) | f.txActiveReqOut | f.rxActiveAckOut |
              rxSlices.map(_.anyAct).reduce(_ | _) | txSlices.map(_.anyAct).reduce(_ | _)
            DitDahA1Formal.assertActive(!anyPortAct | f.txSActiveOut, s"chi_icn_txsactive_no_lag_$tag")

          for i <- 0 until numRnf do
            assertPortLinkSafety(
              s"rnf$i", rnfFsms(i),
              Seq(rnfReqRxSl(i), rnfRspRxSl(i), rnfDatRxSl(i)),
              Seq(rnfSnpTxSl(i), rnfRspTxSl(i), rnfDatTxSl(i)),
              Seq(rnfPorts(i).txReq.lcrdv, rnfPorts(i).txRsp.lcrdv, rnfPorts(i).txDat.lcrdv),
              slaveFollowing = true
            )
          for i <- 0 until numRni do
            assertPortLinkSafety(
              s"rni$i", rniFsms(i),
              Seq(rniReqRxSl(i), rniRspRxSl(i), rniDatRxSl(i)),
              Seq(rniRspTxSl(i), rniDatTxSl(i)),
              Seq(rniPorts(i).txReq.lcrdv, rniPorts(i).txRsp.lcrdv, rniPorts(i).txDat.lcrdv),
              slaveFollowing = true
            )
          for h <- 0 until numHnf do
            assertPortLinkSafety(
              s"hnf$h", hnfFsms(h),
              Seq(hnfSnpRxSl(h), hnfRspRxSl(h), hnfDatRxSl(h)),
              Seq(hnfReqTxSl(h), hnfRspTxSl(h), hnfDatTxSl(h)),
              Seq(hnfPorts(h).rxSnp.get.lcrdv, hnfPorts(h).rxRsp.lcrdv, hnfPorts(h).rxDat.lcrdv),
              slaveFollowing = false
            )
            assertPortLinkSafety(
              s"hnfMem$h", hnfMemFsms(h),
              Seq(hnfMemReqRxSl(h), hnfMemRspRxSl(h), hnfMemDatRxSl(h)),
              Seq(hnfMemRspTxSl(h), hnfMemDatTxSl(h)),
              Seq(hnfMemPorts(h).txReq.lcrdv, hnfMemPorts(h).txRsp.lcrdv, hnfMemPorts(h).txDat.lcrdv),
              slaveFollowing = true
            )
          for s <- 0 until numSnf do
            assertPortLinkSafety(
              s"snf$s", snfFsms(s),
              Seq(snfRspRxSl(s), snfDatRxSl(s)),
              Seq(snfReqTxSl(s), snfRspTxSl(s), snfDatTxSl(s)),
              Seq(snfPorts(s).rxRsp.lcrdv, snfPorts(s).rxDat.lcrdv),
              slaveFollowing = false
            )

        layer("Cover"):
          // Cover direct RN-F -> RN-F DCT CompData delivery, direct SN-F -> RN-F DMT CompData delivery,
          // and simultaneous multi-channel independent delivery!
          if numRnf >= 2 then
            val dctDat = rnfDatEnqValid(0) & rnfDatTx(0).enqReady &
              (fieldU(rnfDatEnqFlit(0), datLayout, "srcId") === parameter.rnfNodeIds(1).U(p.nodeIdBits))
            DitDahA1Formal.coverActive(dctDat, "icn_cover_dct_direct_rnf_to_rnf_dat")
          val dmtDat = rnfDatEnqValid(0) & rnfDatTx(0).enqReady &
            (fieldU(rnfDatEnqFlit(0), datLayout, "srcId") === parameter.snfNodeIds(0).U(p.nodeIdBits))
          DitDahA1Formal.coverActive(dmtDat, "icn_cover_dmt_direct_snf_to_rnf_dat")
          DitDahA1Formal.coverActive(
            ((rnReqMetrics.outCount =/= 0.U(6)) | (memReqMetrics.outCount =/= 0.U(6))) & (datMetrics.outCount =/= 0.U(6)),
            "icn_cover_concurrent_req_and_dat"
          )
          DitDahA1Formal.coverActive(
            (snpMetrics.outCount =/= 0.U(6)) & (rspMetrics.outCount =/= 0.U(6)),
            "icn_cover_concurrent_snp_and_rsp"
          )

// -----------------------------------------------------------------------------
// Syntheke Auxiliary Stubs (RN-I, SN-F, Clock/Reset Fanout) & Full System Builder
// -----------------------------------------------------------------------------

class DitDahA1ChiRniStubIO(parameter: DitDahA1ChiNodeStubParameter) extends HWBundle(parameter):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val chi    = Aligned(new ChiELinkPort(parameter.chi, hasSnp = false))
  val status = Aligned(new PulseBundle)

@generator
object DitDahA1ChiRniStub
    extends Generator[DitDahA1ChiNodeStubParameter, DitDahA1ChiNodeStubLayers, DitDahA1ChiRniStubIO, DitDahA1ChiNodeStubProbe]:
  override def moduleName(parameter: DitDahA1ChiNodeStubParameter): String = "DitDahA1ChiRniStub"

  def architecture(parameter: DitDahA1ChiNodeStubParameter) =
    val io = summon[Interface[DitDahA1ChiRniStubIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)
    val p = parameter.chi
    val fsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
    fsm.io.clock.clock          := io.clock.clock
    fsm.io.reset.reset          := io.reset.reset
    fsm.io.txEnable             := true.B
    fsm.io.txHasPending         := false.B
    fsm.io.txAllCreditsReturned := true.B
    fsm.io.txLinkActiveAck      := io.chi.txLinkActiveAck
    fsm.io.rxLinkActiveReq      := io.chi.rxLinkActiveReq
    fsm.io.rxSActive            := io.chi.rxSActive
    fsm.io.rxReady              := true.B
    fsm.io.rxCreditFree         := true.B
    fsm.io.rxFlitV              := io.chi.rxRsp.flitV | io.chi.rxDat.flitV
    fsm.io.rxCanDeactivate      := true.B
    io.chi.txLinkActiveReq      := fsm.io.txLinkActiveReq
    io.chi.txSActive            := fsm.io.txSActive
    io.chi.rxLinkActiveAck      := fsm.io.rxLinkActiveAck
    val txPendReg = RegInit(false.B)
    val txVReg    = RegInit(false.B)
    val txSeqReg  = RegInit(0.U(4))
    val txReady   = fsm.io.txCanSendFlit & (io.chi.txReq.lcrdv | io.chi.txRsp.lcrdv | io.chi.txDat.lcrdv)
    txPendReg := txReady
    txVReg    := fsm.io.txCanSendFlit & txPendReg
    when(txVReg) { txSeqReg := (txSeqReg + 1.U(4)).asBits.bits(3, 0).asUInt }
    io.chi.txReq.flitPend       := txPendReg
    io.chi.txReq.flitV          := txVReg
    io.chi.txReq.flit           := (0.B(p.reqFlitBits - 4) ## txSeqReg.asBits).asUInt
    io.chi.txRsp.flitPend       := txPendReg
    io.chi.txRsp.flitV          := txVReg
    io.chi.txRsp.flit           := (0.B(p.rspFlitBits - 4) ## txSeqReg.asBits).asUInt
    io.chi.txDat.flitPend       := txPendReg
    io.chi.txDat.flitV          := txVReg
    io.chi.txDat.flit           := (0.B(p.datFlitBits - 4) ## txSeqReg.asBits).asUInt
    io.chi.rxRsp.lcrdv          := fsm.io.rxSendLcrdv
    io.chi.rxDat.lcrdv          := fsm.io.rxSendLcrdv
    val obs = RegInit(false.B)
    obs := obs ^ io.chi.txReq.lcrdv ^ io.chi.txRsp.lcrdv ^ io.chi.txDat.lcrdv ^
      io.chi.rxRsp.flitPend ^ io.chi.rxRsp.flit.asBits.xorR ^
      io.chi.rxDat.flitPend ^ io.chi.rxDat.flit.asBits.xorR ^
      fsm.io.txCanSendFlit ^ fsm.io.txReturnCredits ^ fsm.io.rxCreditsOut.asBits.xorR ^
      fsm.io.txState.asBits.xorR ^ fsm.io.rxState.asBits.xorR ^ fsm.io.rxActive
    io.status.tick := obs

class DitDahA1ChiSnfStubIO(parameter: DitDahA1ChiNodeStubParameter) extends HWBundle(parameter):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val chi    = Flipped(new ChiELinkPort(parameter.chi, hasSnp = false))
  val status = Aligned(new PulseBundle)

@generator
object DitDahA1ChiSnfStub
    extends Generator[DitDahA1ChiNodeStubParameter, DitDahA1ChiNodeStubLayers, DitDahA1ChiSnfStubIO, DitDahA1ChiNodeStubProbe]:
  override def moduleName(parameter: DitDahA1ChiNodeStubParameter): String = "DitDahA1ChiSnfStub"

  def architecture(parameter: DitDahA1ChiNodeStubParameter) =
    val io = summon[Interface[DitDahA1ChiSnfStubIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)
    val p = parameter.chi
    val fsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
    fsm.io.clock.clock          := io.clock.clock
    fsm.io.reset.reset          := io.reset.reset
    fsm.io.txEnable             := true.B
    fsm.io.txHasPending         := false.B
    fsm.io.txAllCreditsReturned := true.B
    fsm.io.txLinkActiveAck      := io.chi.rxLinkActiveAck
    fsm.io.rxLinkActiveReq      := io.chi.txLinkActiveReq
    fsm.io.rxSActive            := io.chi.txSActive
    fsm.io.rxReady              := true.B
    fsm.io.rxCreditFree         := true.B
    fsm.io.rxFlitV              := io.chi.txReq.flitV | io.chi.txRsp.flitV | io.chi.txDat.flitV
    fsm.io.rxCanDeactivate      := true.B
    io.chi.rxLinkActiveReq      := fsm.io.txLinkActiveReq
    io.chi.rxSActive            := fsm.io.txSActive
    io.chi.txLinkActiveAck      := fsm.io.rxLinkActiveAck
    io.chi.txReq.lcrdv          := fsm.io.rxSendLcrdv
    io.chi.txRsp.lcrdv          := fsm.io.rxSendLcrdv
    io.chi.txDat.lcrdv          := fsm.io.rxSendLcrdv
    val rxPendReg = RegInit(false.B)
    val rxVReg    = RegInit(false.B)
    val rxSeqReg  = RegInit(0.U(4))
    val rxReady   = fsm.io.txCanSendFlit & (io.chi.rxRsp.lcrdv | io.chi.rxDat.lcrdv)
    rxPendReg := rxReady
    rxVReg    := fsm.io.txCanSendFlit & rxPendReg
    when(rxVReg) { rxSeqReg := (rxSeqReg + 1.U(4)).asBits.bits(3, 0).asUInt }
    io.chi.rxRsp.flitPend       := rxPendReg
    io.chi.rxRsp.flitV          := rxVReg
    io.chi.rxRsp.flit           := (0.B(p.rspFlitBits - 4) ## rxSeqReg.asBits).asUInt
    io.chi.rxDat.flitPend       := rxPendReg
    io.chi.rxDat.flitV          := rxVReg
    io.chi.rxDat.flit           := (0.B(p.datFlitBits - 4) ## rxSeqReg.asBits).asUInt
    val obs = RegInit(false.B)
    obs := obs ^ io.chi.rxRsp.lcrdv ^ io.chi.rxDat.lcrdv ^
      io.chi.txReq.flitPend ^ io.chi.txReq.flit.asBits.xorR ^
      io.chi.txRsp.flitPend ^ io.chi.txRsp.flit.asBits.xorR ^
      io.chi.txDat.flitPend ^ io.chi.txDat.flit.asBits.xorR ^
      fsm.io.txCanSendFlit ^ fsm.io.txReturnCredits ^ fsm.io.rxCreditsOut.asBits.xorR ^
      fsm.io.txState.asBits.xorR ^ fsm.io.rxState.asBits.xorR ^ fsm.io.rxActive
    io.status.tick := obs

case class DitDahA1ChiSysFanoutParameter(
  frequencyHz: Long = 40000000L,
  activeHigh: Boolean = true,
  synchronous: Boolean = true
) extends Parameter derives ReadWriter:
  require(frequencyHz > 0L)

class DitDahA1ChiSysFanoutLayers(parameter: DitDahA1ChiSysFanoutParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1ChiSysFanoutProbe(parameter: DitDahA1ChiSysFanoutParameter)
    extends DVBundle[DitDahA1ChiSysFanoutParameter, DitDahA1ChiSysFanoutLayers](parameter)

class DitDahA1ChiSysClkDistIO(parameter: DitDahA1ChiSysFanoutParameter) extends HWBundle(parameter):
  val in   = Flipped(new ClockBundle)
  val rnf0 = Aligned(new ClockBundle)
  val rnf1 = Aligned(new ClockBundle)
  val rni0 = Aligned(new ClockBundle)
  val icn  = Aligned(new ClockBundle)
  val hnf0 = Aligned(new ClockBundle)
  val snf0 = Aligned(new ClockBundle)

@generator
object DitDahA1ChiSysClkDist
    extends Generator[DitDahA1ChiSysFanoutParameter, DitDahA1ChiSysFanoutLayers, DitDahA1ChiSysClkDistIO, DitDahA1ChiSysFanoutProbe]:
  override def moduleName(parameter: DitDahA1ChiSysFanoutParameter): String = "DitDahA1ChiSysClkDist"
  def architecture(parameter: DitDahA1ChiSysFanoutParameter) =
    val io = summon[Interface[DitDahA1ChiSysClkDistIO]]
    io.rnf0 :<= io.in
    io.rnf1 :<= io.in
    io.rni0 :<= io.in
    io.icn  :<= io.in
    io.hnf0 :<= io.in
    io.snf0 :<= io.in

class DitDahA1ChiSysRstDistIO(parameter: DitDahA1ChiSysFanoutParameter) extends HWBundle(parameter):
  val in   = Flipped(new ResetBundle)
  val rnf0 = Aligned(new ResetBundle)
  val rnf1 = Aligned(new ResetBundle)
  val rni0 = Aligned(new ResetBundle)
  val icn  = Aligned(new ResetBundle)
  val hnf0 = Aligned(new ResetBundle)
  val snf0 = Aligned(new ResetBundle)

@generator
object DitDahA1ChiSysRstDist
    extends Generator[DitDahA1ChiSysFanoutParameter, DitDahA1ChiSysFanoutLayers, DitDahA1ChiSysRstDistIO, DitDahA1ChiSysFanoutProbe]:
  override def moduleName(parameter: DitDahA1ChiSysFanoutParameter): String = "DitDahA1ChiSysRstDist"
  def architecture(parameter: DitDahA1ChiSysFanoutParameter) =
    val io = summon[Interface[DitDahA1ChiSysRstDistIO]]
    io.rnf0 :<= io.in
    io.rnf1 :<= io.in
    io.rni0 :<= io.in
    io.icn  :<= io.in
    io.hnf0 :<= io.in
    io.snf0 :<= io.in

final case class DitDahA1ChiSystemConfig(
  moduleName: String = "DitDahA1ChiSystem",
  topology: String = "Crossbar",
  clockHz: Long = 40000000L,
  hnfSeparateClockHz: Option[Long] = None,
  nodeIdBits: Int = 7,
  txnIdBits: Int = 12,
  addrBits: Int = 48,
  dataBits: Int = 256,
  hnfDataBits: Int = 256,
  lCreditDepth: Int = 4,
  hnfLCreditDepth: Int = 4,
  pipelineStages: Int = 1,
  rnf0NodeId: Int = 0,
  rnf1NodeId: Int = 1,
  rni0NodeId: Int = 8,
  hnf0NodeId: Int = 16,
  snf0NodeId: Int = 32,
  icnNodeId: Int = 64,
  pocEntries: Int = 4,
  dirEntries: Int = 16,
  samRanges: Vector[AddressRange] = Vector(
    AddressRange("dram0", BigInt("000080000000", 16), BigInt("000040000000", 16)),
    AddressRange("dram1", BigInt("000100000000", 16), BigInt("000040000000", 16))
  ),
  enableFormalLayers: Boolean = false
)

final case class DitDahA1ChiSystemPorts(
  clock: InwardBoundary[ClockProtocol.type],
  reset: InwardBoundary[ResetProtocol.type],
  rnf0Status: OutwardBoundary[PulseProtocol.type],
  rnf1Status: OutwardBoundary[PulseProtocol.type],
  rni0Status: OutwardBoundary[PulseProtocol.type],
  icnStatus: OutwardBoundary[PulseProtocol.type],
  hnf0Status: OutwardBoundary[PulseProtocol.type],
  snf0Status: OutwardBoundary[PulseProtocol.type]
)

/** Native Syntheke CHI-E multi-node system builder (2xRN-F + 1xRN-I <-> ICN <-> HN-F <-> SN-F). */
object DitDahA1ChiSystemBuilder:
  private val clkDef = zaozi(DitDahA1ChiSysClkDist)
  private val rstDef = zaozi(DitDahA1ChiSysRstDist)
  private val rnfDef = zaozi(DitDahA1ChiRnfStub)
  private val rniDef = zaozi(DitDahA1ChiRniStub)
  private val icnDef = zaozi(DitDahA1ChiIcn)
  private val hnfDef = zaozi(DitDahA1ChiHnf)
  private val snfDef = zaozi(DitDahA1ChiSnfStub)

  def build(cfg: DitDahA1ChiSystemConfig): Wrapper[DitDahA1ChiSystemPorts] =
    wrapper(cfg.moduleName) {
      val sysClk = ClockDomain.Properties(frequencyHz = cfg.clockHz).declare
      val sysRst = ResetDomain.Properties(activeHigh = true, synchronous = true, clock = sysClk).declare
      val hnfClkOpt = cfg.hnfSeparateClockHz.map(hz => ClockDomain.Properties(frequencyHz = hz).declare)
      val hnfRstOpt = hnfClkOpt.map(c => ResetDomain.Properties(activeHigh = true, synchronous = true, clock = c).declare)
      val hnfClk: DomainRef[ClockDomain.type] = hnfClkOpt.getOrElse(sysClk)
      val hnfRst: DomainRef[ResetDomain.type] = hnfRstOpt.getOrElse(sysRst)
      val rstShape = ResetProtocol.Shape(activeHigh = true, synchronous = true)

      val knownNodes = Vector(
        "rnf0" -> cfg.rnf0NodeId,
        "rnf1" -> cfg.rnf1NodeId,
        "rni0" -> cfg.rni0NodeId,
        "hnf0" -> cfg.hnf0NodeId,
        "snf0" -> cfg.snf0NodeId,
        "icn0" -> cfg.icnNodeId
      )

      val rnfShape = ChiLinkProtocol.Shape(
        role = ChiLinkRole.RnfIcn,
        nodeIdBits = cfg.nodeIdBits,
        txnIdBits = cfg.txnIdBits,
        addrBits = cfg.addrBits,
        dataBits = cfg.dataBits,
        lCreditDepth = cfg.lCreditDepth
      )
      val rniShape = rnfShape.copy(role = ChiLinkRole.RniIcn)
      val hnfShape = ChiLinkProtocol.Shape(
        role = ChiLinkRole.RnfIcn,
        nodeIdBits = cfg.nodeIdBits,
        txnIdBits = cfg.txnIdBits,
        addrBits = cfg.addrBits,
        dataBits = cfg.hnfDataBits,
        lCreditDepth = cfg.hnfLCreditDepth
      )
      val snfShape = rnfShape.copy(role = ChiLinkRole.IcnSnf)
      val snpTgtShape = ChiSnpTargetProtocol.Shape(nodeIdBits = cfg.nodeIdBits)

      val clkDist = synGenerator(clkDef) {
        val in   = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val rnf0 = outward(ClockProtocol).derive(in)(Right(_))
        val rnf1 = outward(ClockProtocol).derive(in)(Right(_))
        val rni0 = outward(ClockProtocol).derive(in)(Right(_))
        val icn  = outward(ClockProtocol).derive(in)(Right(_))
        val hnf0 = outward(ClockProtocol).derive(in)(_ => Right(Endpoint((), hnfClk)))
        val snf0 = outward(ClockProtocol).derive(in)(Right(_))
        parameters { edge =>
          edge(in).frequencyHz.toRight("missing clock frequency").map(hz => DitDahA1ChiSysFanoutParameter(frequencyHz = hz))
        }
        (in = in, rnf0 = rnf0, rnf1 = rnf1, rni0 = rni0, icn = icn, hnf0 = hnf0, snf0 = snf0)
      }

      val rstDist = synGenerator(rstDef) {
        val in   = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val rnf0 = outward(ResetProtocol).derive(in)(Right(_))
        val rnf1 = outward(ResetProtocol).derive(in)(Right(_))
        val rni0 = outward(ResetProtocol).derive(in)(Right(_))
        val icn  = outward(ResetProtocol).derive(in)(Right(_))
        val hnf0 = outward(ResetProtocol).derive(in)(_ => Right(Endpoint(rstShape, hnfRst)))
        val snf0 = outward(ResetProtocol).derive(in)(Right(_))
        parameters { edge =>
          val r = edge(in)
          Right(DitDahA1ChiSysFanoutParameter(activeHigh = r.activeHigh, synchronous = r.synchronous))
        }
        (in = in, rnf0 = rnf0, rnf1 = rnf1, rni0 = rni0, icn = icn, hnf0 = hnf0, snf0 = snf0)
      }

      val rnf0 = synGenerator(rnfDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val chi = outward(ChiLinkProtocol).fixed(
          Endpoint(
            rnfShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = cfg.rnf0NodeId, devType = ChiDevType.Rnf,
              lCreditDepth = cfg.lCreditDepth, dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val c = edge(chi)
          Right(DitDahA1ChiNodeStubParameter(
            chi = ChiEParameter(c.nodeIdBits, c.txnIdBits, c.addrBits, c.dataBits, c.lCreditDepth, cfg.pipelineStages, enableFormalLayers = false),
            nodeId = 0, isHnf = false
          ))
        }
        (clock = clock, reset = reset, chi = chi, status = status)
      }

      val rnf1 = synGenerator(rnfDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val chi = outward(ChiLinkProtocol).fixed(
          Endpoint(
            rnfShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = cfg.rnf1NodeId, devType = ChiDevType.Rnf,
              lCreditDepth = cfg.lCreditDepth, dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val c = edge(chi)
          Right(DitDahA1ChiNodeStubParameter(
            chi = ChiEParameter(c.nodeIdBits, c.txnIdBits, c.addrBits, c.dataBits, c.lCreditDepth, cfg.pipelineStages, enableFormalLayers = false),
            nodeId = 0, isHnf = false
          ))
        }
        (clock = clock, reset = reset, chi = chi, status = status)
      }

      val rni0 = synGenerator(rniDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val chi = outward(ChiLinkProtocol).fixed(
          Endpoint(
            rniShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = cfg.rni0NodeId, devType = ChiDevType.Rni,
              lCreditDepth = cfg.lCreditDepth, dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val c = edge(chi)
          Right(DitDahA1ChiNodeStubParameter(
            chi = ChiEParameter(c.nodeIdBits, c.txnIdBits, c.addrBits, c.dataBits, c.lCreditDepth, cfg.pipelineStages, enableFormalLayers = false),
            nodeId = cfg.rni0NodeId, isHnf = false
          ))
        }
        (clock = clock, reset = reset, chi = chi, status = status)
      }

      val icn = synGenerator(icnDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val icnFacts = ChiLinkProtocol.Facts(
          clock = sysClk, reset = sysRst, nodeId = cfg.icnNodeId, devType = ChiDevType.Icn,
          lCreditDepth = cfg.lCreditDepth, dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
        )
        val rnf0 = inward(ChiLinkProtocol).fixed(Endpoint(rnfShape, icnFacts))
        val rnf1 = Some(inward(ChiLinkProtocol).fixed(Endpoint(rnfShape, icnFacts)))
        val rnf2 = None
        val rnf3 = None
        val rni0 = Some(inward(ChiLinkProtocol).fixed(Endpoint(rniShape, icnFacts)))
        val rni1 = None
        val hnf0 = outward(ChiLinkProtocol).fixed(Endpoint(rnfShape, icnFacts))
        val hnf1 = None
        val hnfSnpTgt0 = inward(ChiSnpTargetProtocol).fixed(Endpoint(snpTgtShape, ChiSnpTargetProtocol.Facts(sysClk, sysRst)))
        val hnfSnpTgt1 = None
        val hnfMem0 = inward(ChiLinkProtocol).fixed(
          Endpoint(
            snfShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = cfg.snf0NodeId, devType = ChiDevType.Snf,
              lCreditDepth = cfg.lCreditDepth, dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
            )
          )
        )
        val hnfMem1 = None
        val snf0 = outward(ChiLinkProtocol).fixed(Endpoint(snfShape, icnFacts))
        val snf1 = None
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val c = edge(hnf0)
          val sam = if c.samRanges.nonEmpty then c.samRanges else cfg.samRanges
          Right(DitDahA1ChiIcnParameter(
            chi = ChiEParameter(c.nodeIdBits, c.txnIdBits, c.addrBits, c.dataBits, c.lCreditDepth, cfg.pipelineStages, enableFormalLayers = false),
            topology = cfg.topology,
            rnfNodeIds = Vector(cfg.rnf0NodeId, cfg.rnf1NodeId),
            rniNodeIds = Vector(cfg.rni0NodeId),
            hnfNodeIds = Vector(cfg.hnf0NodeId),
            snfNodeIds = Vector(cfg.snf0NodeId),
            samRanges = sam,
            samHnfIndex = Vector.fill(sam.size)(0),
            enableFormalLayers = cfg.enableFormalLayers
          ))
        }
        (
          clock = clock, reset = reset,
          rnf0 = rnf0, rnf1 = rnf1, rnf2 = rnf2, rnf3 = rnf3,
          rni0 = rni0, rni1 = rni1,
          hnf0 = hnf0, hnf1 = hnf1,
          hnfSnpTgt0 = hnfSnpTgt0, hnfSnpTgt1 = hnfSnpTgt1,
          hnfMem0 = hnfMem0, hnfMem1 = hnfMem1,
          snf0 = snf0, snf1 = snf1,
          status = status
        )
      }

      val hnf0 = synGenerator(hnfDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), hnfClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, hnfRst))
        val icn = inward(ChiLinkProtocol).fixed(
          Endpoint(
            hnfShape,
            ChiLinkProtocol.Facts(
              clock = hnfClk, reset = hnfRst, nodeId = cfg.hnf0NodeId, devType = ChiDevType.Hnf,
              samRanges = cfg.samRanges, lCreditDepth = cfg.hnfLCreditDepth,
              dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
            )
          )
        )
        val snpTgt = outward(ChiSnpTargetProtocol).fixed(Endpoint(snpTgtShape, ChiSnpTargetProtocol.Facts(hnfClk, hnfRst)))
        val mem = outward(ChiLinkProtocol).fixed(
          Endpoint(
            snfShape.copy(dataBits = cfg.hnfDataBits, lCreditDepth = cfg.hnfLCreditDepth),
            ChiLinkProtocol.Facts(
              clock = hnfClk, reset = hnfRst, nodeId = cfg.hnf0NodeId, devType = ChiDevType.Hnf,
              lCreditDepth = cfg.hnfLCreditDepth, dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(hnfClk, hnfRst, 1000000L)))
        parameters { edge =>
          val c = edge(icn)
          Right(DitDahA1ChiHnfParameter(
            chi = ChiEParameter(c.nodeIdBits, c.txnIdBits, c.addrBits, c.dataBits, c.lCreditDepth, cfg.pipelineStages, enableFormalLayers = false),
            hnfNodeId = cfg.hnf0NodeId,
            snfNodeId = cfg.snf0NodeId,
            rnfNodeIds = Vector(cfg.rnf0NodeId, cfg.rnf1NodeId),
            rniNodeIds = Vector(cfg.rni0NodeId),
            pocEntries = cfg.pocEntries,
            dirEntries = cfg.dirEntries,
            enableFormalLayers = cfg.enableFormalLayers
          ))
        }
        (clock = clock, reset = reset, icn = icn, snpTgt = snpTgt, mem = mem, status = status)
      }

      val snf0 = synGenerator(snfDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val chi = inward(ChiLinkProtocol).fixed(
          Endpoint(
            snfShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = cfg.snf0NodeId, devType = ChiDevType.Snf,
              lCreditDepth = cfg.lCreditDepth, dctEnabled = true, dmtEnabled = true, knownNodes = knownNodes
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val c = edge(chi)
          Right(DitDahA1ChiNodeStubParameter(
            chi = ChiEParameter(c.nodeIdBits, c.txnIdBits, c.addrBits, c.dataBits, c.lCreditDepth, cfg.pipelineStages, enableFormalLayers = false),
            nodeId = cfg.snf0NodeId, isHnf = false
          ))
        }
        (clock = clock, reset = reset, chi = chi, status = status)
      }

      rnf0.clock <-- clkDist.rnf0
      rnf1.clock <-- clkDist.rnf1
      rni0.clock <-- clkDist.rni0
      icn.clock  <-- clkDist.icn
      hnf0.clock <-- clkDist.hnf0
      snf0.clock <-- clkDist.snf0

      rnf0.reset <-- rstDist.rnf0
      rnf1.reset <-- rstDist.rnf1
      rni0.reset <-- rstDist.rni0
      icn.reset  <-- rstDist.icn
      hnf0.reset <-- rstDist.hnf0
      snf0.reset <-- rstDist.snf0

      icn.rnf0       <-- rnf0.chi
      icn.rnf1.get   <-- rnf1.chi
      icn.rni0.get   <-- rni0.chi
      hnf0.icn       <-- icn.hnf0
      icn.hnfSnpTgt0 <-- hnf0.snpTgt
      icn.hnfMem0    <-- hnf0.mem
      snf0.chi       <-- icn.snf0

      val clkB  = clkDist.in.boundary(Endpoint((), sysClk))(using name = "clock")
      val rstB  = rstDist.in.boundary(Endpoint(rstShape, sysRst))(using name = "reset")
      val rnf0S = rnf0.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "rnf0Status")
      val rnf1S = rnf1.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "rnf1Status")
      val rni0S = rni0.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "rni0Status")
      val icnS  = icn.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "icnStatus")
      val hnf0S = hnf0.status.boundary(Endpoint((), PulseProtocol.Facts(hnfClk, hnfRst, 1000000L)))(using name = "hnf0Status")
      val snf0S = snf0.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "snf0Status")
      DitDahA1ChiSystemPorts(clkB, rstB, rnf0S, rnf1S, rni0S, icnS, hnf0S, snf0S)
    }

object DitDahA1ChiIcnMain:
  def main(args: Array[String]): Unit =
    var mode = "negotiate"
    var topology = "Crossbar"
    var negativeTest = Option.empty[String]
    var outputDir = Path.of("result", "chi-icn")
    var stages = 1
    var lCredit = 4
    var dataBits = 256
    var formalLayers = false

    var i = 0
    while i < args.length do
      args(i) match
        case "--mode" if i + 1 < args.length          => mode = args(i + 1); i += 2
        case "--topology" if i + 1 < args.length      => topology = args(i + 1); i += 2
        case "--negative-test" if i + 1 < args.length => negativeTest = Some(args(i + 1)); i += 2
        case "--output" if i + 1 < args.length        => outputDir = Path.of(args(i + 1)); i += 2
        case "--stages" if i + 1 < args.length        => stages = args(i + 1).toInt; i += 2
        case "--lcredit" if i + 1 < args.length       => lCredit = args(i + 1).toInt; i += 2
        case "--data-bits" if i + 1 < args.length     => dataBits = args(i + 1).toInt; i += 2
        case "--formal-layers"                        => formalLayers = true; i += 1
        case other => throw IllegalArgumentException(s"Unknown argument: $other")

    val baseCfg = DitDahA1ChiSystemConfig(
      moduleName = s"DitDahA1ChiSystem_$topology",
      topology = topology,
      dataBits = dataBits,
      hnfDataBits = dataBits,
      lCreditDepth = lCredit,
      hnfLCreditDepth = lCredit,
      pipelineStages = stages,
      enableFormalLayers = formalLayers
    )

    val cfg = negativeTest match
      case None                        => baseCfg
      case Some("duplicate-node-id")   => baseCfg.copy(rnf1NodeId = baseCfg.rnf0NodeId)
      case Some("sam-overlap")         =>
        baseCfg.copy(samRanges = Vector(
          AddressRange("dram0", BigInt("000080000000", 16), BigInt("000040000000", 16)),
          AddressRange("dram1", BigInt("0000a0000000", 16), BigInt("000040000000", 16))
        ))
      case Some("data-bits-mismatch")  => baseCfg.copy(hnfDataBits = if baseCfg.dataBits == 256 then 128 else 256)
      case Some("lcredit-mismatch")    => baseCfg.copy(hnfLCreditDepth = if baseCfg.lCreditDepth == 4 then 6 else 4)
      case Some("clock-domain-mismatch") => baseCfg.copy(hnfSeparateClockHz = Some(25000000L))
      case Some(other)                 => throw IllegalArgumentException(s"Unknown negative test: $other")

    val resolved = DitDahA1ChiSystemBuilder.build(cfg).negotiate
    require(
      resolved.pendingConnections.isEmpty,
      s"Unresolved pending connections: ${resolved.pendingConnections.map(_.checks.mkString("; ")).mkString(", ")}"
    )

    val outPath = outputDir.toAbsolutePath.normalize()
    Files.createDirectories(outPath)
    val specJson = ujson.Obj(
      "topModule" -> cfg.moduleName,
      "topology" -> cfg.topology,
      "pipelineStages" -> cfg.pipelineStages,
      "lCreditDepth" -> cfg.lCreditDepth,
      "topologySpec" -> writeJs(resolved.spec),
      "domains" -> Export.domains(resolved),
      "edges" -> ujson.Arr.from(resolved.edges.map(writeJs(_))),
      "generators" -> ujson.Arr.from(resolved.generatorModules.map(writeJs(_)))
    )
    Files.writeString(outPath.resolve("syntheke_spec.json"), ujson.write(specJson, indent = 2) + "\n")

    if mode == "elaborate" then
      val mlirDir = os.Path(outPath.resolve("mlirbc"))
      os.makeDir.all(mlirDir)
      val units = os.dynamicPwd.withValue(mlirDir)(Elaborator.elaborate(Seq(resolved)))
      println(s"Elaborated ${units.size} CHI-E Syntheke system unit(s) into $outPath")
    else if mode == "negotiate" then
      println(s"Negotiated ${cfg.moduleName} into ${outPath.resolve("syntheke_spec.json")}")
    else
      throw IllegalArgumentException(s"Unknown mode: $mode")
