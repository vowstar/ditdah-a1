// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

@generator
object DitDahA1Module extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1IO, DitDahA1SystemProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateRtl()
    val io = summon[Interface[DitDahA1IO]]
    if parameter.clusterInterconnect && parameter.chiInterconnect then
      architectureChiFabric(parameter, io)
    else if parameter.clusterInterconnect && parameter.clusterCount == 1 then
      architectureSingleCluster(parameter, io)
    else if parameter.clusterInterconnect && parameter.clusterCount >= 2 then
      architectureClusterRing(parameter, io)
    else
      architectureLegacy(parameter, io)

  private def connectRasAndPower(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1IO],
    processorReset: Ref[Reset],
    allSleep: Referable[Bool],
    fabricIdle: Referable[Bool],
    extraWake: Referable[Bool],
    l2FlushReqOut: Option[Wire[Bool]] = None,
    internalL2FlushDone: Option[Referable[Bool]] = None,
    syscoReqOut: Option[Wire[Bool]] = None,
    syscoAckIn: Option[Referable[Bool]] = None
  )(using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): (Option[Referable[Bool]], Option[Referable[Bool]]) =
    val aonClock = io.clkAlwaysOn.getOrElse(io.clock.clock)
    val eccEvt = Option.when(parameter.enableCacheEcc) {
      val inj = io.eccInject.get
      val flip = inj.flipMask.asBits
      val (_, _, syn, sec, ded) = DitDahA1Ecc.decode(64, flip.bits(63, 0).asUInt, flip.bits(71, 64).asUInt)
      val evt = Wire(new ReriErrorEvent)
      evt.valid := inj.valid & (sec | ded)
      evt.uncorrected := ded
      evt.addrValid := inj.valid
      evt.addr := inj.addr
      evt.syndrome := syn
      evt.errorCode := ded.?(2.U(8), 1.U(8))
      evt.sourceId := inj.sourceId
      io.eccReport.get :<= evt
      evt
    }
    val (reriCeIrq, reriUeRnmi): (Option[Referable[Bool]], Option[Referable[Bool]]) =
      if parameter.reriRecords > 0 then
        val reri = DitDahA1Reri.instantiate(parameter)
        reri.io.clock := io.clock.clock
        reri.io.reset := processorReset
        reri.io.memory :<>= io.reriMemory.get
        for i <- 0 until parameter.reriRecords do
          if i == 0 && eccEvt.nonEmpty then
            reri.io.errorIn(0) :<= eccEvt.get
          else
            reri.io.errorIn(i).valid := false.B
            reri.io.errorIn(i).uncorrected := false.B
            reri.io.errorIn(i).addrValid := false.B
            reri.io.errorIn(i).addr := 0.U(64)
            reri.io.errorIn(i).syndrome := 0.U(8)
            reri.io.errorIn(i).errorCode := 0.U(8)
            reri.io.errorIn(i).sourceId := 0.U(8)
        io.reriCeIrq.get.lines := reri.io.ceIrq.asBits.asUInt
        io.reriUeRnmi.get.lines := reri.io.ueRnmi.asBits.asUInt
        (Some(reri.io.ceIrq), Some(reri.io.ueRnmi))
      else (None, None)
    if io.power.isEmpty then
      l2FlushReqOut.foreach(_ := false.B)
      syscoReqOut.foreach(_ := true.B)
    io.power.foreach { qport =>
      given ClockScope = ClockScope.posedge(io.clock.clock)
      given ResetScope = ResetScope.syncActiveHigh(processorReset)
      val pwr = DitDahA1PowerCtrl.instantiate(parameter)
      val meipWake: Referable[Bool] = io.meip.map(_.lines =/= 0.U(parameter.hartCount)).getOrElse(false.B)
      val msipWake: Referable[Bool] = io.msip.map(_.lines =/= 0.U(parameter.hartCount)).getOrElse(false.B)
      val mtipWake: Referable[Bool] = io.mtip.map(_.lines =/= 0.U(parameter.hartCount)).getOrElse(false.B)
      val irqWake: Referable[Bool] = meipWake | msipWake | mtipWake
      val seipWake: Referable[Bool] = io.seip.map(_.lines =/= 0.U(parameter.hartCount)).getOrElse(false.B)
      val rnmiWake: Referable[Bool] = io.rnmi.map { r =>
        (0 until parameter.hartCount).map[Referable[Bool]](h => r(h).pending).reduce(_ | _)
      }.getOrElse(false.B)
      val mainAxiIdle: Referable[Bool] =
        if io.axi.nonEmpty then DitDahA1PowerCtrl.axiIdle(io.axi.get)
        else if io.axi5.nonEmpty then DitDahA1PowerCtrl.axi5Idle(io.axi5.get)
        else if io.axiMem.nonEmpty then
          (0 until parameter.axiMemPorts).map[Referable[Bool]](p => DitDahA1PowerCtrl.axiIdle(io.axiMem.get(p))).reduce(_ & _)
        else true.B
      val mmioAxiIdle: Referable[Bool] = io.mmioAxi.map(DitDahA1PowerCtrl.axiIdle).getOrElse(true.B)
      val dmaAxiIdle: Referable[Bool] = io.dmaAxi.map(DitDahA1PowerCtrl.axiIdle).getOrElse(true.B)
      val extChiRnfWake: Referable[Bool] = io.extChiRnf.map { ch =>
        ch.rxSActive | ch.rxRsp.flitPend | ch.rxRsp.flitV | ch.rxDat.flitPend | ch.rxDat.flitV |
          ch.rxSnp.map(s => s.flitPend | s.flitV).getOrElse(false.B)
      }.getOrElse(false.B)
      val extChiPeerRnfWake: Referable[Bool] = io.extChiPeerRnf.map { ch =>
        ch.txSActive | ch.txReq.flitPend | ch.txReq.flitV | ch.txRsp.flitPend | ch.txRsp.flitV |
          ch.txDat.flitPend | ch.txDat.flitV
      }.getOrElse(false.B)
      val extChiPeerRniWake: Referable[Bool] = io.extChiPeerRni.map { ch =>
        ch.txSActive | ch.txReq.flitPend | ch.txReq.flitV | ch.txRsp.flitPend | ch.txRsp.flitV |
          ch.txDat.flitPend | ch.txDat.flitV
      }.getOrElse(false.B)
      val extChiSnfWake: Referable[Bool] = io.extChiSnf.map { ch =>
        ch.rxSActive | ch.rxRsp.flitPend | ch.rxRsp.flitV | ch.rxDat.flitPend | ch.rxDat.flitV
      }.getOrElse(false.B)
      val extChiWake: Referable[Bool] = extChiRnfWake | extChiPeerRnfWake | extChiPeerRniWake | extChiSnfWake
      pwr.io.clock := aonClock
      pwr.io.reset := io.reset.reset
      pwr.io.qchannel.qreqn := qport.qreqn
      qport.qacceptn := pwr.io.qchannel.qacceptn
      qport.qdeny := pwr.io.qchannel.qdeny
      qport.qactive := pwr.io.qchannel.qactive
      qport.l2FlushReq := pwr.io.qchannel.l2FlushReq
      qport.quiesceReq := pwr.io.qchannel.quiesceReq
      qport.clockGateEn := pwr.io.qchannel.clockGateEn
      pwr.io.qchannel.l2FlushDone := (
        if parameter.enableChiSysco then internalL2FlushDone.getOrElse(true.B)
        else internalL2FlushDone.map(_ & qport.l2FlushDone).getOrElse(qport.l2FlushDone)
      )
      l2FlushReqOut.foreach(_ := pwr.io.qchannel.l2FlushReq)
      syscoReqOut.foreach(_ := pwr.io.syscoReq.get)
      pwr.io.syscoAck.foreach(_ := syscoAckIn.get)
      pwr.io.allHartsSleep := allSleep
      pwr.io.fabricIdle := fabricIdle & mainAxiIdle & mmioAxiIdle & dmaAxiIdle & !extChiWake
      pwr.io.wakePending := irqWake | seipWake | rnmiWake | extraWake | extChiWake |
        io.systemReset.map(_.req).getOrElse(false.B) | reriCeIrq.getOrElse(false.B) | reriUeRnmi.getOrElse(false.B)
      pwr.io.needL2Flush := (parameter.l2CacheBytes != 0).B
      pwr.io.dftClockBypass := io.dft.map(d => d.testMode | d.clockBypass).getOrElse(false.B)
    }
    (reriCeIrq, reriUeRnmi)

  private def tieOffAuxBridge(parameter: DitDahA1Parameter, br: Interface[DitDahA1CoherentLinkAxiBridgeIO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    br.timeTick.foreach(_ := false.B)
    br.debugMemory.foreach { dm =>
      dm.request.ready := true.B
      dm.response.valid := false.B
      dm.response.bits.data := 0.U(64)
      dm.response.bits.fault := false.B
      dm.response.bits.tag := 0.U(8)
      dm.response.bits.last := true.B
    }
    br.mmioAxi.foreach { mm =>
      mm.ar.ready := true.B
      mm.aw.ready := true.B
      mm.w.ready := true.B
      mm.r.valid := false.B
      mm.r.bits.id := 0.U(parameter.axiIdBits)
      mm.r.bits.data := 0.U(parameter.axiDataBits)
      mm.r.bits.resp := 0.U(2)
      mm.r.bits.last := true.B
      mm.b.valid := false.B
      mm.b.bits.id := 0.U(parameter.axiIdBits)
      mm.b.bits.resp := 0.U(2)
    }

  private def architectureChiFabric(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val aonClock = io.clkAlwaysOn.getOrElse(io.clock.clock)
    val testModeOpt = io.dft.map(_.testMode)
    val testModeBool = testModeOpt.getOrElse(false.B)
    val fabric = DitDahA1ChiClusterFabric.instantiate(parameter)
    val (processorReset, jtagHaltWake): (Ref[Reset], Referable[Bool]) = if !parameter.enableJtag then
      io.hartHalted.foreach(hh => for h <- 0 until parameter.hartCount do hh(h) := false.B)
      (io.reset.reset, false.B)
    else
      val dtm = DitDahA1JtagDtm.instantiate(parameter)
      val dmiBridge = DitDahA1DmiBridge.instantiate(parameter)
      val dm = DitDahA1DebugModule.instantiate(parameter)
      val pins = io.jtag.get
      dtm.io.tck := pins.tck
      dtm.io.reset := io.reset.reset
      dtm.io.trstN := pins.trstN
      dtm.io.tms := pins.tms
      dtm.io.tdi := pins.tdi
      dtm.io.testMode.foreach(_ := io.dft.get.testMode)
      dtm.io.scanClock.foreach(_ := aonClock)
      dtm.io.jtagIdcode.foreach(_ := io.jtagIdcode.get)
      pins.tdo := dtm.io.tdo
      pins.tdoEnable := dtm.io.tdoEnable
      dmiBridge.io.clock := aonClock
      dmiBridge.io.tck := pins.tck
      dmiBridge.io.reset := io.reset.reset
      dmiBridge.io.testMode.foreach(_ := io.dft.get.testMode)
      dmiBridge.io.upstream :<>= dtm.io.dmi
      dm.io.clock := aonClock
      dm.io.reset := DebugReset.release(aonClock, io.reset.reset, testModeOpt)
      dm.io.extResetHaltReq.foreach(_ := io.resethaltreq.get)
      dm.io.dmi :<>= dmiBridge.io.downstream
      dm.io.memory :<>= fabric.io.debugMemory.get
      dm.io.memoryHart := fabric.io.debugHart.get
      dm.io.sba.foreach(io.sbaAxi.get :<>= _)
      val requestedReset = Wire(new DebugReset.Signal)
      val rawSysReq = (io.systemReset.get.req | dm.io.ndmreset) & !testModeBool
      requestedReset.value := (io.reset.reset.asBool | rawSysReq).asReset
      val reset = DebugReset.release(aonClock, requestedReset.value, testModeOpt)
      dm.io.hartsReset := reset.asBool
      io.systemResetActive.get.active := reset.asBool
      for h <- 0 until parameter.hartCount do
        dm.io.hartsResetVec(h) := reset.asBool | fabric.io.hartResetActive.map(_(h)).getOrElse(false.B)
        fabric.io.debug.get(h).haltReq := dm.io.harts(h).haltReq
        fabric.io.debug.get(h).resetHaltCause.foreach(_ := dm.io.harts(h).resetHaltCause.get)
        fabric.io.debug.get(h).entryPc := dm.io.harts(h).entryPc
        fabric.io.debug.get(h).exceptionPc := dm.io.harts(h).exceptionPc
        dm.io.harts(h).mode := fabric.io.debug.get(h).mode
        dm.io.harts(h).haltedByReq := fabric.io.debug.get(h).haltedByReq
        io.hartHalted.foreach(_(h) := fabric.io.debug.get(h).mode)
      val haltWake = (0 until parameter.hartCount).map[Referable[Bool]](h => dm.io.harts(h).haltReq).reduce(_ | _) |
        dm.io.debugWake.getOrElse(false.B) | dmiBridge.io.wake.getOrElse(false.B)
      (reset, haltWake)
    fabric.io.clock := io.clock.clock
    fabric.io.clkAlwaysOn.foreach(_ := aonClock)
    fabric.io.reset := processorReset
    fabric.io.clusterIdStrap.foreach(_ := io.clusterId.get)
    fabric.io.hartIdBase.foreach(_ := io.hartIdBase.get)
    fabric.io.rnmiVector.foreach(_ := io.rnmiVector.get)
    fabric.io.mimpid.foreach(_ := io.mimpid.get)
    io.axi.foreach(_ :<>= fabric.io.axi.get)
    io.axi5.foreach(_ :<>= fabric.io.axi5.get)
    io.mmioAxi.foreach(_ :<>= fabric.io.mmioAxi.get)
    io.dmaAxi.foreach(fabric.io.dmaAxi.get :<>= _)
    io.extChiRnf.foreach(_ :<>= fabric.io.extChiRnf.get)
    io.extChiPeerRnf.foreach(fabric.io.extChiPeerRnf.get :<>= _)
    io.extChiPeerRni.foreach(fabric.io.extChiPeerRni.get :<>= _)
    io.extChiSnf.foreach(_ :<>= fabric.io.extChiSnf.get)
    fabric.io.timeTick.foreach(_ := io.timeTick.get.tick)
    fabric.io.timeValue.foreach(_ := io.timeValue.get.value)
    fabric.io.meip.foreach(_ := io.meip.get.lines)
    fabric.io.msip.foreach(_ := io.msip.get.lines)
    fabric.io.mtip.foreach(_ := io.mtip.get.lines)
    fabric.io.seip.foreach(_ := io.seip.get.lines)
    fabric.io.resetVector.foreach(_ :<= io.resetVector.get)
    fabric.io.hartReset.foreach(_ :<= io.hartReset.get)
    val l2FlushReqWire = Option.when(parameter.enablePowerControl)(Wire(Bool()))
    l2FlushReqWire.foreach(w => fabric.io.l2FlushReq.get := w)
    val syscoReqWire = Option.when(parameter.enableChiSysco)(Wire(Bool()))
    syscoReqWire.foreach(w => fabric.io.syscoReq.get := w)
    val (_, reriUeRnmi) = connectRasAndPower(
      parameter, io, processorReset, fabric.io.status.sleep, fabric.io.fabricIdle,
      jtagHaltWake | fabric.io.localWake | fabric.io.sstcWake.getOrElse(false.B),
      l2FlushReqOut = l2FlushReqWire,
      internalL2FlushDone = fabric.io.l2FlushDone,
      syscoReqOut = syscoReqWire,
      syscoAckIn = fabric.io.syscoAck
    )
    if parameter.enableSmrnmi then
      for h <- 0 until parameter.hartCount do
        fabric.io.rnmi.get(h) :<= io.rnmi.get(h)
        if h == 0 then
          reriUeRnmi.foreach { ue =>
            fabric.io.rnmi.get(0).pending := io.rnmi.get(0).pending | ue
            fabric.io.rnmi.get(0).cause := io.rnmi.get(0).pending.?(io.rnmi.get(0).cause, 1.U(63))
          }
    io.criticalErr.foreach(_ := fabric.io.criticalErr.get | reriUeRnmi.getOrElse(false.B))
    io.hartSleep.foreach(_ :<= fabric.io.hartSleep.get)
    io.hwTrace.foreach(_ :<>= fabric.io.hwTrace.get)
    io.status :<= fabric.io.status

  private def architectureClusterRing(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val aonClock = io.clkAlwaysOn.getOrElse(io.clock.clock)
    val testModeOpt = io.dft.map(_.testMode)
    val testModeBool = testModeOpt.getOrElse(false.B)
    val ring = DitDahA1ClusterRing.instantiate(parameter)
    val bridges = Seq.tabulate(parameter.axiMemPorts) { p =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(if p == 0 then "bridge" else s"bridge_$p")
      DitDahA1CoherentLinkAxiBridge.instantiate(parameter)
    }
    val bridge = bridges.head
    for br <- bridges.tail do tieOffAuxBridge(parameter, br.io)
    val (processorReset, jtagHaltWake): (Ref[Reset], Referable[Bool]) = if !parameter.enableJtag then
      io.hartHalted.foreach(hh => for h <- 0 until parameter.hartCount do hh(h) := false.B)
      (io.reset.reset, false.B)
    else
      val dtm = DitDahA1JtagDtm.instantiate(parameter)
      val dmiBridge = DitDahA1DmiBridge.instantiate(parameter)
      val dm = DitDahA1DebugModule.instantiate(parameter)
      val pins = io.jtag.get
      dtm.io.tck := pins.tck
      dtm.io.reset := io.reset.reset
      dtm.io.trstN := pins.trstN
      dtm.io.tms := pins.tms
      dtm.io.tdi := pins.tdi
      dtm.io.testMode.foreach(_ := io.dft.get.testMode)
      dtm.io.scanClock.foreach(_ := aonClock)
      dtm.io.jtagIdcode.foreach(_ := io.jtagIdcode.get)
      pins.tdo := dtm.io.tdo
      pins.tdoEnable := dtm.io.tdoEnable
      dmiBridge.io.clock := aonClock
      dmiBridge.io.tck := pins.tck
      dmiBridge.io.reset := io.reset.reset
      dmiBridge.io.testMode.foreach(_ := io.dft.get.testMode)
      dmiBridge.io.upstream :<>= dtm.io.dmi
      dm.io.clock := aonClock
      dm.io.reset := DebugReset.release(aonClock, io.reset.reset, testModeOpt)
      dm.io.extResetHaltReq.foreach(_ := io.resethaltreq.get)
      dm.io.dmi :<>= dmiBridge.io.downstream
      dm.io.memory :<>= bridge.io.debugMemory.get
      dm.io.memoryHart := bridge.io.debugHart.get
      dm.io.sba.foreach(io.sbaAxi.get :<>= _)
      val requestedReset = Wire(new DebugReset.Signal)
      val rawSysReq = (io.systemReset.get.req | dm.io.ndmreset) & !testModeBool
      requestedReset.value := (io.reset.reset.asBool | rawSysReq).asReset
      val reset = DebugReset.release(aonClock, requestedReset.value, testModeOpt)
      dm.io.hartsReset := reset.asBool
      io.systemResetActive.get.active := reset.asBool
      for h <- 0 until parameter.hartCount do
        dm.io.hartsResetVec(h) := reset.asBool | ring.io.hartResetActive.map(_(h)).getOrElse(false.B)
        ring.io.debug.get(h).haltReq := dm.io.harts(h).haltReq
        ring.io.debug.get(h).resetHaltCause.foreach(_ := dm.io.harts(h).resetHaltCause.get)
        ring.io.debug.get(h).entryPc := dm.io.harts(h).entryPc
        ring.io.debug.get(h).exceptionPc := dm.io.harts(h).exceptionPc
        dm.io.harts(h).mode := ring.io.debug.get(h).mode
        dm.io.harts(h).haltedByReq := ring.io.debug.get(h).haltedByReq
        io.hartHalted.foreach(_(h) := ring.io.debug.get(h).mode)
      val haltWake = (0 until parameter.hartCount).map[Referable[Bool]](h => dm.io.harts(h).haltReq).reduce(_ | _) |
        dm.io.debugWake.getOrElse(false.B) | dmiBridge.io.wake.getOrElse(false.B)
      (reset, haltWake)
    ring.io.clock := io.clock.clock
    ring.io.clkAlwaysOn.foreach(_ := aonClock)
    ring.io.reset := processorReset
    ring.io.clusterIdStrap.foreach(_ := io.clusterId.get)
    ring.io.hartIdBase.foreach(_ := io.hartIdBase.get)
    ring.io.rnmiVector.foreach(_ := io.rnmiVector.get)
    ring.io.mimpid.foreach(_ := io.mimpid.get)
    for (br, p) <- bridges.zipWithIndex do
      br.io.clock := io.clock.clock
      br.io.clkAlwaysOn.foreach(_ := aonClock)
      br.io.reset := processorReset
      if parameter.axiMemPorts == 1 then
        br.io.link :<>= ring.io.mem.get
        io.axi.get :<>= br.io.axi
      else
        br.io.link :<>= ring.io.memPorts.get(p)
        io.axiMem.get(p) :<>= br.io.axi
    io.mmioAxi.foreach(_ :<>= bridge.io.mmioAxi.get)
    io.dmaAxi.foreach { dmaPort =>
      val dmaBridge = DitDahA1DmaCoherenceBridge.instantiate(parameter)
      dmaBridge.io.clock := io.clock.clock
      dmaBridge.io.reset := processorReset
      dmaBridge.io.dmaAxi :<>= dmaPort
      ring.io.dmaLink.get :<>= dmaBridge.io.link
    }
    bridge.io.timeTick.foreach(_ := io.timeTick.get.tick)
    ring.io.timeTick.foreach(_ := bridge.io.timeTickOut.getOrElse(io.timeTick.get.tick))
    ring.io.timeSync.foreach(_ :<= bridge.io.timeSync.get)
    ring.io.timeValue.foreach(_ := io.timeValue.get.value)
    if parameter.enableInterrupts then
      for h <- 0 until parameter.hartCount do
        ring.io.interrupts.get(h).external := io.meip.get.lines.asBits.bit(h)
        if parameter.localInterruptBase.nonEmpty then
          ring.io.interrupts.get(h).software := bridge.io.localInterrupts.get(h).software
          ring.io.interrupts.get(h).timer := bridge.io.localInterrupts.get(h).timer
        else
          ring.io.interrupts.get(h).software := io.msip.get.lines.asBits.bit(h)
          ring.io.interrupts.get(h).timer := io.mtip.get.lines.asBits.bit(h)
    ring.io.supervisorExternal.foreach { se =>
      for h <- 0 until parameter.hartCount do
        se(h) := io.seip.get.lines.asBits.bit(h)
    }
    ring.io.setSupervisorSoftware.foreach(_ :<= bridge.io.setSupervisorSoftware.get)
    ring.io.resetVector.foreach(_ :<= io.resetVector.get)
    ring.io.hartReset.foreach(_ :<= io.hartReset.get)
    io.hartSleep.foreach(_ :<= ring.io.hartSleep.get)
    io.hwTrace.foreach(_ :<>= ring.io.hwTrace.get)
    io.status :<= ring.io.status
    val ringLocalWake: Referable[Bool] = bridge.io.localInterrupts.map { li =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => li(h).software | li(h).timer).reduce(_ | _)
    }.getOrElse(false.B) | bridge.io.setSupervisorSoftware.map { ss =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => ss(h)).reduce(_ | _)
    }.getOrElse(false.B)
    val l2FlushReqWire = Option.when(parameter.enablePowerControl)(Wire(Bool()))
    l2FlushReqWire.foreach(w => ring.io.l2FlushReq.get := w)
    val ringFabricIdle = ring.io.fabricIdle.getOrElse(ring.io.activeMshrs === 0.U(7))
    val (_, reriUeRnmi) = connectRasAndPower(
      parameter, io, processorReset, ring.io.status.sleep, ringFabricIdle,
      jtagHaltWake | ringLocalWake | ring.io.sstcWake.getOrElse(false.B),
      l2FlushReqOut = l2FlushReqWire,
      internalL2FlushDone = ring.io.l2FlushDone
    )
    if parameter.enableSmrnmi then
      for h <- 0 until parameter.hartCount do
        ring.io.rnmi.get(h) :<= io.rnmi.get(h)
        if h == 0 then
          reriUeRnmi.foreach { ue =>
            ring.io.rnmi.get(0).pending := io.rnmi.get(0).pending | ue
            ring.io.rnmi.get(0).cause := io.rnmi.get(0).pending.?(io.rnmi.get(0).cause, 1.U(63))
          }
    io.criticalErr.foreach(_ := ring.io.criticalErr.get | reriUeRnmi.getOrElse(false.B))

  private def architectureSingleCluster(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val aonClock = io.clkAlwaysOn.getOrElse(io.clock.clock)
    val testModeOpt = io.dft.map(_.testMode)
    val testModeBool = testModeOpt.getOrElse(false.B)
    val cluster = DitDahA1Cluster.instantiate(parameter)
    val bridges = Seq.tabulate(parameter.axiMemPorts) { p =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(if p == 0 then "bridge" else s"bridge_$p")
      DitDahA1CoherentLinkAxiBridge.instantiate(parameter)
    }
    val bridge = bridges.head
    for br <- bridges.tail do tieOffAuxBridge(parameter, br.io)
    val (processorReset, jtagHaltWake): (Ref[Reset], Referable[Bool]) = if !parameter.enableJtag then
      io.hartHalted.foreach(hh => for h <- 0 until parameter.hartCount do hh(h) := false.B)
      (io.reset.reset, false.B)
    else
      val dtm = DitDahA1JtagDtm.instantiate(parameter)
      val dmiBridge = DitDahA1DmiBridge.instantiate(parameter)
      val dm = DitDahA1DebugModule.instantiate(parameter)
      val pins = io.jtag.get
      dtm.io.tck := pins.tck
      dtm.io.reset := io.reset.reset
      dtm.io.trstN := pins.trstN
      dtm.io.tms := pins.tms
      dtm.io.tdi := pins.tdi
      dtm.io.testMode.foreach(_ := io.dft.get.testMode)
      dtm.io.scanClock.foreach(_ := aonClock)
      dtm.io.jtagIdcode.foreach(_ := io.jtagIdcode.get)
      pins.tdo := dtm.io.tdo
      pins.tdoEnable := dtm.io.tdoEnable
      dmiBridge.io.clock := aonClock
      dmiBridge.io.tck := pins.tck
      dmiBridge.io.reset := io.reset.reset
      dmiBridge.io.testMode.foreach(_ := io.dft.get.testMode)
      dmiBridge.io.upstream :<>= dtm.io.dmi
      dm.io.clock := aonClock
      dm.io.reset := DebugReset.release(aonClock, io.reset.reset, testModeOpt)
      dm.io.extResetHaltReq.foreach(_ := io.resethaltreq.get)
      dm.io.dmi :<>= dmiBridge.io.downstream
      dm.io.memory :<>= bridge.io.debugMemory.get
      dm.io.memoryHart := bridge.io.debugHart.get
      dm.io.sba.foreach(io.sbaAxi.get :<>= _)
      val requestedReset = Wire(new DebugReset.Signal)
      val rawSysReq = (io.systemReset.get.req | dm.io.ndmreset) & !testModeBool
      requestedReset.value := (io.reset.reset.asBool | rawSysReq).asReset
      val reset = DebugReset.release(aonClock, requestedReset.value, testModeOpt)
      dm.io.hartsReset := reset.asBool
      io.systemResetActive.get.active := reset.asBool
      for h <- 0 until parameter.hartCount do
        dm.io.hartsResetVec(h) := reset.asBool | cluster.io.hartResetActive.map(_(h)).getOrElse(false.B)
        cluster.io.debug.get(h).haltReq := dm.io.harts(h).haltReq
        cluster.io.debug.get(h).resetHaltCause.foreach(_ := dm.io.harts(h).resetHaltCause.get)
        cluster.io.debug.get(h).entryPc := dm.io.harts(h).entryPc
        cluster.io.debug.get(h).exceptionPc := dm.io.harts(h).exceptionPc
        dm.io.harts(h).mode := cluster.io.debug.get(h).mode
        dm.io.harts(h).haltedByReq := cluster.io.debug.get(h).haltedByReq
        io.hartHalted.foreach(_(h) := cluster.io.debug.get(h).mode)
      val haltWake = (0 until parameter.hartCount).map[Referable[Bool]](h => dm.io.harts(h).haltReq).reduce(_ | _) |
        dm.io.debugWake.getOrElse(false.B) | dmiBridge.io.wake.getOrElse(false.B)
      (reset, haltWake)
    cluster.io.clock := io.clock.clock
    cluster.io.clkAlwaysOn.foreach(_ := aonClock)
    cluster.io.reset := processorReset
    cluster.io.clusterId := 0.U(2)
    cluster.io.clusterIdStrap.foreach(_ := io.clusterId.get)
    cluster.io.hartIdBase.foreach(_ := io.hartIdBase.get)
    cluster.io.rnmiVector.foreach(_ := io.rnmiVector.get)
    cluster.io.mimpid.foreach(_ := io.mimpid.get)
    for br <- bridges do
      br.io.clock := io.clock.clock
      br.io.clkAlwaysOn.foreach(_ := aonClock)
      br.io.reset := processorReset
    val l3HomeNodes = if parameter.l3CacheBytes > 0 then
      Seq.tabulate(parameter.axiMemPorts) { p =>
        given sourcecode.Name.Machine = sourcecode.Name.Machine(if p == 0 then "hn_0" else s"hn_$p")
        val hn = DitDahA1HomeNode.instantiate(parameter)
        hn.io.clock := io.clock.clock
        hn.io.reset := processorReset
        hn.io.hnId := p.U(2)
        hn
      }
    else Seq.empty
    if parameter.l3CacheBytes > 0 then
      if parameter.enableCoherentDmaPort then
        given ClockScope = ClockScope.posedge(io.clock.clock)
        given ResetScope = ResetScope.syncActiveHigh(processorReset)
        val lp = parameter.coherentLinkParameter
        val dmaBridge = DitDahA1DmaCoherenceBridge.instantiate(parameter)
        dmaBridge.io.clock := io.clock.clock
        dmaBridge.io.reset := processorReset
        dmaBridge.io.dmaAxi :<>= io.dmaAxi.get
        val clLink = cluster.io.link.get
        val dma = dmaBridge.io.link
        val rn = l3HomeNodes.head.io.rn
        val cReq = clLink.req
        val dReq = dma.req
        val rLock = RegInit(false.B)
        val rLockDma = RegInit(false.B)
        val rRr = RegInit(false.B)
        val rSelDma = rLock.?(rLockDma, (cReq.valid & dReq.valid).?(rRr, dReq.valid))
        val rAny = rLock.?(rLockDma.?(dReq.valid, cReq.valid), cReq.valid | dReq.valid)
        rn.req.valid := rAny
        rn.req.bits :<= cReq.bits
        when(rSelDma) { rn.req.bits :<= dReq.bits }
        cReq.ready := rAny & !rSelDma & rn.req.ready
        dReq.ready := rAny & rSelDma & rn.req.ready
        when(rAny) {
          when(rn.req.ready) { rLock := false.B; rRr := !rSelDma }
            .otherwise { rLock := true.B; rLockDma := rSelDma }
        }
        val cDat = clLink.datOut
        val dDat = dma.datOut
        val dLock = RegInit(false.B)
        val dLockDma = RegInit(false.B)
        val dRr = RegInit(false.B)
        val dSelDma = dLock.?(dLockDma, (cDat.valid & dDat.valid).?(dRr, dDat.valid))
        val dAny = dLock.?(dLockDma.?(dDat.valid, cDat.valid), cDat.valid | dDat.valid)
        rn.datOut.valid := dAny
        rn.datOut.bits :<= cDat.bits
        when(dSelDma) { rn.datOut.bits :<= dDat.bits }
        cDat.ready := dAny & !dSelDma & rn.datOut.ready
        dDat.ready := dAny & dSelDma & rn.datOut.ready
        when(dAny) {
          when(rn.datOut.ready) {
            when(rn.datOut.bits.last) { dLock := false.B; dRr := !dSelDma }
              .otherwise { dLock := true.B; dLockDma := dSelDma }
          }.otherwise {
            dLock := true.B
            dLockDma := dSelDma
          }
        }
        clLink.snp :<>= rn.snp
        rn.rspOut :<>= clLink.rspOut
        dma.snp.valid := false.B
        dma.snp.bits.opcode := 0.U(3); dma.snp.bits.addr := 0.U(64)
        dma.snp.bits.txnId := 0.U(lp.txnIdBits); dma.snp.bits.srcId := 0.U(lp.nodeIdBits)
        dma.snp.bits.dstId := 0.U(lp.nodeIdBits); dma.snp.bits.fwdId := 0.U(lp.nodeIdBits)
        dma.snp.bits.retToSrc := false.B; dma.snp.bits.invalidate := false.B
        dma.rspOut.ready := true.B
        val datToDma = rn.datIn.bits.dstId.asBits.bit(3)
        clLink.datIn.valid := rn.datIn.valid & !datToDma
        clLink.datIn.bits :<= rn.datIn.bits
        dma.datIn.valid := rn.datIn.valid & datToDma
        dma.datIn.bits :<= rn.datIn.bits
        rn.datIn.ready := datToDma.?(dma.datIn.ready, clLink.datIn.ready)
        val rspToDma = rn.rspIn.bits.dstId.asBits.bit(3)
        clLink.rspIn.valid := rn.rspIn.valid & !rspToDma
        clLink.rspIn.bits :<= rn.rspIn.bits
        dma.rspIn.valid := rn.rspIn.valid & rspToDma
        dma.rspIn.bits :<= rn.rspIn.bits
        rn.rspIn.ready := rspToDma.?(dma.rspIn.ready, clLink.rspIn.ready)
        bridges(0).io.link :<>= l3HomeNodes.head.io.mem
      else
        for p <- 0 until parameter.axiMemPorts do
          if parameter.axiMemPorts == 1 then l3HomeNodes(0).io.rn :<>= cluster.io.link.get
          else l3HomeNodes(p).io.rn :<>= cluster.io.memLinks.get(p)
          bridges(p).io.link :<>= l3HomeNodes(p).io.mem
    else if parameter.enableCoherentDmaPort then
      val dmaBridge = DitDahA1DmaCoherenceBridge.instantiate(parameter)
      val dmaCoord = DitDahA1SingleClusterDmaCoord.instantiate(parameter)
      dmaBridge.io.clock := io.clock.clock
      dmaBridge.io.reset := processorReset
      dmaBridge.io.dmaAxi :<>= io.dmaAxi.get
      dmaCoord.io.clock := io.clock.clock
      dmaCoord.io.reset := processorReset
      dmaCoord.io.dmaLink :<>= dmaBridge.io.link
      for p <- 0 until parameter.axiMemPorts do
        if parameter.axiMemPorts == 1 then
          dmaCoord.io.clusterLinks(0) :<>= cluster.io.link.get
        else
          dmaCoord.io.clusterLinks(p) :<>= cluster.io.memLinks.get(p)
        bridges(p).io.link :<>= dmaCoord.io.memLinks(p)
    else
      for p <- 0 until parameter.axiMemPorts do
        if parameter.axiMemPorts == 1 then bridges(0).io.link :<>= cluster.io.link.get
        else bridges(p).io.link :<>= cluster.io.memLinks.get(p)
    if parameter.axiMemPorts == 1 then io.axi.get :<>= bridge.io.axi
    else
      for p <- 0 until parameter.axiMemPorts do io.axiMem.get(p) :<>= bridges(p).io.axi
    io.mmioAxi.foreach(_ :<>= bridge.io.mmioAxi.get)
    bridge.io.timeTick.foreach(_ := io.timeTick.get.tick)
    cluster.io.timeTick.foreach(_ := bridge.io.timeTickOut.getOrElse(io.timeTick.get.tick))
    cluster.io.timeSync.foreach(_ :<= bridge.io.timeSync.get)
    cluster.io.timeValue.foreach(_ := io.timeValue.get.value)
    if parameter.enableInterrupts then
      for h <- 0 until parameter.hartCount do
        cluster.io.interrupts.get(h).external := io.meip.get.lines.asBits.bit(h)
        if parameter.localInterruptBase.nonEmpty then
          cluster.io.interrupts.get(h).software := bridge.io.localInterrupts.get(h).software
          cluster.io.interrupts.get(h).timer := bridge.io.localInterrupts.get(h).timer
        else
          cluster.io.interrupts.get(h).software := io.msip.get.lines.asBits.bit(h)
          cluster.io.interrupts.get(h).timer := io.mtip.get.lines.asBits.bit(h)
    cluster.io.supervisorExternal.foreach { se =>
      for h <- 0 until parameter.hartCount do
        se(h) := io.seip.get.lines.asBits.bit(h)
    }
    cluster.io.setSupervisorSoftware.foreach(_ :<= bridge.io.setSupervisorSoftware.get)
    cluster.io.resetVector.foreach(_ :<= io.resetVector.get)
    cluster.io.hartReset.foreach(_ :<= io.hartReset.get)
    val clusterLocalWake: Referable[Bool] = bridge.io.localInterrupts.map { li =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => li(h).software | li(h).timer).reduce(_ | _)
    }.getOrElse(false.B) | bridge.io.setSupervisorSoftware.map { ss =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => ss(h)).reduce(_ | _)
    }.getOrElse(false.B)
    val l3Idle: Referable[Bool] = if l3HomeNodes.isEmpty then true.B
      else l3HomeNodes.map[Referable[Bool]](_.io.activeMshrs === 0.U(3)).reduce(_ & _)
    val clusterFabricIdle = cluster.io.fabricIdle.getOrElse(cluster.io.activeMshrs === 0.U(5)) & l3Idle
    val l2FlushReqWire = Option.when(parameter.enablePowerControl)(Wire(Bool()))
    l2FlushReqWire.foreach(w => cluster.io.l2FlushReq.get := w)
    val (_, reriUeRnmi) = connectRasAndPower(
      parameter, io, processorReset, cluster.io.status.sleep, clusterFabricIdle,
      jtagHaltWake | clusterLocalWake | cluster.io.sstcWake.getOrElse(false.B),
      l2FlushReqOut = l2FlushReqWire,
      internalL2FlushDone = cluster.io.l2FlushDone
    )
    if parameter.enableSmrnmi then
      for h <- 0 until parameter.hartCount do
        cluster.io.rnmi.get(h) :<= io.rnmi.get(h)
        if h == 0 then
          reriUeRnmi.foreach { ue =>
            cluster.io.rnmi.get(0).pending := io.rnmi.get(0).pending | ue
            cluster.io.rnmi.get(0).cause := io.rnmi.get(0).pending.?(io.rnmi.get(0).cause, 1.U(63))
          }
    io.criticalErr.foreach(_ := cluster.io.criticalErr.get | reriUeRnmi.getOrElse(false.B))
    io.hartSleep.foreach(_ :<= cluster.io.hartSleep.get)
    io.hwTrace.foreach(_ :<>= cluster.io.hwTrace.get)
    io.status :<= cluster.io.status

  private def connectVectorRows(
    parameter: DitDahA1Parameter,
    scalar: Ref[MemoryPort],
    cache: Ref[MemoryPort],
    vector: Ref[VectorWideMemPort],
    bus: Ref[VectorWideMemPort],
    row: Ref[VectorCacheRow]
  )(using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context,
    org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext, ClockScope,
    ResetScope): Unit =
    // Reserve the scalar response channel only after older requests drain.
    // The wide bit denotes a lookup only. Misses cannot escape as scalar
    // stores. An authorized read may refill and retry the lookup once.
    val idle = 0.U(3)
    val lookup = 1.U(3)
    val refill = 2.U(3)
    val filling = 3.U(3)
    val retry = 4.U(3)
    val send = 5.U(3)
    val waitBus = 6.U(3)
    val held = 7.U(3)
    val phase = RegInit(0.U(3))
    val saved = Reg(new VectorWideMemRequest(parameter))
    val heldData = Reg(UInt(128))
    val first = phase === idle
    val incoming = vector.request
    val active = first.?(incoming.bits, saved)
    val port = cache.request
    val out = vector.response
    val cancel = vector.cancel.get
    val useRow = first & incoming.valid & !scalar.request.valid &
      row.ready & !cancel
    val pending = (phase === retry) | (phase === refill)
    val issue = useRow | (pending & row.ready & !cancel)
    // The refill may return its critical word before the final beat.
    // Retain ownership until the cache is idle again, even on a flush.
    row.cancel := cancel & ((phase === filling) | (phase === retry) |
      (phase === lookup))
    bus.cancel.get := false.B
    row.busy := !first
    val readLine = phase === refill
    port.valid := (first & scalar.request.valid) | issue
    port.bits :<= scalar.request.bits
    scalar.request.ready := first & port.ready
    scalar.response.valid := first & cache.response.valid
    scalar.response.bits :<= cache.response.bits
    cache.response.ready := !first | scalar.response.ready
    incoming.ready := first & !scalar.request.valid & row.ready &
      port.ready & !cancel
    row.upper := active.data.asBits.bits(127, 64).asUInt
    row.mask := active.mask
    when(issue) {
      val req = port.bits
      req.wide.get := !readLine
      req.address := active.address
      req.data := active.data.asBits.bits(63, 0).asUInt
      req.mask := active.mask.asBits.bits(7, 0).asUInt
      req.size := readLine.?(3.U(3), 4.U(3))
      req.refillSize := readLine.?(6.U(3), 0.U(3))
      req.tag := active.tag
      req.privileged := active.privileged
      req.pbmt.foreach(_ := active.pbmt.get)
      req.debug.foreach(_ := active.debug.get)
      req.write := active.write & !readLine
      req.fetch := false.B
      req.atomic := false.B
      req.scEligible := false.B
      req.atomicOperation := 0.U(5)
      req.cacheOperation := 0.U(2)
    }
    // Keep sequential, full-row reads from displacing resident lines.
    // The page offset is only a prediction. Every row still checks tags.
    val seen = RegInit(false.B)
    val nextRow = (saved.address.asBits.bits(11, 4).asUInt + 1.U(8))
      .asBits.bits(7, 0)
    val sequential = !seen | (!saved.write &
      (nextRow === incoming.bits.address.asBits.bits(11, 4)))
    val partial = incoming.bits.mask =/= 65535.U(16)
    // Keep the history across redirects. It grants no access or ownership.
    when(issue & port.ready) {
      phase := readLine.?(filling, lookup)
      when(first) {
        saved :<= incoming.bits
        saved.lineAllowed.get := incoming.bits.lineAllowed.get &
          (partial | !sequential)
        seen := true.B
      }
    }
    val result = (phase === lookup) & cache.response.valid
    val hit = result & row.hit
    val discard = (result & cancel) | (pending & row.ready & cancel)
    val miss = result & !row.hit & !cancel
    val allocate = miss & saved.lineAllowed.get & row.canRefill
    val forward = (phase === send) | (miss & !allocate)
    bus.request.valid := forward
    bus.request.bits :<= saved
    bus.response.ready := (phase === waitBus) & out.ready
    when(miss) { phase := allocate.?(refill, send) }
    when(forward & bus.request.ready) { phase := waitBus }
    when((phase === filling) & cache.response.valid) {
      saved.lineAllowed.get := false.B
      phase := (cache.response.bits.fault & !cancel).?(send, retry)
    }
    out.valid := hit | discard | (phase === held) |
      ((phase === waitBus) & bus.response.valid)
    out.bits.data := (phase === waitBus).?(bus.response.bits.data,
      hit.?(row.data, heldData))
    out.bits.tag := saved.tag
    out.bits.fault := (phase === waitBus) & bus.response.bits.fault
    when((hit | discard) & !out.ready) {
      heldData := row.data
      phase := held
    }
    when(out.valid & out.ready) { phase := idle }

  private def architectureLegacy(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val aonClock = io.clkAlwaysOn.getOrElse(io.clock.clock)
    val testModeOpt = io.dft.map(_.testMode)
    val testModeBool = testModeOpt.getOrElse(false.B)
    val cores = Seq.tabulate(parameter.hartCount) { hart =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"core_$hart")
      DitDahA1Core.instantiate(parameter)
    }
    val fabric = DitDahA1MemoryFabric.instantiate(parameter)
    val hartsResetVec = Option.when(parameter.enableJtag)(Wire(Vec(parameter.hartCount, Bool())))
    val writes = Option.when(parameter.enableA)(Seq.fill(1 + (if parameter.dCacheWriteback then parameter.hartCount else 0))(
      Wire(new MemoryWriteEvent(parameter))))
    val (processorReset, jtagHaltWake): (Ref[Reset], Referable[Bool]) = if !parameter.enableJtag then
      io.hartHalted.foreach(hh => for h <- 0 until parameter.hartCount do hh(h) := false.B)
      (io.reset.reset, false.B)
    else
      val dtm = DitDahA1JtagDtm.instantiate(parameter)
      val bridge = DitDahA1DmiBridge.instantiate(parameter)
      val dm = DitDahA1DebugModule.instantiate(parameter)
      val pins = io.jtag.get
      dtm.io.tck := pins.tck
      dtm.io.reset := io.reset.reset
      dtm.io.trstN := pins.trstN
      dtm.io.tms := pins.tms
      dtm.io.tdi := pins.tdi
      dtm.io.testMode.foreach(_ := io.dft.get.testMode)
      dtm.io.scanClock.foreach(_ := aonClock)
      dtm.io.jtagIdcode.foreach(_ := io.jtagIdcode.get)
      pins.tdo := dtm.io.tdo
      pins.tdoEnable := dtm.io.tdoEnable
      bridge.io.clock := aonClock
      bridge.io.tck := pins.tck
      bridge.io.reset := io.reset.reset
      bridge.io.testMode.foreach(_ := io.dft.get.testMode)
      bridge.io.upstream :<>= dtm.io.dmi
      dm.io.clock := aonClock
      dm.io.reset := DebugReset.release(aonClock, io.reset.reset, testModeOpt)
      dm.io.extResetHaltReq.foreach(_ := io.resethaltreq.get)
      dm.io.dmi :<>= bridge.io.downstream
      dm.io.memory :<>= fabric.io.debugMemory.get
      dm.io.memoryHart := fabric.io.debugHart.get
      dm.io.sba.foreach(io.sbaAxi.get :<>= _)
      val requestedReset = Wire(new DebugReset.Signal)
      val rawSysReq = (io.systemReset.get.req | dm.io.ndmreset) & !testModeBool
      requestedReset.value := (io.reset.reset.asBool | rawSysReq).asReset
      val reset = DebugReset.release(aonClock, requestedReset.value, testModeOpt)
      dm.io.hartsReset := reset.asBool
      dm.io.hartsResetVec :<= hartsResetVec.get
      io.systemResetActive.get.active := reset.asBool
      for (core, hart) <- cores.zipWithIndex do
        core.io.debug.get.haltReq := dm.io.harts(hart).haltReq
        core.io.debug.get.resetHaltCause.foreach(_ := dm.io.harts(hart).resetHaltCause.get)
        core.io.debug.get.entryPc := dm.io.harts(hart).entryPc
        core.io.debug.get.exceptionPc := dm.io.harts(hart).exceptionPc
        dm.io.harts(hart).mode := core.io.debug.get.mode
        dm.io.harts(hart).haltedByReq := core.io.debug.get.haltedByReq
        io.hartHalted.foreach(_(hart) := core.io.debug.get.mode)
      val haltWake = (0 until parameter.hartCount).map[Referable[Bool]](h => dm.io.harts(h).haltReq).reduce(_ | _) |
        dm.io.debugWake.getOrElse(false.B) | bridge.io.wake.getOrElse(false.B)
      (reset, haltWake)
    val allSleep = cores.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)
    val legacySstcWake: Referable[Bool] =
      if parameter.enableSstc && parameter.enablePowerControl then
        cores.map[Referable[Bool]](_.io.sstcWake.get).reduce(_ | _)
      else false.B
    val legacyFabricIdle = Wire(Bool())
    val legacyLocalWake: Referable[Bool] = fabric.io.localInterrupts.map { li =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => li(h).software | li(h).timer).reduce(_ | _)
    }.getOrElse(false.B) | fabric.io.setSupervisorSoftware.map { ss =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => ss(h)).reduce(_ | _)
    }.getOrElse(false.B)
    val l2FlushReqWire = Option.when(parameter.enablePowerControl && parameter.l2CacheBytes != 0)(Wire(Bool()))
    val l2FlushDoneWire = Option.when(parameter.enablePowerControl && parameter.l2CacheBytes != 0)(Wire(Bool()))
    val (_, reriUeRnmi) = connectRasAndPower(
      parameter, io, processorReset, allSleep, legacyFabricIdle,
      jtagHaltWake | legacyLocalWake | legacySstcWake,
      l2FlushReqOut = l2FlushReqWire,
      internalL2FlushDone = l2FlushDoneWire
    )
    io.criticalErr.foreach { ce =>
      ce := cores.map[Referable[Bool]](_.io.criticalErr.get).reduce(_ | _) | reriUeRnmi.getOrElse(false.B)
    }
    val legacyCacheIdles = scala.collection.mutable.ArrayBuffer[Referable[Bool]]()
    val sharedTime = fabric.io.timeSync.map { sync =>
      given ClockScope = ClockScope.posedge(aonClock)
      given ResetScope = ResetScope.syncActiveHigh(processorReset)
      val localTime = RegInit(0.U(64))
      val tick = fabric.io.timeTickOut.getOrElse(io.timeTick.get.tick)
      val baseTime = sync.writeValid.?(sync.writeData, localTime)
      when(sync.writeValid | tick) {
        localTime := (baseTime + tick.?(1.U(64), 0.U(64))).asBits.bits(63, 0).asUInt
      }
      localTime
    }
    for (core, hart) <- cores.zipWithIndex do
      val fence = Option.when(parameter.enablePerHartReset) {
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"reset_fence_$hart")
        val f = DitDahA1HartResetFence.instantiate(parameter)
        f.io.clock := io.clock.clock
        f.io.reset := processorReset
        f.io.hartResetReq := io.hartReset.get(hart)
        f
      }
      core.io.clock := io.clock.clock
      val coreReset = processorReset.asBool | fence.map(_.io.coreResetOut).getOrElse(false.B)
      hartsResetVec.foreach(_(hart) := coreReset)
      if parameter.enablePerHartReset then
        val hartRst = Wire(new DebugReset.Signal)
        hartRst.value := coreReset.asReset
        core.io.reset := hartRst.value
      else core.io.reset := processorReset
      if parameter.enableBootStraps then
        val sumHart = (io.hartIdBase.get + hart.U(10)).asBits.bits(9, 0)
        core.io.hartId := (io.clusterId.get.asBits ## sumHart).asUInt
      else
        core.io.hartId := hart.U(4)
      core.io.rnmiVector.foreach(_ := io.rnmiVector.get)
      core.io.mimpid.foreach(_ := io.mimpid.get)
      if parameter.enableSmrnmi then
        core.io.rnmi.get :<= io.rnmi.get(hart)
        if hart == 0 then
          reriUeRnmi.foreach { ue =>
            core.io.rnmi.get.pending := io.rnmi.get(0).pending | ue
            core.io.rnmi.get.cause := io.rnmi.get(0).pending.?(io.rnmi.get(0).cause, 1.U(63))
          }
      core.io.timeValue.foreach(_ := sharedTime.getOrElse(io.timeValue.get.value))
      if parameter.enableInterrupts then
        core.io.interrupts.get.external := io.meip.get.lines.asBits.bit(hart)
        if parameter.localInterruptBase.nonEmpty then
          core.io.interrupts.get.software := fabric.io.localInterrupts.get(hart).software
          core.io.interrupts.get.timer := fabric.io.localInterrupts.get(hart).timer
        else
          core.io.interrupts.get.software := io.msip.get.lines.asBits.bit(hart)
          core.io.interrupts.get.timer := io.mtip.get.lines.asBits.bit(hart)
      core.io.supervisorExternal.foreach(_ := io.seip.get.lines.asBits.bit(hart))
      core.io.setSupervisorSoftware.foreach(_ := fabric.io.setSupervisorSoftware.get(hart))
      core.io.resetVector.foreach(_ := io.resetVector.get(hart))
      io.hwTrace.foreach(_(hart) :<>= core.io.hwTrace.get)
      io.hartSleep.foreach(_(hart) := core.io.status.sleep)
      fence match
        case Some(f) =>
          f.io.upInst :<>= core.io.instruction
          fabric.io.instruction(hart) :<>= f.io.downInst
          f.io.upWide.foreach(_ :<>= core.io.wideMem.get)
          fabric.io.wideMem.foreach(_(hart) :<>= f.io.downWide.get)
        case None =>
          if !parameter.vectorCacheRows then
            fabric.io.wideMem.foreach(_(hart) :<>= core.io.wideMem.get)
          fabric.io.instruction(hart) :<>= core.io.instruction
      core.io.fetchLine.foreach(_ := fabric.io.fetchLine.get)
      if parameter.dCacheBytes == 0 then
        fence match
          case Some(f) =>
            f.io.upData :<>= core.io.data
            fabric.io.data(hart) :<>= f.io.downData
          case None =>
            fabric.io.data(hart) :<>= core.io.data
        core.io.snoopAlert.foreach { s => s.valid := false.B; s.lineAddr := 0.U(58) }
        core.io.viptMiss.foreach(_ := false.B)
      else
        val cache =
          given sourcecode.Name.Machine = sourcecode.Name.Machine(s"data_cache_$hart")
          DitDahA1DataCache.instantiate(parameter)
        cache.io.clock := io.clock.clock
        cache.io.reset := processorReset
        fence match
          case Some(f) =>
            f.io.upData :<>= core.io.data
            cache.io.upstream :<>= f.io.downData
            cache.io.earlyLoad.foreach { ce =>
              val ue = core.io.earlyLoad.get
              ce.reqValid := !f.io.coreResetOut & ue.reqValid
              ce.reqAddr := ue.reqAddr
              ue.reqReady := !f.io.coreResetOut & ce.reqReady
              ue.respValid := !f.io.coreResetOut & ce.respValid
              ue.respWordValid := ce.respWordValid
              ue.respTag := ce.respTag
              ue.respData := ce.respData
            }
            cache.io.viptHint.foreach { vh =>
              val uh = core.io.viptHint.get
              vh.valid := !f.io.coreResetOut & uh.valid
              vh.word := uh.word
            }
          case None =>
            if parameter.vectorCacheRows then
              given ClockScope = ClockScope.posedge(io.clock.clock)
              given ResetScope = ResetScope.syncActiveHigh(processorReset)
              connectVectorRows(parameter, core.io.data, cache.io.upstream,
                core.io.wideMem.get, fabric.io.wideMem.get(hart),
                cache.io.row.get)
            else cache.io.upstream :<>= core.io.data
            cache.io.earlyLoad.foreach(_ :<>= core.io.earlyLoad.get)
            cache.io.viptHint.foreach(_ :<= core.io.viptHint.get)
        cache.io.idle.foreach(legacyCacheIdles += _)
        core.io.dCacheMiss.foreach(_ := cache.io.miss.get)
        core.io.snoopAlert.foreach(_ :<= cache.io.snoopAlert.get)
        core.io.viptMiss.foreach(_ := cache.io.viptMiss.get)
        fabric.io.data(hart) :<>= cache.io.downstream
        fabric.io.wb.foreach(_(hart) :<>= cache.io.wb.get)
        if parameter.dCacheWriteback && parameter.hartCount > 1 then
          given ClockScope = ClockScope.posedge(io.clock.clock)
          given ResetScope = ResetScope.syncActiveHigh(processorReset)
          cache.io.probe.request :<>= fabric.io.probe.get(hart).request
          val probeRespValid = RegInit(false.B)
          val probeRespBits = Reg(new CacheProbeResponse(parameter.probeDataBits))
          val probeRespFire = probeRespValid & fabric.io.probe.get(hart).response.ready
          fabric.io.probe.get(hart).response.valid := probeRespValid
          fabric.io.probe.get(hart).response.bits :<= probeRespBits
          cache.io.probe.response.ready := probeRespFire
          when(probeRespFire) { probeRespValid := false.B }
            .otherwise {
              when(!probeRespValid & cache.io.probe.response.valid) {
                probeRespValid := true.B
                probeRespBits :<= cache.io.probe.response.bits
              }
            }
        else cache.io.probe :<>= fabric.io.probe.get(hart)
        cache.io.writeEvent.foreach(event => writes.get(hart + 1) :<= event)
    fabric.io.clock := io.clock.clock
    fabric.io.clkAlwaysOn.foreach(_ := aonClock)
    fabric.io.reset := processorReset
    if parameter.localInterruptBase.nonEmpty then fabric.io.timeTick.get := io.timeTick.get.tick
    io.mmioAxi.foreach(_ :<>= fabric.io.mmioAxi.get)
    val (mainAxi, maintPort, combinerIdle) = if !parameter.enableAxiWriteCombine then
      (fabric.io.axi, fabric.io.maintenance, true.B)
    else
      val wc = DitDahA1WriteCombiner.instantiate(parameter)
      wc.io.clock := io.clock.clock
      wc.io.reset := processorReset
      wc.io.upstream :<>= fabric.io.axi
      if parameter.enableZicbom then
        wc.io.maintenance.get :<>= fabric.io.maintenance.get
      (wc.io.downstream, wc.io.maintenanceOut, wc.io.idle.getOrElse(true.B))
    val sharedCacheIdle: Referable[Bool] = if parameter.l2CacheBytes == 0 then
      io.axi.get :<>= mainAxi
      true.B
    else
      val sharedCache = DitDahA1SharedCache.instantiate(parameter)
      sharedCache.io.clock := io.clock.clock
      sharedCache.io.reset := processorReset
      sharedCache.io.upstream :<>= mainAxi
      sharedCache.io.maintenance.foreach(_ :<>= maintPort.get)
      l2FlushReqWire.foreach(w => sharedCache.io.flushReq.get := w)
      l2FlushDoneWire.foreach(w => w := sharedCache.io.flushDone.get)
      io.axi.get :<>= sharedCache.io.downstream
      sharedCache.io.idle.getOrElse(true.B)
    val allCachesIdle = if legacyCacheIdles.isEmpty then true.B else legacyCacheIdles.reduce(_ & _)
    legacyFabricIdle := fabric.io.idle.getOrElse(true.B) & allCachesIdle & sharedCacheIdle & combinerIdle
    writes.foreach { events =>
      events.head :<= fabric.io.writeEvent.get
      // Reduce multi-hart write events to one comparator per core; conservatively invalidate if >=2 fire simultaneously.
      val (activeEvents, multiValid): (Seq[Referable[MemoryWriteEvent]], Referable[Bool]) =
        if parameter.hartCount > 1 && events.size > 1 then
          val merged = Wire(new MemoryWriteEvent(parameter))
          var anyPrev: Referable[Bool] = false.B
          var multi: Referable[Bool] = false.B
          for e <- events do
            multi = multi | (anyPrev & e.valid)
            anyPrev = anyPrev | e.valid
          merged.valid := anyPrev
          merged.address := events.map[Referable[Bits]](e => e.valid.?(e.address.asBits, 0.B(64))).reduce(_ | _).asUInt
          merged.mask := events.map[Referable[Bits]](e => e.valid.?(e.mask.asBits, 0.B(parameter.memoryPortBits / 8))).reduce(_ | _).asUInt
          (Seq(merged), multi)
        else (events, false.B)
      for (core, hart) <- cores.zipWithIndex do
        val reservation = core.io.reservation.get
        reservation.begin := io.axi.get.ar.valid & io.axi.get.ar.ready & io.axi.get.ar.bits.lock & (io.axi.get.ar.bits.id === hart.U(parameter.axiIdBits))
        val rawInvalidate = multiValid | activeEvents.map { event =>
          val overlap = (0 until parameter.memoryPortBits / 64).map { word =>
            val address = if word == 0 then event.address else (event.address + (word * 8).U(64)).asBits.bits(63, 0).asUInt
            (address === reservation.address) &
              ((event.mask.asBits.bits(word * 8 + 7, word * 8) & reservation.mask.asBits) =/= 0.B(8))
          }.reduce(_ | _)
          event.valid & overlap
        }.reduce(_ | _)
        if parameter.hartCount > 1 then
          given ClockScope = ClockScope.posedge(io.clock.clock)
          given ResetScope = ResetScope.syncActiveHigh(processorReset)
          val invReg = RegInit(false.B)
          invReg := rawInvalidate
          reservation.invalidate := invReg
        else reservation.invalidate := rawInvalidate
    }
    io.status.trap := cores.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
    io.status.busy := cores.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
    io.status.sleep := allSleep

