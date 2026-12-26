// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

@generator
object DitDahA1Core extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1CoreIO, DitDahA1Probe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Core"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateCore()
    val io = summon[Interface[DitDahA1CoreIO]]
    val probe = summon[ProbeInterface[DitDahA1Probe]]
    val frontend = DitDahA1Frontend.instantiate(parameter)
    val backend = DitDahA1Backend.instantiate(parameter)
    frontend.io.clock := io.clock
    frontend.io.reset := io.reset
    backend.io.clock := io.clock
    backend.io.reset := io.reset
    backend.io.hartId := io.hartId
    io.earlyLoad.foreach(_ :<>= backend.io.earlyLoad.get)
    io.viptHint.foreach(_ :<= backend.io.viptHint.get)
    io.viptMiss.foreach(m => backend.io.viptMiss.get := m)
    io.snoopAlert.foreach(s => backend.io.snoopAlert.get :<= s)
    io.reservation.foreach(_ :<>= backend.io.reservation.get)
    backend.io.timeValue.foreach(_ := io.timeValue.get)
    backend.io.debug.foreach { debug =>
      debug.haltReq := io.debug.get.haltReq
      debug.resetHaltCause.foreach(_ := io.debug.get.resetHaltCause.get)
      debug.entryPc := io.debug.get.entryPc
      debug.exceptionPc := io.debug.get.exceptionPc
      io.debug.get.mode := debug.mode
      io.debug.get.haltedByReq := debug.haltedByReq
    }
    io.hwTrace.foreach(_ :<>= backend.io.hwTrace.get)
    if parameter.enableInterrupts then backend.io.interrupts.get :<= io.interrupts.get
    if parameter.enableSmrnmi then backend.io.rnmi.get :<= io.rnmi.get
    backend.io.rnmiVector.foreach(_ := io.rnmiVector.get)
    backend.io.mimpid.foreach(_ := io.mimpid.get)
    io.sstcWake.foreach(_ := backend.io.sstcWake.get)
    io.criticalErr.foreach(_ := backend.io.criticalErr.get)
    backend.io.supervisorExternal.foreach(_ := io.supervisorExternal.get)
    backend.io.setSupervisorSoftware.foreach(_ := io.setSupervisorSoftware.get)
    frontend.io.resetVector.foreach(_ := io.resetVector.get)
    backend.io.resetVector.foreach(_ := io.resetVector.get)
    if parameter.pmpEntries != 0 then frontend.io.pmp.get :<= backend.io.pmp.get
    backend.io.instruction :<>= frontend.io.output
    frontend.io.backendIdle.foreach(_ := backend.io.idle.get)
    val rawHalt = if parameter.enableJtag then backend.io.status.sleep | (io.debug.get.haltReq & !backend.io.debug.get.mode)
      else backend.io.status.sleep
    if parameter.iCacheBytes != 0 && parameter.enableC then
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val haltReg = RegInit(false.B)
      haltReg := rawHalt
      frontend.io.halt := haltReg
    else
      frontend.io.halt := rawHalt
    if parameter.iCacheBytes != 0 || parameter.wideUncachedFetch then frontend.io.invalidate.get := backend.io.invalidate.get
    frontend.io.redirect := backend.io.redirect
    frontend.io.redirectPc := backend.io.redirectPc
    frontend.io.prediction.foreach(_ :<= backend.io.prediction.get)
    frontend.io.privilege := backend.io.privilege
    frontend.io.virtualMode.foreach(_ := backend.io.virtualMode.get)
    frontend.io.debugMode.foreach(_ := backend.io.debug.get.mode)
    io.wideMem.foreach(_ :<>= backend.io.wideMem.get)
    io.instruction :<>= frontend.io.memory
    frontend.io.fetchLine.foreach(_ := io.fetchLine.get)
    val iTlbMissWire = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Wire(Bool()))
    val dTlbMissWire = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Wire(Bool()))
    val sTlbMissWire = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Wire(Bool()))
    iTlbMissWire.foreach(_ := false.B)
    dTlbMissWire.foreach(_ := false.B)
    sTlbMissWire.foreach(_ := false.B)
    if !parameter.enableTranslation then io.data :<>= backend.io.data
    else
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val translation = DitDahA1Translation.instantiate(parameter)
      translation.io.clock := io.clock
      translation.io.reset := io.reset
      translation.io.state :<= backend.io.translationState.get
      translation.io.cancelInstruction := backend.io.redirect
      // A masked-off PPN bit can hide a mode switch from the raw write-data check.
      val changedMode = if parameter.hasTranslationCache && parameter.asidBits != 0 &&
          parameter.virtualAddressBits == 48 && parameter.physicalAddressBits < 56 && !parameter.enableHypervisorMode then
        val previousSv48 = RegInit(false.B)
        val retained = RegInit(false.B)
        val sv48 = backend.io.translationState.get.satp.asBits.bit(60)
        val maintenance = backend.io.translationMaintenance.get
        previousSv48 := sv48
        retained := maintenance.valid & !maintenance.fence & !backend.io.invalidateTranslation.get
        retained & (previousSv48 ^ sv48)
      else false.B
      if parameter.hasTranslationCache then translation.io.invalidate.get := backend.io.invalidateTranslation.get | changedMode
      if parameter.preciseTranslationMaintenance then translation.io.maintenance.get :<= backend.io.translationMaintenance.get
      if parameter.pmpEntries != 0 then translation.io.pmp.get :<= backend.io.pmp.get
      translation.io.ports(0) :<>= frontend.io.translation.get
      frontend.io.translationLocalReady.foreach(_ := translation.io.instructionLocalReady.get & !changedMode)
      frontend.io.translationLocalResponseValid.foreach(_ := translation.io.instructionLocalResponseValid.get & !changedMode)
      val dataTranslation = backend.io.translation.get
      if parameter.enableViptFast then
        translation.io.ports(1) :<>= dataTranslation
      else
        translation.io.ports(1).request :<>= dataTranslation.request
        translation.io.ports(1).response.ready := dataTranslation.response.ready & translation.io.registeredDataValid
        dataTranslation.response.valid := translation.io.registeredDataValid
        dataTranslation.response.bits :<= translation.io.registeredDataResponse
      iTlbMissWire.foreach(_ := translation.io.iTlbMiss.get)
      dTlbMissWire.foreach(_ := translation.io.dTlbMiss.get)
      sTlbMissWire.foreach(_ := translation.io.sTlbMiss.get)
      if parameter.loadQueueEntries == 1 then
        DitDahA1MemoryArbiter.arbitrate(parameter, Seq(backend.io.data, translation.io.memory), io.data)
      else DitDahA1MemoryArbiter.dataTranslation(backend.io.data, translation.io.memory, io.data)
    backend.io.hpmExternal.foreach { hpmExt =>
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val icReg = RegInit(false.B); icReg := frontend.io.iCacheMiss.getOrElse(false.B)
      val dcReg = RegInit(false.B); dcReg := io.dCacheMiss.getOrElse(false.B)
      val itReg = RegInit(false.B); itReg := iTlbMissWire.get
      val dtReg = RegInit(false.B); dtReg := dTlbMissWire.get
      val stReg = RegInit(false.B); stReg := sTlbMissWire.get
      hpmExt.iCacheMiss := icReg
      hpmExt.dCacheMiss := dcReg
      hpmExt.iTlbMiss := itReg
      hpmExt.dTlbMiss := dtReg
      hpmExt.sTlbMiss := stReg
    }
    io.status :<= backend.io.status
    layer("DV"):
      probe.valid <== backend.probe.valid
      probe.count <== backend.probe.count
      probe.issueCount <== backend.probe.issueCount
      probe.order <== backend.probe.order
      probe.pc <== backend.probe.pc
      probe.instruction <== backend.probe.instruction
      probe.fetchTag <== backend.probe.fetchTag
      probe.nextPc <== backend.probe.nextPc
      probe.rd <== backend.probe.rd
      probe.rdWrite <== backend.probe.rdWrite
      probe.value <== backend.probe.value
      probe.trap <== backend.probe.trap
      probe.cause <== backend.probe.cause
      probe.tval <== backend.probe.tval
      probe.pipelineOccupancy <== backend.probe.pipelineOccupancy
      probe.pipelineStall <== backend.probe.pipelineStall
      if parameter.enableVector then
        probe.priv.get <== backend.probe.priv.get
        probe.fpWrite.get <== backend.probe.fpWrite.get
        probe.fpValue.get <== backend.probe.fpValue.get
        probe.fpFlags.get <== backend.probe.fpFlags.get
        probe.vecVs.get <== backend.probe.vecVs.get
        probe.vecFs.get <== backend.probe.vecFs.get
        probe.vecVl.get <== backend.probe.vecVl.get
        probe.vecVtype.get <== backend.probe.vecVtype.get
        probe.vecVstart.get <== backend.probe.vecVstart.get
        probe.vecVxrm.get <== backend.probe.vecVxrm.get
        probe.vecVxsat.get <== backend.probe.vecVxsat.get
        probe.vecFflags.get <== backend.probe.vecFflags.get
        probe.dataMemFire.get <== backend.probe.dataMemFire.get
        probe.dataMemWrite.get <== backend.probe.dataMemWrite.get
        probe.dataMemAddr.get <== backend.probe.dataMemAddr.get
        probe.dataMemMask.get <== backend.probe.dataMemMask.get
        probe.dataMemData.get <== backend.probe.dataMemData.get
        if parameter.enableTrace then
          probe.vecVrfWriteValid.get <== backend.probe.vecVrfWriteValid.get
          probe.vecVrfWriteAddr.get <== backend.probe.vecVrfWriteAddr.get
          probe.vecVrfWriteMask.get <== backend.probe.vecVrfWriteMask.get
          probe.vecVrfWriteData.get <== backend.probe.vecVrfWriteData.get
          probe.vecVrfAuxWriteValid.get <== backend.probe.vecVrfAuxWriteValid.get
          probe.vecVrfAuxWriteAddr.get <== backend.probe.vecVrfAuxWriteAddr.get
          probe.vecVrfAuxWriteMask.get <== backend.probe.vecVrfAuxWriteMask.get
          probe.vecVrfAuxWriteData.get <== backend.probe.vecVrfAuxWriteData.get

