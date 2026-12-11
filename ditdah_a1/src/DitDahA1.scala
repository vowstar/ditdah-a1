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
    if parameter.clusterInterconnect && parameter.clusterCount == 1 then
      architectureSingleCluster(parameter, io)
    else if parameter.clusterInterconnect && parameter.clusterCount >= 2 then
      architectureClusterRing(parameter, io)
    else
      architectureLegacy(parameter, io)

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

  private def architectureClusterRing(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val ring = DitDahA1ClusterRing.instantiate(parameter)
    val bridges = Seq.tabulate(parameter.axiMemPorts) { p =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(if p == 0 then "bridge" else s"bridge_$p")
      DitDahA1CoherentLinkAxiBridge.instantiate(parameter)
    }
    val bridge = bridges.head
    for br <- bridges.tail do tieOffAuxBridge(parameter, br.io)
    val processorReset = if !parameter.enableJtag then io.reset else
      val dtm = DitDahA1JtagDtm.instantiate(parameter)
      val dmiBridge = DitDahA1DmiBridge.instantiate(parameter)
      val dm = DitDahA1DebugModule.instantiate(parameter)
      val pins = io.jtag.get
      dtm.io.tck := pins.tck
      dtm.io.reset := io.reset
      dtm.io.trstN := pins.trstN
      dtm.io.tms := pins.tms
      dtm.io.tdi := pins.tdi
      pins.tdo := dtm.io.tdo
      pins.tdoEnable := dtm.io.tdoEnable
      dmiBridge.io.clock := io.clock
      dmiBridge.io.tck := pins.tck
      dmiBridge.io.reset := io.reset
      dmiBridge.io.upstream :<>= dtm.io.dmi
      dm.io.clock := io.clock
      dm.io.reset := DebugReset.release(io.clock, io.reset)
      dm.io.dmi :<>= dmiBridge.io.downstream
      dm.io.memory :<>= bridge.io.debugMemory.get
      dm.io.memoryHart := bridge.io.debugHart.get
      dm.io.sba.foreach(io.sbaAxi.get :<>= _)
      val requestedReset = Wire(new DebugReset.Signal)
      requestedReset.value := (io.reset.asBool | io.systemReset.get | dm.io.ndmreset).asReset
      val reset = DebugReset.release(io.clock, requestedReset.value)
      dm.io.hartsReset := reset.asBool
      io.systemResetActive.get := reset.asBool
      for h <- 0 until parameter.hartCount do
        ring.io.debug.get(h).haltReq := dm.io.harts(h).haltReq
        ring.io.debug.get(h).entryPc := dm.io.harts(h).entryPc
        ring.io.debug.get(h).exceptionPc := dm.io.harts(h).exceptionPc
        dm.io.harts(h).mode := ring.io.debug.get(h).mode
      reset
    ring.io.clock := io.clock
    ring.io.reset := processorReset
    for (br, p) <- bridges.zipWithIndex do
      br.io.clock := io.clock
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
      dmaBridge.io.clock := io.clock
      dmaBridge.io.reset := processorReset
      dmaBridge.io.dmaAxi :<>= dmaPort
      ring.io.dmaLink.get :<>= dmaBridge.io.link
    }
    bridge.io.timeTick.foreach(_ := io.timeTick.get)
    ring.io.timeTick.foreach(_ := bridge.io.timeTickOut.getOrElse(io.timeTick.get))
    ring.io.timeSync.foreach(_ :<= bridge.io.timeSync.get)
    ring.io.timeValue.foreach(_ := io.timeValue.get)
    if parameter.enableInterrupts then
      for h <- 0 until parameter.hartCount do
        ring.io.interrupts.get(h) :<= io.interrupts.get(h)
        if parameter.localInterruptBase.nonEmpty then
          ring.io.interrupts.get(h).software := io.interrupts.get(h).software | bridge.io.localInterrupts.get(h).software
          ring.io.interrupts.get(h).timer := io.interrupts.get(h).timer | bridge.io.localInterrupts.get(h).timer
    ring.io.supervisorExternal.foreach(_ :<= io.supervisorExternal.get)
    ring.io.setSupervisorSoftware.foreach(_ :<= bridge.io.setSupervisorSoftware.get)
    ring.io.resetVector.foreach(_ :<= io.resetVector.get)
    io.hartSleep.foreach(_ :<= ring.io.hartSleep.get)
    io.hwTrace.foreach(_ :<>= ring.io.hwTrace.get)
    io.status :<= ring.io.status

  private def architectureSingleCluster(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val cluster = DitDahA1Cluster.instantiate(parameter)
    val bridges = Seq.tabulate(parameter.axiMemPorts) { p =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(if p == 0 then "bridge" else s"bridge_$p")
      DitDahA1CoherentLinkAxiBridge.instantiate(parameter)
    }
    val bridge = bridges.head
    for br <- bridges.tail do tieOffAuxBridge(parameter, br.io)
    val processorReset = if !parameter.enableJtag then io.reset else
      val dtm = DitDahA1JtagDtm.instantiate(parameter)
      val dmiBridge = DitDahA1DmiBridge.instantiate(parameter)
      val dm = DitDahA1DebugModule.instantiate(parameter)
      val pins = io.jtag.get
      dtm.io.tck := pins.tck
      dtm.io.reset := io.reset
      dtm.io.trstN := pins.trstN
      dtm.io.tms := pins.tms
      dtm.io.tdi := pins.tdi
      pins.tdo := dtm.io.tdo
      pins.tdoEnable := dtm.io.tdoEnable
      dmiBridge.io.clock := io.clock
      dmiBridge.io.tck := pins.tck
      dmiBridge.io.reset := io.reset
      dmiBridge.io.upstream :<>= dtm.io.dmi
      dm.io.clock := io.clock
      dm.io.reset := DebugReset.release(io.clock, io.reset)
      dm.io.dmi :<>= dmiBridge.io.downstream
      dm.io.memory :<>= bridge.io.debugMemory.get
      dm.io.memoryHart := bridge.io.debugHart.get
      dm.io.sba.foreach(io.sbaAxi.get :<>= _)
      val requestedReset = Wire(new DebugReset.Signal)
      requestedReset.value := (io.reset.asBool | io.systemReset.get | dm.io.ndmreset).asReset
      val reset = DebugReset.release(io.clock, requestedReset.value)
      dm.io.hartsReset := reset.asBool
      io.systemResetActive.get := reset.asBool
      for h <- 0 until parameter.hartCount do
        cluster.io.debug.get(h).haltReq := dm.io.harts(h).haltReq
        cluster.io.debug.get(h).entryPc := dm.io.harts(h).entryPc
        cluster.io.debug.get(h).exceptionPc := dm.io.harts(h).exceptionPc
        dm.io.harts(h).mode := cluster.io.debug.get(h).mode
      reset
    cluster.io.clock := io.clock
    cluster.io.reset := processorReset
    cluster.io.clusterId := 0.U(2)
    for br <- bridges do
      br.io.clock := io.clock
      br.io.reset := processorReset
    if parameter.enableCoherentDmaPort then
      val dmaBridge = DitDahA1DmaCoherenceBridge.instantiate(parameter)
      val dmaCoord = DitDahA1SingleClusterDmaCoord.instantiate(parameter)
      dmaBridge.io.clock := io.clock
      dmaBridge.io.reset := processorReset
      dmaBridge.io.dmaAxi :<>= io.dmaAxi.get
      dmaCoord.io.clock := io.clock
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
    bridge.io.timeTick.foreach(_ := io.timeTick.get)
    cluster.io.timeTick.foreach(_ := bridge.io.timeTickOut.getOrElse(io.timeTick.get))
    cluster.io.timeSync.foreach(_ :<= bridge.io.timeSync.get)
    cluster.io.timeValue.foreach(_ := io.timeValue.get)
    if parameter.enableInterrupts then
      for h <- 0 until parameter.hartCount do
        cluster.io.interrupts.get(h) :<= io.interrupts.get(h)
        if parameter.localInterruptBase.nonEmpty then
          cluster.io.interrupts.get(h).software := io.interrupts.get(h).software | bridge.io.localInterrupts.get(h).software
          cluster.io.interrupts.get(h).timer := io.interrupts.get(h).timer | bridge.io.localInterrupts.get(h).timer
    cluster.io.supervisorExternal.foreach(_ :<= io.supervisorExternal.get)
    cluster.io.setSupervisorSoftware.foreach(_ :<= bridge.io.setSupervisorSoftware.get)
    cluster.io.resetVector.foreach(_ :<= io.resetVector.get)
    io.hartSleep.foreach(_ :<= cluster.io.hartSleep.get)
    io.hwTrace.foreach(_ :<>= cluster.io.hwTrace.get)
    io.status :<= cluster.io.status

  private def architectureLegacy(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val cores = Seq.tabulate(parameter.hartCount) { hart =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"core_$hart")
      DitDahA1Core.instantiate(parameter)
    }
    val fabric = DitDahA1MemoryFabric.instantiate(parameter)
    val writes = Option.when(parameter.enableA)(Seq.fill(1 + (if parameter.dCacheWriteback then parameter.hartCount else 0))(
      Wire(new MemoryWriteEvent(parameter))))
    val processorReset = if !parameter.enableJtag then io.reset else
      val dtm = DitDahA1JtagDtm.instantiate(parameter)
      val bridge = DitDahA1DmiBridge.instantiate(parameter)
      val dm = DitDahA1DebugModule.instantiate(parameter)
      val pins = io.jtag.get
      dtm.io.tck := pins.tck
      dtm.io.reset := io.reset
      dtm.io.trstN := pins.trstN
      dtm.io.tms := pins.tms
      dtm.io.tdi := pins.tdi
      pins.tdo := dtm.io.tdo
      pins.tdoEnable := dtm.io.tdoEnable
      bridge.io.clock := io.clock
      bridge.io.tck := pins.tck
      bridge.io.reset := io.reset
      bridge.io.upstream :<>= dtm.io.dmi
      dm.io.clock := io.clock
      dm.io.reset := DebugReset.release(io.clock, io.reset)
      dm.io.dmi :<>= bridge.io.downstream
      dm.io.memory :<>= fabric.io.debugMemory.get
      dm.io.memoryHart := fabric.io.debugHart.get
      dm.io.sba.foreach(io.sbaAxi.get :<>= _)
      val requestedReset = Wire(new DebugReset.Signal)
      requestedReset.value := (io.reset.asBool | io.systemReset.get | dm.io.ndmreset).asReset
      val reset = DebugReset.release(io.clock, requestedReset.value)
      dm.io.hartsReset := reset.asBool
      io.systemResetActive.get := reset.asBool
      for (core, hart) <- cores.zipWithIndex do
        core.io.debug.get.haltReq := dm.io.harts(hart).haltReq
        core.io.debug.get.entryPc := dm.io.harts(hart).entryPc
        core.io.debug.get.exceptionPc := dm.io.harts(hart).exceptionPc
        dm.io.harts(hart).mode := core.io.debug.get.mode
      reset
    for (core, hart) <- cores.zipWithIndex do
      core.io.clock := io.clock
      core.io.reset := processorReset
      core.io.hartId := hart.U(4)
      core.io.timeValue.foreach { timePort =>
        if parameter.localInterruptBase.nonEmpty then
          given ClockScope = ClockScope.posedge(io.clock)
          given ResetScope = ResetScope.syncActiveHigh(processorReset)
          val localTime = RegInit(0.U(64))
          val sync = fabric.io.timeSync.get
          val tick = fabric.io.timeTickOut.getOrElse(io.timeTick.get)
          val baseTime = sync.writeValid.?(sync.writeData, localTime)
          when(sync.writeValid | tick) {
            localTime := (baseTime + tick.?(1.U(64), 0.U(64))).asBits.bits(63, 0).asUInt
          }
          timePort := localTime
        else timePort := io.timeValue.get
      }
      if parameter.enableInterrupts then
        core.io.interrupts.get :<= io.interrupts.get(hart)
        if parameter.localInterruptBase.nonEmpty then
          core.io.interrupts.get.software := io.interrupts.get(hart).software | fabric.io.localInterrupts.get(hart).software
          core.io.interrupts.get.timer := io.interrupts.get(hart).timer | fabric.io.localInterrupts.get(hart).timer
      core.io.supervisorExternal.foreach(_ := io.supervisorExternal.get(hart))
      core.io.setSupervisorSoftware.foreach(_ := fabric.io.setSupervisorSoftware.get(hart))
      core.io.resetVector.foreach(_ := io.resetVector.get(hart))
      io.hwTrace.foreach(_(hart) :<>= core.io.hwTrace.get)
      io.hartSleep.foreach(_(hart) := core.io.status.sleep)
      fabric.io.wideMem.foreach(_(hart) :<>= core.io.wideMem.get)
      fabric.io.instruction(hart) :<>= core.io.instruction
      core.io.fetchLine.foreach(_ := fabric.io.fetchLine.get)
      if parameter.dCacheBytes == 0 then
        fabric.io.data(hart) :<>= core.io.data
        core.io.snoopAlert.foreach { s => s.valid := false.B; s.lineAddr := 0.U(58) }
      else
        val cache =
          given sourcecode.Name.Machine = sourcecode.Name.Machine(s"data_cache_$hart")
          DitDahA1DataCache.instantiate(parameter)
        cache.io.clock := io.clock
        cache.io.reset := processorReset
        cache.io.upstream :<>= core.io.data
        cache.io.earlyLoad.foreach(_ :<>= core.io.earlyLoad.get)
        core.io.snoopAlert.foreach(_ :<= cache.io.snoopAlert.get)
        fabric.io.data(hart) :<>= cache.io.downstream
        if parameter.dCacheWriteback && parameter.hartCount > 1 then
          given ClockScope = ClockScope.posedge(io.clock)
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
    fabric.io.clock := io.clock
    fabric.io.reset := processorReset
    if parameter.localInterruptBase.nonEmpty then fabric.io.timeTick.get := io.timeTick.get
    io.mmioAxi.foreach(_ :<>= fabric.io.mmioAxi.get)
    val (mainAxi, maintPort) = if !parameter.enableAxiWriteCombine then (fabric.io.axi, fabric.io.maintenance) else
      val wc = DitDahA1WriteCombiner.instantiate(parameter)
      wc.io.clock := io.clock
      wc.io.reset := processorReset
      wc.io.upstream :<>= fabric.io.axi
      if parameter.enableZicbom then
        wc.io.maintenance.get :<>= fabric.io.maintenance.get
      (wc.io.downstream, wc.io.maintenanceOut)
    if parameter.l2CacheBytes == 0 then io.axi.get :<>= mainAxi
    else
      val sharedCache = DitDahA1SharedCache.instantiate(parameter)
      sharedCache.io.clock := io.clock
      sharedCache.io.reset := processorReset
      sharedCache.io.upstream :<>= mainAxi
      sharedCache.io.maintenance.foreach(_ :<>= maintPort.get)
      io.axi.get :<>= sharedCache.io.downstream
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
          given ClockScope = ClockScope.posedge(io.clock)
          given ResetScope = ResetScope.syncActiveHigh(processorReset)
          val invReg = RegInit(false.B)
          invReg := rawInvalidate
          reservation.invalidate := invReg
        else reservation.invalidate := rawInvalidate
    }
    io.status.trap := cores.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
    io.status.busy := cores.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
    io.status.sleep := cores.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)

