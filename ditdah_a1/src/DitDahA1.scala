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

  private def architectureClusterRing(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val ring = DitDahA1ClusterRing.instantiate(parameter)
    val bridge = DitDahA1CoherentLinkAxiBridge.instantiate(parameter)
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
    bridge.io.clock := io.clock
    bridge.io.reset := processorReset
    bridge.io.link :<>= ring.io.mem
    ring.io.timeTick.foreach(_ := io.timeTick.get)
    bridge.io.timeTick.foreach(_ := io.timeTick.get)
    ring.io.timeSync.foreach(_ :<= bridge.io.timeSync.get)
    ring.io.timeValue.foreach(_ := io.timeValue.get)
    if parameter.enableInterrupts then
      for h <- 0 until parameter.hartCount do
        ring.io.interrupts.get(h) :<= io.interrupts.get(h)
        if parameter.localInterruptBase.nonEmpty then
          ring.io.interrupts.get(h).software := io.interrupts.get(h).software | bridge.io.localInterrupts.get(h).software
          ring.io.interrupts.get(h).timer := io.interrupts.get(h).timer | bridge.io.localInterrupts.get(h).timer
    io.axi :<>= bridge.io.axi
    io.status :<= ring.io.status

  private def architectureSingleCluster(parameter: DitDahA1Parameter, io: Interface[DitDahA1IO])
    (using java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, org.llvm.mlir.scalalib.capi.ir.Block, InstanceContext): Unit =
    val cluster = DitDahA1Cluster.instantiate(parameter)
    val bridge = DitDahA1CoherentLinkAxiBridge.instantiate(parameter)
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
    bridge.io.clock := io.clock
    bridge.io.reset := processorReset
    bridge.io.link :<>= cluster.io.link
    cluster.io.timeTick.foreach(_ := io.timeTick.get)
    bridge.io.timeTick.foreach(_ := io.timeTick.get)
    cluster.io.timeSync.foreach(_ :<= bridge.io.timeSync.get)
    cluster.io.timeValue.foreach(_ := io.timeValue.get)
    if parameter.enableInterrupts then
      for h <- 0 until parameter.hartCount do
        cluster.io.interrupts.get(h) :<= io.interrupts.get(h)
        if parameter.localInterruptBase.nonEmpty then
          cluster.io.interrupts.get(h).software := io.interrupts.get(h).software | bridge.io.localInterrupts.get(h).software
          cluster.io.interrupts.get(h).timer := io.interrupts.get(h).timer | bridge.io.localInterrupts.get(h).timer
    io.axi :<>= bridge.io.axi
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
          val tick = io.timeTick.get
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
      fabric.io.wideMem.foreach(_(hart) :<>= core.io.wideMem.get)
      fabric.io.instruction(hart) :<>= core.io.instruction
      core.io.fetchLine.foreach(_ := fabric.io.fetchLine.get)
      if parameter.dCacheBytes == 0 then fabric.io.data(hart) :<>= core.io.data
      else
        val cache =
          given sourcecode.Name.Machine = sourcecode.Name.Machine(s"data_cache_$hart")
          DitDahA1DataCache.instantiate(parameter)
        cache.io.clock := io.clock
        cache.io.reset := processorReset
        cache.io.upstream :<>= core.io.data
        cache.io.earlyLoad.foreach(_ :<>= core.io.earlyLoad.get)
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
    if parameter.l2CacheBytes == 0 then io.axi :<>= fabric.io.axi
    else
      val sharedCache = DitDahA1SharedCache.instantiate(parameter)
      sharedCache.io.clock := io.clock
      sharedCache.io.reset := processorReset
      sharedCache.io.upstream :<>= fabric.io.axi
      sharedCache.io.maintenance.foreach(_ :<>= fabric.io.maintenance.get)
      io.axi :<>= sharedCache.io.downstream
    writes.foreach { events =>
      events.head :<= fabric.io.writeEvent.get
      // For hartCount > 1, arbiter/coherence serializes all write completions so events are mutually exclusive;
      // reduce to one bus once at the root instead of fanning out 17 buses to 16 cores (272 -> 16 comparators).
      val activeEvents: Seq[Referable[MemoryWriteEvent]] =
        if parameter.hartCount > 1 && events.size > 1 then
          val merged = Wire(new MemoryWriteEvent(parameter))
          merged.valid := events.map[Referable[Bool]](_.valid).reduce(_ | _)
          merged.address := events.map[Referable[Bits]](e => e.valid.?(e.address.asBits, 0.B(64))).reduce(_ | _).asUInt
          merged.mask := events.map[Referable[Bits]](e => e.valid.?(e.mask.asBits, 0.B(parameter.memoryPortBits / 8))).reduce(_ | _).asUInt
          Seq(merged)
        else events
      for (core, hart) <- cores.zipWithIndex do
        val reservation = core.io.reservation.get
        reservation.begin := io.axi.ar.valid & io.axi.ar.ready & io.axi.ar.bits.lock & (io.axi.ar.bits.id === hart.U(parameter.axiIdBits))
        val rawInvalidate = activeEvents.map { event =>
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

