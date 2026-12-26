// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

@generator
object DitDahA1MemoryFabric extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1MemoryFabricIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1MemoryFabric"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateFabric()
    val io = summon[Interface[DitDahA1MemoryFabricIO]]
    val arbiter = DitDahA1MemoryArbiter.instantiate(parameter)
    val memory = DitDahA1Memory.instantiate(parameter)
    val axi = DitDahA1Axi.instantiate(parameter)
    val readers = Option.when(parameter.resolvedFabricReadSlots > 0)(DitDahA1ReadQueue.instantiate(parameter))
    // Independent non-blocking MMIO path when enableSplitMmioAxi is enabled (zero HoL on io.axi!)
    val (effInstruction, effData) = if !parameter.enableSplitMmioAxi then (io.instruction, io.data) else
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val mmioArb = DitDahA1MemoryArbiter.instantiate(parameter)
      val mmioMem = DitDahA1Memory.instantiate(parameter)
      val mmioAxi = DitDahA1Axi.instantiate(parameter)
      mmioArb.io.clock := io.clock; mmioArb.io.reset := io.reset
      mmioMem.io.clock := io.clock; mmioMem.io.reset := io.reset
      mmioAxi.io.clock := io.clock; mmioAxi.io.reset := io.reset
      mmioAxi.io.hartId := mmioArb.io.hartId
      mmioAxi.io.vectorWriteData.foreach(_ := 0.U(parameter.vectorMemBits))
      mmioAxi.io.vectorWriteMask.foreach(_ := 0.U(parameter.vectorMemBytes))
      mmioAxi.io.vectorReadLen.foreach(_ := 0.U(3))
      mmioAxi.io.vectorWriteLen.foreach(_ := 0.U(3))
      mmioAxi.io.vectorWriteBeat.foreach { beat =>
        beat.valid := false.B
        beat.bits := 0.U(parameter.vectorMemBits)
      }
      for idx <- 2 * parameter.hartCount until parameter.fabricRequesters do
        val unused = mmioArb.io.ports(idx)
        unused.request.valid := false.B
        unused.request.bits.address := 0.U(64)
        unused.request.bits.data := 0.U(64)
        unused.request.bits.mask := 0.U(8)
        unused.request.bits.size := 0.U(3)
        unused.request.bits.tag := 0.U(8)
        unused.request.bits.write := false.B
        unused.request.bits.fetch := false.B
        unused.request.bits.privileged := false.B
        unused.request.bits.atomic := false.B
        unused.request.bits.atomicOperation := 0.U(5)
        unused.request.bits.scEligible := false.B
        unused.request.bits.cacheOperation := 0.U(2)
        unused.request.bits.refillSize := 0.U(3)
        unused.request.bits.wide.foreach(_ := false.B)
        unused.request.bits.pbmt.foreach(_ := 0.U(2))
        unused.request.bits.debug.foreach(_ := false.B)
        unused.response.ready := true.B
      mmioMem.io.upstream :<>= mmioArb.io.downstream
      mmioAxi.io.memory :<>= mmioMem.io.downstream
      io.mmioAxi.get :<>= mmioAxi.io.axi
      val memInst = Wire(Vec(parameter.hartCount, new MemoryPort(parameter)))
      val memData = Wire(Vec(parameter.hartCount, new MemoryPort(parameter)))
      for h <- 0 until parameter.hartCount do
        for (isData, extPort, ramPort, mmIdx) <- Seq(
          (false, io.instruction(h), memInst(h), 2 * h),
          (true, io.data(h), memData(h), 2 * h + 1)
        ) do
          val mmPort = mmioArb.io.ports(mmIdx)
          val mmPending = RegInit(false.B)
          val ramCntBits = if parameter.resolvedFabricReadSlots > 3 then 4 else 2
          val ramInflight = RegInit(0.U(ramCntBits))
          val ramPending = ramInflight =/= 0.U(ramCntBits)
          val req = extPort.request.bits
          val isPhysDev = DitDahA1Memory.physicalDevice(parameter, req.address)
          val isDbg = DitDahA1Memory.debugWindow(parameter, req.address, 0.U(3))
          val isLoc = DitDahA1Memory.localInterruptWindow(parameter, req.address)
          val pbmtOk = req.pbmt.map(_ =/= 3.U(2)).getOrElse(true.B)
          val goMmio = isPhysDev & pbmtOk & !isDbg & !isLoc & (req.cacheOperation === 0.U(2))
          ramPort.request.bits :<= req
          mmPort.request.bits :<= req
          mmPort.request.bits.refillSize := 0.U(3)
          mmPort.request.bits.wide.foreach(_ := false.B)
          ramPort.request.valid := extPort.request.valid & !goMmio & !mmPending
          mmPort.request.valid := extPort.request.valid & goMmio & !ramPending & !mmPending
          extPort.request.ready := goMmio.?(mmPort.request.ready & !ramPending & !mmPending, ramPort.request.ready & !mmPending)
          when(mmPort.request.valid & mmPort.request.ready) { mmPending := true.B }
          when(mmPort.response.valid & mmPort.response.ready & mmPort.response.bits.last) { mmPending := false.B }
          val ramReqFire = ramPort.request.valid & ramPort.request.ready
          val ramRespFire = ramPort.response.valid & ramPort.response.ready & ramPort.response.bits.last
          when(ramReqFire & !ramRespFire) { ramInflight := (ramInflight + 1.U(ramCntBits)).asBits.bits(ramCntBits - 1, 0).asUInt }
          when(!ramReqFire & ramRespFire) { ramInflight := (ramInflight - 1.U(ramCntBits)).asBits.bits(ramCntBits - 1, 0).asUInt }
          extPort.response.valid := mmPending.?(mmPort.response.valid, ramPort.response.valid)
          extPort.response.bits :<= ramPort.response.bits
          when(mmPending) { extPort.response.bits :<= mmPort.response.bits }
          ramPort.response.ready := extPort.response.ready & !mmPending
          mmPort.response.ready := extPort.response.ready & mmPending
      (memInst, memData)
    arbiter.io.clock := io.clock
    arbiter.io.reset := io.reset
    memory.io.clock := io.clock
    memory.io.reset := io.reset
    axi.io.clock := io.clock
    axi.io.reset := io.reset
    axi.io.hartId := arbiter.io.hartId
    io.fetchLine.foreach(_ := axi.io.fetchLine.get)
    io.writeEvent.foreach(_ :<= axi.io.writeEvent.get)
    val wideAllowed = Wire(Bool())
    wideAllowed := true.B
    val probeLen = Wire(UInt(3))
    probeLen := 0.U(3)
    val probeWriteLen = Wire(UInt(3))
    probeWriteLen := 0.U(3)
    val widePorts = io.wideMem.toSeq.flatMap { ports =>
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val writeData = Reg(UInt(parameter.vectorMemBits))
      val writeMask = Reg(UInt(parameter.vectorMemBytes))
      val wideHart = RegInit(0.U(4))
      val readLen = axi.io.vectorReadLen.map(_ => RegInit(0.U(3)))
      val writeLen = axi.io.vectorWriteLen.map(_ => RegInit(0.U(3)))
      axi.io.vectorWriteData.get := writeData
      axi.io.vectorWriteMask.get := writeMask
      readLen.foreach { reg =>
        axi.io.vectorReadLen.get := reg
        probeLen := reg
      }
      writeLen.foreach { reg =>
        axi.io.vectorWriteLen.get := reg
        probeWriteLen := reg
      }
      axi.io.vectorWriteBeat.foreach { beatPort =>
        beatPort.valid := ports(0).writeBeat.get.valid
        beatPort.bits := ports(0).writeBeat.get.bits
        ports(0).writeBeat.get.ready := (if parameter.hartCount == 1 then beatPort.ready else (wideHart === 0.U(4)) & beatPort.ready)
        for h <- 1 until parameter.hartCount do
          when(wideHart === h.U(4)) {
            beatPort.valid := ports(h).writeBeat.get.valid
            beatPort.bits := ports(h).writeBeat.get.bits
          }
          ports(h).writeBeat.get.ready := (wideHart === h.U(4)) & beatPort.ready
      }
      (0 until parameter.hartCount).map { hart =>
        val up = ports(hart)
        val port = arbiter.io.ports(2 * parameter.hartCount + hart)
        val request = up.request.bits
        port.request.valid := up.request.valid & wideAllowed
        up.request.ready := !up.request.valid | (wideAllowed & port.request.ready)
        val bits = port.request.bits
        bits.address := request.address
        bits.data := request.data.asBits.bits(63, 0).asUInt
        bits.mask := (request.mask =/= 0.U(parameter.vectorMemBytes)).?(255.U(8), 0.U(8))
        when(port.request.valid & port.request.ready) {
          wideHart := hart.U(4)
          writeData := request.data
          writeMask := request.mask
          readLen.foreach(_ := request.readLen.get)
          writeLen.foreach(_ := request.write.?(request.writeLen.get, 0.U(3)))
        }
        bits.write := request.write
        bits.wide.get := true.B
        bits.size := Integer.numberOfTrailingZeros(parameter.vectorMemBytes).U(3)
        bits.tag := request.tag
        bits.privileged := request.privileged
        bits.fetch := false.B
        bits.atomic := false.B
        bits.scEligible := false.B
        bits.atomicOperation := 0.U(5)
        bits.cacheOperation := 0.U(2)
        // Wide requests carry AxLEN in the unused scalar refill field through arbitration and probes.
        bits.refillSize := request.readLen.map(len => request.write.?(request.writeLen.get, len)).getOrElse(0.U(3))
        bits.pbmt.foreach(_ := request.pbmt.get)
        bits.debug.foreach(_ := request.debug.get)
        up.response.valid := port.response.valid
        up.response.bits.data := axi.io.vectorReadData.get
        up.response.bits.fault := port.response.bits.fault
        up.response.bits.tag := port.response.bits.tag
        up.response.bits.last.foreach(_ := port.response.bits.last)
        port.response.ready := up.response.ready
        up.writeBeat.foreach { beat =>
          // Local rejection precedes AXI issue. Consume the rest of the store before returning its fault.
          val left = writeLen.get
          val drain = port.response.valid & port.response.bits.fault & (left =/= 0.U(3))
          when(drain) {
            beat.ready := true.B
            up.response.valid := false.B
            port.response.ready := false.B
          }
          when(beat.valid & beat.ready) { left := (left - 1.U(3)).asBits.bits(2, 0).asUInt }
        }
        port
      }
    }
    val exclusive = readers.map { queue =>
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val active = RegInit(false.B)
      val preferRead = RegInit(true.B)
      queue.io.clock := io.clock
      queue.io.reset := io.reset
      val ports = (0 until 2 * parameter.hartCount).map(i => if i % 2 == 0 then effInstruction(i / 2) else effData(i / 2))
      val ordinary = ports.zipWithIndex.map { (port, idx) =>
        val request = port.request.bits
        val device = DitDahA1Memory.device(parameter, request.address, request.pbmt.getOrElse(0.U(2)))
        val coherent = if parameter.dCacheWriteback then
          if parameter.hartCount == 1 && (idx % 2 == 1) then false.B
          else DitDahA1Memory.dataCacheable(parameter, request.address, 1)
        else false.B
        val debug = DitDahA1Memory.debugWindow(parameter, request.address, 0.U(3))
        val local = if parameter.enableSvpbmt then DitDahA1Memory.localInterruptWindow(parameter, request.address) else false.B
        (request.cacheOperation === 0.U(2)) & !request.write & !request.atomic &
          ((request.size <= 3.U(3)) | DitDahA1Axi.lineRead(parameter, request)) & !device & !coherent & !debug & !local
      }
      val readWaiting = ports.indices.map(i => ports(i).request.valid & ordinary(i)).reduce(_ | _)
      val exclusiveWaiting = ports.indices.map(i => ports(i).request.valid & !ordinary(i)).reduce(_ | _)
      val wideWaiting = io.wideMem.map(p => (0 until parameter.hartCount).map[Referable[Bool]](h => p(h).request.valid).reduce(_ | _)).getOrElse(false.B)
      val wideStreak = RegInit(0.U(2))
      val widePriority = wideWaiting & (wideStreak =/= 3.U(2))
      val allowRead = !active & (!(exclusiveWaiting | wideWaiting) | (preferRead & !widePriority))
      val allowExclusive = queue.io.empty & (!(preferRead & readWaiting) | widePriority)
      wideAllowed := allowExclusive
      val grants = (0 until parameter.fabricRequesters).map { i =>
        val request = arbiter.io.ports(i).request
        (request.valid & request.ready).asBits
      }.reduce(_ ## _)
      val response = arbiter.io.downstream.response
      when(grants =/= 0.B(parameter.fabricRequesters)) { active := true.B }
      when(response.valid & response.ready & response.bits.last) {
        active := false.B
        preferRead := true.B
      }
      when(!readWaiting) { wideStreak := 0.U(2) }
      for port <- widePorts do
        when(port.request.valid & port.request.ready & readWaiting & (wideStreak =/= 3.U(2))) {
          wideStreak := (wideStreak + 1.U(2)).asBits.bits(1, 0).asUInt
        }
      for i <- ports.indices do
        val port = ports(i)
        val read = queue.io.ports(i)
        val single = arbiter.io.ports(i)
        read.request.bits :<= port.request.bits
        single.request.bits :<= port.request.bits
        read.request.valid := port.request.valid & ordinary(i) & allowRead
        single.request.valid := port.request.valid & !ordinary(i) & allowExclusive
        port.request.ready := ordinary(i).?(read.request.ready & allowRead, single.request.ready & allowExclusive)
        port.response.valid := read.response.valid | single.response.valid
        port.response.bits :<= single.response.bits
        when(read.response.valid) { port.response.bits :<= read.response.bits }
        read.response.ready := port.response.ready
        single.response.ready := port.response.ready
        when(read.request.valid & read.request.ready) { preferRead := false.B; wideStreak := 0.U(2) }
      active
    }.getOrElse(true.B)
    if readers.isEmpty then
      for hart <- 0 until parameter.hartCount do
        arbiter.io.ports(2 * hart) :<>= effInstruction(hart)
        arbiter.io.ports(2 * hart + 1) :<>= effData(hart)
    val serialized = if !parameter.enableDebugMemory then arbiter.io.downstream else
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val up = arbiter.io.downstream
      val down = Wire(new MemoryPort(parameter))
      val debug = io.debugMemory.get
      val selected = !up.request.bits.wide.getOrElse(false.B) &
        DitDahA1Memory.debugWindow(parameter, up.request.bits.address, 0.U(3))
      val responseDebug = RegInit(false.B)
      io.debugHart.get := arbiter.io.hartId
      down.request.bits :<= up.request.bits
      debug.request.bits :<= up.request.bits
      down.request.valid := up.request.valid & !selected
      debug.request.valid := up.request.valid & selected
      up.request.ready := selected.?(debug.request.ready, down.request.ready)
      when(up.request.valid & up.request.ready) { responseDebug := selected }
      up.response.valid := responseDebug.?(debug.response.valid, down.response.valid)
      up.response.bits :<= down.response.bits
      when(responseDebug) { up.response.bits :<= debug.response.bits }
      down.response.ready := up.response.ready & !responseDebug
      debug.response.ready := up.response.ready & responseDebug
      down
    val physical = if parameter.dCacheBytes == 0 then
      memory.io.upstream :<>= serialized
      memory.io.downstream
    else
      val coherence = DitDahA1Coherence.instantiate(parameter)
      coherence.io.clock := io.clock
      coherence.io.reset := io.reset
      coherence.io.hartId := arbiter.io.hartId
      coherence.io.vectorReadLen.foreach(_ := probeLen)
      coherence.io.vectorWriteLen.foreach(_ := probeWriteLen)
      io.probe.get :<>= coherence.io.probe
      if parameter.dCacheWriteback then
        coherence.io.upstream :<>= serialized
        memory.io.upstream :<>= coherence.io.downstream
        memory.io.downstream
      else
        memory.io.upstream :<>= serialized
        coherence.io.upstream :<>= memory.io.downstream
        coherence.io.downstream
    val controlled = if !parameter.enableZicbom then physical else
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val up = physical
      val down = Wire(new MemoryPort(parameter))
      val completed = RegInit(false.B)
      val tag = Reg(UInt(8))
      val maintenance = up.request.bits.cacheOperation === 3.U(2)
      val ready = io.maintenance.map(_.ready).getOrElse(true.B)
      io.maintenance.foreach { port =>
        port.valid := up.request.valid & maintenance & !completed
        port.bits := up.request.bits.address
      }
      down.request.bits :<= up.request.bits
      down.request.valid := up.request.valid & !maintenance & !completed
      up.request.ready := !completed & maintenance.?(ready, down.request.ready)
      up.response.valid := completed | down.response.valid
      up.response.bits :<= down.response.bits
      when(completed) {
        up.response.bits.data := 0.U(64); up.response.bits.fault := false.B
        up.response.bits.tag := tag; up.response.bits.last := true.B
      }
      down.response.ready := up.response.ready & !completed
      when(up.request.valid & up.request.ready & maintenance) { completed := true.B; tag := up.request.bits.tag }
      when(completed & up.response.ready) { completed := false.B }
      down
    if parameter.localInterruptBase.isEmpty then axi.io.memory :<>= controlled
    else
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val localInterrupts = DitDahA1LocalInterrupts.instantiate(parameter)
      val port = controlled
      val selected = DitDahA1Memory.localInterruptWindow(parameter, port.request.bits.address)
      val responseLocal = RegInit(false.B)
      localInterrupts.io.clock := io.clkAlwaysOn.getOrElse(io.clock)
      localInterrupts.io.reset := io.reset
      localInterrupts.io.timeTick := io.timeTick.get
      io.timeValue.foreach(_ := localInterrupts.io.timeValue.get)
      io.timeSync.foreach(_ :<= localInterrupts.io.timeSync.get)
      io.localInterrupts.get :<= localInterrupts.io.interrupts
      io.setSupervisorSoftware.foreach(_ :<= localInterrupts.io.setSupervisorSoftware.get)
      io.timeTickOut.foreach(_ := localInterrupts.io.timeTickOut.get)
      axi.io.memory.request.bits :<= port.request.bits
      localInterrupts.io.memory.request.bits :<= port.request.bits
      axi.io.memory.request.valid := port.request.valid & !selected
      localInterrupts.io.memory.request.valid := port.request.valid & selected
      port.request.ready := selected.?(localInterrupts.io.memory.request.ready, axi.io.memory.request.ready)
      when(port.request.valid & port.request.ready) { responseLocal := selected }
      port.response.valid := responseLocal.?(localInterrupts.io.memory.response.valid, axi.io.memory.response.valid)
      port.response.bits :<= axi.io.memory.response.bits
      when(responseLocal) { port.response.bits :<= localInterrupts.io.memory.response.bits }
      axi.io.memory.response.ready := port.response.ready & !responseLocal
      localInterrupts.io.memory.response.ready := port.response.ready & responseLocal
    io.axi :<>= axi.io.axi
    val wbIdle = io.wb.map { wbPorts =>
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      val wbBeats = 512 / parameter.axiDataBits
      val wbBeatBits = math.max(1, Integer.numberOfTrailingZeros(wbBeats))
      val wbSize = Integer.numberOfTrailingZeros(parameter.axiDataBits / 8)
      val wbStrbBits = parameter.axiDataBits / 8
      val wbOwnerBits = math.max(1, 32 - Integer.numberOfLeadingZeros(math.max(1, parameter.hartCount - 1)))
      val wbState = RegInit(0.U(2))
      val wbOwner = RegInit(0.U(wbOwnerBits))
      val wbRr = RegInit(0.U(wbOwnerBits))
      val wbAddr = Reg(UInt(64))
      val wbData = Reg(UInt(512))
      val wbMask = Reg(UInt(64))
      val wbBeat = RegInit(0.U(wbBeatBits))
      val wbAwDone = RegInit(false.B)
      val wbWDone = RegInit(false.B)
      val wbFault = RegInit(false.B)
      val axiWrOwned = RegInit(false.B)
      val wbBusOwned = (wbState === 1.U(2)) | (wbState === 2.U(2))
      val wbReqValids = (0 until parameter.hartCount).map[Referable[Bool]](h => wbPorts(h).request.valid)
      val wbAnyReq = wbReqValids.reduce(_ | _)
      val wbSel = if parameter.hartCount == 1 then 0.U(wbOwnerBits) else DitDahA1MemoryArbiter.select(wbReqValids, wbRr)
      val wbAccept = (wbState === 0.U(2)) & wbAnyReq & !axiWrOwned & !axi.io.axi.aw.valid & !axi.io.axi.w.valid
      for h <- 0 until parameter.hartCount do
        wbPorts(h).request.ready := wbAccept & (wbSel === h.U(wbOwnerBits))
        wbPorts(h).response.valid := (wbState === 3.U(2)) & (wbOwner === h.U(wbOwnerBits))
        wbPorts(h).response.bits := wbFault
      val wbSelAddr = Wire(UInt(64)); wbSelAddr := wbPorts(0).request.bits.address
      val wbSelData = Wire(UInt(512)); wbSelData := wbPorts(0).request.bits.data
      val wbSelMask = Wire(UInt(64)); wbSelMask := wbPorts(0).request.bits.mask
      for h <- 1 until parameter.hartCount do
        when(wbSel === h.U(wbOwnerBits)) {
          wbSelAddr := wbPorts(h).request.bits.address
          wbSelData := wbPorts(h).request.bits.data
          wbSelMask := wbPorts(h).request.bits.mask
        }
      when(wbAccept) {
        wbOwner := wbSel
        wbAddr := wbSelAddr
        wbData := wbSelData
        wbMask := wbSelMask
        wbBeat := 0.U(wbBeatBits)
        wbAwDone := false.B
        wbWDone := false.B
        wbFault := false.B
        wbState := 1.U(2)
      }
      val wbBeatData = Wire(UInt(parameter.axiDataBits))
      val wbBeatStrb = Wire(UInt(wbStrbBits))
      wbBeatData := wbData.asBits.bits(parameter.axiDataBits - 1, 0).asUInt
      wbBeatStrb := wbMask.asBits.bits(wbStrbBits - 1, 0).asUInt
      for b <- 1 until wbBeats do
        when(wbBeat === b.U(wbBeatBits)) {
          wbBeatData := wbData.asBits.bits((b + 1) * parameter.axiDataBits - 1, b * parameter.axiDataBits).asUInt
          wbBeatStrb := wbMask.asBits.bits((b + 1) * wbStrbBits - 1, b * wbStrbBits).asUInt
        }
      val wbAxiId = if parameter.hartCount == 1 then 0.U(parameter.axiIdBits) else
        (if parameter.axiIdBits >= wbOwnerBits then (0.B(parameter.axiIdBits - wbOwnerBits) ## wbOwner.asBits).asUInt
         else wbOwner.asBits.bits(parameter.axiIdBits - 1, 0).asUInt)
      val wbLastBeat = if wbBeats == 1 then true.B else wbBeat === (wbBeats - 1).U(wbBeatBits)
      val wbAwValid = (wbState === 1.U(2)) & !wbAwDone
      val wbWValid = (wbState === 1.U(2)) & !wbWDone
      val wbBReady = wbState === 2.U(2)
      when(wbBusOwned) {
        io.axi.aw.valid := wbAwValid
        io.axi.aw.bits.addr := wbAddr.asBits.bits(parameter.physicalAddressBits - 1, 0).asUInt
        io.axi.aw.bits.id := wbAxiId
        io.axi.aw.bits.len := (wbBeats - 1).U(8)
        io.axi.aw.bits.size := wbSize.U(3)
        io.axi.aw.bits.burst := 1.U(2)
        io.axi.aw.bits.lock := false.B
        io.axi.aw.bits.cache := (if parameter.l2CacheBytes != 0 || parameter.enableAxiWriteCombine then
          (if parameter.enableAxiWriteCombine then 7.U(4) else 6.U(4)) else 0.U(4))
        io.axi.aw.bits.prot := 1.U(3)
        io.axi.aw.bits.qos := 0.U(4)
        io.axi.aw.bits.region.foreach(_ := 0.U(parameter.axiParameter.regionBits))
        io.axi.w.valid := wbWValid
        io.axi.w.bits.data := wbBeatData
        io.axi.w.bits.strb := wbBeatStrb
        io.axi.w.bits.last := wbLastBeat
        io.axi.b.ready := wbBReady
        axi.io.axi.aw.ready := false.B
        axi.io.axi.w.ready := false.B
        axi.io.axi.b.valid := false.B
      }
      val axiWrFire = !wbBusOwned & ((axi.io.axi.aw.valid & io.axi.aw.ready) | (axi.io.axi.w.valid & io.axi.w.ready))
      val axiBFire = !wbBusOwned & io.axi.b.valid & axi.io.axi.b.ready
      when(axiWrFire) { axiWrOwned := true.B }
      when(axiBFire) { axiWrOwned := false.B }
      val wbAwFire = wbBusOwned & wbAwValid & io.axi.aw.ready
      val wbWFire = wbBusOwned & wbWValid & io.axi.w.ready
      val wbWLastFire = wbWFire & wbLastBeat
      when(wbAwFire) { wbAwDone := true.B }
      when(wbWFire) {
        when(wbLastBeat) { wbWDone := true.B }
          .otherwise { wbBeat := (wbBeat + 1.U(wbBeatBits)).asBits.bits(wbBeatBits - 1, 0).asUInt }
      }
      when((wbState === 1.U(2)) & (wbAwDone | wbAwFire) & (wbWDone | wbWLastFire)) { wbState := 2.U(2) }
      when(wbBusOwned & wbBReady & io.axi.b.valid) {
        wbFault := (io.axi.b.bits.resp =/= 0.U(2)) | (io.axi.b.bits.id =/= wbAxiId)
        wbState := 3.U(2)
      }
      val wbRespReady = (0 until parameter.hartCount).map[Referable[Bool]](h => (wbOwner === h.U(wbOwnerBits)) & wbPorts(h).response.ready).reduce(_ | _)
      when((wbState === 3.U(2)) & wbRespReady) {
        wbState := 0.U(2)
        if parameter.hartCount > 1 then
          wbRr := (wbOwner === (parameter.hartCount - 1).U(wbOwnerBits)).?(0.U(wbOwnerBits),
            (wbOwner + 1.U(wbOwnerBits)).asBits.bits(wbOwnerBits - 1, 0).asUInt)
      }
      (wbState === 0.U(2)) & !wbAnyReq
    }.getOrElse(true.B)
    readers.foreach { queue =>
      io.axi.ar.valid := exclusive.?(axi.io.axi.ar.valid, queue.io.ar.valid)
      when(!exclusive) { io.axi.ar.bits :<= queue.io.ar.bits }
      axi.io.axi.ar.ready := io.axi.ar.ready & exclusive
      queue.io.ar.ready := io.axi.ar.ready & !exclusive
      queue.io.r.bits :<= io.axi.r.bits
      queue.io.r.valid := io.axi.r.valid & !exclusive
      axi.io.axi.r.valid := io.axi.r.valid & exclusive
      io.axi.r.ready := exclusive.?(axi.io.axi.r.ready, queue.io.r.ready)
    }
    io.idle.foreach { fabricIdleOut =>
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      def portIdle(port: Referable[MemoryPort]): Referable[Bool] =
        val inf = RegInit(0.U(4))
        val reqFire = port.request.valid & port.request.ready
        val respDone = port.response.valid & port.response.ready & port.response.bits.last
        when(reqFire & !respDone & (inf =/= 15.U(4))) { inf := (inf + 1.U(4)).asBits.bits(3, 0).asUInt }
        when(!reqFire & respDone & (inf =/= 0.U(4))) { inf := (inf - 1.U(4)).asBits.bits(3, 0).asUInt }
        (inf === 0.U(4)) & !port.request.valid & !port.response.valid
      val instIdle = (0 until parameter.hartCount).map[Referable[Bool]](h => portIdle(io.instruction(h))).reduce(_ & _)
      val dataIdle = (0 until parameter.hartCount).map[Referable[Bool]](h => portIdle(io.data(h))).reduce(_ & _)
      val wideIdle = io.wideMem.map { wp =>
        (0 until parameter.hartCount).map[Referable[Bool]] { h =>
          val inf = RegInit(0.U(4))
          val reqFire = wp(h).request.valid & wp(h).request.ready
          val respDone = wp(h).response.valid & wp(h).response.ready & wp(h).response.bits.last.getOrElse(true.B)
          when(reqFire & !respDone & (inf =/= 15.U(4))) { inf := (inf + 1.U(4)).asBits.bits(3, 0).asUInt }
          when(!reqFire & respDone & (inf =/= 0.U(4))) { inf := (inf - 1.U(4)).asBits.bits(3, 0).asUInt }
          (inf === 0.U(4)) & !wp(h).request.valid & !wp(h).response.valid
        }.reduce(_ & _)
      }.getOrElse(true.B)
      val mainAxiIdle = DitDahA1PowerCtrl.axiIdle(io.axi)
      val mmioAxiIdle = io.mmioAxi.map(DitDahA1PowerCtrl.axiIdle).getOrElse(true.B)
      fabricIdleOut := instIdle & dataIdle & wideIdle & wbIdle & mainAxiIdle & mmioAxiIdle
    }

    {
      given ClockScope = ClockScope.posedge(io.clock)
      given ResetScope = ResetScope.syncActiveHigh(io.reset)
      DitDahA1Formal.assume(parameter):
        for h <- 0 until parameter.hartCount do
          for (tag, port) <- Seq((s"inst_$h", io.instruction(h)), (s"data_$h", io.data(h))) do
            val (reqBits, reqWidth) = DitDahA1Formal.packMemoryRequest(parameter, port.request.bits)
            val prevStall = RegInit(false.B)
            val prevBits = Reg(Bits(reqWidth))
            prevStall := port.request.valid & !port.request.ready
            prevBits := reqBits
            DitDahA1Formal.assumeActive(!prevStall | port.request.valid, s"fabric_assume_${tag}_req_valid_stable")
            DitDahA1Formal.assumeActive(!prevStall | (reqBits === prevBits), s"fabric_assume_${tag}_req_bits_stable")
      DitDahA1Formal.safety(parameter):
        readers.foreach { queue =>
          DitDahA1Formal.assertActive(!(axi.io.axi.ar.ready & queue.io.ar.ready), "fabric_ar_ready_mutex_rq_axi")
          DitDahA1Formal.assertActive(!(axi.io.axi.r.valid & queue.io.r.valid), "fabric_r_valid_mutex_rq_axi")
          DitDahA1Formal.assertActive(
            io.axi.ar.valid === exclusive.?(axi.io.axi.ar.valid, queue.io.ar.valid),
            "fabric_ar_valid_mux_exact"
          )
          DitDahA1Formal.assertActive(
            io.axi.r.ready === exclusive.?(axi.io.axi.r.ready, queue.io.r.ready),
            "fabric_r_ready_mux_exact"
          )
          DitDahA1Formal.assertActive(!(exclusive & !queue.io.empty), "fabric_exclusive_requires_rq_empty")
        }
        val arPay = io.axi.ar.bits.addr.asBits ## io.axi.ar.bits.id.asBits ## io.axi.ar.bits.len.asBits ##
          io.axi.ar.bits.size.asBits ## io.axi.ar.bits.burst.asBits
        val awPay = io.axi.aw.bits.addr.asBits ## io.axi.aw.bits.id.asBits ## io.axi.aw.bits.len.asBits ##
          io.axi.aw.bits.size.asBits ## io.axi.aw.bits.burst.asBits
        val wPay = io.axi.w.bits.data.asBits ## io.axi.w.bits.strb.asBits ## io.axi.w.bits.last.asBits
        DitDahA1Formal.assertDecoupledStable(io.axi.ar.valid, io.axi.ar.ready, arPay, arPay.width, "fabric_axi_ar_stable")
        DitDahA1Formal.assertDecoupledStable(io.axi.aw.valid, io.axi.aw.ready, awPay, awPay.width, "fabric_axi_aw_stable")
        DitDahA1Formal.assertDecoupledStable(io.axi.w.valid, io.axi.w.ready, wPay, wPay.width, "fabric_axi_w_stable")
        io.mmioAxi.foreach { mm =>
          val mArPay = mm.ar.bits.addr.asBits ## mm.ar.bits.id.asBits ## mm.ar.bits.len.asBits ## mm.ar.bits.size.asBits
          val mAwPay = mm.aw.bits.addr.asBits ## mm.aw.bits.id.asBits ## mm.aw.bits.len.asBits ## mm.aw.bits.size.asBits
          DitDahA1Formal.assertDecoupledStable(mm.ar.valid, mm.ar.ready, mArPay, mArPay.width, "fabric_mmio_ar_stable")
          DitDahA1Formal.assertDecoupledStable(mm.aw.valid, mm.aw.ready, mAwPay, mAwPay.width, "fabric_mmio_aw_stable")
        }
        io.idle.foreach { idleSig =>
          val anyReqOrResp = (0 until parameter.hartCount).map { h =>
            io.instruction(h).request.valid | io.instruction(h).response.valid |
              io.data(h).request.valid | io.data(h).response.valid
          }.reduce(_ | _)
          DitDahA1Formal.assertActive(!idleSig | !anyReqOrResp, "fabric_idle_implies_no_port_activity")
        }
      DitDahA1Formal.cover(parameter):
        DitDahA1Formal.coverActive(io.axi.ar.valid & io.axi.ar.ready, "fabric_cover_axi_ar_fire")
        DitDahA1Formal.coverActive(io.axi.aw.valid & io.axi.aw.ready, "fabric_cover_axi_aw_fire")
        DitDahA1Formal.coverActive(io.axi.r.valid & io.axi.r.ready & io.axi.r.bits.last, "fabric_cover_axi_r_last")
        DitDahA1Formal.coverActive(io.axi.b.valid & io.axi.b.ready, "fabric_cover_axi_b_fire")
        readers.foreach { _ =>
          DitDahA1Formal.coverActive(!exclusive & io.axi.ar.valid & io.axi.ar.ready, "fabric_cover_rq_ar_fire")
        }
        io.mmioAxi.foreach { mm =>
          DitDahA1Formal.coverActive((mm.ar.valid & mm.ar.ready) | (mm.aw.valid & mm.aw.ready), "fabric_cover_mmio_fire")
        }
    }
