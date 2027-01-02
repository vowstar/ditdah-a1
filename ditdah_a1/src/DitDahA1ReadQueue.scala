// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1ReadQueueIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val ports = Flipped(Vec(2 * parameter.hartCount, new MemoryPort(parameter)))
  val ar = Aligned(new Decoupled(new AxiAddress(parameter.axiParameter)))
  val r = Flipped(new Decoupled(new AxiRead(parameter.axiParameter)))
  val empty = Aligned(Bool())

@generator
object DitDahA1ReadQueue extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1ReadQueueIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1ReadQueue"
  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.resolvedFabricReadSlots > 0, "Read queue requires a positive slot count")
    parameter.validateReadSlots()
    val io = summon[Interface[DitDahA1ReadQueueIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val count = 2 * parameter.hartCount
    val ownerBits = 32 - Integer.numberOfLeadingZeros(count - 1)
    val depth = parameter.resolvedFabricReadSlots
    val slotBits = math.max(1, 32 - Integer.numberOfLeadingZeros(depth - 1))
    val state = Seq.fill(depth)(RegInit(0.U(3)))
    val owner = Seq.fill(depth)(Reg(UInt(ownerBits)))
    val request = Seq.fill(depth)(Reg(new MemoryRequest(parameter)))
    val data = Seq.fill(depth)(Reg(UInt(64)))
    val fault = Seq.fill(depth)(RegInit(false.B))
    val poisoned = RegInit(false.B)
    val line = request.map(DitDahA1Axi.lineRead(parameter, _))
    val beat = Option.when(parameter.enableLineRefill)(Seq.fill(depth)(RegInit(0.U(3))))
    val terminal = Option.when(parameter.enableLineRefill)(Seq.fill(depth)(Reg(Bool())))
    val slices = parameter.axiDataBits / 64
    val sliceBits = math.max(1, Integer.numberOfTrailingZeros(slices))
    val slice = Option.when(parameter.enableLineRefill && slices > 1)(RegInit(0.U(sliceBits)))
    val block = Option.when(slice.isDefined)(Reg(UInt(parameter.axiDataBits)))
    val finalSlice = slice.map(_ === (slices - 1).U(sliceBits)).getOrElse(true.B)
    val blockBusy = if block.isDefined then state.map(_ === 5.U(3)).reduce(_ | _) else false.B
    val next = RegInit(0.U(ownerBits))
    val free = state.map(_ === 0.U(3))
    val waiting = state.map(s => (s === 3.U(3)) | (if parameter.enableLineRefill then s === 6.U(3) else false.B))
    val inflight = (0 until depth).map(n => waiting(n) |
      terminal.map(t => (state(n) === 5.U(3)) & !t(n)).getOrElse(false.B))
    val allowMultiLine = parameter.loadQueueEntries > 2 || parameter.dCacheMshrs > 2
    val dataPortCap = if parameter.loadQueueEntries == 2 && parameter.dCacheMshrs <= 2 then 2
      else if depth > 2 && parameter.hartCount == 1 && parameter.enableBurstRefill then
        math.min(depth - 1, math.max(parameter.loadQueueEntries, parameter.dCacheMshrs))
      else math.min(depth, math.max(parameter.loadQueueEntries, parameter.dCacheMshrs))
    val cntBits = 32 - Integer.numberOfLeadingZeros(depth)
    val available = (0 until count).map { i =>
      val owned = (0 until depth).map(n => !free(n) & (owner(n) === i.U(ownerBits)))
      val multiBeatLineBlock = if parameter.enableLineRefill && parameter.axiDataBits < 512 && !allowMultiLine then
        val portHasLine = (0 until depth).map(n => owned(n) & line(n)).reduce(_ | _)
        portHasLine & DitDahA1Axi.lineRead(parameter, io.ports(i).request.bits)
      else false.B
      if parameter.loadQueueEntries == 1 || i % 2 == 0 then !owned.reduce(_ | _)
      else
        val underCap = if dataPortCap == 2 then
          !(0 until depth).flatMap(n => (n + 1 until depth).map(m => owned(n) & owned(m)))
            .foldLeft[Referable[Bool]](false.B)(_ | _)
        else
          val ownedCnt = owned.map(b => (0.B(cntBits - 1) ## b.asBits).asUInt)
            .reduce((a, b) => (a + b).asBits.bits(cntBits - 1, 0).asUInt)
          ownedCnt < dataPortCap.U(cntBits)
        underCap &
          !(0 until depth).map(n => owned(n) & (request(n).tag === io.ports(i).request.bits.tag)).reduce(_ | _) &
          !multiBeatLineBlock
    }
    val valid = (0 until count).map(i => io.ports(i).request.valid & available(i))
    val selected = DitDahA1MemoryArbiter.select(valid, next)
    val captured = DitDahA1MemoryArbiter.selectRequest(valid.indices.map(i => io.ports(i).request.bits), selected)
    val accept = valid.reduce(_ | _) & free.reduce(_ | _) & !poisoned
    val slot = if depth == 1 then 0.U(1) else DitDahA1MemoryArbiter.select(free, 0.U(slotBits))
    io.empty := free.reduce(_ & _) & !poisoned
    val rStreamTake = Wire(Vec(depth, Bool()))
    for n <- 0 until depth do rStreamTake(n) := false.B
    val portLocks = (0 until count).map { i =>
      val port = io.ports(i)
      port.request.ready := available(i) & free.reduce(_ | _) & (selected === i.U(ownerBits)) & !poisoned
      port.response.valid := false.B
      port.response.bits.data := 0.U(64)
      port.response.bits.fault := false.B
      port.response.bits.tag := 0.U(8)
      port.response.bits.last := true.B
      val responses = (0 until depth).map(n => ((state(n) === 4.U(3)) |
        (if parameter.enableLineRefill then state(n) === 5.U(3) else false.B)) & (owner(n) === i.U(ownerBits)))
      val responseLock = if parameter.loadQueueEntries == 1 || i % 2 == 0 || depth == 1 then None else
        val held = RegInit(false.B)
        val saved = Reg(UInt(slotBits))
        val next = RegInit(0.U(slotBits))
        val selected = held.?(saved, DitDahA1MemoryArbiter.select(responses, next))
        when(port.response.valid & (!port.response.ready | !port.response.bits.last)) { held := true.B; saved := selected }
        when(port.response.valid & port.response.ready & port.response.bits.last) {
          held := false.B
          next := (selected === (depth - 1).U(slotBits)).?(0.U(slotBits),
            (selected + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt)
        }
        Some((held, saved, selected))
      val responseSlot = responseLock.map(_._3)
      for n <- 0 until depth do
        val streaming = if parameter.enableLineRefill then state(n) === 5.U(3) else false.B
        when(responses(n) & responseSlot.map(_ === n.U(slotBits)).getOrElse(true.B)) {
          port.response.valid := true.B
          port.response.bits.data := data(n)
          block.foreach { value =>
            when(streaming) { port.response.bits.data := (value >> (slice.get.asBits ## 0.B(6)).asUInt).asBits.bits(63, 0).asUInt }
          }
          port.response.bits.fault := fault(n)
          port.response.bits.tag := request(n).tag
          terminal.foreach(t => port.response.bits.last := !streaming | (t(n) & finalSlice))
          if parameter.enableLineRefill then
            val end = beat.get(n) === (512 / parameter.axiDataBits - 1).U(3)
            rStreamTake(n) := streaming & port.response.ready & finalSlice & !terminal.get(n) & !end
          when(port.response.ready) {
            state(n) := 0.U(3)
            if parameter.enableLineRefill then
              when(streaming) {
                slice.foreach(s => s := (s + 1.U(sliceBits)).asBits.bits(sliceBits - 1, 0).asUInt)
                state(n) := 5.U(3)
                when(finalSlice) {
                  val end = beat.get(n) === (512 / parameter.axiDataBits - 1).U(3)
                  when(!end) { beat.get(n) := (beat.get(n) + 1.U(3)).asBits.bits(2, 0).asUInt }
                  state(n) := terminal.get(n).?(0.U(3), end.?(6.U(3), 3.U(3)))
                }
              }
          }
        }
      responseLock
    }
    val addressActive = state.map(_ === 2.U(3)).reduce(_ | _)
    val addressSlot = RegInit((depth - 1).U(slotBits))
    val addressNext = (addressSlot === (depth - 1).U(slotBits)).?(0.U(slotBits),
      (addressSlot + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt)
    val state1Any = state.map(_ === 1.U(3)).reduce(_ | _)
    val addressSelected = DitDahA1MemoryArbiter.select(state.map(_ === 1.U(3)), addressNext)
    val addressRequest = DitDahA1MemoryArbiter.selectRequest(request, addressSlot)
    DitDahA1Axi.readAddress(parameter, io.ar.bits, addressRequest, addressSlot)
    io.ar.valid := addressActive
    val arFire = io.ar.valid & io.ar.ready
    val canPromote = !addressActive | arFire
    val portLockedOther = (0 until depth).map { n =>
      (0 until count).map { i =>
        portLocks(i).map { case (held, saved, _) =>
          held & (owner(n) === i.U(ownerBits)) & (saved =/= n.U(slotBits))
        }.getOrElse(false.B)
      }.reduce(_ | _)
    }
    val matches = (0 until depth).map(n => inflight(n) & (io.r.bits.id === n.U(parameter.axiIdBits)))
    val known = matches.reduce(_ | _)
    val rReadySelected = (!known & inflight.reduce(_ | _)) | (0 until depth).map(n =>
      matches(n) & ((waiting(n) & (!line(n) | (!blockBusy & !portLockedOther(n)) | (state(n) === 6.U(3)))) |
        rStreamTake(n))).reduce(_ | _)
    io.r.ready := io.r.valid & rReadySelected
    val unexpected = io.r.valid & io.r.ready & !known
    when(unexpected) { poisoned := true.B }
    val capturedOrdinary = !DitDahA1Memory.device(parameter, captured.address, captured.pbmt.getOrElse(0.U(2)))
    val capturedPermitted = !captured.write & !captured.atomic & capturedOrdinary & DitDahA1Memory.permitted(parameter, captured)
    for n <- 0 until depth do
      val ordinary = !DitDahA1Memory.device(parameter, request(n).address, request(n).pbmt.getOrElse(0.U(2)))
      val permitted = !request(n).write & !request(n).atomic &
        ordinary & DitDahA1Memory.permitted(parameter, request(n))
      when((state(n) === 1.U(3)) & !permitted) {
        data(n) := 0.U(64)
        fault(n) := true.B
        state(n) := 4.U(3)
      }
      when(!poisoned & !unexpected & canPromote & (state(n) === 1.U(3)) & permitted &
        (addressSelected === n.U(slotBits))) {
        addressSlot := n.U(slotBits)
        state(n) := 2.U(3)
      }
      when(arFire & (addressSlot === n.U(slotBits))) { state(n) := 3.U(3) }
      val laneBits = Integer.numberOfTrailingZeros(parameter.axiDataBits / 8)
      val shift = (request(n).address.asBits.bits(laneBits - 1, 0) ## 0.B(3)).asUInt
      when(io.r.valid & io.r.ready & matches(n)) {
        data(n) := DitDahA1Axi.readData(request(n).size, io.r.bits.data, shift)
        fault(n) := fault(n) | poisoned | (io.r.bits.resp =/= 0.U(2)) | !io.r.bits.last
        when(io.r.bits.last) { state(n) := 4.U(3) }
        if parameter.enableLineRefill then
          when(line(n) & ((state(n) === 3.U(3)) | rStreamTake(n))) {
            val nextBeatVal = rStreamTake(n).?((beat.get(n) + 1.U(3)).asBits.bits(2, 0).asUInt, beat.get(n))
            block.foreach(_ := io.r.bits.data)
            slice.foreach(_ := 0.U(sliceBits))
            terminal.get(n) := io.r.bits.last
            data(n) := io.r.bits.data.asBits.bits(63, 0).asUInt
            fault(n) := fault(n) | poisoned | (io.r.bits.resp =/= 0.U(2)) |
              (io.r.bits.last =/= (nextBeatVal === (512 / parameter.axiDataBits - 1).U(3)))
            state(n) := 5.U(3)
          }
          when(state(n) === 6.U(3)) {
            fault(n) := true.B
            data(n) := 0.U(64)
          }
      }
      when(accept & (slot === n.U(slotBits))) {
        request(n) :<= captured
        owner(n) := selected
        fault(n) := false.B
        beat.foreach(_(n) := 0.U(3))
        val fastPromote = !unexpected & canPromote & !state1Any & capturedPermitted
        state(n) := fastPromote.?(2.U(3), 1.U(3))
        when(fastPromote) { addressSlot := n.U(slotBits) }
      }
    when(accept) {
      next := (selected === (count - 1).U(ownerBits)).?(0.U(ownerBits),
        (selected + 1.U(ownerBits)).asBits.bits(ownerBits - 1, 0).asUInt)
    }
    DitDahA1CoreFormal.readQueue(parameter, io, slotBits, portLocks)
