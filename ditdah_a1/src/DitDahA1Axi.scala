// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1AxiIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val writeEvent = Option.when(parameter.enableA)(Aligned(new MemoryWriteEvent(parameter)))
  val vectorWriteData = Option.when(parameter.hasNativeVectorMemory)(Flipped(UInt(parameter.vectorMemBits)))
  val vectorWriteMask = Option.when(parameter.hasNativeVectorMemory)(Flipped(UInt(parameter.vectorMemBytes)))
  val vectorReadData = Option.when(parameter.hasNativeVectorMemory)(Aligned(UInt(parameter.vectorMemBits)))
  val fetchLine = Option.when(parameter.wideUncachedFetch)(Aligned(UInt(512)))
  val vectorReadLen = Option.when(parameter.vectorReadBursts)(Flipped(UInt(3)))
  val vectorWriteLen = Option.when(parameter.vectorReadBursts)(Flipped(UInt(3)))
  val vectorWriteBeat = Option.when(parameter.vectorReadBursts)(Flipped(new Decoupled(UInt(parameter.vectorMemBits))))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val hartId = Flipped(UInt(4))
  val memory = Flipped(new MemoryPort(parameter))
  val axi = Aligned(new AxiBundle(parameter.axiParameter))

@generator
object DitDahA1Axi extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1AxiIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Axi"
  def address(parameter: DitDahA1Parameter, channel: Referable[AxiAddress], request: Referable[MemoryRequest],
    id: Referable[UInt])(using Arena, Context, Block, InstanceContext): Unit =
    channel.addr := request.address.asBits.bits(parameter.physicalAddressBits - 1, 0).asUInt
    channel.id := id
    channel.len := 0.U(8)
    channel.size := request.size
    channel.burst := 1.U(2)
    channel.lock := request.atomic
    channel.cache := 0.U(4)
    if parameter.l2CacheBytes != 0 || parameter.enableAxiWriteCombine then
      val scalarSizes = Seq(0, 1, 2, 3, 6)
      val vectorSize = Option.when(parameter.hasNativeVectorMemory)(Integer.numberOfTrailingZeros(parameter.vectorMemBytes))
      for size <- (scalarSizes ++ vectorSize).distinct do
        val bytes = 1 << size
        val selected = (request.size === size.U(3)) & (if scalarSizes.contains(size) then true.B else request.wide.get)
        val cacheable = request.fetch.?(DitDahA1Memory.executable(parameter, request.address, bytes),
          DitDahA1Memory.dataCacheable(parameter, request.address, bytes)) & !request.atomic
        for region <- parameter.memoryRegions.filter(r => !r.device && r.size >= bytes) do
          when(selected & (request.address >= region.base.U(64)) &
            (request.address <= (region.base + region.size - bytes).U(64))) {
            val wrCache = if parameter.enableAxiWriteCombine then 7.U(4) else 6.U(4)
            val ncCache = if parameter.enableAxiWriteCombine then (request.write & !request.atomic).?(3.U(4), 2.U(4)) else 2.U(4)
            channel.cache := cacheable.?(request.write.?(wrCache, 14.U(4)), ncCache)
          }
    request.pbmt.foreach { value =>
      val ncCache = if parameter.enableAxiWriteCombine then (request.write & !request.atomic).?(3.U(4), 2.U(4)) else 2.U(4)
      when(value =/= 0.U(2)) { channel.cache := (value === 1.U(2)).?(ncCache, 0.U(4)) }
    }
    val privileged = if parameter.enableUserMode then request.privileged else true.B
    val nonSecure = parameter.axiNonSecure.B
    channel.prot := (request.fetch.asBits ## nonSecure.asBits ## privileged.asBits).asUInt
    channel.qos := 0.U(4)
    channel.region.foreach(_ := 0.U(parameter.axiParameter.regionBits))

  def lineRead(parameter: DitDahA1Parameter, request: Referable[MemoryRequest])
    (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val client = (if parameter.enableBurstRefill then request.fetch else false.B) |
      (if parameter.enableDataBurstRefill then !request.fetch else false.B)
    client & !request.wide.getOrElse(false.B) & !request.write & !request.atomic & (request.size === 6.U(3))

  def readAddress(parameter: DitDahA1Parameter, channel: Referable[AxiAddress], request: Referable[MemoryRequest],
    id: Referable[UInt])(using Arena, Context, Block, InstanceContext): Unit =
    address(parameter, channel, request, id)
    if parameter.enableLineRefill then
      when(lineRead(parameter, request)) {
        channel.len := (512 / parameter.axiDataBits - 1).U(8)
        channel.size := Integer.numberOfTrailingZeros(parameter.axiDataBits / 8).U(3)
      }

  def readData(size: Referable[UInt], data: Referable[UInt], shift: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val shifted = (data >> shift).asBits.bits(63, 0)
    val result = Wire(UInt(64))
    result := 0.U(64)
    for width <- 0 to 3 do
      when(size === width.U(3)) { result := shifted.bits((8 << width) - 1, 0).asUInt }
    result

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1AxiIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val state = RegInit(0.U(3))
    val request = Reg(new MemoryRequest(parameter))
    val idBits = parameter.axiIdBits
    val hartId = Reg(UInt(idBits))
    val lr = request.atomic & (request.atomicOperation === 2.U(5))
    val sc = request.atomic & (request.atomicOperation === 3.U(5))
    val amo = request.atomic & !lr & !sc
    val data = RegInit(0.U(64))
    val fault = RegInit(false.B)
    val awDone = RegInit(false.B)
    val wDone = RegInit(false.B)
    val line = lineRead(parameter, request)
    val beat = Option.when(parameter.enableLineRefill)(RegInit(0.U(3)))
    val terminal = Option.when(parameter.enableLineRefill)(Reg(Bool()))
    val slices = parameter.axiDataBits / 64
    val sliceBits = math.max(1, Integer.numberOfTrailingZeros(slices))
    val slice = Option.when(parameter.enableLineRefill && slices > 1)(RegInit(0.U(sliceBits)))
    val block = Option.when(slice.isDefined)(Reg(UInt(parameter.axiDataBits)))
    val finalSlice = slice.map(_ === (slices - 1).U(sliceBits)).getOrElse(true.B)
    val aw = io.axi.aw
    val w = io.axi.w
    val b = io.axi.b
    val ar = io.axi.ar
    val r = io.axi.r
    io.memory.request.ready := state === 0.U(3)
    io.memory.response.valid := (state === 4.U(3)) | (if parameter.enableLineRefill then state === 5.U(3) else false.B)
    io.memory.response.bits.data := data
    block.foreach { value =>
      when(state === 5.U(3)) { io.memory.response.bits.data := (value >> (slice.get.asBits ## 0.B(6)).asUInt).asBits.bits(63, 0).asUInt }
    }
    io.memory.response.bits.fault := fault
    io.memory.response.bits.tag := request.tag
    io.memory.response.bits.last := terminal.map(last => (state =/= 5.U(3)) | (last & finalSlice)).getOrElse(true.B)
    address(parameter, aw.bits, request, hartId)
    readAddress(parameter, ar.bits, request, hartId)
    ar.valid := (state === 1.U(3)) & !request.write
    aw.valid := (state === 1.U(3)) & request.write & !awDone
    w.valid := (state === 1.U(3)) & request.write & !wDone
    w.bits.last := true.B
    val laneBits = Integer.numberOfTrailingZeros(parameter.axiDataBits / 8)
    val lane = request.address.asBits.bits(laneBits - 1, 0).asUInt
    val byteShift = (lane.asBits ## 0.B(3)).asUInt
    val update = Wire(UInt(64))
    update := request.data
    if parameter.enableA then
      def operand(value: Referable[UInt]): Referable[UInt] =
        (request.size === 2.U(3)).?((value.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## value.asBits.bits(31, 0)).asUInt, value)
      val left = operand(data)
      val right = operand(request.data)
      val less = request.atomicOperation.asBits.bit(3).?(left < right, left.asBits.asSInt < right.asBits.asSInt)
      update := (left + right).asBits.bits(63, 0).asUInt
      when(request.atomicOperation === 1.U(5)) { update := right }
      when(request.atomicOperation === 4.U(5)) { update := (left.asBits ^ right.asBits).asUInt }
      when(request.atomicOperation === 8.U(5)) { update := (left.asBits | right.asBits).asUInt }
      when(request.atomicOperation === 12.U(5)) { update := (left.asBits & right.asBits).asUInt }
      when(request.atomicOperation.asBits.bit(4)) { update := (less ^ request.atomicOperation.asBits.bit(2)).?(left, right) }
    val writeData = amo.?((request.size === 2.U(3)).?(update.asBits.bits(31, 0).asUInt, update), request.data)
    w.bits.data := (writeData << byteShift).asBits.bits(parameter.axiDataBits - 1, 0).asUInt
    w.bits.strb := (request.mask << lane).asBits.bits(parameter.axiDataBits / 8 - 1, 0).asUInt
    request.wide.foreach { wide =>
      when(wide) {
        w.bits.data := (io.vectorWriteData.get << byteShift).asBits.bits(parameter.axiDataBits - 1, 0).asUInt
        w.bits.strb := (io.vectorWriteMask.get << lane).asBits.bits(parameter.axiDataBits / 8 - 1, 0).asUInt
      }
    }
    val vectorRead = io.vectorReadData.map { port =>
      val value = Reg(UInt(parameter.vectorMemBits))
      port := value
      value
    }
    val fetchLineReg = io.fetchLine.map { port =>
      val value = Reg(UInt(512))
      port := value
      value
    }
    val readValue = readData(request.size, r.bits.data, byteShift)
    r.ready := (state === 2.U(3)) | (if parameter.enableLineRefill then state === 6.U(3) else false.B)
    b.ready := state === 3.U(3)
    when(io.memory.request.valid & io.memory.request.ready) {
      request :<= io.memory.request.bits
      hartId := io.hartId.asBits.bits(idBits - 1, 0).asUInt
      val inputSc = io.memory.request.bits.atomic & (io.memory.request.bits.atomicOperation === 3.U(5))
      request.write := io.memory.request.bits.write & (!io.memory.request.bits.atomic | inputSc)
      awDone := false.B
      wDone := false.B
      fault := false.B
      data := 0.U(64)
      beat.foreach(_ := 0.U(3))
      state := 1.U(3)
      when(inputSc & !io.memory.request.bits.scEligible) { data := 1.U(64); state := 4.U(3) }
      if parameter.enableZicbom then
        when(io.memory.request.bits.cacheOperation === 3.U(2)) { fault := true.B; state := 4.U(3) }
    }
    val awFire = aw.valid & aw.ready
    val wFire = w.valid & w.ready
    val wLastFire = wFire & w.bits.last
    when(awFire) { awDone := true.B }
    when(wLastFire) { wDone := true.B }
    when(r.valid & r.ready) {
      data := readValue
      request.wide.foreach { wide =>
        when(wide) { vectorRead.get := (r.bits.data >> byteShift).asBits.bits(parameter.vectorMemBits - 1, 0).asUInt }
      }
      fetchLineReg.foreach { lineReg =>
        when(request.fetch) { lineReg := r.bits.data }
      }
      val readFault = fault | (r.bits.resp =/= request.atomic.?(1.U(2), 0.U(2))) | (r.bits.id =/= hartId) | !r.bits.last
      fault := readFault
      when(r.bits.last) {
        when(amo & !readFault) { request.write := true.B; state := 1.U(3) }
          .otherwise { state := 4.U(3) }
      }
      if parameter.enableLineRefill then
        when(line & (state === 2.U(3))) {
          block.foreach(_ := r.bits.data)
          slice.foreach(_ := 0.U(sliceBits))
          terminal.get := r.bits.last
          data := r.bits.data.asBits.bits(63, 0).asUInt
          fault := fault | (r.bits.resp =/= 0.U(2)) | (r.bits.id =/= hartId) |
            (r.bits.last =/= (beat.get === (512 / parameter.axiDataBits - 1).U(3)))
          state := 5.U(3)
        }
        when(state === 6.U(3)) {
          fault := true.B
          data := 0.U(64)
          when(r.bits.last) { state := 4.U(3) }
        }
    }
    io.writeEvent.foreach { event =>
      event.valid := b.valid & b.ready & request.write & (b.bits.id === hartId) &
        (b.bits.resp === request.atomic.?(1.U(2), 0.U(2))) & (request.mask =/= 0.U(8))
      event.address := (request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt
      event.mask := (request.mask << request.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
      request.wide.foreach(wide => when(wide) { event.mask := io.vectorWriteMask.get })
    }
    when(b.valid & b.ready) {
      when(amo & (b.bits.resp === 0.U(2)) & (b.bits.id === hartId)) {
        request.write := false.B
        awDone := false.B
        wDone := false.B
        state := 1.U(3)
      }.otherwise {
        fault := (b.bits.resp =/= request.atomic.?(1.U(2), 0.U(2))) | (b.bits.id =/= hartId)
        when(sc) {
          data := (b.bits.resp === 0.U(2)).?(1.U(64), 0.U(64))
          fault := b.bits.resp.asBits.bit(1) | (b.bits.id =/= hartId)
        }
        state := 4.U(3)
      }
    }
    when(io.memory.response.valid & io.memory.response.ready) {
      state := 0.U(3)
      if parameter.enableLineRefill then
        when(state === 5.U(3)) {
          slice.foreach(value => value := (value + 1.U(sliceBits)).asBits.bits(sliceBits - 1, 0).asUInt)
          state := 5.U(3)
          when(finalSlice) {
            beat.get := (beat.get + 1.U(3)).asBits.bits(2, 0).asUInt
            state := terminal.get.?(0.U(3), (beat.get === (512 / parameter.axiDataBits - 1).U(3)).?(6.U(3), 2.U(3)))
          }
        }
    }
    io.vectorWriteBeat.foreach(_.ready := false.B)
    io.vectorReadLen.foreach { len =>
      val wLen = io.vectorWriteLen.get
      val wBeatPort = io.vectorWriteBeat.get
      val latchedReadLen = RegInit(0.U(3))
      val latchedWriteLen = RegInit(0.U(3))
      val wideRead = request.wide.get & !request.write
      val wideWrite = request.wide.get & request.write
      val received = RegInit(0.U(3))
      val wBeat = RegInit(0.U(3))
      val reqIn = io.memory.request.bits
      val inWide = (state === 0.U(3)) & io.memory.request.valid & reqIn.wide.get
      val spanOk = DitDahA1Memory.vectorSpanAllowed(parameter, reqIn, reqIn.write.?(wLen, len))
      val inWideRead = inWide & !reqIn.write & spanOk
      val inWideWrite = inWide & reqIn.write & spanOk
      val inFastFetch = (state === 0.U(3)) & io.memory.request.valid & reqIn.fetch &
        !reqIn.write & !reqIn.atomic & !reqIn.wide.get & !lineRead(parameter, reqIn)
      val fastFetchResp = !request.wide.get & request.fetch & !request.write & !request.atomic & !line
      val inHartId = io.hartId.asBits.bits(idBits - 1, 0).asUInt
      val inLane = reqIn.address.asBits.bits(laneBits - 1, 0).asUInt
      val inByteShift = (inLane.asBits ## 0.B(3)).asUInt
      when(io.memory.request.valid & io.memory.request.ready) {
        latchedReadLen := len
        latchedWriteLen := wLen
      }
      when(inWide & !spanOk) {
        fault := true.B
        wBeat := 1.U(3)
        state := (reqIn.write & (wLen =/= 0.U(3))).?(7.U(3), 4.U(3))
      }
      // Discard trailing beats of a rejected store without driving either AXI write channel.
      when(state === 7.U(3)) {
        wBeatPort.ready := true.B
        when(wBeatPort.valid) {
          wBeat := (wBeat + 1.U(3)).asBits.bits(2, 0).asUInt
          when(wBeat === latchedWriteLen) { state := 4.U(3) }
        }
      }
      when(wideRead) { ar.bits.len := (0.B(5) ## latchedReadLen.asBits).asUInt }
      when(wideWrite) {
        aw.bits.len := (0.B(5) ## latchedWriteLen.asBits).asUInt
        w.bits.last := wBeat === latchedWriteLen
      }
      when(inWideRead) {
        ar.valid := true.B
        readAddress(parameter, ar.bits, reqIn, inHartId)
        ar.bits.len := (0.B(5) ## len.asBits).asUInt
      }
      when(inFastFetch) {
        ar.valid := true.B
        readAddress(parameter, ar.bits, reqIn, inHartId)
      }
      when(inWideWrite) {
        aw.valid := true.B
        address(parameter, aw.bits, reqIn, inHartId)
        aw.bits.len := (0.B(5) ## wLen.asBits).asUInt
        w.valid := true.B
        w.bits.data := (io.vectorWriteData.get << inByteShift).asBits.bits(parameter.axiDataBits - 1, 0).asUInt
        w.bits.strb := (io.vectorWriteMask.get << inLane).asBits.bits(parameter.axiDataBits / 8 - 1, 0).asUInt
        w.bits.last := wLen === 0.U(3)
        wBeat := wFire.?(1.U(3), 0.U(3))
      }
      when(ar.valid & ar.ready) { received := 0.U(3) }
      val sendingWrite = (state === 1.U(3)) & wideWrite & !wDone
      when(sendingWrite & wFire) {
        wBeat := (wBeat + 1.U(3)).asBits.bits(2, 0).asUInt
      }
      when(sendingWrite & (wBeat =/= 0.U(3))) {
        w.valid := wBeatPort.valid
        w.bits.data := wBeatPort.bits
        w.bits.strb := ((BigInt(1) << (parameter.axiDataBits / 8)) - 1).U(parameter.axiDataBits / 8)
        wBeatPort.ready := w.ready
        io.writeEvent.foreach { event =>
          val axiSizeLog = Integer.numberOfTrailingZeros(parameter.axiDataBits / 8)
          val beatOffset = (0.B(61 - axiSizeLog) ## wBeat.asBits ## 0.B(axiSizeLog)).asUInt
          event.valid := wFire
          event.address := ((request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt + beatOffset).asBits.bits(63, 0).asUInt
          event.mask := ((BigInt(1) << (parameter.memoryPortBits / 8)) - 1).U(parameter.memoryPortBits / 8)
        }
      }
      when(wideRead & (state === 2.U(3))) {
        io.vectorReadData.get := (r.bits.data >> byteShift).asBits.bits(parameter.vectorMemBits - 1, 0).asUInt
        io.memory.response.valid := r.valid
        io.memory.response.bits.last := r.bits.last
        io.memory.response.bits.fault := (r.bits.id =/= hartId) | (r.bits.resp =/= 0.U(2)) |
          (r.bits.last =/= (received === latchedReadLen))
        r.ready := io.memory.response.ready
        when(r.valid & r.ready) {
          received := (received + 1.U(3)).asBits.bits(2, 0).asUInt
          state := r.bits.last.?(0.U(3), 2.U(3))
        }
      }
      when(fastFetchResp & (state === 2.U(3))) {
        io.fetchLine.foreach(_ := r.bits.data)
        io.memory.response.valid := r.valid
        io.memory.response.bits.data := readValue
        io.memory.response.bits.last := true.B
        io.memory.response.bits.fault := (r.bits.resp =/= 0.U(2)) | (r.bits.id =/= hartId) | !r.bits.last
        r.ready := io.memory.response.ready
        when(r.valid & r.ready & r.bits.last) { state := 0.U(3) }
      }
      when(wideWrite & (state === 3.U(3))) {
        io.memory.response.valid := b.valid
        io.memory.response.bits.last := true.B
        io.memory.response.bits.fault := (b.bits.resp =/= 0.U(2)) | (b.bits.id =/= hartId)
        b.ready := io.memory.response.ready
        when(b.valid & b.ready) { state := 0.U(3) }
      }
    }
    // Completed flags belong to the registered request only. A bypassed write starts with both clear.
    val issuing = state === 1.U(3)
    when(ar.valid & ar.ready) { state := 2.U(3) }
    when(((issuing & awDone) | awFire) & ((issuing & wDone) | wLastFire)) {
      state := 3.U(3)
    }

    DitDahA1Formal.assume(parameter):
      val (upReqBits, upReqWidth) = DitDahA1Formal.packMemoryRequest(parameter, io.memory.request.bits)
      val prevUpStall = RegInit(false.B)
      val prevUpBits = Reg(Bits(upReqWidth))
      prevUpStall := io.memory.request.valid & !io.memory.request.ready
      prevUpBits := upReqBits
      DitDahA1Formal.assumeActive(!prevUpStall | io.memory.request.valid, "axi_assume_mem_req_valid_stable")
      DitDahA1Formal.assumeActive(!prevUpStall | (upReqBits === prevUpBits), "axi_assume_mem_req_bits_stable")
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(io.memory.request.ready === (state === 0.U(3)), "axi_mem_req_ready_idle_only")
      DitDahA1Formal.assertActive(!(ar.valid & aw.valid), "axi_ar_aw_mutually_exclusive")
      DitDahA1Formal.assertActive(!(ar.valid & w.valid), "axi_ar_w_mutually_exclusive")
      DitDahA1Formal.assertActive(!ar.valid | (ar.bits.burst === 1.U(2)), "axi_ar_burst_incr")
      DitDahA1Formal.assertActive(!aw.valid | (aw.bits.burst === 1.U(2)), "axi_aw_burst_incr")
      DitDahA1Formal.assertActive(b.ready === (state === 3.U(3)), "axi_b_ready_wait_write_only")
      if !parameter.enableLineRefill then
        DitDahA1Formal.assertActive(r.ready === (state === 2.U(3)), "axi_r_ready_wait_read_only")
      else
        DitDahA1Formal.assertActive(r.ready === ((state === 2.U(3)) | (state === 6.U(3))), "axi_r_ready_wait_read_or_drain")
      if !parameter.vectorReadBursts then
        DitDahA1Formal.assertActive(!w.valid | w.bits.last, "axi_scalar_w_always_last")
      val arPay = ar.bits.addr.asBits ## ar.bits.id.asBits ## ar.bits.len.asBits ##
        ar.bits.size.asBits ## ar.bits.burst.asBits ## ar.bits.lock.asBits ##
        ar.bits.cache.asBits ## ar.bits.prot.asBits ## ar.bits.qos.asBits
      val awPay = aw.bits.addr.asBits ## aw.bits.id.asBits ## aw.bits.len.asBits ##
        aw.bits.size.asBits ## aw.bits.burst.asBits ## aw.bits.lock.asBits ##
        aw.bits.cache.asBits ## aw.bits.prot.asBits ## aw.bits.qos.asBits
      val wPay = w.bits.data.asBits ## w.bits.strb.asBits ## w.bits.last.asBits
      val respPay = io.memory.response.bits.data.asBits ## io.memory.response.bits.tag.asBits ##
        io.memory.response.bits.fault.asBits ## io.memory.response.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(ar.valid, ar.ready, arPay, arPay.width, "axi_ar_stable")
      DitDahA1Formal.assertDecoupledStable(aw.valid, aw.ready, awPay, awPay.width, "axi_aw_stable")
      DitDahA1Formal.assertDecoupledStable(w.valid, w.ready, wPay, wPay.width, "axi_w_stable")
      if !parameter.vectorReadBursts then
        DitDahA1Formal.assertDecoupledStable(io.memory.response.valid, io.memory.response.ready, respPay, respPay.width, "axi_mem_resp_stable")
      // Failed SC without eligibility returns 1 immediately without touching AXI channels.
      val scIneligible = io.memory.request.valid & io.memory.request.ready &
        io.memory.request.bits.atomic & (io.memory.request.bits.atomicOperation === 3.U(5)) &
        !io.memory.request.bits.scEligible &
        (if parameter.enableZicbom then io.memory.request.bits.cacheOperation =/= 3.U(2) else true.B)
      val prevScIneligible = RegInit(false.B)
      prevScIneligible := scIneligible
      DitDahA1Formal.assertActive(
        !prevScIneligible | ((state === 4.U(3)) & io.memory.response.valid & !io.memory.response.bits.fault &
          (io.memory.response.bits.data === 1.U(64)) & !ar.valid & !aw.valid & !w.valid),
        "axi_sc_ineligible_local_fail"
      )
    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(ar.valid & ar.ready, "axi_cover_ar_fire")
      DitDahA1Formal.coverActive(aw.valid & aw.ready, "axi_cover_aw_fire")
      DitDahA1Formal.coverActive(b.valid & b.ready, "axi_cover_b_fire")
      DitDahA1Formal.coverActive(r.valid & r.ready & r.bits.last, "axi_cover_r_last_fire")
      DitDahA1Formal.coverActive(
        io.memory.response.valid & io.memory.response.ready & !io.memory.response.bits.fault,
        "axi_cover_resp_ok"
      )
      DitDahA1Formal.coverActive(
        io.memory.response.valid & io.memory.response.ready & io.memory.response.bits.fault,
        "axi_cover_resp_fault"
      )
      if parameter.enableA then
        DitDahA1Formal.coverActive(ar.valid & ar.ready & ar.bits.lock, "axi_cover_exclusive_ar")
