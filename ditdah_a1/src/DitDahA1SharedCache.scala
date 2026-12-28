// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1SharedCacheIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val maintenance = Option.when(parameter.enableZicbom)(Flipped(new Decoupled(UInt(64))))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val upstream = Flipped(new AxiBundle(parameter.axiParameter))
  val downstream = Aligned(new AxiBundle(parameter.axiParameter))
  val idle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))
  val flushReq = Option.when(parameter.enablePowerControl)(Flipped(Bool()))
  val flushDone = Option.when(parameter.enablePowerControl)(Aligned(Bool()))

@generator
object DitDahA1SharedCache extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1SharedCacheIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1SharedCache"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateSharedCache()
    require(parameter.l2CacheBytes != 0, "Shared cache requires nonzero capacity")
    val io = summon[Interface[DitDahA1SharedCacheIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val up = io.upstream
    val down = io.downstream
    val capacityBits = Integer.numberOfTrailingZeros(parameter.l2CacheBytes)
    val beatBits = Integer.numberOfTrailingZeros(parameter.axiDataBits / 8)
    val rowBits = capacityBits - beatBits
    val rows = parameter.l2CacheBytes / (parameter.axiDataBits / 8)
    val sectors = 64 / (parameter.axiDataBits / 8)
    val state = RegInit(0.U(3))
    val address = Reg(new AxiAddress(parameter.axiParameter))
    val beat = RegInit(0.U(8))
    val failed = RegInit(false.B)
    val valid = RegInit(0.B(rows))
    val writing = RegInit(false.B)
    val awDone = RegInit(false.B)
    val wDone = RegInit(false.B)
    val idle = state === 0.U(3)
    val readAccepted = up.ar.valid & up.ar.ready
    val writeAccepted = up.aw.valid & up.aw.ready
    val dataAccepted = up.w.valid & up.w.ready
    val set = address.addr.asBits.bits(capacityBits - 1, 6).asUInt
    val row = address.addr.asBits.bits(capacityBits - 1, beatBits).asUInt
    val tag = address.addr.asBits.bits(parameter.physicalAddressBits - 1, capacityBits).asUInt
    val shift = if beatBits == 6 then set else (set.asBits ## 0.B(6 - beatBits)).asUInt
    val lineMask = (((1 << sectors) - 1).U(rows) << shift).asBits.bits(rows - 1, 0)
    val rowMask = (1.U(rows) << row).asBits.bits(rows - 1, 0)
    val requested = (address.len === 0.U(8)).?(rowMask, lineMask)
    val aligned = Wire(Bool())
    val permitted = Wire(Bool())
    aligned := false.B
    permitted := false.B
    for size <- 0 to beatBits do
      when(address.size === size.U(3)) {
        aligned := (if size == 0 then true.B else address.addr.asBits.bits(size - 1, 0) === 0.B(size))
        for region <- parameter.memoryRegions.filter(r => !r.device && r.size >= (1 << size)) do
          val permission = address.prot.asBits.bit(2).?(region.executable.B, (region.readable && region.dataCacheable).B)
          val end = (address.len === 0.U(8)).?((region.base + region.size - (1 << size)).U(64),
            (region.base + region.size - region.size.min(BigInt(64))).U(64))
          val span = (address.len === 0.U(8)) | (region.size >= 64).B
          when(permission & span & (address.addr >= region.base.U(64)) & (address.addr <= end)) { permitted := true.B }
      }
    val scalar = (address.len === 0.U(8)) & (address.size <= beatBits.U(3)) & aligned
    val line = (address.len === (sectors - 1).U(8)) & (address.size === beatBits.U(3)) &
      (address.addr.asBits.bits(5, 0) === 0.B(6))
    val cacheable = !address.lock & address.cache.asBits.bit(1) &
      (address.cache.asBits.bit(2) | address.cache.asBits.bit(3)) &
      (address.burst === 1.U(2)) & (scalar | line) & permitted
    val allocate = cacheable & address.cache.asBits.bit(2) & (address.size === beatBits.U(3))
    val responseAccepted = (state === 3.U(3)) & down.r.valid & up.r.ready
    val responseFault = (down.r.bits.id =/= address.id) | (down.r.bits.resp =/= 0.U(2)) |
      (down.r.bits.last =/= (beat === address.len))
    val publish = responseAccepted & down.r.bits.last & !failed & !responseFault & allocate
    val readNext = (state === 4.U(3)) & up.r.ready & (beat =/= address.len)
    val currentRow = (row + beat).asBits.bits(rowBits - 1, 0).asUInt
    val readRow = readAccepted.?(up.ar.bits.addr.asBits.bits(capacityBits - 1, beatBits).asUInt,
      readNext.?((currentRow + 1.U(1)).asBits.bits(rowBits - 1, 0).asUInt, currentRow))
    val data = StorageArray("sharedData", rows, parameter.axiDataBits, readRow,
      currentRow, down.r.bits.data, responseAccepted & allocate & !failed & !responseFault,
      readAccepted | (state === 1.U(3)) | (state === 4.U(3)), io.clock)
    val storedTag = StorageArray("sharedTags", parameter.l2CacheBytes / 64, parameter.physicalAddressBits - capacityBits,
      up.ar.bits.addr.asBits.bits(capacityBits - 1, 6).asUInt, set, tag, publish, readAccepted, io.clock)
    val sameTag = storedTag === tag
    val sectorsValid = (valid & requested) === requested
    val hit = cacheable & sameTag & sectorsValid
    val maintaining = io.maintenance.map(_.valid).getOrElse(false.B)
    val awLock = RegInit(false.B)
    val wLock = RegInit(false.B)
    val allowWrite = !maintaining | writing | awLock | wLock
    val fastNative = parameter.hasNativeVectorMemory && sectors == 1
    val fastArLockReg = Option.when(fastNative)(RegInit(false.B))
    val fastArLock: Referable[Bool] = fastArLockReg.getOrElse(false.B)
    val fastBurstRaw = fastNative.B & idle & !writing & !up.aw.valid & !up.w.valid & !maintaining & (up.ar.bits.len =/= 0.U(8))
    val fastBurst = fastArLock | fastBurstRaw
    val fastHit = fastNative.B & (state === 1.U(3)) & hit & (address.len === 0.U(8))
    up.ar.ready := (fastArLock | (idle & !writing & !up.aw.valid & !up.w.valid & !maintaining)) & (!fastBurst | down.ar.ready)
    down.ar.valid := (state === 2.U(3)) | (fastBurst & up.ar.valid)
    down.ar.bits :<= fastBurst.?(up.ar.bits, address)
    fastArLockReg.foreach { r =>
      when(fastBurst & up.ar.valid) {
        r := !down.ar.ready
      }.otherwise {
        r := false.B
      }
    }
    up.r.valid := (state === 4.U(3)) | fastHit | ((state === 3.U(3)) & down.r.valid)
    up.r.bits :<= down.r.bits
    when((state === 4.U(3)) | fastHit) {
      up.r.bits.data := data
      up.r.bits.id := address.id
      up.r.bits.resp := 0.U(2)
      up.r.bits.last := beat === address.len
    }
    down.r.ready := (state === 3.U(3)) & up.r.ready
    down.aw.valid := up.aw.valid & idle & !awDone & allowWrite & !fastArLock
    down.aw.bits :<= up.aw.bits
    up.aw.ready := down.aw.ready & idle & !awDone & allowWrite & !fastArLock
    when(down.aw.valid) { awLock := !down.aw.ready }.otherwise { awLock := false.B }
    down.w.valid := up.w.valid & idle & !wDone & allowWrite & !fastArLock
    down.w.bits :<= up.w.bits
    up.w.ready := down.w.ready & idle & !wDone & allowWrite & !fastArLock
    when(down.w.valid) { wLock := !down.w.ready }.otherwise { wLock := false.B }
    up.b.valid := down.b.valid & awDone & wDone
    up.b.bits :<= down.b.bits
    down.b.ready := up.b.ready & awDone & wDone
    when(readAccepted) { address :<= up.ar.bits; beat := 0.U(8); failed := false.B; state := fastBurst.?(3.U(3), 1.U(3)) }
    when(state === 1.U(3)) {
      state := fastHit.?(up.r.ready.?(0.U(3), 4.U(3)), hit.?(4.U(3), 2.U(3)))
      val replace = !sameTag | (line & !sectorsValid)
      when((allocate & replace) | address.lock) { valid := valid & ~lineMask }
    }
    when(down.ar.valid & down.ar.ready & (state === 2.U(3))) { state := 3.U(3) }
    when(responseAccepted) {
      beat := (beat + 1.U(1)).asBits.bits(7, 0).asUInt
      failed := failed | responseFault
      when(publish) { valid := valid | requested }
      when(down.r.bits.last) { state := 0.U(3) }
    }
    when((state === 4.U(3)) & up.r.ready) {
      beat := (beat + 1.U(1)).asBits.bits(7, 0).asUInt
      when(beat === address.len) { state := 0.U(3) }
    }
    when(writeAccepted) {
      writing := true.B; awDone := true.B
      val addrLow = up.aw.bits.addr.asBits.bits(capacityBits - 1, 0).asUInt
      val wrAligned = Wire(Bool())
      wrAligned := false.B
      for sz <- 0 to beatBits do
        when(up.aw.bits.size === sz.U(3)) {
          wrAligned := (if sz == 0 then true.B else up.aw.bits.addr.asBits.bits(sz - 1, 0) === 0.B(sz))
        }
      val burstMask = (0 until 8).map { k =>
        val stepOffset = Wire(UInt(capacityBits))
        stepOffset := k.U(capacityBits)
        for sz <- 1 to beatBits do
          when(up.aw.bits.size === sz.U(3)) { stepOffset := (k << sz).U(capacityBits) }
        val beatAddr = (addrLow + stepOffset).asBits.bits(capacityBits - 1, 0)
        val beatSet = beatAddr.bits(capacityBits - 1, 6).asUInt
        val beatShift = if beatBits == 6 then beatSet else (beatSet.asBits ## 0.B(6 - beatBits)).asUInt
        val beatLineMask = (((1 << sectors) - 1).U(rows) << beatShift).asBits.bits(rows - 1, 0)
        (k.U(8) <= up.aw.bits.len).?(beatLineMask, 0.B(rows))
      }.reduce(_ | _)
      val okBurst = (up.aw.bits.burst === 1.U(2)) & wrAligned & (up.aw.bits.len <= 7.U(8))
      valid := okBurst.?(valid & ~burstMask, 0.B(rows))
    }
    when(dataAccepted) { writing := true.B; when(up.w.bits.last) { wDone := true.B } }
    when(up.b.valid & up.b.ready) { writing := false.B; awDone := false.B; wDone := false.B }
    io.maintenance.foreach { port =>
      port.ready := idle & !writing & !fastArLock & !awLock & !wLock
      val set = port.bits.asBits.bits(capacityBits - 1, 6).asUInt
      val shift = if beatBits == 6 then set else (set.asBits ## 0.B(6 - beatBits)).asUInt
      val mask = (((1 << sectors) - 1).U(rows) << shift).asBits.bits(rows - 1, 0)
      when(port.valid & port.ready) { valid := valid & ~mask }
    }
    io.idle.foreach { l2Idle =>
      val isIdle = idle & !writing & !fastArLock & !awLock & !wLock & !maintaining &
        !up.ar.valid & !up.aw.valid & !up.w.valid
      l2Idle := isIdle
      val flDone = RegInit(false.B)
      val flReq = io.flushReq.get
      when(!flReq) {
        flDone := false.B
      }.otherwise {
        when(!flDone & isIdle) {
          valid := 0.B(rows)
          flDone := true.B
        }
      }
      io.flushDone.get := flDone
    }
    DitDahA1InterconnectFormal.sharedCache(parameter, io, valid)
