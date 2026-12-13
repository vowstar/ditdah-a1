// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1LocalInterruptsIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val timeValue = Option.when(parameter.enableCounters)(Aligned(UInt(64)))
  val timeSync = Option.when(parameter.enableCounters)(Aligned(new TimeSyncBundle))
  val timeTickOut = Option.when(parameter.asyncTimeTick)(Aligned(Bool()))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val timeTick = Flipped(Bool())
  val memory = Flipped(new MemoryPort(parameter))
  val interrupts = Aligned(Vec(parameter.hartCount, new InterruptBundle))
  val setSupervisorSoftware = Option.when(parameter.enableAclintSswi)(Aligned(Vec(parameter.hartCount, Bool())))

@generator
object DitDahA1LocalInterrupts extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1LocalInterruptsIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1LocalInterrupts"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateFabric()
    require(parameter.localInterruptBase.nonEmpty, "Local interrupt base is required")
    val io = summon[Interface[DitDahA1LocalInterruptsIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val base = parameter.localInterruptBase.get
    val pending = RegInit(false.B)
    val response = Reg(new MemoryResponse)
    val time = RegInit(0.U(64))
    val timeWritePending = Option.when(parameter.enableCounters)(RegInit(false.B))
    val tickPulse: Referable[Bool] = if parameter.asyncTimeTick then
      val sync0 = RegInit(false.B)
      val sync1 = RegInit(false.B)
      val syncPrev = RegInit(false.B)
      sync0 := io.timeTick
      sync1 := sync0
      syncPrev := sync1
      val pulse = sync1 & !syncPrev
      io.timeTickOut.get := pulse
      pulse
    else io.timeTick
    io.timeValue.foreach(_ := time)
    io.timeSync.foreach { sync =>
      sync.writeValid := timeWritePending.get
      sync.writeData := time
    }
    val software = Seq.fill(parameter.hartCount)(RegInit(false.B))
    val compare = Seq.fill(parameter.hartCount)(RegInit(((BigInt(1) << 64) - 1).U(64)))
    val memory = io.memory
    val request = memory.request.bits
    val accepted = memory.request.valid & memory.request.ready
    val permitted = !request.fetch & !request.atomic
    val write = accepted & permitted & request.write
    val word = (request.size === 2.U(3)) & (!request.write | (request.mask === 15.U(8)))
    val doubleword = (request.size === 3.U(3)) & (!request.write | (request.mask === 255.U(8)))
    val valid = Wire(Bool())
    val data = Wire(UInt(64))
    valid := false.B
    data := 0.U(64)
    memory.request.ready := !pending
    memory.response.valid := pending
    memory.response.bits :<= response
    when(tickPulse) { time := (time + 1.U(64)).asBits.bits(63, 0).asUInt }
    val upperWord = request.address.asBits.bit(2)
    val timerSize = (word & (request.address.asBits.bits(1, 0) === 0.B(2))) |
      (doubleword & (request.address.asBits.bits(2, 0) === 0.B(3)))
    def timerRegister(location: BigInt, reg: Reg[UInt]): Referable[Bool] =
      val hit = timerSize & (request.address.asBits.bits(63, 3) === (location >> 3).B(61))
      val lo = reg.asBits.bits(31, 0)
      val hi = reg.asBits.bits(63, 32)
      val part = request.data.asBits.bits(31, 0)
      when(hit) {
        valid := permitted
        data := word.?((0.B(32) ## upperWord.?(hi, lo)).asUInt, reg)
      }
      when(write & hit) {
        reg := word.?(upperWord.?(part ## lo, hi ## part).asUInt, request.data)
      }
      write & hit
    for hart <- 0 until parameter.hartCount do
      val softwareAccess = (request.address === (base + 4 * hart).U(64)) & word
      timerRegister(base + 0x4000 + 8 * hart, compare(hart))
      io.interrupts(hart).software := software(hart)
      io.interrupts(hart).timer := time >= compare(hart)
      io.interrupts(hart).external := false.B
      when(softwareAccess) { valid := permitted; data := software(hart).?(1.U(64), 0.U(64)) }
      when(write & softwareAccess) { software(hart) := request.data.asBits.bit(0) }
      io.setSupervisorSoftware.foreach { sswi =>
        val sswiAccess = (request.address === (base + 0xc000 + 4 * hart).U(64)) & word
        sswi(hart) := write & sswiAccess & request.data.asBits.bit(0)
        when(sswiAccess) { valid := permitted; data := 0.U(64) }
      }
    val timeWrite = timerRegister(base + 0xbff8, time)
    timeWritePending.foreach(_ := timeWrite)
    when(memory.response.valid & memory.response.ready) { pending := false.B }
    when(accepted) {
      pending := true.B
      response.data := (valid & !request.write).?(data, 0.U(64))
      response.fault := !valid
      response.tag := request.tag
      response.last := true.B
    }
    DitDahA1PlatformFormal.localInterrupts(parameter, io, time, tickPulse, timeWrite)
