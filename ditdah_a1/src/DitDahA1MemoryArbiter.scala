// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1MemoryArbiterIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val ports = Flipped(Vec(parameter.fabricRequesters, new MemoryPort(parameter)))
  val downstream = Aligned(new MemoryPort(parameter))
  val hartId = Aligned(UInt(4))

@generator
object DitDahA1MemoryArbiter extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1MemoryArbiterIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1MemoryArbiter"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1MemoryArbiterIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val owner = arbitrate(parameter, (0 until parameter.fabricRequesters).map(io.ports(_)), io.downstream)
    io.hartId := 0.U(4)
    for hart <- 1 until parameter.hartCount do
      val scalar = (owner === (2 * hart).U) | (owner === (2 * hart + 1).U)
      val vector = if parameter.hasNativeVectorMemory then owner === (2 * parameter.hartCount + hart).U else false.B
      when(scalar | vector) { io.hartId := hart.U(4) }

  def arbitrate(parameter: DitDahA1Parameter, ports: Seq[Referable[MemoryPort]], down: Referable[MemoryPort],
      enableBypass: Boolean = false)
    (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Referable[UInt] =
    val state = RegInit(0.U(2))
    val count = ports.size
    val bits = 32 - Integer.numberOfLeadingZeros(count - 1)
    val owner = Reg(UInt(bits))
    val next = RegInit(0.U(bits))
    val fetchWait = Option.when(parameter.hasNativeVectorMemory && count == 3)(RegInit(0.U(3)))
    val request = Reg(new MemoryRequest(parameter))
    val idle = state === 0.U(2)
    val valid = (0 until count).map(i => ports(i).request.valid)
    val rrSelected = select(valid, next)
    val anyValid = valid.foldLeft[Referable[Bool]](false.B)(_ | _)
    val selected = if fetchWait.isDefined then
      val fw = fetchWait.get
      val vecPreferFetch = valid(2) & valid(0) & !valid(1) & (fw =/= 7.U(3))
      val chosen = vecPreferFetch.?(2.U(bits), rrSelected)
      when(idle & anyValid) {
        when(chosen === 0.U(bits)) { fw := 0.U(3) }
          .otherwise {
            when(valid(0) & (fw =/= 7.U(3))) { fw := (fw + 1.U(3)).asBits.bits(2, 0).asUInt }
          }
      }
      chosen
    else rrSelected
    val captured = selectRequest(ports.map(_.request.bits), selected)
    val bypass = enableBypass.B & idle & anyValid
    down.request.valid := (state === 1.U(2)) | bypass
    down.request.bits :<= request
    if enableBypass then
      when(bypass) { down.request.bits :<= captured }
    when(idle & anyValid) {
      request :<= captured
      owner := selected
      state := 1.U(2)
    }
    for i <- 0 until count do
      val port = ports(i)
      port.request.ready := idle & (selected === i.U(bits))
      port.response.valid := (state === 2.U(2)) & (owner === i.U(bits)) & down.response.valid
      port.response.bits :<= down.response.bits
    down.response.ready := (state === 2.U(2)) & (0 until count).map { i =>
      (owner === i.U(bits)) & ports(i).response.ready
    }.reduce(_ | _)
    when(down.request.valid & down.request.ready) { state := 2.U(2) }
    when(down.response.valid & down.response.ready & down.response.bits.last) {
      next := (owner === (count - 1).U(bits)).?(0.U(bits), (owner + 1.U(bits)).asBits.bits(bits - 1, 0).asUInt)
      state := 0.U(2)
    }
    if enableBypass then idle.?(selected, owner) else owner

  def dataTranslation(data: Referable[MemoryPort], translation: Referable[MemoryPort], down: Referable[MemoryPort])
    (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val held = RegInit(false.B)
    val owner = Reg(UInt(1))
    // Keep payload mux select purely registered/translation-state driven so late data.request.valid stays off the 150-bit bus mux.
    val translating = held.?(owner === 1.U(1), translation.request.valid)
    val selected = translating.?(1.U(1), 0.U(1))
    down.request.valid := translating.?(translation.request.valid, data.request.valid)
    down.request.bits :<= data.request.bits
    when(translating) { down.request.bits :<= translation.request.bits; down.request.bits.tag := 2.U(8) }
    data.request.ready := !translating & down.request.ready
    translation.request.ready := translating & down.request.ready
    when(down.request.valid & !down.request.ready) { held := true.B; owner := selected }
    when(!down.request.valid) { held := false.B }
    when(down.request.valid & down.request.ready) { held := false.B }
    val translated = down.response.bits.tag === 2.U(8)
    data.response.valid := down.response.valid & !translated
    data.response.bits :<= down.response.bits
    translation.response.valid := down.response.valid & translated
    translation.response.bits :<= down.response.bits
    translation.response.bits.tag := 0.U(8)
    down.response.ready := translated.?(translation.response.ready, data.response.ready)

  def scalarVector(scalar: Referable[MemoryPort], vector: Referable[MemoryPort], down: Referable[MemoryPort])
    (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val held = RegInit(false.B)
    val owner = Reg(UInt(1))
    val vecInFlight = RegInit(false.B)
    val vecTag = Reg(UInt(8))
    // Zero-cycle combinational pass-through for scalar LSU (tags 0,1,3); vector slowMem uses reserved tag 4.
    val vecReqActive = vector.request.valid & !vecInFlight
    val pickVec = held.?(owner === 1.U(1), vecReqActive)
    val selected = pickVec.?(1.U(1), 0.U(1))
    down.request.valid := pickVec.?(vecReqActive, scalar.request.valid)
    down.request.bits :<= scalar.request.bits
    when(pickVec) { down.request.bits :<= vector.request.bits; down.request.bits.tag := 4.U(8) }
    scalar.request.ready := !pickVec & down.request.ready
    vector.request.ready := pickVec & !vecInFlight & down.request.ready
    when(down.request.valid & !down.request.ready) { held := true.B; owner := selected }
    when(!down.request.valid) { held := false.B }
    when(down.request.valid & down.request.ready) { held := false.B }
    when(vector.request.valid & vector.request.ready) { vecInFlight := true.B; vecTag := vector.request.bits.tag }
    val isVecResp = down.response.bits.tag === 4.U(8)
    scalar.response.valid := down.response.valid & !isVecResp
    scalar.response.bits :<= down.response.bits
    vector.response.valid := down.response.valid & isVecResp
    vector.response.bits :<= down.response.bits
    vector.response.bits.tag := vecTag
    down.response.ready := isVecResp.?(vector.response.ready, scalar.response.ready)
    when(vector.response.valid & vector.response.ready & vector.response.bits.last) { vecInFlight := false.B }

  def selectRequest(requests: Seq[Referable[MemoryRequest]], index: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[MemoryRequest] =
    if requests.size == 1 then requests.head else
      val split = Integer.highestOneBit(requests.size - 1)
      val high = index.asBits.bit(Integer.numberOfTrailingZeros(split))
      high.?(selectRequest(requests.drop(split), index), selectRequest(requests.take(split), index))

  def select(valid: Seq[Referable[Bool]], next: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val bits = math.max(1, 32 - Integer.numberOfLeadingZeros(valid.size - 1))
    def first(candidates: Seq[Referable[Bool]], lo: Int, hi: Int): (Referable[Bool], Referable[UInt]) =
      if hi - lo == 1 then (candidates(lo), lo.U(bits)) else
        val mid = (lo + hi) / 2
        val (left, i) = first(candidates, lo, mid)
        val (right, j) = first(candidates, mid, hi)
        (left | right, left.?(i, j))
    val following = valid.indices.map(i => valid(i) & (next <= i.U(bits)))
    val (any, wrapped) = first(valid, 0, valid.size)
    val (found, selected) = first(following, 0, valid.size)
    found.?(selected, any.?(wrapped, 0.U(bits)))
