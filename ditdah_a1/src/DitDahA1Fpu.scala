// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class FloatingRequest extends Bundle:
  val instruction = Aligned(UInt(32))
  val a = Aligned(UInt(64))
  val b = Aligned(UInt(64))
  val c = Aligned(UInt(64))
  val roundingMode = Aligned(UInt(3))
class FloatingResult extends Bundle:
  val value = Aligned(UInt(64))
  val flags = Aligned(UInt(5))
class DitDahA1FpuIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val input = Flipped(new Decoupled(new FloatingRequest))
  val output = Aligned(new Decoupled(new FloatingResult))

class DitDahA1FloatFormatIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val request = Flipped(new FloatingRequest)
  val divideValid = Flipped(Bool())
  val arithmeticValid = Flipped(Bool())
  val conversionValid = Flipped(Bool())
  val immediate = Aligned(new FloatingResult)
  val arithmetic = Aligned(new FloatingResult)
  val conversion = Aligned(new FloatingResult)
  val division = Aligned(new FloatingResult)
  val arithmeticDone = Aligned(Bool())
  val conversionDone = Aligned(Bool())
  val divideDone = Aligned(Bool())
  val divideReady = Aligned(Bool())

private class ScalarFloat(parameter: DitDahA1Parameter, io: Interface[DitDahA1FloatFormatIO], w: Int)
    (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope) extends FloatingPoint:
  val fmt = format(w)
  val flen = parameter.floatingPointBits
  val half = parameter.enableZfhmin || parameter.enableZfh
  val bf = parameter.enableZfbfmin
  val zfa = parameter.enableZfa.B
  val req = io.request
  val ins = req.instruction
  val mode = req.roundingMode
  val op = part(ins, 31, 27)
  val rs2 = part(ins, 24, 20)
  val sub = part(ins, 14, 12)
  val isHalf = part(ins, 26, 25) === 2.U(2)
  def box(x: Word, width: Int): Word =
    pad(if width == flen then x else cat(ones(flen - width), x), 64)
  def extend(x: Word, width: Int): Word =
    cat(bit(x, width - 1).?(ones(64 - width), 0.U(64 - width)), low(x, width))
  def operand(x: Word, fp: Format): Word =
    if fp.w == flen then low(x, fp.w)
    else (part(x, flen - 1, fp.w) === ones(flen - fp.w)).?(low(x, fp.w), fp.qnan)
  val a = operand(req.a, fmt)
  val b = operand(req.b, fmt)
  val c = operand(req.c, fmt)
  val ar = fmt.unpack(a)
  val br = fmt.unpack(b)
  val fusedOp = !(low(ins, 7) === 83.U(7))
  val add = !fusedOp & (op <= 1.U(5))
  val mul = !fusedOp & (op === 2.U(5))
  val sign = fmt.sign(a) ^ fmt.sign(b)
  val multiplier = add.?(fmt.one, b)
  val addend = add.?(b, mul.?(shift(sign.asBits.asUInt, w - 1), c))
  val control = fusedOp.?(part(ins, 3, 2), bits(false.B, add & bit(op, 0)))
  val product = fused(fmt, ar, fmt.unpack(multiplier), fmt.unpack(addend), control, mode, true.B, false)
  val pipeline = RegInit(0.U(3))
  pipeline := cat(low(pipeline, 2), io.arithmeticValid.asBits.asUInt)
  io.arithmeticDone := bit(pipeline, 2)
  io.arithmetic.value := box(product.value, w)
  io.arithmetic.flags := product.flags

  val (quotient, idle) = divide(fmt, ar, br, op === 11.U(5), mode, io.divideValid, false)
  val dividing = RegInit(false.B)
  dividing := io.divideValid | (dividing & !idle)
  io.divideReady := idle
  io.divideDone := dividing & idle
  io.division.value := box(quotient.value, w)
  io.division.flags := quotient.flags

  def immediate(fp: Format): Word =
    val index = part(ins, 19, 15)
    val powers = Seq(0, fp.min, -16, -15, -8, -7, -4, -3) ++
      (0 until 15).map(i => i / 4 - 2) ++ Seq(2, 3, 4, 7, 8, 15, 16)
    powers.indices.foldLeft((index === 30.U(5)).?(fp.infinity.U(fp.w), fp.qnan)) { (acc, i) =>
      val fraction = if i >= 8 && i <= 22 then i % 4 else 0
      val k = powers(i) + fp.bias
      val magnitude = if k <= 0 then BigInt(1) << (fp.f + k - 1)
        else (BigInt(k * 4 + fraction) << (fp.f - 2))
      val value = if i == 0 then magnitude.setBit(fp.w - 1) else magnitude
      (index === i.U(5)).?(value.U(fp.w), acc)
    }

  val cmp = new fmt.Compare(a, b)
  val signaling = (op === 20.U(5)) & !(sub === 2.U(3)) & !(zfa & bit(sub, 2))
  val compare = (sub === 2.U(3)).?(cmp.equal, cmp.less | (!bit(sub, 0) & cmp.equal))
  val inject = bit(sub, 1).?(sign, fmt.sign(b) ^ bit(sub, 0))
  val minMax = cmp.extrema(bit(sub, 0), zfa & bit(sub, 1))
  val shortMove = (half || bf).B & isHalf
  val move = shortMove.?(extend(req.a, 16), if w == 32 then extend(req.a, 32) else req.a)
  val literal = (half.B & isHalf).?(box(immediate(format(16)), 16), box(immediate(fmt), w))
  val moveIn = (zfa & (rs2 === 1.U(5))).?(literal, shortMove.?(box(low(req.a, 16), 16), box(low(req.a, w), w)))
  io.immediate.value := (op === 20.U(5)).?(pad(compare.asBits.asUInt, 64),
    (op === 28.U(5)).?(bit(sub, 0).?(pad(fmt.classify(a), 64), move),
    (op === 30.U(5)).?(moveIn, box((op === 4.U(5)).?(cat(inject.asBits.asUInt, low(a, w - 1)),
      (op === 5.U(5)).?(minMax, 0.U(w))), w))))
  io.immediate.flags := shift((((op === 5.U(5)) | (op === 20.U(5))) &
    (cmp.invalid | (cmp.unordered & signaling))).asBits.asUInt, 4)

  val take = io.conversionValid
  val done = RegInit(false.B)
  done := take
  io.conversionDone := done
  val cv = enabled(a, w, take)
  val src = ar.pipe(fmt.p, take)
  val rm = enabled(mode, 3, take)
  val kind = enabled(op, 5, take)
  val spec = enabled(part(ins, 26, 20), 7, take)
  val narrow = part(spec, 6, 5) === 2.U(2)
  val modulo = zfa & (w == 64).B & (low(spec, 5) === 8.U(5))
  val integral = zfa & (part(spec, 4, 1) === 2.U(4)) & (if w == 16 then narrow else !bit(spec, 6))
  val word = fmt.toInt(src, 32, !bit(spec, 0), modulo.?(1.U(3), rm))
  val long = fmt.toInt(src, 64, !bit(spec, 0), rm)
  val intResult = long.select(bit(spec, 1), Result(extend(word.value, 32), word.flags))
  val integer = bit(ins, 21).?(req.a, bit(ins, 20).?(pad(low(req.a, 32), 64), extend(req.a, 32)))
  val from = fmt.fromInt(integer, 64, !bit(ins, 20)).pipe(64, take)
  val converted = fmt.convert(from, 64, rm)
  def boxed(r: Result, width: Int) = Result(box(r.value, width), r.flags)
  def cast(source: Format): Result =
    val raw = source.unpack(operand(req.a, source)).pipe(source.p, take)
    boxed(fmt.convert(raw, source.p, rm), w)

  def formatResult: Result =
    val cross = if flen == 64 && w != 16 then cast(format(96 - w)) else Result(box(0.U(w), w), 0.U(5))
    val rounded = if !parameter.enableZfa then cross else
      // Round in the original encoding. A carry out of the fraction
      // increments the exponent, and inputs below one choose zero or one.
      val whole = src.exponent >= exp(fmt.f)
      val small = src.exponent < exp(0)
      val distance = low(exp(fmt.f) - src.exponent, 6)
      val unit = low(1.U(w - 1) << distance, w - 1)
      val keep = low(ones(w - 1) << distance, w - 1)
      val base = (low(cv, w - 1).asBits & keep.asBits).asUInt
      val aligned = jam(shift(src.sig, 2), fmt.p + 2, pad(distance, 13))
      val inc = increment(rm, src.sign, aligned)
      val magnitude = inc.?(low(base + unit, w - 1), base)
      val halfway = src.exponent === exp(-1)
      val up = (directed(rm, src.sign) & !src.zero) | (halfway &
        ((rm === 4.U(3)) | ((rm === 0.U(3)) & any(fmt.frac(cv), fmt.f))))
      val smallMag = up.?(low(fmt.one, w - 1), 0.U(w - 1))
      val signed = cat(src.sign.asBits.asUInt, small.?(smallMag, magnitude))
      val value = src.nan.?(fmt.qnan, whole.?(cv, signed))
      val nx = bit(spec, 0) & !whole & !src.zero & (small | any(low(aligned, 2), 2))
      Result(box(value, w), cat(src.snan.asBits.asUInt, 0.U(3), nx.asBits.asUInt)).select(integral, cross)
    val binary = if !half || w == 16 then rounded else
      val h = format(16)
      val widen = cast(h).select(low(spec, 5) === 2.U(5), rounded)
      boxed(h.convert(src, fmt.p, rm), 16).select(narrow, widen)
    if !bf || w != 32 then binary else
      val bfloat = new Format(16, 8)
      val widen = cast(bfloat).select(spec === 6.U(7), binary)
      boxed(bfloat.convert(src, fmt.p, rm), 16).select(spec === 72.U(7), widen)

  def modular: Word =
    val left = low(src.exponent - exp(fmt.f), 13)
    val right = low(exp(fmt.f) - src.exponent, 13)
    val mag = (src.exponent >= exp(fmt.f)).?(low(src.sig << low(left, 5), 32),
      pad(src.sig >> low(right, 6), 32))
    val valid = !src.special & (src.exponent >= exp(0)) & (src.exponent < exp(fmt.f + 32))
    valid.?(extend(src.sign.?(neg(mag, 32), mag), 32), 0.U(64))

  val integerOut = if w == 64 && parameter.enableZfa then
    Result(modulo.?(modular, intResult.value), intResult.flags) else intResult
  val conversion = integerOut.select(kind === 24.U(5), boxed(converted, w).select(kind === 26.U(5), formatResult))
  io.conversion.value := conversion.value
  io.conversion.flags := conversion.flags

@generator
object DitDahA1Float16 extends Generator[DitDahA1Parameter, DitDahA1NoLayers, DitDahA1FloatFormatIO, DitDahA1NoProbe]:
  override def moduleName(parameter: DitDahA1Parameter) = "DitDahA1Float16"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1FloatFormatIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    new ScalarFloat(parameter, io, 16)
    ()

@generator
object DitDahA1Float32 extends Generator[DitDahA1Parameter, DitDahA1NoLayers, DitDahA1FloatFormatIO, DitDahA1NoProbe]:
  override def moduleName(parameter: DitDahA1Parameter) = "DitDahA1Float32"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1FloatFormatIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    new ScalarFloat(parameter, io, 32)
    ()

@generator
object DitDahA1Float64 extends Generator[DitDahA1Parameter, DitDahA1NoLayers, DitDahA1FloatFormatIO, DitDahA1NoProbe]:
  override def moduleName(parameter: DitDahA1Parameter) = "DitDahA1Float64"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1FloatFormatIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    new ScalarFloat(parameter, io, 64)
    ()

@generator
object DitDahA1Fpu extends Generator[DitDahA1Parameter, DitDahA1NoLayers, DitDahA1FpuIO, DitDahA1NoProbe]:
  override def moduleName(parameter: DitDahA1Parameter) = "DitDahA1Fpu"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1FpuIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val busy = RegInit(false.B)
    val valid = RegInit(false.B)
    val value = Reg(UInt(64))
    val flags = Reg(UInt(5))
    val input = io.input.bits
    val ins = input.instruction.asBits
    val op = ins.bits(31, 27).asUInt
    val rs2 = ins.bits(24, 20).asUInt
    val regular = ins.bits(6, 0) === 83.B(7)
    val half = ins.bits(26, 25) === 2.B(2)
    val cross = regular & (op === 8.U(5)) & ((rs2 <= 1.U(5)) | (rs2 === 8.U(5)))
    val move = regular & ((op === 30.U(5)) | ((op === 28.U(5)) & (ins.bits(14, 12) === 0.B(3))))
    val halfPrecision = parameter.enableZfh.B & half & !cross & !move
    val doublePrecision = (ins.bits(26, 25) === 1.B(2)) |
      ((parameter.enableZfhmin || parameter.enableZfh).B & half & cross & (rs2 === 1.U(5)))
    val division = regular & ((op === 3.U(5)) | (op === 11.U(5)))
    val supported = (parameter.floatingPointBits == 64).B | !doublePrecision
    val arithmetic = supported & (!regular | (op <= 2.U(5)))
    val conversion = supported & regular & ((op === 8.U(5)) | (op === 24.U(5)) | (op === 26.U(5)))
    val ready = Wire(Bool())
    ready := false.B
    io.input.ready := !busy & !valid & (!division | ready)
    val accept = io.input.valid & io.input.ready
    io.output.valid := valid
    io.output.bits.value := value
    io.output.bits.flags := flags
    when(valid & io.output.ready) { valid := false.B }
    when(accept) {
      value := 0.U(64)
      flags := 0.U(5)
      busy := division | arithmetic | conversion
      valid := !(division | arithmetic | conversion)
    }
    def connect(unit: Instance[DitDahA1FloatFormatIO, DitDahA1NoProbe], selected: Referable[Bool]): Unit =
      val port = unit.io
      port.clock := io.clock
      port.reset := io.reset
      port.request.instruction := input.instruction
      port.request.a := input.a
      port.request.b := input.b
      port.request.c := input.c
      port.request.roundingMode := input.roundingMode
      port.divideValid := accept & selected & division
      port.arithmeticValid := accept & selected & arithmetic
      port.conversionValid := accept & selected & conversion
      when(selected) { ready := port.divideReady }
      when(accept & selected) {
        value := port.immediate.value
        flags := port.immediate.flags
      }
      when(busy & (port.arithmeticDone | port.conversionDone | port.divideDone)) {
        busy := false.B
        valid := true.B
        value := port.arithmeticDone.?(port.arithmetic.value,
          port.conversionDone.?(port.conversion.value, port.division.value))
        flags := port.arithmeticDone.?(port.arithmetic.flags,
          port.conversionDone.?(port.conversion.flags, port.division.flags))
      }
    connect(DitDahA1Float32.instantiate(parameter), !doublePrecision & !halfPrecision)
    if parameter.floatingPointBits == 64 then connect(DitDahA1Float64.instantiate(parameter), doublePrecision)
    if parameter.enableZfh then connect(DitDahA1Float16.instantiate(parameter), halfPrecision)
