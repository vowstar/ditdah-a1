// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

private class VectorFloatingPoint(parameter: DitDahA1Parameter, io: Interface[DitDahA1VectorFpIO], streamOnly: Boolean)
    (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope) extends FloatingPoint:
  import VectorFpOp.*

  val widths = if parameter.enableZvfh then Seq(16, 32, 64) else Seq(32, 64)
  def sewOf(w: Int) = (Integer.numberOfTrailingZeros(w) - 3).U(2)
  def lane(x: Word, w: Int, i: Int) = part(x, (i + 1) * w - 1, i * w)
  def is(x: Word, codes: Int*) = codes.map(c => x === c.U(6)).reduce(_ | _)
  def range(x: Word, lo: Int, hi: Int) = (x >= lo.U(6)) & (x <= hi.U(6))
  def combine(values: Seq[Result], active: Word): Result =
    val flags = values.zipWithIndex.map((r, i) => bit(active, i).?(r.flags, 0.U(5))).reduce(union)
    Result(cat(values.reverse.map(_.value)*), flags)

  val r = io.req.bits
  val out = io.resp.bits
  val stream = RegInit(0.U(7))
  val streaming = bit(stream, 6)
  val advance = !streaming | io.resp.ready
  val eligible = !r.widening & (bit(r.sew, 1) | (parameter.enableZvfh.B & (r.sew === 1.U(2)))) &
    (range(r.op, Add, Mul) | range(r.op, Macc, Nmsub))
  val fast = if streamOnly then true.B else eligible
  val ready = Wire(Bool())
  io.req.ready := ready
  val accept = ready & io.req.valid & !io.flush
  val hold = accept & !fast
  val nextStream = cat(low(stream, 6), (accept & fast).asBits.asUInt)
  when(advance) { stream := nextStream }
  when(io.flush) { stream := 0.U(7) }

  val tag = enabled(r.tag, 4, advance, 7)
  val byteMask = enabled(r.byteMask, 8, advance, 7)
  val byteMaskHi = enabled(r.byteMaskHi, 8, advance, 7)
  val streamSew = enabled(r.sew, 2, advance, 7)
  val streamActive = enabled(r.elemActive, 4, advance, 7)
  val age = RegInit(0.U(6))
  val held = any(age, 6)
  val hi = age === 2.U(6)
  val op = enabled(r.op, 6, hold)
  val mode = enabled(r.frm, 3, hold)
  val sew = enabled(r.sew, 2, hold)
  val vs1 = enabled(r.vs1, 64, hold)
  val vs2 = enabled(r.vs2, 64, hold)
  val vs2Hi = enabled(r.vs2Hi, 64, hold)
  val vd = enabled(r.vd, 64, hold)
  val active = enabled(r.elemActive, 4, hold)
  val wide = delay(r.widening, hold)
  val narrow = delay(r.narrowing, hold)
  val masked = delay(r.masked, hold)
  val mask = enabled(r.mask, 4, hold)
  val heldMask = enabled(r.byteMask, 8, hold)
  val heldMaskHi = enabled(r.byteMaskHi, 8, hold)
  val heldTag = enabled(r.tag, 4, hold)

  // The two widening beats reuse the same multipliers as the seven-cycle
  // stream. Only the stream can be stalled while the pipeline contains data.
  def arithmetic(w: Int, i: Int): Result =
    val fp = format(w)
    val cmd = held.?(op, r.op)
    val rm = held.?(mode, r.frm)
    val add = is(cmd, Add, Sub, AddW, SubW)
    val reverse = is(cmd, RSub)
    val mul = is(cmd, Mul)
    val accumulate = range(cmd, Macc, Nmsac) | is(cmd, WmaccBf16)
    val invert = bits(is(cmd, Nmacc, Nmsac, Nmadd, Nmsub), is(cmd, Sub, RSub, SubW, Nmacc, Msac, Nmadd, Msub))
    def source(in: Word, lo: Word): Word = lane(held.?(hi.?(vs2Hi, lo), in), w, i)
    val first = lane(r.vs1, w, i)
    val second = source(r.vs2, vs2)
    val dest = source(r.vd, vd)
    val firstRec = fp.encode(first)
    val secondRec = fp.encode(second)
    val destRec = fp.encode(dest)
    val (xRec, yRec) = if w == 16 || streamOnly then (firstRec, secondRec) else
      val n = w / 2
      def expandRec(data: Word): Word =
        val v = hi.?(lane(data, n, i + 64 / w), lane(data, n, i))
        val src = format(n)
        val rec = src.encode(v)
        val code = part(rec, n - 1, src.f)
        val tag = part(rec, n - 1, n - 3)
        // Carry signaling NaNs to the fused operation, including the
        // invalid flag for an operand widened before a multiply.
        val wideCode = (tag === 0.U(3)).?(0.U(fp.e + 1),
          (tag === 6.U(3)).?((6 << (fp.e - 2)).U(fp.e + 1),
          (tag === 7.U(3)).?((7 << (fp.e - 2)).U(fp.e + 1),
          low(pad(code, fp.e + 1) + ((1 << fp.e) - (1 << src.e)).U(fp.e + 1), fp.e + 1))))
        val widened = cat(bit(rec, n).asBits.asUInt, wideCode, shift(low(rec, src.f), fp.f - src.f))
        if w == 32 && parameter.enableZvfbfwma then
          val bf = new Format(16, 8)
          is(cmd, WmaccBf16).?(shift(bf.encode(v), 16), widened)
        else widened
      (held.?(expandRec(vs1), firstRec), (held & !is(cmd, AddW, SubW)).?(expandRec(vs2), secondRec))
    val oneRec = cat(0.U(1), (1 << fp.e).U(fp.e + 1), 0.U(fp.f))
    val zeroRec = cat((bit(xRec, w) ^ bit(yRec, w)).asBits.asUInt, 0.U(w))
    val aRec = (add | mul).?(yRec, xRec)
    val bRec = (add | reverse).?(oneRec, mul.?(xRec, accumulate.?(yRec, destRec)))
    val cRec = add.?(xRec, mul.?(zeroRec, accumulate.?(destRec, yRec)))
    def rawOf(rec: Word) = fp.raw(enabled(rec, w + 1, advance))
    fused(fp, rawOf(aRec), rawOf(bRec), rawOf(cRec), enabled(invert, 2, advance),
      enabled(rm, 3, advance), advance, true)

  val lanes = widths.map(w => w -> (0 until 64 / w).map(i => arithmetic(w, i))).toMap
  def packed(sel: Word, en: Word): Result =
    widths.foldLeft(Result(0.U(64), 0.U(5))) { (acc, w) =>
      combine(lanes(w), en).select(sel === sewOf(w), acc)
    }
  val streamed = packed(streamSew, streamActive)

  def lookup(table: Seq[Int], index: Word): Word =
    val columns = (6 to 0 by -1).map { b =>
      val column = table.zipWithIndex.foldLeft(BigInt(0)) { case (x, (v, i)) =>
        if (v & (1 << b)) == 0 then x else x.setBit(i)
      }
      bit(column.U(128) >> index, 0)
    }
    bits(columns*)

  def estimate(fp: Format, x: Word): Result =
    val a = fp.unpack(x)
    val rec = is(op, Rec7)
    val n = fp.f
    val idx = part(a.sig, n - 1, n - 7)
    val inv = lookup(EstimateTable.reciprocal, idx)
    val root = lookup(EstimateTable.root, cat((!bit(a.exponent, 0)).asBits.asUInt, part(idx, 6, 1)))
    val expInv = low(exp(fp.bias - 1) - a.exponent, 13)
    val expRoot = part(exp(2 * fp.bias - 1) - a.exponent, fp.e, 1)
    val inf = fp.infinity.U(fp.w - 1)
    val normalized = cat(low(expInv, fp.e), shift(inv, n - 7))
    val denorm = shift(cat(1.U(1), inv), n - 8)
    val mag = (expInv === 0.U(13)).?(pad(denorm, fp.w - 1),
      (expInv === ones(13)).?(pad(part(denorm, n - 1, 1), fp.w - 1), normalized))
    val overflow = rec & (a.exponent < exp(-fp.bias - 1))
    val up = (mode === 0.U(3)) | (mode === 4.U(3)) | directed(mode, a.sign)
    val limit = up.?(inf, (fp.infinity - 1).U(fp.w - 1))
    val invalid = a.snan | (!rec & a.sign & !a.nan & !a.zero)
    val value = a.zero.?(inf, a.inf.?(0.U(fp.w - 1),
      rec.?(overflow.?(limit, mag), cat(expRoot, shift(root, n - 7)))))
    val flags = invalid.?(16.U(5), a.zero.?(8.U(5), (overflow & !a.special).?(5.U(5), 0.U(5))))
    Result((a.nan | invalid).?(fp.qnan, cat(a.sign.asBits.asUInt, value)), flags)

  def misc(fp: Format, i: Int): (Result, Bit) =
    val w = fp.w
    val a = lane(vs2, w, i)
    val b = lane(vs1, w, i)
    val cmp = new fp.Compare(a, b)
    val compare = range(op, CmpEq, CmpGe)
    val maskBit = (is(op, CmpEq) & cmp.equal) | (is(op, CmpNe) & !cmp.equal) |
      (is(op, CmpLt, CmpLe) & cmp.less) | (is(op, CmpGt, CmpGe) & cmp.greater) |
      (is(op, CmpLe, CmpGe) & cmp.equal)
    val extrema = is(op, Min, Max)
    val invalid = (compare | extrema) & (cmp.invalid | (range(op, CmpLt, CmpGe) & cmp.unordered))
    val inject = fp.sign(b) ^ is(op, Sgnjn) ^ (is(op, Sgnjx) & fp.sign(a))
    val move = (is(op, Merge) & masked & !bit(mask, i)).?(a, b)
    val value = is(op, Merge, MoveBits).?(move, compare.?(0.U(w),
      extrema.?(cmp.extrema(is(op, Max), false.B), is(op, Class).?(pad(fp.classify(a), w),
        cat(inject.asBits.asUInt, low(a, w - 1))))))
    val result = estimate(fp, a).select(is(op, Rec7, Rsqrt7), Result(value, shift(invalid.asBits.asUInt, 4)))
    (result, maskBit)

  // The BF16 rounding point is fixed even for a subnormal binary32.
  // Detect tininess at full precision before applying the subnormal shift.
  def narrowBfloat(x: Word, fp: Format, bf: Format, rm: Word): Result =
    val inc = increment(rm, fp.sign(x), bits(bit(x, 16), bit(x, 15), any(low(x, 15), 15)))
    val inexact = any(low(x, 16), 16)
    val tiny = !any(fp.field(x), 8)
    val carry = (part(x, 22, 15) === ones(8)) &
      increment(rm, fp.sign(x), bits(true.B, bit(x, 14), any(low(x, 14), 14)))
    val rounded = low(part(x, 30, 16) + inc.asBits.asUInt, 15)
    val special = fp.field(x) === ones(8)
    val overflow = part(rounded, 14, 7) === ones(8)
    val flags = overflow.?(5.U(5), bits(false.B, false.B, false.B, tiny & inexact & !carry, inexact))
    val value = cat(fp.sign(x).asBits.asUInt, rounded)
    Result(fp.nan(x).?(bf.qnan, value), special.?(shift(fp.snan(x).asBits.asUInt, 4), flags))

  def conversions: Result =
    val signed = is(op, CvtXF, CvtFX, CvtRtzXF)
    val from = is(op, CvtFX, CvtFXu)
    val to = is(op, CvtXuF, CvtXF, CvtRtzXuF, CvtRtzXF)
    val rm = is(op, CvtRtzXuF, CvtRtzXF).?(1.U(3), is(op, CvtRodFF).?(6.U(3), mode))
    val rm1 = enabled(rm, 3, true.B)
    val signed1 = delay(signed, true.B)
    // Operands and controls stay fixed for four clocks. Register alignment
    // and rounding separately so the final cycle only selects and saturates.
    val source = cat(vs2Hi, vs2)
    val formats = Seq((16, 32), (32, 16), (32, 32), (32, 64), (64, 32), (64, 64)) ++
      (if parameter.enableZvfh then Seq((16, 16), (8, 16), (16, 8)) else Seq.empty)
    formats.foldLeft(Result(0.U(128), 0.U(5))) { case (acc, (iw, ow)) =>
      val n = math.min(iw, ow)
      val select = (sew === sewOf(n)) & (wide === (iw < ow).B) & (narrow === (iw > ow).B)
      val in = format(math.max(iw, 16))
      val dst = format(math.max(ow, 16))
      val values = (0 until 64 / n).map { i =>
        val x = lane(source, iw, i)
        val result = if iw == 8 then dst.convert(dst.fromInt(x, iw, signed), iw, rm, vector = true)
          else if ow == 8 then in.toInt(in.unpack(x).pipe(in.p, true.B), ow, signed1, rm1, piped = true)
          else
            val raw = in.unpack(x).pipe(in.p, true.B)
            val int = dst.fromInt(x, iw, signed).pipe(iw, true.B)
            // Both casts and integer inputs feed one rounding path per lane.
            val input = if iw == ow then int else
              Raw(from.?(int.sign, raw.sign), from.?(int.exponent, raw.exponent),
                from.?(int.sig, shift(raw.sig, in.e)), from.?(int.zero, raw.zero),
                !from & raw.inf, !from & raw.nan, !from & raw.snan)
            val cast = dst.convert(input.pipe(iw, true.B), iw, rm1, vector = true)
            val standard = in.toInt(raw, ow, signed1, rm1, piped = true).select(to, cast)
            if n == 16 && iw != ow && parameter.enableZvfbfmin then
              val bf = new Format(16, 8)
              // BF16 and binary32 share the exponent and bias. Widening
              // preserves even subnormals by padding the fraction.
              val alt = if iw == 16 then
                Result(bf.nan(x).?(dst.qnan, shift(x, 16)), shift(bf.snan(x).asBits.asUInt, 4))
              else narrowBfloat(x, in, bf, rm).pipe(16, true.B)
              alt.select(is(op, CvtBf16W, CvtBf16N), standard)
            else standard
        result.pipe(ow, true.B)
      }
      val grouped = combine(values, if n == 8 then heldMask else active)
      Result(pad(grouped.value, 128), grouped.flags).select(select, acc)
    }

  if streamOnly then
    ready := advance
    age := 0.U(6)
    io.resp.valid := streaming & !io.flush
    out.tag := tag
    out.result := streamed.value
    out.resultHi := 0.U(64)
    out.maskResult := 0.U(4)
    out.byteMask := byteMask
    out.byteMaskHi := byteMaskHi
    out.fflags := streamed.flags
  else
    val division = is(op, Div, RDiv, Sqrt)
    val conversion = range(op, CvtXuF, CvtRodFF) | is(op, CvtBf16W, CvtBf16N)
    val extended = is(op, Rec7, Rsqrt7, Min, Max) | range(op, CmpEq, CmpGe)
    val converted = conversions
    val valid = RegInit(false.B)
    val drain = RegInit(false.B)
    val value = Reg(UInt(64))
    val upper = Reg(UInt(64))
    val flags = Reg(UInt(5))
    val compare = Reg(UInt(4))
    val launch = age === 3.U(6)
    val empty = Result(0.U(64), 0.U(5))
    val divided = widths.foldLeft(empty) { (acc, w) =>
      val fp = format(w)
      val start = launch & division & (sew === sewOf(w))
      val values = (0 until 64 / w).map { i =>
        val a = lane(vs2, w, i)
        val b = lane(vs1, w, i)
        val reverse = is(op, RDiv)
        def operand(v: Word) = fp.unpack(v).pipe(fp.p, true.B)
        divide(fp, operand(reverse.?(b, a)), operand(reverse.?(a, b)), is(op, Sqrt), mode, start, true)._1
      }
      combine(values, active).select(sew === sewOf(w), acc)
    }
    val (other, cmp) = widths.foldLeft((empty, 0.U(4): Word)) { case ((acc, maskBits), w) =>
      val values = (0 until 64 / w).map(i => misc(format(w), i))
      val sel = sew === sewOf(w)
      val m = pad(bits(values.reverse.map(_._2)*), 4)
      (combine(values.map(_._1), active).select(sel, acc), sel.?(m, maskBits))
    }
    val widened = wide & (range(op, Add, Mul) | range(op, Macc, SubW) | is(op, WmaccBf16))
    val lowBeat = age === 8.U(6)
    val highBeat = age === 9.U(6)
    val highActive = (sew === 1.U(2)).?(pad(part(active, 3, 2), 4), pad(part(active, 3, 1), 4))
    val beat = packed(low(sew + 1.U(2), 2), highBeat.?(highActive, active))
    val divFinish = widths.map { w =>
      (sew === sewOf(w)) & (age === (6 + (format(w).p + 1) / 2).U(6))
    }.reduce(_ | _)
    val finish = division.?(divFinish, conversion.?(age === 5.U(6),
      widened.?(highBeat, extended.?(launch, hi))))
    val normal = divided.select(division, other)
    ready := !held & !valid & !drain & advance & (fast | !any(stream, 7))
    drain := false.B
    when(valid & io.resp.ready) { valid := false.B }
    when(hold) { age := 1.U(6) }
    val nextAge = low(age + 1.U(6), 6)
    val combinedFlags = union(flags, beat.flags)
    val cvtLow = low(converted.value, 64)
    val cvtHigh = part(converted.value, 127, 64)
    when(held) {
      age := nextAge
      when(widened & lowBeat) {
        value := beat.value
        flags := beat.flags
      }
      when(finish) {
        age := 0.U(6)
        valid := true.B
        compare := cmp
        upper := 0.U(64)
        value := normal.value
        flags := normal.flags
        when(conversion) {
          value := cvtLow
          upper := cvtHigh
          flags := converted.flags
        }
        when(widened) {
          value := value
          upper := beat.value
          flags := combinedFlags
        }
      }
    }
    when(io.flush) {
      drain := division & (age >= 3.U(6))
      age := 0.U(6)
      valid := false.B
    }
    io.resp.valid := (streaming | valid) & !io.flush
    out.tag := streaming.?(tag, heldTag)
    out.result := streaming.?(streamed.value, value)
    out.resultHi := streaming.?(0.U(64), upper)
    out.maskResult := streaming.?(0.U(4), compare)
    out.byteMask := streaming.?(byteMask, heldMask)
    out.byteMaskHi := streaming.?(byteMaskHi, heldMaskHi)
    out.fflags := streaming.?(streamed.flags, flags)

private object EstimateTable:
  val root = Seq(
    52, 51, 50, 48, 47, 46, 44, 43, 42, 41, 40, 39, 38, 36, 35, 34,
    33, 32, 31, 30, 30, 29, 28, 27, 26, 25, 24, 23, 23, 22, 21, 20,
    19, 19, 18, 17, 16, 16, 15, 14, 14, 13, 12, 12, 11, 10, 10, 9,
    9, 8, 7, 7, 6, 6, 5, 4, 4, 3, 3, 2, 2, 1, 1, 0,
    127, 125, 123, 121, 119, 118, 116, 114, 113, 111, 109, 108, 106, 105, 103, 102,
    100, 99, 97, 96, 95, 93, 92, 91, 90, 88, 87, 86, 85, 84, 83, 82,
    80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 70, 69, 68, 67, 66,
    65, 64, 63, 63, 62, 61, 60, 59, 59, 58, 57, 56, 56, 55, 54, 53)
  val reciprocal = Seq(
    127, 125, 123, 121, 119, 117, 116, 114, 112, 110, 109, 107, 105, 104, 102, 100,
    99, 97, 96, 94, 93, 91, 90, 88, 87, 85, 84, 83, 81, 80, 79, 77,
    76, 75, 74, 72, 71, 70, 69, 68, 66, 65, 64, 63, 62, 61, 60, 59,
    58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43,
    42, 41, 40, 40, 39, 38, 37, 36, 35, 35, 34, 33, 32, 31, 31, 30,
    29, 28, 28, 27, 26, 25, 25, 24, 23, 23, 22, 21, 21, 20, 19, 19,
    18, 17, 17, 16, 15, 15, 14, 14, 13, 12, 12, 11, 11, 10, 9, 9,
    8, 8, 7, 7, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 0)
