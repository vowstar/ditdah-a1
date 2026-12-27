// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Normalized operands use a common exponent offset. Even the smallest
  * binary64 product and complete cancellation fit in thirteen bits.
  */
private[a1] class FloatingPoint(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope):
  type Word = Referable[UInt]
  type Bit = Referable[Bool]
  val offset = 4096
  def exp(n: Int) = (offset + n).U(13)
  def low(x: Word, n: Int) = x.asBits.bits(n - 1, 0).asUInt
  def part(x: Word, hi: Int, lo: Int) = x.asBits.bits(hi, lo).asUInt
  def bit(x: Word, i: Int) = x.asBits.bit(i)
  def cat(xs: Word*) = xs.map(_.asBits).reduce[Referable[Bits]](_ ## _).asUInt
  def bits(xs: Bit*) = xs.map(_.asBits).reduce[Referable[Bits]](_ ## _).asUInt
  def pad(x: Word, n: Int) = low(cat(0.U(n), x), n)
  def ones(n: Int) = ((BigInt(1) << n) - 1).U(n)
  def neg(x: Word, n: Int) = low(0.U(n) - x, n)
  def shift(x: Word, n: Int) = if n == 0 then x else cat(x, 0.U(n))
  def any(x: Word, n: Int): Bit =
    if n <= 8 then !(x === 0.U(n))
    else
      val k = n / 2
      any(part(x, n - 1, k), n - k) | any(low(x, k), k)

  def allOnes(x: Word, n: Int): Bit =
    if n <= 4 then x === ones(n)
    else
      val k = n / 2
      allOnes(part(x, n - 1, k), n - k) & allOnes(low(x, k), k)
  def enabled(x: Word, n: Int, en: Bit, cycles: Int = 1): Word =
    (0 until cycles).foldLeft(x) { (d, _) =>
      val q = Reg(UInt(n))
      when(en) { q := d }
      q
    }
  def delay(x: Bit, en: Bit, cycles: Int = 1): Bit =
    bit(enabled(x.asBits.asUInt, 1, en, cycles), 0)

  // Balanced priority tree. The count for zero is immaterial.
  def clz(x: Word, n: Int): Word =
    def count(top: Int, size: Int): Word =
      if size == 1 then (n - top - 1).U(8)
      else
        val k = size / 2
        any(part(x, top, top - k + 1), k).?(count(top, k), count(top - k, size - k))
    count(n - 1, n)

  def union(a: Word, b: Word) = (a.asBits | b.asBits).asUInt

  def jam(x: Word, n: Int, distance: Word): Word =
    val width = 32 - Integer.numberOfLeadingZeros(n)
    val d = (distance >= n.U(13)).?(n.U(width), low(distance, width))
    shiftSticky(x, n, d)

  def prefixOr(x: Word, n: Int): Word =
    def step(v: Word, s: Int): Word =
      if s >= n then v else step(union(v, low(shift(v, s), n + 1)), s * 2)
    step(cat(x, 0.U(1)), 1)

  def shiftSticky(x: Word, n: Int, d: Word): Word =
    val sticky = bit(prefixOr(x, n) >> d, 0)
    union(x >> d, pad(sticky.asBits.asUInt, n))

  def csa32(a: Word, b: Word, c: Word, n: Int): (Word, Word) =
    val ab = a.asBits ^ b.asBits
    val sum = (ab ^ c.asBits).asUInt
    val carry = ((a.asBits & b.asBits) | (ab & c.asBits)).asUInt
    (sum, low(shift(carry, 1), n))

  private def prefixCarry(gs: IndexedSeq[Bit], ps: IndexedSeq[Bit]): IndexedSeq[Bit] =
    val m = gs.size
    def step(g: IndexedSeq[Bit], p: IndexedSeq[Bit], s: Int): IndexedSeq[Bit] =
      if s >= m then g
      else
        val ng = (0 until m).map(i => if i < s then g(i) else g(i) | (p(i) & g(i - s)))
        val np = (0 until m).map(i => if i < s then p(i) else p(i) & p(i - s))
        step(ng, np, s * 2)
    step(gs, ps, 1)

  def fastInc(a: Word, n: Int, cin: Bit): Word =
    val limbs = (0 until n by 8).map { i =>
      val size = math.min(8, n - i)
      (part(a, i + size - 1, i), size)
    }
    val m = limbs.size
    val limbOnes = limbs.map((x, size) => allOnes(x, size))
    def prefixAnd(v: IndexedSeq[Bit], s: Int): IndexedSeq[Bit] =
      if s >= m then v
      else prefixAnd((0 until m).map(i => if i < s then v(i) else v(i) & v(i - s)), s * 2)
    val allBelow = prefixAnd(limbOnes, 1)
    val plusOne = cat(limbs.zipWithIndex.map { case ((x, size), k) =>
      val incLimb = low(x + 1.U(size), size)
      if k == 0 then incLimb else allBelow(k - 1).?(incLimb, x)
    }.reverse*)
    cin.?(plusOne, a)

  def fastNeg(a: Word, n: Int): Word =
    fastInc((a.asBits ^ ones(n).asBits).asUInt, n, true.B)

  def fastAdd(a: Word, b: Word, n: Int, cin: Boolean = false): Word =
    val limbs = (0 until n by 8).map { i =>
      val size = math.min(8, n - i)
      (part(a, i + size - 1, i), part(b, i + size - 1, i), size)
    }
    val gp = limbs.zipWithIndex.map { case ((x, y, size), k) =>
      val ny = (y.asBits ^ ones(size).asBits).asUInt
      val g = if cin && k == 0 then !(x < ny) else x > ny
      val p = if cin && k == 0 then false.B else (x.asBits ^ y.asBits).asUInt === ones(size)
      (g, p)
    }
    val carries = prefixCarry(gp.map(_._1), gp.map(_._2))
    val res = limbs.zipWithIndex.map { case ((x, y, size), k) =>
      val ny = (y.asBits ^ ones(size).asBits).asUInt
      val sum0 = low(x + y, size)
      val sum1 = low(x - ny, size)
      if k == 0 then (if cin then sum1 else sum0)
      else carries(k - 1).?(sum1, sum0)
    }
    cat(res.reverse*)

  def fastSub(a: Word, b: Word, n: Int): (Word, Bit) =
    val limbs = (0 until n by 8).map { i =>
      val size = math.min(8, n - i)
      (part(a, i + size - 1, i), part(b, i + size - 1, i), size)
    }
    val borrows = prefixCarry(limbs.map((x, y, _) => x < y), limbs.map((x, y, _) => x === y))
    val res = limbs.zipWithIndex.map { case ((x, y, size), k) =>
      val diff0 = low(x - y, size)
      val diff1 = (low(y - x, size).asBits ^ ones(size).asBits).asUInt
      if k == 0 then diff0 else borrows(k - 1).?(diff1, diff0)
    }
    (cat(res.reverse*), borrows.last)

  case class Result(value: Word, flags: Word):
    def select(cond: Bit, other: Result): Result =
      Result(cond.?(value, other.value), cond.?(flags, other.flags))
    def pipe(n: Int, en: Bit, cycles: Int = 1): Result =
      Result(enabled(value, n, en, cycles), enabled(flags, 5, en, cycles))

  case class Raw(sign: Bit, exponent: Word, sig: Word, zero: Bit, inf: Bit, nan: Bit, snan: Bit):
    def special = zero | inf | nan
    def pipe(n: Int, en: Bit) = Raw(delay(sign, en), enabled(exponent, 13, en),
      enabled(sig, n, en), delay(zero, en), delay(inf, en), delay(nan, en), delay(snan, en))

  def directed(rm: Word, sign: Bit) = ((rm === 2.U(3)) & sign) | ((rm === 3.U(3)) & !sign)
  def increment(rm: Word, sign: Bit, sig: Word): Bit =
    val g = bit(sig, 1)
    val s = bit(sig, 0)
    (g & ((rm === 4.U(3)) | ((rm === 0.U(3)) & (s | bit(sig, 2))))) |
      ((g | s) & directed(rm, sign))

  def resizeSig(x: Word, from: Int, to: Int): Word =
    if from <= to then shift(x, to - from)
    else cat(part(x, from - 1, from - to + 1), any(low(x, from - to + 1), from - to + 1).asBits.asUInt)

  class Format(val w: Int, val e: Int):
    val p = w - e
    val f = p - 1
    val bias = (1 << (e - 1)) - 1
    val min = 1 - bias
    val one = (BigInt(bias) << f).U(w)
    val infinity = ((BigInt(2 * bias + 1)) << f)
    val qnan = (infinity + (BigInt(1) << (f - 1))).U(w)
    def sign(x: Word) = bit(x, w - 1)
    def field(x: Word) = part(x, w - 2, f)
    def frac(x: Word) = low(x, f)
    def nan(x: Word) = (field(x) === ones(e)) & any(frac(x), f)
    def snan(x: Word) = nan(x) & !bit(x, f - 1)
    def zero(x: Word) = !any(low(x, w - 1), w - 1)
    def classify(x: Word): Word =
      val z = !any(field(x), e)
      val i = field(x) === ones(e)
      val t = any(frac(x), f)
      val n = sign(x)
      val normal = !z & !i
      bits(nan(x) & !snan(x), snan(x), !n & i & !t, !n & normal, !n & z & t,
        !n & z & !t, n & z & !t, n & z & t, n & normal, n & i & !t)

    class Compare(a: Word, b: Word):
      val unordered = nan(a) | nan(b)
      val invalid = snan(a) | snan(b)
      val equal = !unordered & ((a === b) | (zero(a) & zero(b)))
      val before = (sign(a) ^ sign(b)).?(sign(a), (a < b) ^ sign(a))
      val less = !unordered & !equal & before
      val greater = !unordered & !equal & !before
      def extrema(max: Bit, propagate: Bit): Word =
        (unordered & (propagate | (nan(a) & nan(b)))).?(qnan,
          nan(a).?(b, nan(b).?(a, (max ^ before).?(a, b))))

    // recFN has a separate zero code and normalizes subnormal fractions.
    def encode(x: Word): Word =
      val sub = !any(field(x), e)
      val d = clz(frac(x), f)
      val subExp = low(((1 << (e - 1)) + 1).U(13) - d, e + 1)
      val normalExp = low(field(x) + ((1 << (e - 1)) + 1).U(e + 1), e + 1)
      val code = zero(x).?(0.U(e + 1), nan(x).?((7 << (e - 2)).U(e + 1), sub.?(subExp, normalExp)))
      cat(sign(x).asBits.asUInt, code, sub.?(low(shift(frac(x), 1) << low(d, 6), f), frac(x)))

    def raw(rec: Word): Raw =
      val code = part(rec, w - 1, f)
      val tag = part(rec, w - 1, w - 3)
      val z = tag === 0.U(3)
      val isNan = tag === 7.U(3)
      Raw(bit(rec, w), low(code + (offset - (1 << e)).U(13), 13),
        cat((!z).asBits.asUInt, frac(rec)), z, tag === 6.U(3), isNan, isNan & !bit(rec, f - 1))
    def unpack(x: Word) = raw(encode(x))

    // Input significand includes the leading one, guard and sticky bits.
    // Pack directly into IEEE encoding so a subnormal carry increments the exponent.
    def round(x: Raw, rm: Word, invalid: Bit, dz: Bit, after: Bit = true.B,
        vector: Boolean = false): Result =
      val n = p + 2
      val k = 32 - Integer.numberOfLeadingZeros(n)
      val tiny = x.exponent < exp(min)
      val far = x.exponent <= exp(min - n)
      val distance = low(exp(min) - x.exponent, k)
      val stickyVec = prefixOr(x.sig, n)
      val rawShifted = x.sig >> distance
      val shiftedSticky = bit(stickyVec >> distance, 0)
      val shiftedLow2 = bits(bit(rawShifted, 1), bit(rawShifted, 0) | shiftedSticky)
      val shiftedSig3 = cat(bit(rawShifted, 2).asBits.asUInt, shiftedLow2)
      val up = directed(rm, x.sign)
      val nearest = (rm === 0.U(3)) | (rm === 4.U(3))
      val normalInc = increment(rm, x.sign, x.sig)
      val subInc = increment(rm, x.sign, shiftedSig3)
      val farSticky = bit(stickyVec, n)
      val farInc = farSticky & up
      val nx = tiny.?(far.?(farSticky, any(shiftedLow2, 2)), any(low(x.sig, 2), 2))
      val odd = (rm === 6.U(3)) & nx
      val normalBase = low(x.exponent + bias.U(13), e)
      val normalFracIn = part(x.sig, p, 2)
      val fracAllOnes = allOnes(normalFracIn, f)
      val normalExp = (normalInc & fracAllOnes).?(low(normalBase + 1.U(e), e), normalBase)
      val normalFrac = if vector || w >= 32 then fastInc(normalFracIn, f, normalInc)
        else low(normalFracIn + normalInc.asBits.asUInt, f)
      val normalSum = cat(normalExp, normalFrac)
      val subPacked = cat(0.U(1), part(rawShifted, p, 2))
      val subPlusOne = if vector || w >= 32 then
        val oneHot = shift(low(1.U(n) << distance, n), 2)
        val xPlus = fastAdd(pad(x.sig, n + 2), oneHot, n + 2)
        part(xPlus >> distance, p + 1, 2)
      else low(subPacked + 1.U(1), p)
      val subSum = pad(subInc.?(subPlusOne, subPacked), w - 1)
      val farSum = pad(farInc.asBits.asUInt, w - 1)
      val sum = tiny.?(far.?(farSum, subSum), normalSum)
      val mag = union(sum, pad(odd.asBits.asUInt, w - 1))
      val overflow = (x.exponent > exp(bias)) |
        ((x.exponent === exp(bias)) & fracAllOnes & normalInc)
      val fullCarry = allOnes(part(x.sig, p + 1, 2), p) &
        ((nearest & bit(x.sig, 1)) | (up & any(low(x.sig, 2), 2)))
      val uf = tiny & nx & !(after & (x.exponent === exp(min - 1)) & fullCarry)
      val limit = (up | nearest).?(infinity.U(w - 1), (infinity - 1).U(w - 1))
      val value = x.inf.?(infinity.U(w - 1), x.zero.?(0.U(w - 1), overflow.?(limit, mag)))
      val flags = x.special.?(0.U(5), overflow.?(5.U(5), bits(false.B, false.B, false.B, uf, nx)))
      Result((invalid | x.nan).?(qnan, cat(x.sign.asBits.asUInt, value)),
        invalid.?(16.U(5), dz.?(8.U(5), flags)))

    def convert(x: Raw, precision: Int, rm: Word, vector: Boolean = false): Result =
      round(x.copy(sig = resizeSig(x.sig, precision, p + 2)), rm, x.snan, false.B, vector = vector)

    def fromInt(x: Word, n: Int, signed: Bit): Raw =
      val s = signed & bit(x, n - 1)
      val mag = s.?(if n >= 32 then fastNeg(x, n) else neg(x, n), x)
      val d = clz(mag, n)
      Raw(s, low(exp(n - 1) - d, 13), low(mag << low(d, 6), n),
        !any(x, n), false.B, false.B, false.B)

    def toInt(x: Raw, n: Int, signed: Bit, rm: Word, piped: Boolean = false): Result =
      val width = math.max(n, p)
      val dist = low(exp(width - 1) - x.exponent, 13)
      val aligned = jam(shift(x.sig, width + 2 - p), width + 2, dist)
      val sig = if piped then enabled(aligned, width + 2, true.B) else aligned
      val sign = if piped then delay(x.sign, true.B) else x.sign
      val discarded = any(low(sig, 2), 2)
      val inc = increment(rm, sign, sig)
      val oddBit = (rm === 6.U(3)) & discarded
      val negative = if piped then delay(x.sign & !x.nan, true.B, 2) else x.sign & !x.nan
      val invalid = x.nan | x.inf | (x.exponent >= exp(n))
      val inv = if piped then delay(invalid, true.B, 2) else invalid
      val limit = signed.?(negative.?((BigInt(1) << (n - 1)).U(n), pad(ones(n - 1), n)),
        negative.?(0.U(n), ones(n)))
      if piped && n == 64 then
        val loSum = low(pad(part(sig, 33, 2), 33) + inc.asBits.asUInt, 33)
        val loRounded = union(low(loSum, 32), pad(oddBit.asBits.asUInt, 32))
        val loReg = enabled(loRounded, 32, true.B)
        val loNz = delay(any(loRounded, 32), true.B)
        val loCarryReg = delay(bit(loSum, 32), true.B)
        val hiReg = enabled(part(sig, 65, 34), 32, true.B)
        val nx = delay(discarded, true.B)
        val hiSum = low(pad(hiReg, 33) + loCarryReg.asBits.asUInt, 33)
        val topBit = bit(hiSum, 32)
        val msb = bit(hiSum, 31)
        val lowAny = any(low(hiSum, 31), 31) | loNz
        val tooLarge = signed.?(topBit | (msb & (!negative | lowAny)),
          negative.?(topBit | msb | lowAny, topBit))
        val bad = inv | tooLarge
        val invHi = (hiReg.asBits ^ ones(32).asBits).asUInt
        val negHi = (loCarryReg | loNz).?(invHi, low(invHi + 1.U(32), 32))
        val negated = cat(negHi, neg(loReg, 32))
        val posVal = cat(low(hiSum, 32), loReg)
        Result(bad.?(limit, negative.?(negated, posVal)), bad.?(16.U(5), pad(nx.asBits.asUInt, 5)))
      else
        val summed = if n >= 32 then fastInc(pad(part(sig, n + 1, 2), n + 1), n + 1, inc)
          else low(part(sig, n + 1, 2) + inc.asBits.asUInt, n + 1)
        val rounded = union(summed, pad(oddBit.asBits.asUInt, n + 1))
        val mag = if piped then enabled(rounded, n + 1, true.B) else rounded
        val nx = if piped then delay(discarded, true.B) else discarded
        val topBit = bit(mag, n)
        val msb = bit(mag, n - 1)
        val lowAny = any(low(mag, n - 1), n - 1)
        val tooLarge = signed.?(topBit | (msb & (!negative | lowAny)),
          negative.?(topBit | msb | lowAny, topBit))
        val bad = inv | tooLarge
        val negated = if n >= 32 then fastNeg(low(mag, n), n) else neg(mag, n)
        Result(bad.?(limit, negative.?(negated, low(mag, n))), bad.?(16.U(5), pad(nx.asBits.asUInt, 5)))

  def format(w: Int) = new Format(w, if w == 16 then 5 else if w == 32 then 8 else 11)

  // Use disjoint limbs so a mapper cannot turn repeated prefix
  // comparisons into a ripple chain across a double-precision product.
  def vectorMagnitude(a: Word, b: Word, n: Int, subtract: Bit): (Word, Bit) =
    val limbs = (0 until n by 8).map { i =>
      val size = math.min(8, n - i)
      (part(a, i + size - 1, i), part(b, i + size - 1, i), size)
    }
    val abBorrows = prefixCarry(limbs.map((x, y, _) => x < y), limbs.map((x, y, _) => x === y))
    val baBorrows = prefixCarry(limbs.map((x, y, _) => y < x), limbs.map((x, y, _) => x === y))
    val addCarries = prefixCarry(
      limbs.map((x, y, s) => x > (y.asBits ^ ones(s).asBits).asUInt),
      limbs.map((x, y, s) => (x.asBits ^ y.asBits).asUInt === ones(s)))
    val negative = subtract & abBorrows.last
    val result = limbs.zipWithIndex.map { case ((x, y, size), k) =>
      def complement(v: Word) = (v.asBits ^ ones(size).asBits).asUInt
      val pos = low(x - y, size)
      val neg = low(y - x, size)
      val sum0 = low(x + y, size)
      val sum1 = low(x - complement(y), size)
      val ab = if k == 0 then pos else abBorrows(k - 1).?(complement(neg), pos)
      val ba = if k == 0 then neg else baBorrows(k - 1).?(complement(pos), neg)
      val plus = if k == 0 then sum0 else addCarries(k - 1).?(sum1, sum0)
      subtract.?(negative.?(ba, ab), plus)
    }
    (cat(result.reverse*), negative)

  // Full product and addend share the same binary point. Three low bits
  // preserve the direction of a subtraction even after a long alignment.
  def fused(fmt: Format, a: Raw, b: Raw, c: Raw, op: Word, rm: Word, en: Bit, vector: Boolean): Result =
    val p = fmt.p
    val n = 2 * p + 5
    val productSign = a.sign ^ b.sign ^ bit(op, 1)
    val addSign = c.sign ^ bit(op, 0)
    val infinite = a.inf | b.inf
    val zero = a.zero | b.zero
    val nan = a.nan | b.nan | c.nan
    val invalid = a.snan | b.snan | c.snan | (zero & infinite) |
      (!nan & infinite & c.inf & (productSign ^ addSign))
    val productExp = low(a.exponent + b.exponent - offset.U(13), 13)
    val useC = zero | (!c.zero & (productExp < c.exponent))
    val distance = useC.?(low(c.exponent - productExp, 13), low(productExp - c.exponent, 13))
    val count = if vector then 2 else 1
    // Register smaller partial products in the vector pipe. Pack disjoint
    // bit ranges into rows, compress with 3:2 CSAs, then finish with fastAdd.
    val product = if vector then
      val tiles = if p > 32 then 4 else 3
      val limb = (p + tiles - 1) / tiles
      def partial(r: Int, c: Int): Word =
        val i = r * limb
        val j = c * limb
        val m = math.min(limb, p - i)
        val k = math.min(limb, p - j)
        val prod = part(a.sig, i + m - 1, i) * part(b.sig, j + k - 1, j)
        pad(shift(enabled(prod, m + k, en), i + j), 2 * p)
      if tiles == 4 then
        val r0 = union(union(partial(0, 0), partial(1, 1)), union(partial(2, 2), partial(3, 3)))
        val r1 = union(union(partial(1, 0), partial(2, 1)), partial(3, 2))
        val r2 = union(union(partial(0, 1), partial(1, 2)), partial(2, 3))
        val r3 = union(partial(2, 0), partial(3, 1))
        val r4 = union(partial(0, 2), partial(1, 3))
        val r5 = partial(3, 0)
        val r6 = partial(0, 3)
        val (s1, c1) = csa32(r0, r1, r2, 2 * p)
        val (s2, c2) = csa32(r3, r4, r5, 2 * p)
        val (s3, c3) = csa32(s1, c1, s2, 2 * p)
        val (s4, c4) = csa32(s3, c3, c2, 2 * p)
        val (s5, c5) = csa32(s4, c4, r6, 2 * p)
        fastAdd(s5, c5, 2 * p)
      else
        val r0 = union(union(partial(0, 0), partial(1, 1)), partial(2, 2))
        val r1 = union(partial(0, 1), partial(1, 2))
        val r2 = union(partial(1, 0), partial(2, 1))
        val r3 = partial(0, 2)
        val r4 = partial(2, 0)
        val (s1, c1) = csa32(r0, r1, r2, 2 * p)
        val (s2, c2) = csa32(s1, c1, r3, 2 * p)
        val (s3, c3) = csa32(s2, c2, r4, 2 * p)
        fastAdd(s3, c3, 2 * p)
    else a.sig * b.sig
    val prod = pad(shift(enabled(product, 2 * p, en), 3), n)
    val add = pad(shift(enabled(c.sig, p, en, count), p + 2), n)
    val reverse = delay(useC, en, count)
    val large = enabled(reverse.?(add, prod), n, en)
    val small = enabled(jam(reverse.?(prod, add), n, enabled(distance, 13, en, count)), n, en)
    val subtract = delay(productSign ^ addSign, en, count + 1)
    val (total, negative) = if vector then vectorMagnitude(large, small, n, subtract) else
      val neg = subtract & (large < small)
      val delta = neg.?(low(small - large, n), low(large - small, n))
      (subtract.?(delta, low(large + small, n)), neg)
    val magnitude = enabled(total, n, en)
    val primary = delay(useC.?(addSign, productSign), en, count + 1)
    val sign = delay(primary ^ negative, en)
    val depth = count + 2
    val base = enabled(useC.?(c.exponent, productExp), 13, en, depth)
    val d = clz(magnitude, n)
    val sig = resizeSig(low(magnitude << low(d, 7), n), n, p + 2)
    val exponent = low(base + 3.U(13) - d, 13)
    val cancelled = !any(magnitude, n)
    val inf = delay(infinite | c.inf, en, depth)
    val infSign = delay(infinite.?(productSign, addSign), en, depth)
    val zeroSign = delay((productSign ^ addSign).?(rm === 2.U(3), productSign), en, depth)
    val result = Raw(inf.?(infSign, cancelled.?(zeroSign, sign)), exponent, sig, cancelled,
      inf, delay(nan, en, depth), delay(invalid, en, depth))
    val norm = if vector then result.pipe(p + 2, en) else result
    val mode = enabled(rm, 3, en, if vector then 5 else 3)
    val rounded = fmt.round(norm, mode, norm.snan, false.B, vector = vector)
    if vector then rounded.pipe(fmt.w, en) else rounded

  // Restoring division and square root. For root digit u the trial
  // subtracts 2*q + u, the change in q squared divided by u.
  def divide(fmt: Format, a: Raw, b: Raw, sqrt: Bit, rm: Word, start: Bit, vector: Boolean): (Result, Bit) =
    val p = fmt.p
    val digits = if vector then (p + 1) / 2 * 2 else p
    val n = digits + 5
    val smaller = if vector then fastSub(a.sig, b.sig, p)._2 else a.sig < b.sig
    val odd = bit(a.exponent, 0)
    val invalidRoot = a.sign & !a.zero & !a.nan
    val invalidDiv = (a.zero & b.zero) | (a.inf & b.inf)
    val nv = a.snan | sqrt.?(invalidRoot, b.snan | invalidDiv)
    val dz = !sqrt & !a.special & b.zero
    val special = a.special | sqrt.?(a.sign, b.special)
    val exponent = sqrt.?(low(part(a.exponent, 12, 1) + (offset / 2).U(13), 13),
      low(a.exponent + offset.U(13) - b.exponent - smaller.asBits.asUInt, 13))
    val numerator = pad(shift(a.sig, digits - p + 1), n)
    val divisor = pad(shift(b.sig, digits - p + 1), n)
    val unit = (BigInt(1) << digits).U(n)
    val scaled = sqrt.?(odd, smaller).?(low(shift(numerator, 1), n), numerator)
    val initial = if vector then fastSub(scaled, sqrt.?(unit, divisor), n)._1
      else low(scaled - sqrt.?(unit, divisor), n)
    val root = delay(sqrt, start)
    val den = enabled(divisor, n, start)
    val den3 = if vector then enabled(fastAdd(divisor, low(shift(divisor, 1), n), n), n, start) else den
    val count = RegInit(0.U(6))
    val rem = Reg(UInt(n))
    val quotient = Reg(UInt(n))
    val q3 = Option.when(vector)(Reg(UInt(n)))
    val weight = Reg(UInt(n))
    def step(r: Word, q: Word, u: Word, isRoot: Bit): (Word, Word, Word) =
      val trial = isRoot.?(union(low(shift(q, 1), n), u), den)
      val next = low(shift(r, 1), n)
      val take = next >= trial
      (take.?(low(next - trial, n), next), take.?(union(q, u), q), pad(part(u, n - 1, 1), n))

    val first = (BigInt(1) << (digits - 1)).U(n)
    val leading = step(initial, unit, first, true.B)
    val early = if vector then false.B else sqrt & odd
    val steps = if vector then (digits / 2).U(6) else
      special.?(0.U(6), sqrt.?(odd.?((p - 1).U(6), p.U(6)), smaller.?((p + 1).U(6), p.U(6))))
    val (nextRem, nextQ, nextW, nextQ3) = if !vector then
      val s = step(rem, quotient, weight, root)
      (s._1, s._2, s._3, None)
    else
      // Test all nonzero radix-four digits in parallel. The square-root
      // correction for digit k is k*(2*q + k*u), with u = weight / 2.
      val u = pad(part(weight, n - 1, 1), n)
      val t = low(shift(rem, 2), n)
      val base = root.?(low(shift(quotient, 1), n), den)
      val delta = root.?(u, 0.U(n))
      val cost1 = union(base, delta)
      val cost2 = union(low(shift(base, 1), n), low(shift(delta, 2), n))
      val curQ3 = q3.get
      val base3 = root.?(low(shift(curQ3, 1), n), den3)
      val delta9 = root.?(union(u, low(shift(u, 3), n)), 0.U(n))
      val w3 = n + 1
      val notBase3 = (pad(base3, w3).asBits ^ ones(w3).asBits).asUInt
      val notDelta9 = (pad(delta9, w3).asBits ^ ones(w3).asBits).asUInt
      val (csaS, csaC) = csa32(pad(t, w3), notBase3, notDelta9, w3)
      val diff3 = fastAdd(csaS, union(csaC, 1.U(w3)), w3, cin = true)
      val ge3 = !bit(diff3, n)
      val res3 = low(diff3, n)
      val (res2, lt2) = fastSub(t, cost2, n)
      val (res1, lt1) = fastSub(t, cost1, n)
      val ge2 = !lt2
      val ge1 = !lt1
      val residue = ge3.?(res3, ge2.?(res2, ge1.?(res1, t)))
      val digit = union(ge2.?(weight, 0.U(n)), (ge3 | (ge1 & !ge2)).?(u, 0.U(n)))
      val q3Plus1 = union(curQ3, union(u, weight))
      val q3Plus2 = union(fastAdd(curQ3, low(shift(weight, 1), n), n), weight)
      val q3Plus3 = union(fastAdd(curQ3, low(shift(u, 3), n), n), u)
      val updatedQ3 = ge3.?(q3Plus3, ge2.?(q3Plus2, ge1.?(q3Plus1, curQ3)))
      (residue, union(quotient, digit), pad(part(weight, n - 1, 2), n), Some(updatedQ3))
    val decrement = low(count - 1.U(6), 6)
    val active = any(weight, n)
    when(any(count, 6)) {
      count := decrement
      when(active) {
        rem := nextRem
        quotient := nextQ
        weight := nextW
        q3.foreach(_ := nextQ3.get)
      }
    }
    when(start) {
      count := steps
      rem := early.?(leading._1, initial)
      quotient := early.?(leading._2, unit)
      weight := early.?(leading._3, first)
      q3.foreach(_ := (BigInt(3) << digits).U(n))
    }
    val sig = resizeSig(cat(low(quotient, digits + 1), any(rem, n).asBits.asUInt), digits + 2, p + 2)
    val roundedSig = if vector then enabled(sig, p + 2, true.B) else sig
    val data = Raw(delay(a.sign ^ (!sqrt & b.sign), start), enabled(exponent, 13, start), roundedSig,
      delay(a.zero | (!sqrt & b.inf), start), delay(a.inf | (!sqrt & b.zero), start),
      delay(a.nan | (!sqrt & b.nan), start), delay(nv, start))
    val result = fmt.round(data, enabled(rm, 3, start), data.snan, delay(dz, start), vector = vector)
    (if vector then result.pipe(fmt.w, true.B) else result, !any(count, 6))
