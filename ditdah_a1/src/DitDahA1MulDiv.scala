// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.Block

class DitDahA1MulDivIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val input = Flipped(new Decoupled(new IssuedPacket(parameter)))
  val output = Aligned(new Decoupled(UInt(64)))
  val wordSum = Option.when(parameter.issueWidth >= 2)(Aligned(UInt(32)))
  val wordCarry = Option.when(parameter.issueWidth >= 2)(Aligned(UInt(32)))

@generator
object DitDahA1MulDiv extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1MulDivIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1MulDiv"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1MulDivIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val busy = RegInit(false.B)
    val valid = RegInit(false.B)
    val factor = Reg(UInt(64))
    val remaining = Reg(UInt(6))
    val work = Reg(UInt(128))
    val functionCode = Reg(UInt(3))
    val wordOperation = Reg(Bool())
    val negateResult = Reg(Bool())
    val divPhase = RegInit(0.U(2))
    val divA = Reg(UInt(64))
    val divSum = Reg(UInt(72))
    val divCarry = Reg(UInt(72))
    val divQ = Reg(UInt(64))
    val divQm = Reg(UInt(64))
    val divLzB = Reg(UInt(6))
    val mulSum = Reg(UInt(128))
    val mulCarry = Reg(UInt(128))
    // Both rows stay live through output backpressure, until the next input.
    io.wordSum.foreach(_ := mulSum.asBits.bits(31, 0).asUInt)
    io.wordCarry.foreach(_ := mulCarry.asBits.bits(31, 0).asUInt)
    val mulStage2 = busy & !functionCode.asBits.bit(2)
    def prefixAdd(a: Referable[Bits], b: Referable[Bits], cin: Referable[Bool], width: Int)(using Block): (Referable[Bits], Referable[Bool]) =
      val p0 = a ^ b
      val g0 = a & b
      val gBit0 = (g0.bit(0) | (p0.bit(0) & cin)).asBits
      var g: Referable[Bits] = if width > 1 then g0.bits(width - 1, 1) ## gBit0 else gBit0
      var p: Referable[Bits] = p0
      var step = 1
      while step < width do
        val gShift = g.bits(width - 1 - step, 0) ## 0.B(step)
        val pShift = p.bits(width - 1 - step, 0) ## 0.B(step)
        g = g | (p & gShift)
        p = p & pShift
        step = step * 2
      val carries = if width > 1 then g.bits(width - 2, 0) ## cin.asBits else cin.asBits
      (p0 ^ carries, g.bit(width - 1))

    // Second cycle: parallel-prefix 64-bit carry-select CPA (lo64 + hi64+0 / hi64+1).
    val (mulProdLo, loCarry) = prefixAdd(mulSum.asBits.bits(63, 0), mulCarry.asBits.bits(63, 0), false.B, 64)
    val (hi0, _) = prefixAdd(mulSum.asBits.bits(127, 64), mulCarry.asBits.bits(127, 64), false.B, 64)
    val (hi1, _) = prefixAdd(mulSum.asBits.bits(127, 64), mulCarry.asBits.bits(127, 64), true.B, 64)
    val mulProdHi = loCarry.?(hi1, hi0)
    val mulProd = (mulProdHi ## mulProdLo).asUInt
    io.output.valid := valid | mulStage2
    io.input.ready := (!busy & !valid) | (io.output.valid & io.output.ready)
    val lowProduct = functionCode === 0.U(3)
    val workLo = work.asBits.bits(63, 0).asUInt
    val workHi = work.asBits.bits(127, 64).asUInt
    val divided = functionCode.asBits.bit(1).?(workHi, workLo)
    val (negDivided, _) = prefixAdd(0.B(64), ~divided.asBits, true.B, 64)
    val corrected = negateResult.?(negDivided.asUInt, divided)
    val heldOut = functionCode.asBits.bit(2).?(corrected, (functionCode === 0.U(3)).?(workLo, workHi))
    // Select the two fresh product halves in parallel with the held result.
    val value = ((mulStage2 & lowProduct).?(mulProdLo, 0.B(64)) |
      (mulStage2 & !lowProduct).?(mulProdHi, 0.B(64)) |
      (!mulStage2).?(heldOut.asBits, 0.B(64))).asUInt
    io.output.bits := wordOperation.?((value.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## value.asBits.bits(31, 0)).asUInt, value)

    def clzTree(bits: Referable[Bits], width: Int)(using Block): (Referable[Bool], Referable[Bits]) =
      if width == 2 then
        val hi = bits.bit(1)
        val lo = bits.bit(0)
        (!(hi | lo), (!hi).asBits)
      else
        val half = width / 2
        val (hiZero, hiCnt) = clzTree(bits.bits(width - 1, half), half)
        val (loZero, loCnt) = clzTree(bits.bits(half - 1, 0), half)
        (hiZero & loZero, hiZero.?(1.B(1) ## loCnt, 0.B(1) ## hiCnt))

    def s7(v: Int)(using Block): Referable[UInt] = ((v & 0x7f) ^ 0x40).U(7)
    val qdsTable = Seq(
      (12, 3, -5, -13),
      (14, 4, -6, -15),
      (15, 4, -6, -16),
      (16, 5, -6, -18),
      (18, 6, -7, -20),
      (19, 6, -7, -21),
      (21, 6, -8, -22),
      (23, 7, -9, -24)
    )
    def pickThresh(k: Referable[UInt], col: Int)(using Block): Referable[UInt] =
      qdsTable.zipWithIndex.tail.foldLeft[Referable[UInt]](s7(qdsTable.head.productElement(col).asInstanceOf[Int])) {
        case (acc, (row, idx)) => (k === idx.U(3)).?(s7(row.productElement(col).asInstanceOf[Int]), acc)
      }

    val dScaled = (0.B(3) ## factor.asBits ## 0.B(5)).asUInt
    val dScaled2 = (0.B(2) ## factor.asBits ## 0.B(6)).asUInt
    val dKey = factor.asBits.bits(62, 60).asUInt
    val thrM2 = pickThresh(dKey, 0)
    val thrM1 = pickThresh(dKey, 1)
    val thrM0 = pickThresh(dKey, 2)
    val thrMm1 = pickThresh(dKey, 3)

    def srt4Step(
      s: Referable[UInt],
      c: Referable[UInt],
      qCur: Referable[UInt],
      qmCur: Referable[UInt]
    )(using Block): (Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt]) =
      val yRaw = (s.asBits.bits(69, 63).asUInt + c.asBits.bits(69, 63).asUInt).asBits.bits(6, 0)
      val yBias = ((!yRaw.bit(6)).asBits ## yRaw.bits(5, 0)).asUInt
      val isP2 = yBias >= thrM2
      val isP1 = !isP2 & (yBias >= thrM1)
      val isZero = !isP2 & !isP1 & (yBias >= thrM0)
      val isM1 = !isP2 & !isP1 & !isZero & (yBias >= thrMm1)
      val isM2 = !isP2 & !isP1 & !isZero & !isM1
      val s4 = s.asBits.bits(69, 0) ## 0.B(2)
      val c4 = c.asBits.bits(69, 0) ## 0.B(2)
      val addend = isP2.?(~dScaled2.asBits, isP1.?(~dScaled.asBits, isM1.?(dScaled.asBits, isM2.?(dScaled2.asBits, 0.B(72)))))
      val cin = isP2 | isP1
      val ns = isZero.?(s4, s4 ^ c4 ^ addend)
      val maj = (s4 & c4) | (s4 & addend) | (c4 & addend)
      val nc = isZero.?(c4, maj.bits(70, 0) ## cin.asBits)
      val qShift = qCur.asBits.bits(61, 0)
      val qmShift = qmCur.asBits.bits(61, 0)
      val nextQ = isP2.?(qShift ## 2.B(2), isP1.?(qShift ## 1.B(2),
        isZero.?(qShift ## 0.B(2), isM1.?(qmShift ## 3.B(2), qmShift ## 2.B(2))))).asUInt
      val nextQm = isP2.?(qShift ## 1.B(2), isP1.?(qShift ## 0.B(2),
        isZero.?(qmShift ## 3.B(2), isM1.?(qmShift ## 2.B(2), qmShift ## 1.B(2))))).asUInt
      (ns.asUInt, nc.asUInt, nextQ, nextQm)

    when(valid & io.output.ready) { valid := false.B }
    when(busy) {
      when(functionCode.asBits.bit(2)) {
        when(divPhase === 1.U(2)) {
          val (_, lzABits) = clzTree(divA.asBits, 64)
          val (_, lzBBits) = clzTree(factor.asBits, 64)
          val lzA = lzABits.asUInt
          val lzB = lzBBits.asUInt
          val bIsZero = factor === 0.U(64)
          val bIsOne = factor === 1.U(64)
          val (_, aGeB) = prefixAdd(divA.asBits, ~factor.asBits, true.B, 64)
          val aLtB = !aGeB
          when(bIsZero) {
            work := (divA.asBits ## BigInt("ffffffffffffffff", 16).B(64)).asUInt
            busy := false.B
            valid := true.B
            divPhase := 0.U(2)
          }.otherwise {
            when(bIsOne) {
              work := (0.B(64) ## divA.asBits).asUInt
              busy := false.B
              valid := true.B
              divPhase := 0.U(2)
            }.otherwise {
              when(aLtB) {
                work := (divA.asBits ## 0.B(64)).asUInt
                busy := false.B
                valid := true.B
                divPhase := 0.U(2)
              }.otherwise {
                val diff = (lzB - lzA).asBits.bits(5, 0).asUInt
                val diffPlus1 = (diff + 1.U(6)).asBits.bits(5, 0).asUInt
                val itersMinus1 = (0.B(2) ## diffPlus1.asBits.bits(5, 2)).asUInt
                val aNorm = (divA << lzA).asBits.bits(63, 0)
                val dNorm = (factor << lzB).asBits.bits(63, 0).asUInt
                val dMod = diff.asBits.bits(1, 0).asUInt
                val initSum = (dMod === 0.U(2)).?(0.B(7) ## aNorm ## 0.B(1),
                  (dMod === 1.U(2)).?(0.B(6) ## aNorm ## 0.B(2),
                    (dMod === 2.U(2)).?(0.B(5) ## aNorm ## 0.B(3),
                      0.B(8) ## aNorm))).asUInt
                factor := dNorm
                divLzB := lzB
                divSum := initSum
                divCarry := 0.U(72)
                divQ := 0.U(64)
                divQm := 0.U(64)
                remaining := itersMinus1
                divPhase := 2.U(2)
              }
            }
          }
        }.otherwise {
          when(divPhase === 2.U(2)) {
            val (s1, c1, q1, qm1) = srt4Step(divSum, divCarry, divQ, divQm)
            val (s2, c2, q2, qm2) = srt4Step(s1, c1, q1, qm1)
            divSum := s2
            divCarry := c2
            divQ := q2
            divQm := qm2
            when(remaining === 0.U(6)) {
              divPhase := 3.U(2)
            }.otherwise {
              remaining := (remaining - 1.U(6)).asBits.bits(5, 0).asUInt
            }
          }.otherwise {
            // Final 72-bit parallel-prefix CPA in parallel with +dScaled fixup CPA, then unscale by divLzB.
            val (remRaw, _) = prefixAdd(divSum.asBits, divCarry.asBits, false.B, 72)
            val fixS = divSum.asBits ^ divCarry.asBits ^ dScaled.asBits
            val fixMaj = (divSum.asBits & divCarry.asBits) | (divSum.asBits & dScaled.asBits) | (divCarry.asBits & dScaled.asBits)
            val fixC = fixMaj.bits(70, 0) ## 0.B(1)
            val (remPlusD, _) = prefixAdd(fixS, fixC, false.B, 72)
            val remNeg = remRaw.bit(71)
            val remSel = remNeg.?(remPlusD, remRaw).bits(68, 5).asUInt
            val remFinal = (remSel >> divLzB).asBits.bits(63, 0)
            val qFinal = remNeg.?(divQm, divQ).asBits
            work := (remFinal ## qFinal).asUInt
            busy := false.B
            valid := true.B
            divPhase := 0.U(2)
          }
        }
      }.otherwise {
        busy := false.B
        when(!io.output.ready) {
          work := mulProd
          valid := true.B
        }
      }
    }
    when(io.input.valid & io.input.ready) {
      val encoding = io.input.bits.decoded.instruction.instruction.asBits
      val function = if parameter.enableC then io.input.bits.decoded.functionCode.get.asBits.bits(2, 0).asUInt else encoding.bits(14, 12).asUInt
      val division = function.asBits.bit(2)
      val signed = division & !function.asBits.bit(0)
      val word = encoding.bits(6, 0) === 0x3b.B(7)
      val operands = Seq(io.input.bits.operand1, io.input.bits.operand2).map { value =>
        val extended = ((signed & value.asBits.bit(31)).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## value.asBits.bits(31, 0)).asUInt
        word.?(extended, value)
      }
      val a = operands(0)
      val b = operands(1)
      val negativeA = signed & a.asBits.bit(63)
      val negativeB = signed & b.asBits.bit(63)
      val (negA, _) = prefixAdd(0.B(64), ~a.asBits, true.B, 64)
      val (negB, _) = prefixAdd(0.B(64), ~b.asBits, true.B, 64)
      val absoluteA = negativeA.?(negA.asUInt, a)
      val absoluteB = negativeB.?(negB.asUInt, b)
      val rawA = io.input.bits.operand1
      val rawB = io.input.bits.operand2
      val signedA = ((function === 1.U(3)) | (function === 2.U(3))) & rawA.asBits.bit(63)
      val signedB = (function === 1.U(3)) & rawB.asBits.bit(63)
      // First cycle: Radix-4 Booth 65x65 partial products + 3:2 CSA Wallace reduction (zero CPA).
      val aSignBit = signedA.asBits
      val a66 = aSignBit ## aSignBit ## rawA.asBits
      val a66x2 = aSignBit ## rawA.asBits ## 0.B(1)
      val bBits = rawB.asBits
      val bSign = signedB
      def bBit(idx: Int): Referable[Bool] =
        if idx < 0 then false.B
        else if idx < 64 then bBits.bit(idx)
        else bSign
      val negBits = scala.collection.mutable.ArrayBuffer.empty[Referable[Bool]]
      val ppRows = (0 until 33).map { k =>
        val b0 = bBit(2 * k - 1)
        val b1 = bBit(2 * k)
        val b2 = bBit(2 * k + 1)
        val one = b0 ^ b1
        val two = (b2 & !b1 & !b0) | (!b2 & b1 & b0)
        val neg = b2 & !(b1 & b0)
        negBits += neg
        val mag = one.?(a66, two.?(a66x2, 0.B(66)))
        val raw = neg.?(~mag, mag)
        val s = raw.bit(65)
        val ns = !s
        val shift = 2 * k
        val ext = if k == 0 then ns.asBits ## s.asBits ## s.asBits ## raw
          else 1.B(1) ## ns.asBits ## raw
        val top = shift + ext.width
        val trimmed = if top > 128 then ext.bits(128 - shift - 1, 0) else ext
        val paddedHi = if top < 128 then 0.B(128 - top) ## trimmed else trimmed
        if shift == 0 then paddedHi else paddedHi ## 0.B(shift)
      }
      val negVec = 0.B(63) ## (0 until 33).reverse.map(k =>
        if k == 32 then negBits(k).asBits else 0.B(1) ## negBits(k).asBits
      ).reduce(_ ## _)
      var rows: Seq[Referable[Bits]] = ppRows :+ negVec
      while rows.size > 2 do
        val nxt = scala.collection.mutable.ArrayBuffer.empty[Referable[Bits]]
        var idx = 0
        while idx + 2 < rows.size do
          val x = rows(idx)
          val y = rows(idx + 1)
          val z = rows(idx + 2)
          nxt += (x ^ y ^ z)
          val maj = (x & y) | (y & z) | (x & z)
          nxt += (maj.bits(126, 0) ## 0.B(1))
          idx += 3
        while idx < rows.size do
          nxt += rows(idx)
          idx += 1
        rows = nxt.toSeq
      mulSum := rows(0).asUInt
      mulCarry := rows(1).asUInt
      divA := absoluteA
      factor := absoluteB
      remaining := word.?(7.U(6), 15.U(6))
      divPhase := division.?(1.U(2), 0.U(2))
      functionCode := function
      wordOperation := word
      negateResult := function.asBits.bit(1).?(negativeA, (negativeA ^ negativeB) & (b =/= 0.U(64)))
      busy := true.B
    }

    // Embedded Formal/{Safety,Cover} layer for Booth/Wallace multiply + Radix-16 SRT divider.
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(!(busy & valid), "muldiv_busy_valid_mutex")
      DitDahA1Formal.assertActive(io.output.valid === (valid | mulStage2), "muldiv_output_valid_exact")
      DitDahA1Formal.assertActive(
        io.input.ready === ((!busy & !valid) | (io.output.valid & io.output.ready)),
        "muldiv_input_ready_exact"
      )
      DitDahA1Formal.assertActive(
        !(busy & functionCode.asBits.bit(2)) | (divPhase =/= 0.U(2)),
        "muldiv_div_phase_active"
      )
      DitDahA1Formal.assertActive(
        !(busy & functionCode.asBits.bit(2) & wordOperation & (divPhase === 1.U(2))) |
          (divA.asBits.bits(63, 32) === 0.B(32)),
        "muldiv_word_div_operand_bounded"
      )
      DitDahA1Formal.assertActive(
        !(busy & functionCode.asBits.bit(2)) | (remaining <= 15.U(6)),
        "muldiv_div_remaining_bounded"
      )
      DitDahA1Formal.assertActive(
        !(busy & functionCode.asBits.bit(2) & wordOperation) | (remaining <= 7.U(6)),
        "muldiv_word_div_remaining_bounded"
      )
      DitDahA1Formal.assertActive(
        !(io.output.valid & wordOperation) |
          (io.output.bits.asBits.bits(63, 32) === io.output.bits.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32))),
        "muldiv_word_sign_extended"
      )
      // Carry-select 64+64 CPA equivalence against direct 128-bit sum.
      val refCpa128 = (mulSum + mulCarry).asBits.bits(127, 0).asUInt
      DitDahA1Formal.assertActive(!mulStage2 | (mulProd === refCpa128), "muldiv_cpa_exact_128")
      DitDahA1Formal.assertDecoupledStable(io.output.valid, io.output.ready, io.output.bits.asBits, 64, "muldiv_output_stable")
      // Booth + Wallace CSA identity checks on accepted multiply instructions.
      val inEnc = io.input.bits.decoded.instruction.instruction.asBits
      val inFn = if parameter.enableC then io.input.bits.decoded.functionCode.get.asBits.bits(2, 0).asUInt else inEnc.bits(14, 12).asUInt
      val inWord = inEnc.bits(6, 0) === 0x3b.B(7)
      val inFireMul = io.input.valid & io.input.ready & !inFn.asBits.bit(2)
      val prevMul = RegInit(false.B)
      val prevFn = RegInit(0.U(3))
      val prevWord = RegInit(false.B)
      val prevA = RegInit(0.U(64))
      val prevB = RegInit(0.U(64))
      prevMul := inFireMul
      when(inFireMul) {
        prevFn := inFn
        prevWord := inWord
        prevA := io.input.bits.operand1
        prevB := io.input.bits.operand2
      }
      DitDahA1Formal.assertActive(!prevMul | mulStage2, "muldiv_mul_single_cycle_to_stage2")
      DitDahA1Formal.assertActive(
        !(prevMul & ((prevA === 0.U(64)) | (prevB === 0.U(64)))) | (mulProd === 0.U(128)),
        "muldiv_booth_wallace_zero_annihilator"
      )
      DitDahA1Formal.assertActive(
        !(prevMul & (prevFn === 0.U(3)) & (prevB === 1.U(64))) | (mulProd.asBits.bits(63, 0).asUInt === prevA),
        "muldiv_booth_wallace_mul_by_one"
      )
      DitDahA1Formal.assertActive(
        !(prevMul & (prevFn === 0.U(3)) & (prevA === 1.U(64))) | (mulProd.asBits.bits(63, 0).asUInt === prevB),
        "muldiv_booth_wallace_one_by_mul"
      )
      DitDahA1Formal.assertActive(
        !(prevMul & (prevFn === 0.U(3)) & (prevB === BigInt("ffffffffffffffff", 16).U(64))) |
          (mulProd.asBits.bits(63, 0).asUInt === (0.U(64) - prevA).asBits.bits(63, 0).asUInt),
        "muldiv_booth_wallace_mul_by_neg_one"
      )
    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(mulStage2 & io.output.ready, "muldiv_cover_mul_complete")
      DitDahA1Formal.coverActive(mulStage2 & !io.output.ready, "muldiv_cover_mul_backpressure")
      DitDahA1Formal.coverActive(valid & functionCode.asBits.bit(2) & io.output.ready, "muldiv_cover_div_complete")
      DitDahA1Formal.coverActive(io.output.valid & io.output.ready & io.input.valid, "muldiv_cover_back_to_back")
      DitDahA1Formal.coverActive(io.output.valid & wordOperation & io.output.bits.asBits.bit(31), "muldiv_cover_word_negative")
