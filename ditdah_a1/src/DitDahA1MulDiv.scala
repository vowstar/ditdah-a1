// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1MulDivIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val input = Flipped(new Decoupled(new IssuedPacket(parameter)))
  val output = Aligned(new Decoupled(UInt(64)))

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
    val mulSum = Reg(UInt(128))
    val mulCarry = Reg(UInt(128))
    val mulStage2 = busy & !functionCode.asBits.bit(2)
    // Second cycle: 64-bit carry-select CPA (parallel lo64 + hi64+0 / hi64+1) for half the delay of a 128-bit adder.
    val loSum65 = ((0.B(1) ## mulSum.asBits.bits(63, 0)).asUInt + (0.B(1) ## mulCarry.asBits.bits(63, 0)).asUInt).asBits
    val mulProdLo = loSum65.bits(63, 0)
    val loCarry = loSum65.bit(64)
    val hi0 = (mulSum.asBits.bits(127, 64).asUInt + mulCarry.asBits.bits(127, 64).asUInt).asBits.bits(63, 0)
    val hi1 = (mulSum.asBits.bits(127, 64).asUInt + mulCarry.asBits.bits(127, 64).asUInt + 1.U(64)).asBits.bits(63, 0)
    val mulProdHi = loCarry.?(hi1, hi0)
    val mulProd = (mulProdHi ## mulProdLo).asUInt
    io.output.valid := valid | mulStage2
    io.input.ready := (!busy & !valid) | (io.output.valid & io.output.ready)
    val activeWork = mulStage2.?(mulProd, work)
    val quotient = activeWork.asBits.bits(63, 0).asUInt
    val remainder = activeWork.asBits.bits(127, 64).asUInt
    val divided = functionCode.asBits.bit(1).?(remainder, quotient)
    val corrected = negateResult.?((0.U(64) - divided).asBits.bits(63, 0).asUInt, divided)
    val value = functionCode.asBits.bit(2).?(corrected, (functionCode === 0.U(3)).?(quotient, remainder))
    io.output.bits := wordOperation.?((value.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## value.asBits.bits(31, 0)).asUInt, value)
    when(valid & io.output.ready) { valid := false.B }
    when(busy) {
      when(functionCode.asBits.bit(2)) {
        val trial = work.asBits.bits(127, 63).asUInt
        val divisor = (0.B(1) ## factor.asBits).asUInt
        val subtract = trial >= divisor
        val nextRemainder = subtract.?((trial - divisor).asBits.bits(63, 0), trial.asBits.bits(63, 0))
        work := (nextRemainder ## work.asBits.bits(62, 0) ## subtract.asBits).asUInt
        remaining := (remaining - 1.U(6)).asBits.bits(5, 0).asUInt
        when(remaining === 0.U(6)) { busy := false.B; valid := true.B }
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
      val absoluteA = negativeA.?((0.U(64) - a).asBits.bits(63, 0).asUInt, a)
      val absoluteB = negativeB.?((0.U(64) - b).asBits.bits(63, 0).asUInt, b)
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
      factor := absoluteB
      remaining := word.?(31.U(6), 63.U(6))
      work := (0.B(64) ## word.?((absoluteA.asBits.bits(31, 0) ## 0.B(32)).asUInt, absoluteA).asBits).asUInt
      functionCode := function
      wordOperation := word
      negateResult := function.asBits.bit(1).?(negativeA, (negativeA ^ negativeB) & (b =/= 0.U(64)))
      busy := true.B
    }

    // Embedded Formal/{Safety,Cover} layer for Booth/Wallace multiply + restoring divider.
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(!(busy & valid), "muldiv_busy_valid_mutex")
      DitDahA1Formal.assertActive(io.output.valid === (valid | mulStage2), "muldiv_output_valid_exact")
      DitDahA1Formal.assertActive(
        io.input.ready === ((!busy & !valid) | (io.output.valid & io.output.ready)),
        "muldiv_input_ready_exact"
      )
      DitDahA1Formal.assertActive(
        !(busy & functionCode.asBits.bit(2) & wordOperation) | (remaining <= 31.U(6)),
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
