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
    val mulLL = Reg(UInt(64))
    val mulLH = Reg(UInt(64))
    val mulHL = Reg(UInt(64))
    val mulHH = Reg(UInt(64))
    val mulCorr = Reg(UInt(64))
    val mulStage2 = busy & !functionCode.asBits.bit(2)
    val midLoSum = ((0.B(2) ## mulLL.asBits.bits(63, 32)).asUInt +
      (0.B(2) ## mulLH.asBits.bits(31, 0)).asUInt +
      (0.B(2) ## mulHL.asBits.bits(31, 0)).asUInt).asBits
    val mulProdLo = (midLoSum.bits(31, 0) ## mulLL.asBits.bits(31, 0)).asUInt
    val mulProdHi = (mulHH + mulCorr +
      (0.B(32) ## mulLH.asBits.bits(63, 32)).asUInt +
      (0.B(32) ## mulHL.asBits.bits(63, 32)).asUInt +
      (0.B(62) ## midLoSum.bits(33, 32)).asUInt).asBits.bits(63, 0).asUInt
    val mulProd = (mulProdHi.asBits ## mulProdLo.asBits).asUInt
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
      val aLo = rawA.asBits.bits(31, 0).asUInt
      val aHi = rawA.asBits.bits(63, 32).asUInt
      val bLo = rawB.asBits.bits(31, 0).asUInt
      val bHi = rawB.asBits.bits(63, 32).asUInt
      mulLL := (aLo * bLo).asBits.bits(63, 0).asUInt
      mulLH := (aLo * bHi).asBits.bits(63, 0).asUInt
      mulHL := (aHi * bLo).asBits.bits(63, 0).asUInt
      mulHH := (aHi * bHi).asBits.bits(63, 0).asUInt
      mulCorr := (0.U(64) - signedA.?(rawB, 0.U(64)) - signedB.?(rawA, 0.U(64))).asBits.bits(63, 0).asUInt
      factor := absoluteB
      remaining := word.?(31.U(6), 63.U(6))
      work := (0.B(64) ## word.?((absoluteA.asBits.bits(31, 0) ## 0.B(32)).asUInt, absoluteA).asBits).asUInt
      functionCode := function
      wordOperation := word
      negateResult := function.asBits.bit(1).?(negativeA, (negativeA ^ negativeB) & (b =/= 0.U(64)))
      busy := true.B
    }
