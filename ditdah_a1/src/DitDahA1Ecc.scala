// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Minimum-weight odd-column Hsiao SECDED parity-check matrices and combinational codecs. */
object DitDahA1Ecc:
  private def weightColumns(checkBits: Int, weight: Int): Seq[Int] =
    (0 until (1 << checkBits)).filter(v => Integer.bitCount(v) == weight)

  /** Balanced Hsiao H-matrix data columns: all distinct, odd weight >= 3. */
  def columns(dataBits: Int): (Int, Seq[Int]) =
    dataBits match
      case 64 =>
        val w3 = weightColumns(8, 3) // 56 columns
        // 8 cyclic weight-5 complements of shifted {0,1,3} keep every row balanced at weight 26.
        val w5 = (0 until 8).map { i =>
          val clearMask = (1 << i) | (1 << ((i + 1) % 8)) | (1 << ((i + 3) % 8))
          0xff ^ clearMask
        }
        val cols = w3 ++ w5
        require(cols.size == 64 && cols.distinct.size == 64 && cols.forall(c => (Integer.bitCount(c) & 1) == 1 && Integer.bitCount(c) >= 3))
        (8, cols)
      case 32 =>
        val w3 = weightColumns(7, 3) // 35 columns
        val skip = Set((1 << 0) | (1 << 1) | (1 << 2), (1 << 2) | (1 << 3) | (1 << 4), (1 << 4) | (1 << 5) | (1 << 6))
        val cols = w3.filterNot(skip.contains)
        require(cols.size == 32 && cols.distinct.size == 32 && cols.forall(c => Integer.bitCount(c) == 3))
        (7, cols)
      case other =>
        throw IllegalArgumentException(s"Unsupported SECDED data width: $other")

  private def xorTree(bits: Seq[Referable[Bool]])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if bits.isEmpty then false.B
    else if bits.size == 1 then bits.head
    else
      val (left, right) = bits.splitAt(bits.size / 2)
      xorTree(left) ^ xorTree(right)

  private def orTree(bits: Seq[Referable[Bool]])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if bits.isEmpty then false.B
    else if bits.size == 1 then bits.head
    else
      val (left, right) = bits.splitAt(bits.size / 2)
      orTree(left) | orTree(right)

  private def andTree(bits: Seq[Referable[Bool]])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if bits.isEmpty then true.B
    else if bits.size == 1 then bits.head
    else
      val (left, right) = bits.splitAt(bits.size / 2)
      andTree(left) & andTree(right)

  private def packBits(bits: Seq[Referable[Bool]])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    bits.reverse.map[Referable[Bits]](_.asBits).reduce(_ ## _).asUInt

  def encode(dataBits: Int, data: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val (checkBits, cols) = columns(dataBits)
    val dBits = data.asBits
    val checks = (0 until checkBits).map { r =>
      val rowInputs = (0 until dataBits).collect { case j if ((cols(j) >> r) & 1) == 1 => dBits.bit(j) }
      xorTree(rowInputs)
    }
    packBits(checks)

  def decode(
    dataBits: Int,
    dataIn: Referable[UInt],
    checkIn: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt], Referable[UInt], Referable[Bool], Referable[Bool]) =
    val (checkBits, cols) = columns(dataBits)
    val dBits = dataIn.asBits
    val cBits = checkIn.asBits
    val synBits = (0 until checkBits).map { r =>
      val rowInputs = (0 until dataBits).collect { case j if ((cols(j) >> r) & 1) == 1 => dBits.bit(j) } :+ cBits.bit(r)
      xorTree(rowInputs)
    }
    val syndrome = packBits(synBits)
    // Every column of H has odd weight, so XOR of all codeword bits equals XOR of syndrome bits.
    val codewordBits = (0 until dataBits).map(dBits.bit) ++ (0 until checkBits).map(cBits.bit)
    val oddParity = xorTree(codewordBits)
    val anyErr = orTree(synBits)
    val sec = anyErr & oddParity
    val ded = anyErr & !oddParity

    val correctedData = (0 until dataBits).map { j =>
      val col = cols(j)
      val hit = andTree((0 until checkBits).map(r => if ((col >> r) & 1) == 1 then synBits(r) else !synBits(r)))
      dBits.bit(j) ^ hit
    }
    val correctedCheck = (0 until checkBits).map { r =>
      val hit = andTree((0 until checkBits).map(b => if b == r then synBits(b) else !synBits(b)))
      cBits.bit(r) ^ hit
    }
    (packBits(correctedData), packBits(correctedCheck), syndrome, sec, ded)

class DitDahA1Ecc64IO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val encData = Flipped(UInt(64))
  val encCheck = Aligned(UInt(8))
  val decDataIn = Flipped(UInt(64))
  val decCheckIn = Flipped(UInt(8))
  val decDataOut = Aligned(UInt(64))
  val decCheckOut = Aligned(UInt(8))
  val syndrome = Aligned(UInt(8))
  val sec = Aligned(Bool())
  val ded = Aligned(Bool())

class DitDahA1Ecc32IO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val encData = Flipped(UInt(32))
  val encCheck = Aligned(UInt(7))
  val decDataIn = Flipped(UInt(32))
  val decCheckIn = Flipped(UInt(7))
  val decDataOut = Aligned(UInt(32))
  val decCheckOut = Aligned(UInt(7))
  val syndrome = Aligned(UInt(7))
  val sec = Aligned(Bool())
  val ded = Aligned(Bool())

@generator
object DitDahA1Ecc64 extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1Ecc64IO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Ecc64"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1Ecc64IO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val encChk = DitDahA1Ecc.encode(64, io.encData)
    val (dOut, cOut, syn, sec, ded) = DitDahA1Ecc.decode(64, io.decDataIn, io.decCheckIn)
    io.encCheck := encChk
    io.decDataOut := dOut
    io.decCheckOut := cOut
    io.syndrome := syn
    io.sec := sec
    io.ded := ded
    DitDahA1RasFormal.ecc(parameter, 64, 8, io.encData, encChk, io.decDataIn, io.decCheckIn, dOut, cOut, syn, sec, ded)

@generator
object DitDahA1Ecc32 extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1Ecc32IO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Ecc32"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1Ecc32IO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val encChk = DitDahA1Ecc.encode(32, io.encData)
    val (dOut, cOut, syn, sec, ded) = DitDahA1Ecc.decode(32, io.decDataIn, io.decCheckIn)
    io.encCheck := encChk
    io.decDataOut := dOut
    io.decCheckOut := cOut
    io.syndrome := syn
    io.sec := sec
    io.ded := ded
    DitDahA1RasFormal.ecc(parameter, 32, 7, io.encData, encChk, io.decDataIn, io.decCheckIn, dOut, cOut, syn, sec, ded)
