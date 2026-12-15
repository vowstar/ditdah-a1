// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

object DitDahA1BitManip:
  private def register(name: String, opcode: Int, function: Int, upper: Int) =
    (name, 0xfe00707fL, (upper.toLong << 25) | (function << 12) | opcode)
  private def unary(name: String, opcode: Int, function: Int, immediate: Int) =
    (name, 0xfff0707fL, (immediate.toLong << 20) | (function << 12) | opcode)
  private def shift(name: String, opcode: Int, function: Int, upper: Int) =
    (name, 0xfc00707fL, (upper.toLong << 26) | (function << 12) | opcode)
  val zba = (for uw <- Seq(false, true); amount <- 1 to 3 yield
    register(s"sh${amount}add${if uw then ".uw" else ""}", if uw then 0x3b else 0x33, amount * 2, 0x10)) ++
    Seq(register("add.uw", 0x3b, 0, 4), shift("slli.uw", 0x1b, 1, 2))
  val zbb = Seq(register("andn", 0x33, 7, 0x20), register("orn", 0x33, 6, 0x20), register("xnor", 0x33, 4, 0x20)) ++
    (for w <- Seq(false, true); (name, offset) <- Seq("clz" -> 0, "ctz" -> 1, "cpop" -> 2) yield unary(name + (if w then "w" else ""), if w then 0x1b else 0x13, 1, 0x600 + offset)) ++
    Seq("min", "minu", "max", "maxu").zipWithIndex.map((name, i) => register(name, 0x33, 4 + i, 5)) ++
    Seq(unary("sext.b", 0x13, 1, 0x604), unary("sext.h", 0x13, 1, 0x605), unary("zext.h", 0x3b, 4, 0x080)) ++
    (for w <- Seq(false, true); (name, function) <- Seq("rol" -> 1, "ror" -> 5) yield register(name + (if w then "w" else ""), if w then 0x3b else 0x33, function, 0x30)) ++
    Seq(shift("rori", 0x13, 5, 0x18), register("roriw", 0x1b, 5, 0x30), unary("orc.b", 0x13, 5, 0x287), unary("rev8", 0x13, 5, 0x6b8))
  val zbc = Seq(register("clmul", 0x33, 1, 5), register("clmulr", 0x33, 2, 5), register("clmulh", 0x33, 3, 5))
  private val zcbAliases = Map("sext.b" -> 0x9c65, "zext.h" -> 0x9c69, "sext.h" -> 0x9c6d, "add.uw" -> 0x9c71)
  val zbs = for immediate <- Seq(false, true); (name, upper, function) <- Seq(("bclr", 0x24, 1), ("bext", 0x24, 5), ("binv", 0x34, 1), ("bset", 0x14, 1)) yield
    if immediate then shift(name + "i", 0x13, function, upper / 2) else register(name, 0x33, function, upper)
  def encodings(p: DitDahA1Parameter) =
    (if p.enableZba then zba else Seq.empty) ++ (if p.enableZbb then zbb else Seq.empty) ++
    (if p.enableZbc then zbc else Seq.empty) ++ (if p.enableZbs then zbs else Seq.empty) ++
    (if p.enableZicond then Seq(register("czero.eqz", 0x33, 5, 7), register("czero.nez", 0x33, 7, 7)) else Seq.empty)

  final class Decoded(
    val zbaAdd: Referable[Bool],
    val zbaUw: Referable[Bool],
    val zbaSh1: Referable[Bool],
    val zbaSh2: Referable[Bool],
    val zbaSh3: Referable[Bool],
    val isSlliUw: Referable[Bool],
    val isAndn: Referable[Bool],
    val isOrn: Referable[Bool],
    val isXnor: Referable[Bool],
    val isMin: Referable[Bool],
    val isMinu: Referable[Bool],
    val isMax: Referable[Bool],
    val isMaxu: Referable[Bool],
    val isRol: Referable[Bool],
    val isRor: Referable[Bool],
    val isRolw: Referable[Bool],
    val isRorw: Referable[Bool],
    val isRori: Referable[Bool],
    val isRoriw: Referable[Bool],
    val isBclr: Referable[Bool],
    val isBset: Referable[Bool],
    val isBinv: Referable[Bool],
    val isBext: Referable[Bool],
    val specialHit: Referable[Bool],
    val specialVal: Referable[UInt]
  )

  def decodeAndSpecial(p: DitDahA1Parameter, in: Referable[IssuedPacket])(using Arena, Context, Block, InstanceContext): Decoded =
    val instruction = in.decoded.instruction.instruction.asBits
    val compressed = p.enableC.B & (in.decoded.instruction.length === 2.U(3))
    val alu = (in.decoded.operation === DitDahA1Isa.AluImmediate.U(5)) | (in.decoded.operation === DitDahA1Isa.AluRegister.U(5))
    val a = in.operand1.asBits
    val b = in.operand2.asBits
    val encMap = encodings(p).map { (name, mask, enc) => name -> (mask, enc) }.toMap
    def hit(name: String)(using Block): Referable[Bool] =
      encMap.get(name) match
        case None => false.B
        case Some((mask, encoding)) =>
          val full = (instruction & BigInt(mask).B(32)) === BigInt(encoding).B(32)
          val compact = if !p.enableC || !p.enableZcb then false.B else zcbAliases.get(name).map { op =>
            (instruction.bits(15, 0) & 0xfc7f.B(16)) === op.B(16)
          }.getOrElse(false.B)
          alu & compressed.?(compact, full)

    val isAddUw = hit("add.uw")
    val isSh1Add = hit("sh1add"); val isSh2Add = hit("sh2add"); val isSh3Add = hit("sh3add")
    val isSh1AddUw = hit("sh1add.uw"); val isSh2AddUw = hit("sh2add.uw"); val isSh3AddUw = hit("sh3add.uw")
    val isSlliUw = hit("slli.uw")
    val zbaUw = isAddUw | isSh1AddUw | isSh2AddUw | isSh3AddUw
    val zbaSh1 = isSh1Add | isSh1AddUw
    val zbaSh2 = isSh2Add | isSh2AddUw
    val zbaSh3 = isSh3Add | isSh3AddUw
    val zbaAdd = isAddUw | zbaSh1 | zbaSh2 | zbaSh3

    val isAndn = hit("andn"); val isOrn = hit("orn"); val isXnor = hit("xnor")
    val isMin = hit("min"); val isMinu = hit("minu"); val isMax = hit("max"); val isMaxu = hit("maxu")
    val isRol = hit("rol"); val isRor = hit("ror"); val isRolw = hit("rolw")
    val isRorw = hit("rorw"); val isRori = hit("rori"); val isRoriw = hit("roriw")
    val isBclr = hit("bclr") | hit("bclri")
    val isBset = hit("bset") | hit("bseti")
    val isBinv = hit("binv") | hit("binvi")
    val isBext = hit("bext") | hit("bexti")

    def extend(x: Referable[Bits], sign: Boolean = false)(using Block) =
      ((if sign then x.bit(x.width - 1).?(((BigInt(1) << (64 - x.width)) - 1).B(64 - x.width), 0.B(64 - x.width)) else 0.B(64 - x.width)) ## x).asUInt

    val specialChoices = scala.collection.mutable.ArrayBuffer.empty[(Referable[Bool], Referable[Bits])]
    def addSpecial(h: Referable[Bool], v: Referable[UInt])(using Block): Unit =
      specialChoices += ((h, h.?(v, 0.U(64)).asBits))

    if p.enableZbb then
      case class Counts(zero: Referable[Bool], leading: Referable[Bits], trailing: Referable[Bits], pop: Referable[Bits])
      def combine(lo: Counts, hi: Counts): Counts =
        val sum = (0.B(1) ## lo.pop).asUInt + (0.B(1) ## hi.pop).asUInt
        Counts(lo.zero & hi.zero,
          hi.zero.asBits ## hi.zero.?(lo.leading, hi.leading),
          lo.zero.asBits ## lo.zero.?(hi.trailing, lo.trailing),
          sum.asBits.bits(lo.pop.width, 0))
      def pairs(xs: Seq[Counts]) = xs.grouped(2).map(g => combine(g(0), g(1))).toSeq
      val bitPairs = (0 until 32).map { i =>
        val lo = a.bit(2 * i)
        val hi = a.bit(2 * i + 1)
        Counts(!lo & !hi, (!hi).asBits, (!lo).asBits, (lo & hi).asBits ## (lo ^ hi).asBits)
      }
      val bytes = pairs(pairs(bitPairs))
      val words = pairs(pairs(bytes))
      def results(c: Counts) =
        def zeros(n: Referable[Bits]) = (c.zero.asBits ## c.zero.?(0.B(n.width), n)).asUInt
        Seq(zeros(c.leading), zeros(c.trailing), c.pop.asUInt)
      val c32 = results(words.head)
      val c64 = results(combine(words.head, words.last))
      addSpecial(hit("clz"), c64(0))
      addSpecial(hit("ctz"), c64(1))
      addSpecial(hit("cpop"), c64(2))
      addSpecial(hit("clzw"), c32(0))
      addSpecial(hit("ctzw"), c32(1))
      addSpecial(hit("cpopw"), c32(2))
      addSpecial(hit("sext.b"), extend(a.bits(7, 0), true))
      addSpecial(hit("sext.h"), extend(a.bits(15, 0), true))
      addSpecial(hit("zext.h"), extend(a.bits(15, 0)))
      addSpecial(hit("orc.b"), (0 until 8).reverse.map(i => (a.bits(i * 8 + 7, i * 8) =/= 0.B(8)).?(255.B(8), 0.B(8))).reduce(_ ## _).asUInt)
      addSpecial(hit("rev8"), (0 until 8).map(i => a.bits(i * 8 + 7, i * 8)).reduce(_ ## _).asUInt)

    if p.enableZbc then
      def xorTree(xs: Seq[Referable[Bits]]): Referable[Bits] =
        var cur = xs
        while cur.size > 1 do
          cur = cur.grouped(2).map(g => if g.size == 2 then g(0) ^ g(1) else g(0)).toSeq
        cur.head
      val clmulProd = (0 until 127).map { k =>
        val lo = math.max(0, k - 63)
        val hi = math.min(63, k)
        xorTree((lo to hi).map(i => (a.bit(i) & b.bit(k - i)).asBits))
      }.reverse.reduce(_ ## _)
      addSpecial(hit("clmul"), clmulProd.bits(63, 0).asUInt)
      addSpecial(hit("clmulr"), clmulProd.bits(126, 63).asUInt)
      addSpecial(hit("clmulh"), (0.B(1) ## clmulProd.bits(126, 64)).asUInt)

    if p.enableZicond then
      val bZero = b === 0.B(64)
      val isEqz = hit("czero.eqz")
      val isNez = hit("czero.nez")
      addSpecial(isEqz | isNez, ((isEqz & !bZero) | (isNez & bZero)).?(a, 0.B(64)).asUInt)

    def select(xs: Seq[(Referable[Bool], Referable[Bits])]): (Referable[Bool], Referable[Bits]) =
      if xs.isEmpty then (false.B, 0.B(64))
      else if xs.size == 1 then xs.head
      else
        val (left, right) = xs.splitAt(xs.size / 2)
        val (lh, ld) = select(left)
        val (rh, rd) = select(right)
        (lh | rh, ld | rd)

    val (specialHit, specialData) = select(specialChoices.toSeq)
    new Decoded(
      zbaAdd, zbaUw, zbaSh1, zbaSh2, zbaSh3, isSlliUw,
      isAndn, isOrn, isXnor,
      isMin, isMinu, isMax, isMaxu,
      isRol, isRor, isRolw, isRorw, isRori, isRoriw,
      isBclr, isBset, isBinv, isBext,
      specialHit, specialData.asUInt
    )
