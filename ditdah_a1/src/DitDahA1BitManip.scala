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
  val zbs = for immediate <- Seq(false, true); (name, upper, function) <- Seq(("bclr", 0x24, 1), ("bext", 0x24, 5), ("binv", 0x34, 1), ("bset", 0x14, 1)) yield
    if immediate then shift(name + "i", 0x13, function, upper / 2) else register(name, 0x33, function, upper)
  def encodings(p: DitDahA1Parameter) =
    (if p.enableZba then zba else Seq.empty) ++ (if p.enableZbb then zbb else Seq.empty) ++
    (if p.enableZbc then zbc else Seq.empty) ++ (if p.enableZbs then zbs else Seq.empty) ++
    (if p.enableZicond then Seq(register("czero.eqz", 0x33, 5, 7), register("czero.nez", 0x33, 7, 7)) else Seq.empty)

  val ctrlBits: Int = 29
  val slowBmBit: Int = 24

  def isSlowCtrl(exCtrl: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    exCtrl.asBits.bit(slowBmBit)

  // Pre-decode 1-hot EX control flags once in Decode (zero 32-bit pattern comparators in EX).
  // Bit map:
  //   [0]=zbaAdd [1]=zbaUw [2]=zbaSh1 [3]=zbaSh2 [4]=zbaSh3 [5]=isSlliUw
  //   [6]=isAndn [7]=isOrn [8]=isXnor [9]=isMin [10]=isMinu [11]=isMax [12]=isMaxu
  //   [13]=isRol [14]=isRor [15]=isRolw [16]=isRorw [17]=isRori [18]=isRoriw
  //   [19]=isBclr [20]=isBset [21]=isBinv [22]=isBext [23]=specialHit [24]=isSlowBm
  //   [28:25]=specialKind (1..6=clz/ctz/cpop/clzw/ctzw/cpopw, 7=sext.b, 8=sext.h, 9=zext.h,
  //                        10=orc.b, 11=rev8, 12=clmul, 13=clmulr, 14=clmulh, 15=czero)
  def encodeCtrl(p: DitDahA1Parameter, insn: Referable[Bits], op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val alu = (op === DitDahA1Isa.AluImmediate.U(DitDahA1Isa.operationBits)) |
      (op === DitDahA1Isa.AluRegister.U(DitDahA1Isa.operationBits))
    val encMap = encodings(p).map { (name, mask, enc) => name -> (mask, enc) }.toMap
    def hit(name: String)(using Block): Referable[Bool] =
      encMap.get(name) match
        case None => false.B
        case Some((mask, encoding)) =>
          alu & ((insn & BigInt(mask).B(32)) === BigInt(encoding).B(32))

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

    val hClz = hit("clz"); val hCtz = hit("ctz"); val hCpop = hit("cpop")
    val hClzw = hit("clzw"); val hCtzw = hit("ctzw"); val hCpopw = hit("cpopw")
    val hSextB = hit("sext.b"); val hSextH = hit("sext.h"); val hZextH = hit("zext.h")
    val hOrcB = hit("orc.b"); val hRev8 = hit("rev8")
    val hClmul = hit("clmul"); val hClmulr = hit("clmulr"); val hClmulh = hit("clmulh")
    val hCzero = hit("czero.eqz") | hit("czero.nez")

    val isSlowBm = hClz | hCtz | hCpop | hClzw | hCtzw | hCpopw | hClmul | hClmulr | hClmulh
    val specialList = Seq(
      (hClz, 1), (hCtz, 2), (hCpop, 3), (hClzw, 4), (hCtzw, 5), (hCpopw, 6),
      (hSextB, 7), (hSextH, 8), (hZextH, 9), (hOrcB, 10), (hRev8, 11),
      (hClmul, 12), (hClmulr, 13), (hClmulh, 14), (hCzero, 15)
    )
    val specialHit = specialList.map(_._1).reduce(_ | _)
    val specialKind = specialList.map { (h, code) => h.?(code.B(4), 0.B(4)) }.reduce(_ | _)

    val flags = Seq[Referable[Bool]](
      zbaAdd, zbaUw, zbaSh1, zbaSh2, zbaSh3, isSlliUw,
      isAndn, isOrn, isXnor, isMin, isMinu, isMax, isMaxu,
      isRol, isRor, isRolw, isRorw, isRori, isRoriw,
      isBclr, isBset, isBinv, isBext, specialHit, isSlowBm
    ).reverse.map[Referable[Bits]](_.asBits).reduce(_ ## _)
    (specialKind ## flags).asUInt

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
    val ctrl = in.decoded.exCtrl.asBits
    val specialKind = ctrl.bits(28, 25)
    val fn = in.decoded.functionCode.map(_.asBits.bits(2, 0)).getOrElse(in.decoded.instruction.instruction.asBits.bits(14, 12))
    val a = in.operand1.asBits
    val b = in.operand2.asBits

    val zbaAdd = if p.enableZba then ctrl.bit(0) else false.B
    val zbaUw = if p.enableZba then ctrl.bit(1) else false.B
    val zbaSh1 = if p.enableZba then ctrl.bit(2) else false.B
    val zbaSh2 = if p.enableZba then ctrl.bit(3) else false.B
    val zbaSh3 = if p.enableZba then ctrl.bit(4) else false.B
    val isSlliUw = if p.enableZba then ctrl.bit(5) else false.B

    val isAndn = if p.enableZbb then ctrl.bit(6) else false.B
    val isOrn = if p.enableZbb then ctrl.bit(7) else false.B
    val isXnor = if p.enableZbb then ctrl.bit(8) else false.B
    val isMin = if p.enableZbb then ctrl.bit(9) else false.B
    val isMinu = if p.enableZbb then ctrl.bit(10) else false.B
    val isMax = if p.enableZbb then ctrl.bit(11) else false.B
    val isMaxu = if p.enableZbb then ctrl.bit(12) else false.B
    val isRol = if p.enableZbb then ctrl.bit(13) else false.B
    val isRor = if p.enableZbb then ctrl.bit(14) else false.B
    val isRolw = if p.enableZbb then ctrl.bit(15) else false.B
    val isRorw = if p.enableZbb then ctrl.bit(16) else false.B
    val isRori = if p.enableZbb then ctrl.bit(17) else false.B
    val isRoriw = if p.enableZbb then ctrl.bit(18) else false.B
    val isBclr = if p.enableZbs then ctrl.bit(19) else false.B
    val isBset = if p.enableZbs then ctrl.bit(20) else false.B
    val isBinv = if p.enableZbs then ctrl.bit(21) else false.B
    val isBext = if p.enableZbs then ctrl.bit(22) else false.B
    val hasSpecial = p.enableZbb || p.enableZbc || p.enableZicond
    val specialHit = if hasSpecial then ctrl.bit(23) else false.B

    def extend(x: Referable[Bits], sign: Boolean = false)(using Block) =
      ((if sign then x.bit(x.width - 1).?(((BigInt(1) << (64 - x.width)) - 1).B(64 - x.width), 0.B(64 - x.width)) else 0.B(64 - x.width)) ## x).asUInt

    val specialChoices = scala.collection.mutable.ArrayBuffer.empty[Referable[Bits]]
    def addSpecial(code: Int, v: Referable[UInt])(using Block): Unit =
      specialChoices += (specialKind === code.B(4)).?(v, 0.U(64)).asBits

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
      addSpecial(1, c64(0))
      addSpecial(2, c64(1))
      addSpecial(3, c64(2))
      addSpecial(4, c32(0))
      addSpecial(5, c32(1))
      addSpecial(6, c32(2))
      addSpecial(7, extend(a.bits(7, 0), true))
      addSpecial(8, extend(a.bits(15, 0), true))
      addSpecial(9, extend(a.bits(15, 0)))
      addSpecial(10, (0 until 8).reverse.map(i => (a.bits(i * 8 + 7, i * 8) =/= 0.B(8)).?(255.B(8), 0.B(8))).reduce(_ ## _).asUInt)
      addSpecial(11, (0 until 8).map(i => a.bits(i * 8 + 7, i * 8)).reduce(_ ## _).asUInt)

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
      addSpecial(12, clmulProd.bits(63, 0).asUInt)
      addSpecial(13, clmulProd.bits(126, 63).asUInt)
      addSpecial(14, (0.B(1) ## clmulProd.bits(126, 64)).asUInt)

    if p.enableZicond then
      val bZero = b === 0.B(64)
      val isNez = fn.bit(1)
      addSpecial(15, (isNez === bZero).?(a, 0.B(64)).asUInt)

    def orTree(xs: Seq[Referable[Bits]]): Referable[Bits] =
      if xs.isEmpty then 0.B(64)
      else
        var cur = xs
        while cur.size > 1 do
          cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
        cur.head

    val specialData = orTree(specialChoices.toSeq)
    new Decoded(
      zbaAdd, zbaUw, zbaSh1, zbaSh2, zbaSh3, isSlliUw,
      isAndn, isOrn, isXnor,
      isMin, isMinu, isMax, isMaxu,
      isRol, isRor, isRolw, isRorw, isRori, isRoriw,
      isBclr, isBset, isBinv, isBext,
      specialHit, specialData.asUInt
    )

class DitDahA1BitManipUnitIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val instruction = Flipped(UInt(32))
  val operation = Flipped(UInt(DitDahA1Isa.operationBits))
  val operand1 = Flipped(UInt(64))
  val operand2 = Flipped(UInt(64))
  val exCtrl = Aligned(UInt(DitDahA1BitManip.ctrlBits))
  val specialHit = Aligned(Bool())
  val specialVal = Aligned(UInt(64))
  val slowBm = Aligned(Bool())

@generator
object DitDahA1BitManipUnit
    extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1BitManipUnitIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1BitManipUnit"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1BitManipUnitIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val ctrl = DitDahA1BitManip.encodeCtrl(parameter, io.instruction.asBits, io.operation)
    val pkt = Wire(new IssuedPacket(parameter))
    pkt.operand1 := io.operand1
    pkt.operand2 := io.operand2
    pkt.operand3.foreach(_ := 0.U(parameter.floatingPointBits))
    pkt.decoded.instruction.pc := 0.U(64)
    pkt.decoded.instruction.instruction := io.instruction
    pkt.decoded.instruction.length := 4.U(3)
    pkt.decoded.instruction.tag := 0.U(8)
    pkt.decoded.instruction.fault := false.B
    pkt.decoded.instruction.cause := 0.U(64)
    pkt.decoded.instruction.tval := 0.U(64)
    pkt.decoded.instruction.predictedTaken := false.B
    pkt.decoded.instruction.predictedPc.foreach(_ := 0.U(64))
    pkt.decoded.instruction.predictedHistory.foreach(_ := 0.U(64))
    pkt.decoded.instruction.rasSp.foreach(_ := 0.U(4))
    pkt.decoded.instruction.rasCnt.foreach(_ := 0.U(5))
    pkt.decoded.instruction.guestValue.foreach(_ := 0.U(62))
    pkt.decoded.instruction.implicitRead.foreach(_ := false.B)
    pkt.decoded.instruction.gva.foreach(_ := false.B)
    pkt.decoded.operation := io.operation
    pkt.decoded.functionCode.foreach(_ := (io.instruction.asBits.bit(30).asBits ## io.instruction.asBits.bits(14, 12)).asUInt)
    pkt.decoded.rs1 := io.instruction.asBits.bits(19, 15).asUInt
    pkt.decoded.rs2 := io.instruction.asBits.bits(24, 20).asUInt
    pkt.decoded.rd := io.instruction.asBits.bits(11, 7).asUInt
    pkt.decoded.usesRs1 := true.B
    pkt.decoded.usesRs2 := true.B
    pkt.decoded.writesRd := true.B
    pkt.decoded.serializing := false.B
    pkt.decoded.immediate := 0.U(64)
    pkt.decoded.exCtrl := ctrl
    pkt.decoded.floating.foreach(_ := false.B)
    pkt.decoded.fpWrite.foreach(_ := false.B)
    pkt.decoded.vector.foreach(_ := false.B)

    val bm = DitDahA1BitManip.decodeAndSpecial(parameter, pkt)
    val slow = DitDahA1BitManip.isSlowCtrl(ctrl)
    io.exCtrl := ctrl
    io.specialHit := bm.specialHit
    io.specialVal := bm.specialVal
    io.slowBm := slow

    DitDahA1Formal.safety(parameter):
      val ctrlBits = ctrl.asBits
      val kind = ctrlBits.bits(28, 25).asUInt
      // Primary bitmanip category flags are mutually exclusive (at most 1 hot).
      val catFlags = Seq(
        bm.zbaAdd, bm.isSlliUw,
        bm.isAndn, bm.isOrn, bm.isXnor,
        bm.isMin, bm.isMinu, bm.isMax, bm.isMaxu,
        bm.isRol, bm.isRor, bm.isRolw, bm.isRorw, bm.isRori, bm.isRoriw,
        bm.isBclr, bm.isBset, bm.isBinv, bm.isBext,
        bm.specialHit
      )
      val catSum = catFlags.map(f => (0.B(4) ## f.asBits).asUInt).reduce((x, y) => (x + y).asBits.bits(4, 0).asUInt)
      DitDahA1Formal.assertActive(catSum <= 1.U(5), "bm_ctrl_categories_onehot0")
      // Zba shift-amount flags are mutually exclusive and imply zbaAdd.
      val shSum = Seq(bm.zbaSh1, bm.zbaSh2, bm.zbaSh3).map(f => (0.B(1) ## f.asBits).asUInt).reduce((x, y) => (x + y).asBits.bits(1, 0).asUInt)
      DitDahA1Formal.assertActive(shSum <= 1.U(2), "bm_zba_shift_onehot0")
      DitDahA1Formal.assertActive(!(bm.zbaUw | bm.zbaSh1 | bm.zbaSh2 | bm.zbaSh3) | bm.zbaAdd, "bm_zba_subflags_imply_add")
      // specialHit <-> kind != 0, and isSlowCtrl exactness.
      DitDahA1Formal.assertActive(bm.specialHit === (kind =/= 0.U(4)), "bm_special_hit_matches_kind")
      val expectedSlow = ((kind >= 1.U(4)) & (kind <= 6.U(4))) | ((kind >= 12.U(4)) & (kind <= 14.U(4)))
      DitDahA1Formal.assertActive(slow === expectedSlow, "bm_slow_ctrl_exact")
      DitDahA1Formal.assertActive(bm.specialHit | (bm.specialVal === 0.U(64)), "bm_special_val_zero_when_inactive")

      val a = io.operand1.asBits
      val b = io.operand2.asBits
      if parameter.enableZbb then
        DitDahA1Formal.assertActive(!(kind === 1.U(4)) | (bm.specialVal <= 64.U(64)), "bm_clz_range")
        DitDahA1Formal.assertActive(!(kind === 2.U(4)) | (bm.specialVal <= 64.U(64)), "bm_ctz_range")
        DitDahA1Formal.assertActive(!(kind === 3.U(4)) | (bm.specialVal <= 64.U(64)), "bm_cpop_range")
        DitDahA1Formal.assertActive(!(kind === 4.U(4)) | (bm.specialVal <= 32.U(64)), "bm_clzw_range")
        DitDahA1Formal.assertActive(!(kind === 5.U(4)) | (bm.specialVal <= 32.U(64)), "bm_ctzw_range")
        DitDahA1Formal.assertActive(!(kind === 6.U(4)) | (bm.specialVal <= 32.U(64)), "bm_cpopw_range")
        DitDahA1Formal.assertActive(!((kind === 1.U(4)) & (io.operand1 === 0.U(64))) | (bm.specialVal === 64.U(64)), "bm_clz_zero")
        DitDahA1Formal.assertActive(!((kind === 2.U(4)) & (io.operand1 === 0.U(64))) | (bm.specialVal === 64.U(64)), "bm_ctz_zero")
        DitDahA1Formal.assertActive(!((kind === 3.U(4)) & (io.operand1 === 0.U(64))) | (bm.specialVal === 0.U(64)), "bm_cpop_zero")
        DitDahA1Formal.assertActive(
          !((kind === 3.U(4)) & (io.operand1 === BigInt("ffffffffffffffff", 16).U(64))) | (bm.specialVal === 64.U(64)),
          "bm_cpop_all_ones"
        )
        DitDahA1Formal.assertActive(!((kind === 1.U(4)) & a.bit(63)) | (bm.specialVal === 0.U(64)), "bm_clz_msb_set")
        DitDahA1Formal.assertActive(!((kind === 2.U(4)) & a.bit(0)) | (bm.specialVal === 0.U(64)), "bm_ctz_lsb_set")
        val sextBRef = (a.bit(7).?(BigInt("ffffffffffffff", 16).B(56), 0.B(56)) ## a.bits(7, 0)).asUInt
        val sextHRef = (a.bit(15).?(BigInt("ffffffffffff", 16).B(48), 0.B(48)) ## a.bits(15, 0)).asUInt
        val zextHRef = (0.B(48) ## a.bits(15, 0)).asUInt
        val rev8Ref = (0 until 8).map(i => a.bits(i * 8 + 7, i * 8)).reduce(_ ## _).asUInt
        val orcBRef = (0 until 8).reverse.map(i => (a.bits(i * 8 + 7, i * 8) =/= 0.B(8)).?(255.B(8), 0.B(8))).reduce(_ ## _).asUInt
        DitDahA1Formal.assertActive(!(kind === 7.U(4)) | (bm.specialVal === sextBRef), "bm_sext_b_exact")
        DitDahA1Formal.assertActive(!(kind === 8.U(4)) | (bm.specialVal === sextHRef), "bm_sext_h_exact")
        DitDahA1Formal.assertActive(!(kind === 9.U(4)) | (bm.specialVal === zextHRef), "bm_zext_h_exact")
        DitDahA1Formal.assertActive(!(kind === 10.U(4)) | (bm.specialVal === orcBRef), "bm_orc_b_exact")
        DitDahA1Formal.assertActive(!(kind === 11.U(4)) | (bm.specialVal === rev8Ref), "bm_rev8_exact")
      if parameter.enableZbc then
        DitDahA1Formal.assertActive(!((kind === 12.U(4)) & ((io.operand1 === 0.U(64)) | (io.operand2 === 0.U(64)))) | (bm.specialVal === 0.U(64)), "bm_clmul_zero")
        DitDahA1Formal.assertActive(!((kind === 12.U(4)) & (io.operand2 === 1.U(64))) | (bm.specialVal === io.operand1), "bm_clmul_by_one")
        DitDahA1Formal.assertActive(!((kind === 14.U(4)) & (io.operand2 === 1.U(64))) | (bm.specialVal === 0.U(64)), "bm_clmulh_by_one")
        DitDahA1Formal.assertActive(!((kind === 13.U(4)) & (io.operand2 === 1.U(64))) | (bm.specialVal === (0.B(63) ## a.bit(63).asBits).asUInt), "bm_clmulr_by_one")
      if parameter.enableZicond then
        val isNez = io.instruction.asBits.bit(13)
        val czeroRef = (isNez === (b === 0.B(64))).?(io.operand1, 0.U(64))
        DitDahA1Formal.assertActive(!(kind === 15.U(4)) | (bm.specialVal === czeroRef), "bm_czero_exact")

    DitDahA1Formal.cover(parameter):
      val kind = ctrl.asBits.bits(28, 25).asUInt
      if parameter.enableZba then DitDahA1Formal.coverActive(bm.zbaAdd & bm.zbaSh3, "bm_cover_zba_sh3add")
      if parameter.enableZbb then
        DitDahA1Formal.coverActive((kind === 1.U(4)) & (io.operand1 =/= 0.U(64)), "bm_cover_zbb_clz")
        DitDahA1Formal.coverActive((kind === 3.U(4)) & (bm.specialVal === 32.U(64)), "bm_cover_zbb_cpop_half")
        DitDahA1Formal.coverActive(kind === 11.U(4), "bm_cover_zbb_rev8")
      if parameter.enableZbc then DitDahA1Formal.coverActive((kind === 12.U(4)) & (bm.specialVal =/= 0.U(64)), "bm_cover_zbc_clmul")
      if parameter.enableZbs then DitDahA1Formal.coverActive(bm.isBext, "bm_cover_zbs_bext")
      if parameter.enableZicond then DitDahA1Formal.coverActive((kind === 15.U(4)) & (io.operand2 === 0.U(64)), "bm_cover_zicond_zero")
