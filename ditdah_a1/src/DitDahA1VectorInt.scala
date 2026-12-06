// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

final case class VectorIntDecoded(
  valid: Referable[Bool],
  op: Referable[UInt],
  signed: Referable[Bool],
  widening: Referable[Bool],
  narrowing: Referable[Bool],
  wideVs2: Referable[Bool],
  wideVd: Referable[Bool],
  maskDest: Referable[Bool],
  noExecMask: Referable[Bool],
  carryMask: Referable[Bool],
  needsVs1: Referable[Bool],
  needsVs2: Referable[Bool],
  needsVd: Referable[Bool],
  useScalar: Referable[Bool],
  useImm: Referable[Bool],
  immZeroExt: Referable[Bool],
  isVrorVi: Referable[Bool],
  extShift: Referable[UInt],
  isZvbb: Referable[Bool]
)

/**
 * Lane-local integer, fixed-point, and Zvbb opcode encodings for DitDahA1VectorInt.
 *
 * Operand convention on VectorIntReq (64-bit per-lane beat):
 * - Single-width: vs1 (64b), vs2 (64b), vd (64b for MAC) -> result (64b), byteMask (8b).
 * - Mask-producing (Madc/Msbc/Mseq..Msgt): -> maskResult (8b), byteMask (8b element enables).
 * - Extension (ExtVf2/4/8): packed narrow source in low 32/16/8 bits of vs2 -> result (64b).
 * - Widening (.vv/.vx/.vi): vs1 (64b), vs2 (64b) -> {resultHi, result} (128b), {byteMaskHi, byteMask}.
 * - Widening (.wv/.wx): vs1 (64b), {vs2Hi, vs2} (128b) -> {resultHi, result} (128b).
 * - Widening MAC (Wmacc*): vs1 (64b), vs2 (64b), {vs2Hi, vd} (128b acc) -> {resultHi, result} (128b).
 * - Narrowing (Nsrl/Nsra/Nclip): vs1 (64b), {vs2Hi, vs2} (128b) -> result (64b), byteMask (8b).
 */
object VectorIntOp:
  val Add = 0
  val Sub = 1
  val Rsub = 2
  val And = 3
  val Or = 4
  val Xor = 5
  val Sll = 6
  val Srl = 7
  val Sra = 8
  val Min = 9
  val Max = 10
  val Adc = 11
  val Madc = 12
  val Sbc = 13
  val Msbc = 14
  val Mseq = 15
  val Msne = 16
  val Mslt = 17
  val Msle = 18
  val Msgt = 19
  val Merge = 20
  val Mv = 21
  val ExtVf2 = 22
  val ExtVf4 = 23
  val ExtVf8 = 24
  val Wadd = 25
  val Wsub = 26
  val WaddW = 27
  val WsubW = 28
  val Nsrl = 29
  val Nsra = 30
  val Sadd = 31
  val Ssub = 32
  val Aadd = 33
  val Asub = 34
  val Smul = 35
  val Ssrl = 36
  val Ssra = 37
  val Nclip = 38
  val Mul = 39
  val Mulh = 40
  val Mulhsu = 41
  val Madd = 42
  val Nmsub = 43
  val Macc = 44
  val Nmsac = 45
  val Wmul = 46
  val Wmulsu = 47
  val Wmacc = 48
  val Wmaccsu = 49
  val Wmaccus = 50
  val Div = 51
  val Rem = 52
  val Andn = 53
  val Brev = 54
  val Brev8 = 55
  val Rev8 = 56
  val Clz = 57
  val Ctz = 58
  val Cpop = 59
  val Rol = 60
  val Ror = 61
  val Wsll = 62

  def streams(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === Add.U(7)) | (op === Mul.U(7)) | (op === Macc.U(7))

  def isMulOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === Smul.U(7)) | ((op >= Mul.U(7)) & (op <= Wmaccus.U(7)))

  def isDivOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === Div.U(7)) | (op === Rem.U(7))

  def isMaskDestOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === Madc.U(7)) | (op === Msbc.U(7)) | ((op >= Mseq.U(7)) & (op <= Msgt.U(7)))

  def isNoExecMaskOp(op: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    (op === Adc.U(7)) | (op === Madc.U(7)) | (op === Sbc.U(7)) | (op === Msbc.U(7)) |
      (op === Merge.U(7)) | (op === Mv.U(7))

  def decode(instruction: Referable[UInt], enableZvbb: Boolean)
      (using Arena, Context, Block, InstanceContext): VectorIntDecoded =
    val insn = instruction.asBits
    val major = insn.bits(6, 0)
    val f3 = insn.bits(14, 12)
    val vs1 = insn.bits(19, 15).asUInt
    val vs2 = insn.bits(24, 20).asUInt
    val vm = insn.bit(25)
    val f6 = insn.bits(31, 26)
    val isOpV = major === 0x57.B(7)
    val isIvv = isOpV & (f3 === 0.B(3))
    val isMvv = isOpV & (f3 === 2.B(3))
    val isIvi = isOpV & (f3 === 3.B(3))
    val isIvx = isOpV & (f3 === 4.B(3))
    val isMvx = isOpV & (f3 === 6.B(3))
    val zvbbEn = if enableZvbb then true.B else false.B

    val valid = Wire(Bool()); valid := false.B
    val op = Wire(UInt(7)); op := 0.U(7)
    val signed = Wire(Bool()); signed := false.B
    val widening = Wire(Bool()); widening := false.B
    val narrowing = Wire(Bool()); narrowing := false.B
    val wideVs2 = Wire(Bool()); wideVs2 := false.B
    val wideVd = Wire(Bool()); wideVd := false.B
    val maskDest = Wire(Bool()); maskDest := false.B
    val noExecMask = Wire(Bool()); noExecMask := false.B
    val carryMask = Wire(Bool()); carryMask := false.B
    val needsVs1 = Wire(Bool()); needsVs1 := false.B
    val needsVs2 = Wire(Bool()); needsVs2 := true.B
    val needsVd = Wire(Bool()); needsVd := false.B
    val useScalar = Wire(Bool()); useScalar := false.B
    val useImm = Wire(Bool()); useImm := false.B
    val immZeroExt = Wire(Bool()); immZeroExt := false.B
    val isVrorVi = Wire(Bool()); isVrorVi := false.B
    val extShift = Wire(UInt(2)); extShift := 0.U(2)
    val isZvbb = Wire(Bool()); isZvbb := false.B

    def hit(cond: Referable[Bool], code: Int, sgn: Boolean = false, wide: Boolean = false,
            narr: Boolean = false, wVs2: Boolean = false, wVd: Boolean = false,
            mDst: Boolean = false, noMask: Boolean = false, cMask: Referable[Bool] = false.B,
            nVd: Boolean = false, uImm: Boolean = false, zvbb: Boolean = false)(using Block): Unit =
      when(cond) {
        valid := true.B
        op := code.U(7)
        signed := sgn.B
        widening := wide.B
        narrowing := narr.B
        wideVs2 := wVs2.B
        wideVd := wVd.B
        maskDest := mDst.B
        noExecMask := noMask.B
        carryMask := cMask
        needsVd := nVd.B
        immZeroExt := uImm.B
        isZvbb := zvbb.B
      }

    // OPIVV / OPIVX / OPIVI shared table
    val isIvvVx = isIvv | isIvx
    val isIvvVxVi = isIvv | isIvx | isIvi
    val isIvxVi = isIvx | isIvi
    hit(isIvvVxVi & (f6 === 0x00.B(6)), Add)
    hit(isIvvVx & (f6 === 0x01.B(6)) & zvbbEn, Andn, zvbb = true)
    hit(isIvvVx & (f6 === 0x02.B(6)), Sub)
    hit(isIvxVi & (f6 === 0x03.B(6)), Rsub)
    hit(isIvvVx & (f6 === 0x04.B(6)), Min, sgn = false)
    hit(isIvvVx & (f6 === 0x05.B(6)), Min, sgn = true)
    hit(isIvvVx & (f6 === 0x06.B(6)), Max, sgn = false)
    hit(isIvvVx & (f6 === 0x07.B(6)), Max, sgn = true)
    hit(isIvvVxVi & (f6 === 0x09.B(6)), And)
    hit(isIvvVxVi & (f6 === 0x0a.B(6)), Or)
    hit(isIvvVxVi & (f6 === 0x0b.B(6)), Xor)
    hit(isIvvVxVi & (f6 === 0x10.B(6)) & !vm, Adc, noMask = true, cMask = true.B)
    hit(isIvvVxVi & (f6 === 0x11.B(6)), Madc, mDst = true, noMask = true, cMask = !vm)
    hit(isIvvVx & (f6 === 0x12.B(6)) & !vm, Sbc, noMask = true, cMask = true.B)
    hit(isIvvVx & (f6 === 0x13.B(6)), Msbc, mDst = true, noMask = true, cMask = !vm)
    hit(isIvvVx & (f6 === 0x14.B(6)) & zvbbEn, Ror, zvbb = true)
    hit(isIvvVx & (f6 === 0x15.B(6)) & zvbbEn, Rol, zvbb = true)
    when(isIvi & ((f6 === 0x14.B(6)) | (f6 === 0x15.B(6))) & zvbbEn) {
      valid := true.B
      op := Ror.U(7)
      immZeroExt := true.B
      isVrorVi := true.B
      isZvbb := true.B
    }
    hit(isIvvVxVi & (f6 === 0x17.B(6)) & !vm, Merge, noMask = true)
    when(isIvvVxVi & (f6 === 0x17.B(6)) & vm & (vs2 === 0.U(5))) {
      valid := true.B
      op := Mv.U(7)
      noExecMask := true.B
      needsVs2 := false.B
    }
    hit(isIvvVxVi & (f6 === 0x18.B(6)), Mseq, mDst = true)
    hit(isIvvVxVi & (f6 === 0x19.B(6)), Msne, mDst = true)
    hit(isIvvVx & (f6 === 0x1a.B(6)), Mslt, sgn = false, mDst = true)
    hit(isIvvVx & (f6 === 0x1b.B(6)), Mslt, sgn = true, mDst = true)
    hit(isIvvVxVi & (f6 === 0x1c.B(6)), Msle, sgn = false, mDst = true)
    hit(isIvvVxVi & (f6 === 0x1d.B(6)), Msle, sgn = true, mDst = true)
    hit(isIvxVi & (f6 === 0x1e.B(6)), Msgt, sgn = false, mDst = true)
    hit(isIvxVi & (f6 === 0x1f.B(6)), Msgt, sgn = true, mDst = true)
    hit(isIvvVxVi & (f6 === 0x20.B(6)), Sadd, sgn = false)
    hit(isIvvVxVi & (f6 === 0x21.B(6)), Sadd, sgn = true)
    hit(isIvvVx & (f6 === 0x22.B(6)), Ssub, sgn = false)
    hit(isIvvVx & (f6 === 0x23.B(6)), Ssub, sgn = true)
    hit(isIvvVxVi & (f6 === 0x25.B(6)), Sll, uImm = true)
    hit(isIvvVx & (f6 === 0x27.B(6)), Smul, sgn = true)
    hit(isIvvVxVi & (f6 === 0x28.B(6)), Srl, uImm = true)
    hit(isIvvVxVi & (f6 === 0x29.B(6)), Sra, uImm = true)
    hit(isIvvVxVi & (f6 === 0x2a.B(6)), Ssrl, uImm = true)
    hit(isIvvVxVi & (f6 === 0x2b.B(6)), Ssra, uImm = true)
    hit(isIvvVxVi & (f6 === 0x2c.B(6)), Nsrl, narr = true, wVs2 = true, uImm = true)
    hit(isIvvVxVi & (f6 === 0x2d.B(6)), Nsra, narr = true, wVs2 = true, uImm = true)
    hit(isIvvVxVi & (f6 === 0x2e.B(6)), Nclip, sgn = false, narr = true, wVs2 = true, uImm = true)
    hit(isIvvVxVi & (f6 === 0x2f.B(6)), Nclip, sgn = true, narr = true, wVs2 = true, uImm = true)
    hit(isIvvVxVi & (f6 === 0x35.B(6)) & zvbbEn, Wsll, wide = true, uImm = true, zvbb = true)

    // OPMVV / OPMVX shared table
    val isMvvVx = isMvv | isMvx
    hit(isMvvVx & (f6 === 0x08.B(6)), Aadd, sgn = false)
    hit(isMvvVx & (f6 === 0x09.B(6)), Aadd, sgn = true)
    hit(isMvvVx & (f6 === 0x0a.B(6)), Asub, sgn = false)
    hit(isMvvVx & (f6 === 0x0b.B(6)), Asub, sgn = true)
    hit(isMvvVx & (f6 === 0x20.B(6)), Div, sgn = false)
    hit(isMvvVx & (f6 === 0x21.B(6)), Div, sgn = true)
    hit(isMvvVx & (f6 === 0x22.B(6)), Rem, sgn = false)
    hit(isMvvVx & (f6 === 0x23.B(6)), Rem, sgn = true)
    hit(isMvvVx & (f6 === 0x24.B(6)), Mulh, sgn = false)
    hit(isMvvVx & (f6 === 0x25.B(6)), Mul)
    hit(isMvvVx & (f6 === 0x26.B(6)), Mulhsu)
    hit(isMvvVx & (f6 === 0x27.B(6)), Mulh, sgn = true)
    hit(isMvvVx & (f6 === 0x29.B(6)), Madd, nVd = true)
    hit(isMvvVx & (f6 === 0x2b.B(6)), Nmsub, nVd = true)
    hit(isMvvVx & (f6 === 0x2d.B(6)), Macc, nVd = true)
    hit(isMvvVx & (f6 === 0x2f.B(6)), Nmsac, nVd = true)
    hit(isMvvVx & (f6 === 0x30.B(6)), Wadd, sgn = false, wide = true)
    hit(isMvvVx & (f6 === 0x31.B(6)), Wadd, sgn = true, wide = true)
    hit(isMvvVx & (f6 === 0x32.B(6)), Wsub, sgn = false, wide = true)
    hit(isMvvVx & (f6 === 0x33.B(6)), Wsub, sgn = true, wide = true)
    hit(isMvvVx & (f6 === 0x34.B(6)), WaddW, sgn = false, wide = true, wVs2 = true)
    hit(isMvvVx & (f6 === 0x35.B(6)), WaddW, sgn = true, wide = true, wVs2 = true)
    hit(isMvvVx & (f6 === 0x36.B(6)), WsubW, sgn = false, wide = true, wVs2 = true)
    hit(isMvvVx & (f6 === 0x37.B(6)), WsubW, sgn = true, wide = true, wVs2 = true)
    hit(isMvvVx & (f6 === 0x38.B(6)), Wmul, sgn = false, wide = true)
    hit(isMvvVx & (f6 === 0x3a.B(6)), Wmulsu, wide = true)
    hit(isMvvVx & (f6 === 0x3b.B(6)), Wmul, sgn = true, wide = true)
    hit(isMvvVx & (f6 === 0x3c.B(6)), Wmacc, sgn = false, wide = true, wVd = true, nVd = true)
    hit(isMvvVx & (f6 === 0x3d.B(6)), Wmacc, sgn = true, wide = true, wVd = true, nVd = true)
    hit(isMvx & (f6 === 0x3e.B(6)), Wmaccus, wide = true, wVd = true, nVd = true)
    hit(isMvvVx & (f6 === 0x3f.B(6)), Wmaccsu, wide = true, wVd = true, nVd = true)

    // OPMVV unary (funct6 = 0x12): vzext/vsext and Zvbb unary ops
    val isUnaryMvv = isMvv & (f6 === 0x12.B(6))
    when(isUnaryMvv & (vs1 === 2.U(5))) { valid := true.B; op := ExtVf8.U(7); signed := false.B; extShift := 3.U(2) }
    when(isUnaryMvv & (vs1 === 3.U(5))) { valid := true.B; op := ExtVf8.U(7); signed := true.B; extShift := 3.U(2) }
    when(isUnaryMvv & (vs1 === 4.U(5))) { valid := true.B; op := ExtVf4.U(7); signed := false.B; extShift := 2.U(2) }
    when(isUnaryMvv & (vs1 === 5.U(5))) { valid := true.B; op := ExtVf4.U(7); signed := true.B; extShift := 2.U(2) }
    when(isUnaryMvv & (vs1 === 6.U(5))) { valid := true.B; op := ExtVf2.U(7); signed := false.B; extShift := 1.U(2) }
    when(isUnaryMvv & (vs1 === 7.U(5))) { valid := true.B; op := ExtVf2.U(7); signed := true.B; extShift := 1.U(2) }
    hit(isUnaryMvv & (vs1 === 8.U(5)) & zvbbEn, Brev8, zvbb = true)
    hit(isUnaryMvv & (vs1 === 9.U(5)) & zvbbEn, Rev8, zvbb = true)
    hit(isUnaryMvv & (vs1 === 10.U(5)) & zvbbEn, Brev, zvbb = true)
    hit(isUnaryMvv & (vs1 === 12.U(5)) & zvbbEn, Clz, zvbb = true)
    hit(isUnaryMvv & (vs1 === 13.U(5)) & zvbbEn, Ctz, zvbb = true)
    hit(isUnaryMvv & (vs1 === 14.U(5)) & zvbbEn, Cpop, zvbb = true)

    needsVs1 := isIvv | (isMvv & !isUnaryMvv)
    useScalar := isIvx | isMvx
    useImm := isIvi

    VectorIntDecoded(
      valid = valid, op = op, signed = signed, widening = widening, narrowing = narrowing,
      wideVs2 = wideVs2, wideVd = wideVd, maskDest = maskDest, noExecMask = noExecMask,
      carryMask = carryMask, needsVs1 = needsVs1, needsVs2 = needsVs2, needsVd = needsVd,
      useScalar = useScalar, useImm = useImm, immZeroExt = immZeroExt, isVrorVi = isVrorVi,
      extShift = extShift, isZvbb = isZvbb
    )

@generator
object DitDahA1VectorInt extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorIntIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorInt"

  private def packBits(elems: Seq[Referable[Bits]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    elems.reverse.reduce(_ ## _).asUInt

  private def packMask8(bits: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val padded: Seq[Referable[Bool]] = bits ++ Seq.fill(8 - bits.size)(false.B)
    padded.reverse.map[Referable[Bits]](_.asBits).reduce(_ ## _).asUInt

  private def selSew4(sew: Referable[UInt], v8: Referable[UInt], v16: Referable[UInt],
                      v32: Referable[UInt], v64: Referable[UInt], width: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val lo = sew.asBits.bit(0).?(v16, v8)
    val hi = sew.asBits.bit(0).?(v64, v32)
    sew.asBits.bit(1).?(hi, lo)

  private def selSew3(sew: Referable[UInt], v8: Referable[UInt], v16: Referable[UInt],
                      v32: Referable[UInt], width: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val lo = sew.asBits.bit(0).?(v16, v8)
    sew.asBits.bit(1).?(v32, lo)

  private def extElem(x: Referable[UInt], fromW: Int, toW: Int, signed: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val extW = toW - fromW
    val hi = (signed & x.asBits.bit(fromW - 1)).?(((BigInt(1) << extW) - 1).B(extW), 0.B(extW))
    (hi ## x.asBits).asUInt

  private def vxrmRoundBit0(bit1: Referable[Bool], bit0: Referable[Bool], vxrm: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val m0 = vxrm.asBits.bit(0)
    val m1 = vxrm.asBits.bit(1)
    val rLo = m0.?(bit0 & bit1, bit0)
    val rHi = m0.?(!bit1 & bit0, false.B)
    m1.?(rHi, rLo)

  private def vxrmMode(vdBit: Referable[Bool], vdm1: Referable[Bool], sticky: Referable[Bool], vxrm: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val m0 = vxrm.asBits.bit(0)
    val m1 = vxrm.asBits.bit(1)
    val rLo = m0.?(vdm1 & (sticky | vdBit), vdm1)
    val rHi = m0.?(!vdBit & (vdm1 | sticky), false.B)
    m1.?(rHi, rLo)

  // Byte carry-link enables for segmented 64-bit datapaths (link(k) bridges byte k -> byte k+1).
  private def byteLinks(sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
    val ge16 = sew =/= 0.U(2)
    val ge32 = sew.asBits.bit(1)
    val is64 = sew === 3.U(2)
    Seq(ge16, ge32, ge16, is64, ge16, ge32, ge16)

  // Map per-element boolean flags (8 bits) to the lowest byte of each active element.
  private def elemToByteCin(elemFlag: Seq[Referable[Bool]], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
    val is8 = sew === 0.U(2)
    val is16 = sew === 1.U(2)
    Seq(
      elemFlag(0),
      elemFlag(1),
      is8.?(elemFlag(2), elemFlag(1)),
      elemFlag(3),
      is8.?(elemFlag(4), is16.?(elemFlag(2), elemFlag(1))),
      elemFlag(5),
      is8.?(elemFlag(6), elemFlag(3)),
      elemFlag(7)
    )

  // Map per-element boolean flags (8 bits) to every byte belonging to that element.
  private def elemBroadcastToBytes(elemFlag: Seq[Referable[Bool]], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
    (0 until 8).map { b =>
      val lo = sew.asBits.bit(0).?(elemFlag(b / 2), elemFlag(b))
      val hi = sew.asBits.bit(0).?(elemFlag(0), elemFlag(b / 4))
      sew.asBits.bit(1).?(hi, lo)
    }

  private def orTree(xs: Seq[Referable[Bits]])
      (using Arena, Context, Block, InstanceContext): Referable[Bits] =
    if xs.size == 1 then xs.head
    else
      val mid = xs.size / 2
      orTree(xs.take(mid)) | orTree(xs.drop(mid))

  private def orTreeBool(xs: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if xs.size == 1 then xs.head
    else
      val mid = xs.size / 2
      orTreeBool(xs.take(mid)) | orTreeBool(xs.drop(mid))

  private def oneHotMux(items: Seq[(Referable[Bool], Referable[UInt])], w: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    orTree(items.map((en, v) => en.?(v.asBits, 0.B(w)))).asUInt

  // Radix-3 prefix w-bit adder (3-bit blocks + radix-3 Kogge-Stone -> <= 5 LUT6 for 96b).
  private def ksAdd(a: Referable[Bits], b: Referable[Bits], w: Int)
      (using Arena, Context, Block, InstanceContext): Referable[Bits] =
    val p0 = a ^ b
    val g0 = a & b
    val nBlk = (w + 2) / 3
    val g2Sub = (0 until nBlk).map { m =>
      val k = m * 3
      if k + 1 < w then g0.bit(k + 1) | (p0.bit(k + 1) & g0.bit(k)) else g0.bit(k)
    }
    val p2Sub = (0 until nBlk).map { m =>
      val k = m * 3
      if k + 1 < w then p0.bit(k + 1) & p0.bit(k) else p0.bit(k)
    }
    var g: Seq[Referable[Bool]] = (0 until nBlk).map { m =>
      val k = m * 3
      if k + 2 < w then g0.bit(k + 2) | (p0.bit(k + 2) & g2Sub(m)) else g2Sub(m)
    }
    var p: Seq[Referable[Bool]] = (0 until nBlk).map { m =>
      val k = m * 3
      if k + 2 < w then p0.bit(k + 2) & p2Sub(m) else p2Sub(m)
    }
    var dist = 1
    while dist < nBlk do
      val d = dist
      val gPrev = g
      val pPrev = p
      g = (0 until nBlk).map { m =>
        if m >= 2 * d then gPrev(m) | (pPrev(m) & gPrev(m - d)) | (pPrev(m) & pPrev(m - d) & gPrev(m - 2 * d))
        else if m >= d then gPrev(m) | (pPrev(m) & gPrev(m - d))
        else gPrev(m)
      }
      p = (0 until nBlk).map { m =>
        if m >= 2 * d then pPrev(m) & pPrev(m - d) & pPrev(m - 2 * d)
        else if m >= d then pPrev(m) & pPrev(m - d)
        else pPrev(m)
      }
      dist = dist * 3
    val sumBits = (0 until w).map { k =>
      val m = k / 3
      val off = k % 3
      val cBlk = if m == 0 then false.B else g(m - 1)
      val c =
        if off == 0 then cBlk
        else if off == 1 then g0.bit(k - 1) | (p0.bit(k - 1) & cBlk)
        else g2Sub(m) | (p2Sub(m) & cBlk)
      (p0.bit(k) ^ c).asBits
    }
    packBits(sumBits).asBits

  // 24-block (2b/3b/3b per byte) Radix-3 Kogge-Stone 64-bit segmented adder (SEW = 8/16/32/64, 5 LUT6 total).
  // Returns (sum64, byteCouts(0..7), elemCouts(0..7)).
  private def segKsAdd64(a: Referable[UInt], b: Referable[UInt], cinByte: Seq[Referable[Bool]],
                         sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Seq[Referable[Bool]], Seq[Referable[Bool]]) =
    val links = byteLinks(sew)
    val aB = a.asBits
    val bB = b.asBits
    val p0 = aB ^ bB
    val g0 = aB & bB
    val isStart = (0 until 8).map(bi => if bi == 0 then true.B else !links(bi - 1))

    // Per-byte 3-block partition: blk0=[1:0] (2b), blk1=[4:2] (3b), blk2=[7:5] (3b) -> 24 blocks <= 3^3
    val g2_1 = (0 until 8).map(bi => g0.bit(bi * 8 + 3) | (p0.bit(bi * 8 + 3) & g0.bit(bi * 8 + 2)))
    val p2_1 = (0 until 8).map(bi => p0.bit(bi * 8 + 3) & p0.bit(bi * 8 + 2))
    val g2_2 = (0 until 8).map(bi => g0.bit(bi * 8 + 6) | (p0.bit(bi * 8 + 6) & g0.bit(bi * 8 + 5)))
    val p2_2 = (0 until 8).map(bi => p0.bit(bi * 8 + 6) & p0.bit(bi * 8 + 5))

    var g: Seq[Referable[Bool]] = (0 until 24).map { m =>
      val bi = m / 3
      val sub = m % 3
      val base = bi * 8
      if sub == 0 then
        val g2 = g0.bit(base + 1) | (p0.bit(base + 1) & g0.bit(base))
        val p2 = p0.bit(base + 1) & p0.bit(base)
        isStart(bi).?(g2 | (p2 & cinByte(bi)), g2)
      else if sub == 1 then
        g0.bit(base + 4) | (p0.bit(base + 4) & g2_1(bi))
      else
        g0.bit(base + 7) | (p0.bit(base + 7) & g2_2(bi))
    }
    var p: Seq[Referable[Bool]] = (0 until 24).map { m =>
      val bi = m / 3
      val sub = m % 3
      val base = bi * 8
      if sub == 0 then !isStart(bi) & p0.bit(base + 1) & p0.bit(base)
      else if sub == 1 then p0.bit(base + 4) & p2_1(bi)
      else p0.bit(base + 7) & p2_2(bi)
    }

    // 3-level Radix-3 Kogge-Stone prefix (d = 1, 3, 9 -> spans 27 >= 24 blocks)
    for d <- Seq(1, 3, 9) do
      val gPrev = g
      val pPrev = p
      g = (0 until 24).map { m =>
        if m >= 2 * d then gPrev(m) | (pPrev(m) & gPrev(m - d)) | (pPrev(m) & pPrev(m - d) & gPrev(m - 2 * d))
        else if m >= d then gPrev(m) | (pPrev(m) & gPrev(m - d))
        else gPrev(m)
      }
      p = (0 until 24).map { m =>
        if m >= 2 * d then pPrev(m) & pPrev(m - d) & pPrev(m - 2 * d)
        else if m >= d then pPrev(m) & pPrev(m - d)
        else pPrev(m)
      }

    val sumBits = (0 until 64).map { k =>
      val bi = k / 8
      val j = k & 7
      val base = bi * 8
      val cIn0 = if bi == 0 then cinByte(0) else isStart(bi).?(cinByte(bi), g(3 * bi - 1))
      val cIn1 = g(3 * bi)
      val cIn2 = g(3 * bi + 1)
      val c = j match
        case 0 => cIn0
        case 1 => g0.bit(base) | (p0.bit(base) & cIn0)
        case 2 => cIn1
        case 3 => g0.bit(base + 2) | (p0.bit(base + 2) & cIn1)
        case 4 => g2_1(bi) | (p2_1(bi) & cIn1)
        case 5 => cIn2
        case 6 => g0.bit(base + 5) | (p0.bit(base + 5) & cIn2)
        case _ => g2_2(bi) | (p2_2(bi) & cIn2)
      (p0.bit(k) ^ c).asBits
    }
    val bCout = (0 until 8).map(bi => g(3 * bi + 2))
    val eCout = (0 until 8).map { i =>
      val c16 = if i < 4 then bCout(2 * i + 1) else false.B
      val c32 = if i < 2 then bCout(4 * i + 3) else false.B
      val c64 = if i == 0 then bCout(7) else false.B
      val lo = sew.asBits.bit(0).?(c16, bCout(i))
      val hi = sew.asBits.bit(0).?(c64, c32)
      sew.asBits.bit(1).?(hi, lo)
    }
    (packBits(sumBits), bCout, eCout)

  // Fast 6-level segmented +1 incrementer (data + elemInc) where prefix-AND runs in parallel with inc.
  private def segInc64(data: Referable[UInt], incByte: Seq[Referable[Bool]], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val links = byteLinks(sew)
    val d = data.asBits
    val isStart = (0 until 8).map(bi => if bi == 0 then true.B else !links(bi - 1))
    val incAll = (0 until 8).map { bi =>
      val lo = sew.asBits.bit(0).?(incByte(bi & ~1), incByte(bi))
      val hi = sew.asBits.bit(0).?(incByte(0), incByte(bi & ~3))
      sew.asBits.bit(1).?(hi, lo)
    }
    // Intra-byte 8-bit prefix-AND (3 AND levels)
    val byteP = (0 until 8).map { bi =>
      var p: Seq[Referable[Bool]] = (0 until 8).map(j => d.bit(bi * 8 + j))
      for step <- Seq(1, 2, 4) do
        val prev = p
        p = (0 until 8).map(j => if j >= step then prev(j) & prev(j - step) else prev(j))
      p
    }
    // Inter-byte carry-propagate from element start up to byte bi-1 (3 levels)
    val pBlk = (0 until 8).map(bi => byteP(bi)(7))
    val pAbove = (0 until 8).map { bi =>
      if bi == 0 then true.B
      else
        val l1 = links(bi - 1)
        val a1 = l1.?(pBlk(bi - 1), true.B)
        val a2 = if bi >= 2 then (l1 & links(bi - 2)).?(pBlk(bi - 2), true.B) else true.B
        val a3 = if bi >= 3 then (l1 & links(bi - 2) & links(bi - 3)).?(pBlk(bi - 3), true.B) else true.B
        val is64 = sew === 3.U(2)
        val hiTerms = (0 until (bi - 3).max(0)).map(k => is64.?(pBlk(k), true.B))
        (Seq(a1, a2, a3) ++ hiTerms).reduce(_ & _)
    }
    val outBits = (0 until 64).map { k =>
      val bi = k / 8
      val j = k & 7
      val bCin = isStart(bi).?(incAll(bi), pAbove(bi) & incAll(bi))
      val carry = if j == 0 then bCin else byteP(bi)(j - 1) & bCin
      (d.bit(k) ^ carry).asBits
    }
    packBits(outBits)

  // Radix-4 (3-stage) segmented 64-bit right barrel shifter supporting SEW = 8/16/32/64.
  private def segRightShift64(data: Referable[UInt], shByte: Seq[Referable[UInt]],
                              sew: Referable[UInt], isArith: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val d = data.asBits
    val is8 = sew === 0.U(2)
    val is16 = sew === 1.U(2)
    val is32 = sew === 2.U(2)
    val fillByte = (0 until 8).map { b =>
      val s8 = d.bit(b * 8 + 7)
      val s16 = d.bit((b | 1) * 8 + 7)
      val s32 = d.bit((b | 3) * 8 + 7)
      val s64 = d.bit(63)
      val lo = sew.asBits.bit(0).?(s16, s8)
      val hi = sew.asBits.bit(0).?(s64, s32)
      isArith & sew.asBits.bit(1).?(hi, lo)
    }
    val shEff = (0 until 8).map { b =>
      val s8 = (0.B(3) ## shByte(b).asBits.bits(2, 0)).asUInt
      val s16 = (0.B(2) ## shByte(b & ~1).asBits.bits(3, 0)).asUInt
      val s32 = (0.B(1) ## shByte(b & ~3).asBits.bits(4, 0)).asUInt
      val s64 = shByte(0).asBits.bits(5, 0).asUInt
      selSew4(sew, s8, s16, s32, s64, 6)
    }
    def tapR(cur: Seq[Referable[Bool]], k: Int, dist: Int): Referable[Bool] =
      if dist == 0 then cur(k)
      else if k + dist >= 64 then fillByte(k / 8)
      else
        val b = k / 8
        val b2 = (k + dist) / 8
        if b == b2 then cur(k + dist)
        else
          val cross8 = true.B
          val cross16 = ((b / 2) != (b2 / 2)).B
          val cross32 = ((b / 4) != (b2 / 4)).B
          val cross = (is8 & cross8) | (is16 & cross16) | (is32 & cross32)
          cross.?(fillByte(b), cur(k + dist))

    var cur: Seq[Referable[Bool]] = (0 until 64).map(k => d.bit(k))
    for grp <- Seq(0, 2, 4) do
      val step = 1 << grp
      val prev = cur
      cur = (0 until 64).map { k =>
        val b = k / 8
        val v0 = tapR(prev, k, 0)
        val v1 = tapR(prev, k, step)
        val v2 = tapR(prev, k, 2 * step)
        val v3 = tapR(prev, k, 3 * step)
        val lo = shEff(b).asBits.bit(grp).?(v1, v0)
        val hi = shEff(b).asBits.bit(grp).?(v3, v2)
        shEff(b).asBits.bit(grp + 1).?(hi, lo)
      }
    packBits(cur.map(_.asBits))

  // Radix-4 (3-stage) segmented 64-bit left barrel shifter supporting SEW = 8/16/32/64.
  private def segLeftShift64(data: Referable[UInt], shByte: Seq[Referable[UInt]],
                             sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val d = data.asBits
    val is8 = sew === 0.U(2)
    val is16 = sew === 1.U(2)
    val is32 = sew === 2.U(2)
    val shEff = (0 until 8).map { b =>
      val s8 = (0.B(3) ## shByte(b).asBits.bits(2, 0)).asUInt
      val s16 = (0.B(2) ## shByte(b & ~1).asBits.bits(3, 0)).asUInt
      val s32 = (0.B(1) ## shByte(b & ~3).asBits.bits(4, 0)).asUInt
      val s64 = shByte(0).asBits.bits(5, 0).asUInt
      selSew4(sew, s8, s16, s32, s64, 6)
    }
    def tapL(cur: Seq[Referable[Bool]], k: Int, dist: Int): Referable[Bool] =
      if dist == 0 then cur(k)
      else if k - dist < 0 then false.B
      else
        val b = k / 8
        val b2 = (k - dist) / 8
        if b == b2 then cur(k - dist)
        else
          val cross = is8 | (is16 & ((b / 2) != (b2 / 2)).B) | (is32 & ((b / 4) != (b2 / 4)).B)
          cross.?(false.B, cur(k - dist))

    var cur: Seq[Referable[Bool]] = (0 until 64).map(k => d.bit(k))
    for grp <- Seq(0, 2, 4) do
      val step = 1 << grp
      val prev = cur
      cur = (0 until 64).map { k =>
        val b = k / 8
        val v0 = tapL(prev, k, 0)
        val v1 = tapL(prev, k, step)
        val v2 = tapL(prev, k, 2 * step)
        val v3 = tapL(prev, k, 3 * step)
        val lo = shEff(b).asBits.bit(grp).?(v1, v0)
        val hi = shEff(b).asBits.bit(grp).?(v3, v2)
        shEff(b).asBits.bit(grp + 1).?(hi, lo)
      }
    packBits(cur.map(_.asBits))

  // Thermometer-LUT fixed-point rounding increment across SEW = 8/16/32/64 (parallel with shifter, no rsh dependency).
  private def thermRoundInc64(data: Referable[UInt], shByte: Seq[Referable[UInt]],
                              sew: Referable[UInt], vxrm: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
    val d = data.asBits
    val shEff = (0 until 8).map { b =>
      val s8 = (0.B(3) ## shByte(b).asBits.bits(2, 0)).asUInt
      val s16 = (0.B(2) ## shByte(b & ~1).asBits.bits(3, 0)).asUInt
      val s32 = (0.B(1) ## shByte(b & ~3).asBits.bits(4, 0)).asUInt
      val s64 = shByte(0).asBits.bits(5, 0).asUInt
      selSew4(sew, s8, s16, s32, s64, 6)
    }
    val vdByte = (0 until 8).map { b =>
      (0 until 8).map { j =>
        val k = b * 8 + j
        val idx = selSew4(sew, (k % 8).U(6), (k % 16).U(6), (k % 32).U(6), k.U(6), 6)
        d.bit(k) & (shEff(b) === idx)
      }.reduce(_ | _)
    }
    val vdm1Byte = (0 until 8).map { b =>
      (0 until 8).map { j =>
        val k = b * 8 + j
        if k == 63 then false.B
        else
          val idxP1 = selSew4(sew, ((k % 8) + 1).U(6), ((k % 16) + 1).U(6), ((k % 32) + 1).U(6), (k + 1).U(6), 6)
          d.bit(k) & (shEff(b) === idxP1)
      }.reduce(_ | _)
    }
    val stickyByte = (0 until 8).map { b =>
      (0 until 8).map { j =>
        val k = b * 8 + j
        if k == 63 then false.B
        else
          val idxP1 = selSew4(sew, ((k % 8) + 1).U(6), ((k % 16) + 1).U(6), ((k % 32) + 1).U(6), (k + 1).U(6), 6)
          d.bit(k) & (shEff(b) > idxP1)
      }.reduce(_ | _)
    }
    def combineOr(bs: Seq[Referable[Bool]]): Seq[Referable[Bool]] =
      val o16 = (0 until 4).map(i => bs(2 * i) | bs(2 * i + 1))
      val o32 = (0 until 2).map(i => o16(2 * i) | o16(2 * i + 1))
      val o64 = o32(0) | o32(1)
      (0 until 8).map { i =>
        val lo = sew.asBits.bit(0).?(if i < 4 then o16(i) else false.B, bs(i))
        val hi = sew.asBits.bit(0).?(if i == 0 then o64 else false.B, if i < 2 then o32(i) else false.B)
        sew.asBits.bit(1).?(hi, lo)
      }
    val vdElem = combineOr(vdByte)
    val vdm1Elem = combineOr(vdm1Byte)
    val stickyElem = combineOr(stickyByte)
    (0 until 8).map(i => vxrmMode(vdElem(i), vdm1Elem(i), stickyElem(i), vxrm))

  private def computeElemEnables(req: Referable[VectorIntReq])
      (using Arena, Context, Block, InstanceContext): (Seq[Referable[Bool]], Referable[UInt], Referable[UInt]) =
    val noExec = VectorIntOp.isNoExecMaskOp(req.op)
    val maskDest = VectorIntOp.isMaskDestOp(req.op)
    val elemEn = (0 until 8).map { i =>
      val inRange = (req.sew === 0.U(2)) |
        ((req.sew === 1.U(2)) & (i < 4).B) |
        ((req.sew === 2.U(2)) & (i < 2).B) |
        ((req.sew === 3.U(2)) & (i < 1).B)
      inRange & req.activeMask.asBits.bit(i) & (noExec | !req.masked | req.mask.asBits.bit(i))
    }
    val singleMask = selSew4(
      req.sew,
      packMask8(elemEn),
      packMask8(Seq(elemEn(0), elemEn(0), elemEn(1), elemEn(1), elemEn(2), elemEn(2), elemEn(3), elemEn(3))),
      packMask8(Seq(elemEn(0), elemEn(0), elemEn(0), elemEn(0), elemEn(1), elemEn(1), elemEn(1), elemEn(1))),
      packMask8(Seq.fill(8)(elemEn(0))),
      8
    )
    val wideMaskLo = selSew3(
      req.sew,
      packMask8(Seq(elemEn(0), elemEn(0), elemEn(1), elemEn(1), elemEn(2), elemEn(2), elemEn(3), elemEn(3))),
      packMask8(Seq(elemEn(0), elemEn(0), elemEn(0), elemEn(0), elemEn(1), elemEn(1), elemEn(1), elemEn(1))),
      packMask8(Seq.fill(8)(elemEn(0))),
      8
    )
    val wideMaskHi = selSew3(
      req.sew,
      packMask8(Seq(elemEn(4), elemEn(4), elemEn(5), elemEn(5), elemEn(6), elemEn(6), elemEn(7), elemEn(7))),
      packMask8(Seq(elemEn(2), elemEn(2), elemEn(2), elemEn(2), elemEn(3), elemEn(3), elemEn(3), elemEn(3))),
      packMask8(Seq.fill(8)(elemEn(1))),
      8
    )
    val maskEnBits = packMask8(elemEn)
    val outMaskLo = maskDest.?(maskEnBits, req.widening.?(wideMaskLo, singleMask))
    val outMaskHi = req.widening.?(wideMaskHi, 0.U(8))
    (elemEn, outMaskLo, outMaskHi)

  private def computeExt(req: Referable[VectorIntReq])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    import VectorIntOp.*
    val s = req.vs2
    val sgn = req.signed
    val vf2_16 = packBits((0 until 4).map(i => extElem(s.asBits.bits(i * 8 + 7, i * 8).asUInt, 8, 16, sgn).asBits))
    val vf2_32 = packBits((0 until 2).map(i => extElem(s.asBits.bits(i * 16 + 15, i * 16).asUInt, 16, 32, sgn).asBits))
    val vf2_64 = extElem(s.asBits.bits(31, 0).asUInt, 32, 64, sgn)
    val vf4_32 = packBits((0 until 2).map(i => extElem(s.asBits.bits(i * 8 + 7, i * 8).asUInt, 8, 32, sgn).asBits))
    val vf4_64 = extElem(s.asBits.bits(15, 0).asUInt, 16, 64, sgn)
    val vf8_64 = extElem(s.asBits.bits(7, 0).asUInt, 8, 64, sgn)
    val vf2 = (req.sew === 1.U(2)).?(vf2_16, (req.sew === 2.U(2)).?(vf2_32, vf2_64))
    val vf4 = (req.sew === 2.U(2)).?(vf4_32, vf4_64)
    (req.op === ExtVf2.U(7)).?(vf2, (req.op === ExtVf4.U(7)).?(vf4, vf8_64))

  // Widen 64-bit packed elements into two 64-bit halves (low 32b -> lo64, high 32b -> hi64).
  private def widenHalf64(src: Referable[UInt], sew: Referable[UInt], signed: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val lo8 = packBits((0 until 4).map(i => extElem(src.asBits.bits(i * 8 + 7, i * 8).asUInt, 8, 16, signed).asBits))
    val hi8 = packBits((4 until 8).map(i => extElem(src.asBits.bits(i * 8 + 7, i * 8).asUInt, 8, 16, signed).asBits))
    val lo16 = packBits((0 until 2).map(i => extElem(src.asBits.bits(i * 16 + 15, i * 16).asUInt, 16, 32, signed).asBits))
    val hi16 = packBits((2 until 4).map(i => extElem(src.asBits.bits(i * 16 + 15, i * 16).asUInt, 16, 32, signed).asBits))
    val lo32 = extElem(src.asBits.bits(31, 0).asUInt, 32, 64, signed)
    val hi32 = extElem(src.asBits.bits(63, 32).asUInt, 32, 64, signed)
    (selSew3(sew, lo8, lo16, lo32, 64), selSew3(sew, hi8, hi16, hi32, 64))

  // Binary-tree CLZ returning (allZero, count[log2(w)-1:0]).
  private def clzTree(x: Referable[Bits], w: Int)
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[Bits]) =
    if w == 2 then
      val b1 = x.bit(1)
      val b0 = x.bit(0)
      (!b1 & !b0, (!b1).asBits)
    else
      val h = w / 2
      val (zHi, cHi) = clzTree(x.bits(w - 1, h), h)
      val (zLo, cLo) = clzTree(x.bits(h - 1, 0), h)
      (zHi & zLo, zHi.asBits ## zHi.?(cLo, cHi))

  private def clzPack(z: Referable[Bool], c: Referable[Bits], w: Int, logW: Int)
      (using Arena, Context, Block, InstanceContext): Referable[Bits] =
    val pad = w - logW - 1
    val body = z.asBits ## z.?(0.B(logW), c)
    if pad > 0 then 0.B(pad) ## body else body

  // 3:2 and 4:2 carry-save adders.
  private def csa32(a: Referable[Bits], b: Referable[Bits], c: Referable[Bits], w: Int)
      (using Arena, Context, Block, InstanceContext): (Referable[Bits], Referable[Bits]) =
    val s = a ^ b ^ c
    val cy = (((a & b) | (a & c) | (b & c)).bits(w - 2, 0)) ## 0.B(1)
    (s, cy)

  private def csa42(a: Referable[Bits], b: Referable[Bits], c: Referable[Bits], d: Referable[Bits], w: Int)
      (using Arena, Context, Block, InstanceContext): (Referable[Bits], Referable[Bits]) =
    val (s1, c1) = csa32(a, b, c, w)
    csa32(s1, c1, d, w)

  // Dadda column reducer: reduces bit columns to 2 rows (sum, carry) in O(log H) FA levels (0 CPA).
  private def daddaReduce(initCols: Seq[Seq[Referable[Bool]]], w: Int,
                          breakAt16: Option[Referable[Bool]] = None)
      (using Arena, Context, Block, InstanceContext): (Referable[Bits], Referable[Bits]) =
    val cols = Array.tabulate(w)(c => collection.mutable.ArrayBuffer.from(initCols(c)))
    val maxH = cols.map(_.size).max
    val targets = Seq(28, 19, 13, 9, 6, 4, 3, 2).filter(_ < maxH)
    for tgt <- targets do
      val carryTo = Array.fill(w)(collection.mutable.ArrayBuffer.empty[Referable[Bool]])
      for c <- 0 until w do
        val col = cols(c)
        val out = collection.mutable.ArrayBuffer.empty[Referable[Bool]]
        var idx = 0
        var rem = col.size + carryTo(c).size
        while rem > tgt do
          if rem >= tgt + 2 && idx + 2 < col.size then
            val a = col(idx); val b = col(idx + 1); val d = col(idx + 2)
            idx += 3
            val ab = a ^ b
            out += (ab ^ d)
            if c + 1 < w then
              val cy = (a & b) | (d & ab)
              carryTo(c + 1) += (if c == 15 && breakAt16.isDefined then !breakAt16.get & cy else cy)
            rem -= 2
          else if idx + 1 < col.size then
            val a = col(idx); val b = col(idx + 1)
            idx += 2
            out += (a ^ b)
            if c + 1 < w then
              val cy = a & b
              carryTo(c + 1) += (if c == 15 && breakAt16.isDefined then !breakAt16.get & cy else cy)
            rem -= 1
          else
            rem = tgt
        while idx < col.size do
          out += col(idx)
          idx += 1
        out ++= carryTo(c)
        cols(c) = out
    assert(cols.forall(_.size <= 2), s"daddaReduce did not converge: max=${cols.map(_.size).max}")
    val sBits = (0 until w).map(c => if cols(c).nonEmpty then cols(c)(0).asBits else 0.B(1))
    val cBits = (0 until w).map(c => if cols(c).size >= 2 then cols(c)(1).asBits else 0.B(1))
    (packBits(sBits).asBits, packBits(cBits).asBits)

  // Shared 32x32 segmented Dadda-tree multiplier tile (4x 16x16 CSA trees, 0 CPAs in tile stage).
  // Returns (sLo32, cLo32, sHi32, cHi32, q01S, q01C, q10S, q10C).
  private def mulTile32(x: Referable[UInt], y: Referable[UInt],
                        is8: Referable[Bool], is16: Referable[Bool],
                        sgnA: Referable[Bool], sgnB: Referable[Bool],
                        wide32: Referable[Bool])
      (using Arena, Context, Block, InstanceContext):
      (Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt],
       Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt]) =
    val xB = x.asBits
    val yB = y.asBits
    val notIs8 = !is8

    def build16Cols(xOff: Int, yOff: Int, gateCross: Boolean): Array[collection.mutable.ArrayBuffer[Referable[Bool]]] =
      val cols = Array.fill(32)(collection.mutable.ArrayBuffer.empty[Referable[Bool]])
      for i <- 0 until 16; j <- 0 until 16 do
        val c = i + j
        val pp =
          if gateCross && ((i < 8) != (j < 8)) then notIs8 & xB.bit(xOff + i) & yB.bit(yOff + j)
          else xB.bit(xOff + i) & yB.bit(yOff + j)
        cols(c) += pp
      cols

    // lo16: x[15:0] * y[15:0] + folded SEW=8 and SEW=16 2's-complement corrections (max height <= 19 -> 6 FA levels)
    val loCols = build16Cols(0, 0, gateCross = true)
    val aN0 = is8 & sgnA & xB.bit(7)
    val bN0 = is8 & sgnB & yB.bit(7)
    val aN1 = is8 & sgnA & xB.bit(15)
    val bN1 = is8 & sgnB & yB.bit(15)
    val aN16Lo = is16 & sgnA & xB.bit(15)
    val bN16Lo = is16 & sgnB & yB.bit(15)
    val aNLoHi = (is8 | is16) & sgnA & xB.bit(15)
    val bNLoHi = (is8 | is16) & sgnB & yB.bit(15)
    for k <- 0 until 8 do
      loCols(8 + k) += (aN0 & !yB.bit(k))
      loCols(8 + k) += (bN0 & !xB.bit(k))
      loCols(16 + k) += (aN16Lo & !yB.bit(k))
      loCols(16 + k) += (bN16Lo & !xB.bit(k))
      loCols(24 + k) += (aNLoHi & !yB.bit(8 + k))
      loCols(24 + k) += (bNLoHi & !xB.bit(8 + k))
    loCols(8) += aN0; loCols(8) += bN0
    loCols(16) += aN16Lo; loCols(16) += bN16Lo
    loCols(24) += aN1; loCols(24) += bN1
    val (sLo, cLo) = daddaReduce(loCols.map(_.toSeq), 32, breakAt16 = Some(is8))

    // hi16: x[31:16] * y[31:16] + mutually exclusive SEW=8 / SEW=16 / SEW=32-64 corrections (max height <= 19 -> 6 FA levels)
    val hiCols = build16Cols(16, 16, gateCross = true)
    val aN2 = is8 & sgnA & xB.bit(23)
    val bN2 = is8 & sgnB & yB.bit(23)
    val aN3 = is8 & sgnA & xB.bit(31)
    val bN3 = is8 & sgnB & yB.bit(31)
    val aN16Hi = is16 & sgnA & xB.bit(31)
    val bN16Hi = is16 & sgnB & yB.bit(31)
    val aN32 = wide32 & sgnA & xB.bit(31)
    val bN32 = wide32 & sgnB & yB.bit(31)
    for k <- 0 until 8 do
      hiCols(k) += (aN32 & !yB.bit(k))
      hiCols(k) += (bN32 & !xB.bit(k))
      hiCols(8 + k) += ((aN2 & !yB.bit(16 + k)) | (aN32 & !yB.bit(8 + k)))
      hiCols(8 + k) += ((bN2 & !xB.bit(16 + k)) | (bN32 & !xB.bit(8 + k)))
      hiCols(16 + k) += ((aN16Hi | aN32) & !yB.bit(16 + k))
      hiCols(16 + k) += ((bN16Hi | bN32) & !xB.bit(16 + k))
      hiCols(24 + k) += ((aN3 | aN16Hi | aN32) & !yB.bit(24 + k))
      hiCols(24 + k) += ((bN3 | bN16Hi | bN32) & !xB.bit(24 + k))
    hiCols(0) += aN32; hiCols(0) += bN32
    hiCols(8) += aN2; hiCols(8) += bN2
    hiCols(16) += aN16Hi; hiCols(16) += bN16Hi
    hiCols(24) += aN3; hiCols(24) += bN3
    val (sHi, cHi) = daddaReduce(hiCols.map(_.toSeq), 32, breakAt16 = Some(is8))

    // Cross 16x16 tiles q01 = x[15:0]*y[31:16] and q10 = x[31:16]*y[15:0] (max height 16 -> 6 FA levels)
    val (q01S, q01C) = daddaReduce(build16Cols(0, 16, gateCross = false).map(_.toSeq), 32)
    val (q10S, q10C) = daddaReduce(build16Cols(16, 0, gateCross = false).map(_.toSeq), 32)
    (sLo.asUInt, cLo.asUInt, sHi.asUInt, cHi.asUInt, q01S.asUInt, q01C.asUInt, q10S.asUInt, q10C.asUInt)

  // Combine registered 32x32 tile partial products via 6:2 CSA + flat 6-level segmented Kogge-Stone CPA.
  private def combineTile32(sLo: Referable[UInt], cLo: Referable[UInt],
                            sHi: Referable[UInt], cHi: Referable[UInt],
                            q01S: Referable[UInt], q01C: Referable[UInt],
                            q10S: Referable[UInt], q10C: Referable[UInt],
                            is8: Referable[Bool], wide32: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val s64 = sHi.asBits ## sLo.asBits
    val c64 = cHi.asBits ## cLo.asBits
    val t0 = 0.B(16) ## q01S.asBits ## 0.B(16)
    val t1 = 0.B(16) ## q01C.asBits ## 0.B(16)
    val t2 = 0.B(16) ## q10S.asBits ## 0.B(16)
    val t3 = 0.B(16) ## q10C.asBits ## 0.B(16)
    val (a1, b1) = csa32(s64, c64, t0, 64)
    val (a2, b2) = csa32(t1, t2, t3, 64)
    val (csaS, csaC) = csa42(a1, b1, a2, b2, 64)
    val addA = wide32.?(csaS, s64).asUInt
    val addB = wide32.?(csaC, c64).asUInt
    val combSew = is8.?(1.U(2), wide32.?(3.U(2), 2.U(2)))
    segKsAdd64(addA, addB, Seq.fill(8)(false.B), combSew)._1

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorIntIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    import VectorIntOp.*

    val sIdle = 0.U(4)
    val sExec = 1.U(4)
    val sShiftRnd = 2.U(4)
    val sMul64Cross = 3.U(4)
    val sMul64Fin = 4.U(4)
    val sMulComb = 5.U(4)
    val sMulPost = 6.U(4)
    val sDivLoop = 7.U(4)
    val sDivFin = 8.U(4)
    val sResp = 9.U(4)
    val sClip = 10.U(4)

    val state = RegInit(sIdle)
    val reqReg = Reg(new VectorIntReq)
    val respBuf = Reg(new VectorIntResp)
    val elemEnReg = Reg(UInt(8))

    // Registered pre-decoded op flags (each <= 6 gates from 7-bit io.req.bits.op).
    val decIsExt = Reg(Bool())
    val decIsWadd = Reg(Bool())
    val decIsWaddW = Reg(Bool())
    val decIsWsub = Reg(Bool())
    val decIsNarrShift = Reg(Bool())
    val decIsNclip = Reg(Bool())
    val decIsWideShift = Reg(Bool())
    val decIsAvg = Reg(Bool())
    val decIsAsub = Reg(Bool())
    val decIsShiftRnd = Reg(Bool())
    val decIsSatAddSub = Reg(Bool())
    val decIsSsub = Reg(Bool())
    val decIsMulRange = Reg(Bool())
    val decIsMulOnly = Reg(Bool())
    val decIsDiv = Reg(Bool())
    val decIsMulh = Reg(Bool())
    val decIsMaddSub = Reg(Bool())
    val decIsMaccSac = Reg(Bool())
    val decIsSubMac = Reg(Bool())
    val decIsWmac = Reg(Bool())
    val decIsWideMul = Reg(Bool())
    val decIsSmul = Reg(Bool())
    val decIsRem = Reg(Bool())
    val decIsRol = Reg(Bool())
    val decIsRor = Reg(Bool())
    val decIsWsll = Reg(Bool())
    val decAluIsSubA = Reg(Bool())
    val decAluIsSubB = Reg(Bool())
    val decAluIsRsub = Reg(Bool())
    val decAluUseCarry = Reg(Bool())
    val decRshArith = Reg(Bool())
    val decSgnCond = Reg(Bool())
    val decSgnAFixed = Reg(Bool())
    val decSgnBFixed = Reg(Bool())

    // Shared multiply / shift-round pipeline registers
    val mulSLo0 = Reg(UInt(32))
    val mulCLo0 = Reg(UInt(32))
    val mulSHi0 = Reg(UInt(32))
    val mulCHi0 = Reg(UInt(32))
    val mulQ01S0 = Reg(UInt(32))
    val mulQ01C0 = Reg(UInt(32))
    val mulQ10S0 = Reg(UInt(32))
    val mulQ10C0 = Reg(UInt(32))
    val mulSLo1 = Reg(UInt(32))
    val mulCLo1 = Reg(UInt(32))
    val mulSHi1 = Reg(UInt(32))
    val mulCHi1 = Reg(UInt(32))
    val mulQ01S1 = Reg(UInt(32))
    val mulQ01C1 = Reg(UInt(32))
    val mulQ10S1 = Reg(UInt(32))
    val mulQ10C1 = Reg(UInt(32))
    val mulProd = Reg(UInt(128))
    val shiftIncReg = Reg(UInt(8))

    // Iterative constant-latency restoring divider registers
    val divRem = Reg(UInt(64))
    val divQuot = Reg(UInt(64))
    val divDivisor = Reg(UInt(64))
    val divZeroF = Reg(UInt(8))
    val divOvfF = Reg(UInt(8))
    val divNegQF = Reg(UInt(8))
    val divNegRF = Reg(UInt(8))
    val divCnt = RegInit(0.U(7))

    val streaming = streams(io.req.bits.op) & !io.req.bits.widening & !io.req.bits.narrowing
    val valid = RegInit(0.B(4))
    val advance = !valid.bit(3) | io.resp.ready
    val tileSew = Reg(UInt(2))
    val postSew = Reg(UInt(2))
    val tileAcc = Reg(UInt(64))
    val postAcc = Reg(UInt(64))
    val tileAdd = Reg(UInt(64))
    val tileIsAdd = Reg(Bool())
    val postValue = Reg(UInt(64))
    io.req.ready := (state === sIdle) & !io.flush & advance & (streaming | (valid === 0.B(4)))
    io.resp.valid := ((state === sResp) | valid.bit(3)) & !io.flush
    when(advance) { valid := valid.bits(2, 0) ## (io.req.valid & io.req.ready & streaming).asBits }
    when(io.flush) { valid := 0.B(4) }
    io.resp.bits :<= respBuf

    // Shallow pre-decode expressions on io.req.bits (all <= 6 gates in->reg)
    val inOp = io.req.bits.op
    val inSgn = io.req.bits.signed
    val inIsWmac = (inOp === Wmacc.U(7)) | (inOp === Wmaccsu.U(7)) | (inOp === Wmaccus.U(7))
    val inIsNarrShift = (inOp === Nsrl.U(7)) | (inOp === Nsra.U(7))
    val inIsNclip = inOp === Nclip.U(7)
    val inIsAvg = (inOp === Aadd.U(7)) | (inOp === Asub.U(7))
    val inIsScaleShift = (inOp === Ssrl.U(7)) | (inOp === Ssra.U(7))
    val inIsWsll = inOp === Wsll.U(7)

    val decIsMul = decIsMulRange | decIsSmul
    val decAluIsSub = decAluIsSubA | decAluIsSubB
    val decSgnA = decSgnCond | decSgnAFixed
    val decSgnB = decSgnCond | decSgnBFixed

    val op = reqReg.op
    val sew = reqReg.sew
    val sewPlus1 = (sew + 1.U(2)).asBits.bits(1, 0).asUInt
    val isSew8 = sew === 0.U(2)
    val isSew16 = sew === 1.U(2)
    val isSew64 = sew === 3.U(2)
    val isWide32 = sew.asBits.bit(1)
    val (regElemEn, regByteMask, regByteMaskHi) = computeElemEnables(reqReg)
    val links = byteLinks(sew)
    val elemEnBits = (0 until 8).map(i => elemEnReg.asBits.bit(i))

    // Widening add/sub operands
    val (wVs2Lo, wVs2Hi) = widenHalf64(reqReg.vs2, sew, reqReg.signed)
    val (wVs1Lo, wVs1Hi) = widenHalf64(reqReg.vs1, sew, reqReg.signed)
    val waddALo = decIsWaddW.?(reqReg.vs2, wVs2Lo)
    val waddAHi = decIsWaddW.?(reqReg.vs2Hi, wVs2Hi)

    // Dedicated sExec segmented Kogge-Stone adder (aluAdd)
    val aluMaskBits = (0 until 8).map(i => reqReg.carryMask & reqReg.mask.asBits.bit(i))
    val aluElemCin = (0 until 8).map { i =>
      val m = decAluUseCarry & aluMaskBits(i)
      decAluIsSub.?(!m, decAluIsRsub.?(true.B, m))
    }
    val aluBaseA = decAluIsRsub.?(reqReg.vs1, reqReg.vs2)
    val aluBaseB = decAluIsRsub.?((~reqReg.vs2.asBits).asUInt, decAluIsSub.?((~reqReg.vs1.asBits).asUInt, reqReg.vs1))
    val aluAddA = decIsDiv.?(0.U(64), decIsWadd.?(waddALo, aluBaseA))
    val aluAddB = decIsDiv.?((~reqReg.vs2.asBits).asUInt,
      decIsWadd.?(decIsWsub.?((~wVs1Lo.asBits).asUInt, wVs1Lo), aluBaseB))
    val aluAddCinE = decIsDiv.?(0xff.U(8), decIsWadd.?(decIsWsub.?(0xff.U(8), 0.U(8)), packMask8(aluElemCin)))
    val aluAddSew = decIsWadd.?(sewPlus1, sew)
    val (aluAddSum, aluByteCout, aluElemCout) = segKsAdd64(
      aluAddA, aluAddB, elemToByteCin((0 until 8).map(i => aluAddCinE.asBits.bit(i)), aluAddSew), aluAddSew
    )

    // Dedicated high-half segmented Kogge-Stone adder (Wadd hi / DivPrep -vs1 / Wmacc hi)
    val isMulPostState = state === sMulPost
    val hiAddA = isMulPostState.?(mulProd.asBits.bits(127, 64).asUInt, decIsDiv.?(0.U(64), waddAHi))
    val hiAddB = isMulPostState.?(reqReg.vs2Hi, decIsDiv.?((~reqReg.vs1.asBits).asUInt,
      decIsWsub.?((~wVs1Hi.asBits).asUInt, wVs1Hi)))
    val hiAddCinE = isMulPostState.?(0.U(8), decIsDiv.?(0xff.U(8), decIsWsub.?(0xff.U(8), 0.U(8))))
    val hiAddSew = (decIsDiv & !isMulPostState).?(sew, sewPlus1)
    val (hiAddSum, _, _) = segKsAdd64(
      hiAddA, hiAddB, elemToByteCin((0 until 8).map(i => hiAddCinE.asBits.bit(i)), hiAddSew), hiAddSew
    )

    // Pre-extract mulProd slices and constant-shift vsmul prep for sMulPost
    val pLo8 = packBits((0 until 8).map(i => mulProd.asBits.bits(i * 16 + 7, i * 16)))
    val pLo16 = packBits((0 until 4).map(i => mulProd.asBits.bits(i * 32 + 15, i * 32)))
    val pLo32 = packBits((0 until 2).map(i => mulProd.asBits.bits(i * 64 + 31, i * 64)))
    val pLo64 = selSew4(sew, pLo8, pLo16, pLo32, mulProd.asBits.bits(63, 0).asUInt, 64)

    val pHi8 = packBits((0 until 8).map(i => mulProd.asBits.bits(i * 16 + 15, i * 16 + 8)))
    val pHi16 = packBits((0 until 4).map(i => mulProd.asBits.bits(i * 32 + 31, i * 32 + 16)))
    val pHi32 = packBits((0 until 2).map(i => mulProd.asBits.bits(i * 64 + 63, i * 64 + 32)))
    val pHi64 = selSew4(sew, pHi8, pHi16, pHi32, mulProd.asBits.bits(127, 64).asUInt, 64)

    def smulPrep(w: Int): (Referable[UInt], Seq[Referable[Bool]], Seq[Referable[Bool]]) =
      val w2 = w * 2
      val count = 64 / w
      val intMin = (BigInt(1) << (w - 1)).U(w)
      val shifted = (0 until count).map(i => mulProd.asBits.bits(i * w2 + w2 - 2, i * w2 + w - 1))
      val incs = (0 until count).map { i =>
        val p = mulProd.asBits.bits(i * w2 + w2 - 1, i * w2)
        val vdBit = p.bit(w - 1)
        val vdm1 = p.bit(w - 2)
        val sticky = p.bits(w - 3, 0) =/= 0.B(w - 2)
        vxrmMode(vdBit, vdm1, sticky, reqReg.vxrm)
      }
      val ovfs = (0 until count).map { i =>
        val a = reqReg.vs2.asBits.bits(i * w + w - 1, i * w).asUInt
        val b = reqReg.vs1.asBits.bits(i * w + w - 1, i * w).asUInt
        (a === intMin) & (b === intMin)
      }
      (packBits(shifted), incs ++ Seq.fill(8 - count)(false.B), ovfs ++ Seq.fill(8 - count)(false.B))

    val (smSh8, smInc8, smOvf8) = smulPrep(8)
    val (smSh16, smInc16, smOvf16) = smulPrep(16)
    val (smSh32, smInc32, smOvf32) = smulPrep(32)
    val (smSh64, smInc64, smOvf64) = smulPrep(64)
    val smulShifted = selSew4(sew, smSh8, smSh16, smSh32, smSh64, 64)
    val smulInc = (0 until 8).map { i =>
      val lo = sew.asBits.bit(0).?(smInc16(i), smInc8(i))
      val hi = sew.asBits.bit(0).?(smInc64(i), smInc32(i))
      sew.asBits.bit(1).?(hi, lo)
    }
    val smulOvf = (0 until 8).map { i =>
      val lo = sew.asBits.bit(0).?(smOvf16(i), smOvf8(i))
      val hi = sew.asBits.bit(0).?(smOvf64(i), smOvf32(i))
      sew.asBits.bit(1).?(hi, lo)
    }

    // Dedicated parallel-prefix segmented incrementers (decoupled between sShiftRnd and sMulPost Smul)
    val srIncLoSew = decIsNclip.?(sewPlus1, sew)
    val srIncLoFlags = (0 until 8).map(i => if i < 4 then shiftIncReg.asBits.bit(i) else !decIsNclip & shiftIncReg.asBits.bit(i))
    val srIncLoRes = segInc64(mulProd.asBits.bits(63, 0).asUInt, elemToByteCin(srIncLoFlags, srIncLoSew), srIncLoSew)
    val srIncHiFlags = (0 until 8).map(i => if i < 4 then shiftIncReg.asBits.bit(4 + i) else false.B)
    val srIncHiRes = segInc64(mulProd.asBits.bits(127, 64).asUInt, elemToByteCin(srIncHiFlags, sewPlus1), sewPlus1)
    val smulIncRes = segInc64(smulShifted, elemToByteCin(smulInc, sew), sew)

    // Dedicated post-stage segmented Kogge-Stone adder (sMulPost MAC/WMAC and sDivFin negate only)
    val divFinRaw = decIsRem.?(divRem, divQuot)
    val isDivFinState = state === sDivFin
    val mulPostA = decIsWmac.?(mulProd.asBits.bits(63, 0).asUInt, decIsMaddSub.?(reqReg.vs2, reqReg.vd))
    val mulPostB = decIsWmac.?(reqReg.vd, decIsSubMac.?((~pLo64.asBits).asUInt, pLo64))
    val mulPostCin = decIsWmac.?(0.U(8), decIsSubMac.?(0xff.U(8), 0.U(8)))
    val mulPostSew = decIsWmac.?(sewPlus1, sew)
    val postAddA = valid.bit(2).?(postAcc, isDivFinState.?(0.U(64), mulPostA))
    val postAddB = valid.bit(2).?(postValue, isDivFinState.?((~divFinRaw.asBits).asUInt, mulPostB))
    val postAddCinE = valid.bit(2).?(0.U(8), isDivFinState.?(0xff.U(8), mulPostCin))
    val postAddSew = valid.bit(2).?(postSew, isDivFinState.?(sew, mulPostSew))
    val (postAddSum, _, _) = segKsAdd64(
      postAddA, postAddB, elemToByteCin((0 until 8).map(i => postAddCinE.asBits.bit(i)), postAddSew), postAddSew
    )

    // Unified radix-4 segmented shifters (2 right + 2 left) serving ALU, FixedPoint, Narrowing, Rotate, and Wsll.
    val vs1Bytes = (0 until 8).map(i => reqReg.vs1.asBits.bits(i * 8 + 7, i * 8).asUInt)
    val shSingle = vs1Bytes.map(b => b.asBits.bits(5, 0).asUInt)
    val shComp = (0 until 8).map { b =>
      val sh = shSingle(b)
      val c8 = (0.B(3) ## (0.U(3) - sh.asBits.bits(2, 0).asUInt).asBits.bits(2, 0)).asUInt
      val c16 = (0.B(2) ## (0.U(4) - sh.asBits.bits(3, 0).asUInt).asBits.bits(3, 0)).asUInt
      val c32 = (0.B(1) ## (0.U(5) - sh.asBits.bits(4, 0).asUInt).asBits.bits(4, 0)).asUInt
      val c64 = (0.U(6) - sh).asBits.bits(5, 0).asUInt
      selSew4(sew, c8, c16, c32, c64, 6)
    }
    val shWideLo = (0 until 8).map { b =>
      selSew3(sew, shSingle(b / 2), shSingle((b / 4) * 2), shSingle(0), 6)
    }
    val shWideHi = (0 until 8).map { b =>
      selSew3(sew, shSingle(4 + b / 2), shSingle(4 + (b / 4) * 2), shSingle(4), 6)
    }
    val rshSew = decIsWideShift.?(sewPlus1, sew)
    val rshLoSh = (0 until 8).map(b => decIsWideShift.?(shWideLo(b), decIsRol.?(shComp(b), shSingle(b))))
    val thermLoSh = (0 until 8).map(b => decIsNclip.?(shWideLo(b), shSingle(b)))
    val lshLoSh = (0 until 8).map(b => decIsWsll.?(shWideLo(b), decIsRor.?(shComp(b), shSingle(b))))
    val (wsllSrcLo, wsllSrcHi) = widenHalf64(reqReg.vs2, sew, false.B)
    val lshLoData = decIsWsll.?(wsllSrcLo, reqReg.vs2)
    val lshLoSew = decIsWsll.?(sewPlus1, sew)

    val rshLo = segRightShift64(reqReg.vs2, rshLoSh, rshSew, decRshArith)
    val rshHi = segRightShift64(reqReg.vs2Hi, shWideHi, sewPlus1, decRshArith)
    val lshLo = segLeftShift64(lshLoData, lshLoSh, lshLoSew)
    val lshHi = segLeftShift64(wsllSrcHi, shWideHi, sewPlus1)

    // Thermometer-LUT rounding increments (100% parallel with shifters)
    val thermIncLo = thermRoundInc64(reqReg.vs2, thermLoSh, decIsNclip.?(sewPlus1, sew), reqReg.vxrm)
    val thermIncHi = thermRoundInc64(reqReg.vs2Hi, shWideHi, sewPlus1, reqReg.vxrm)

    // ALU compare, min/max, merge, saturating add/sub, and averaging add/sub prep (all from aluAdd)
    val aBytes = (0 until 8).map(i => reqReg.vs2.asBits.bits(i * 8 + 7, i * 8).asUInt)
    val bBytes = (0 until 8).map(i => reqReg.vs1.asBits.bits(i * 8 + 7, i * 8).asUInt)
    val sBytes = (0 until 8).map(i => aluAddSum.asBits.bits(i * 8 + 7, i * 8))

    val eqByte = (0 until 8).map(i => aBytes(i) === bBytes(i))
    val eq16 = (0 until 4).map(i => eqByte(2 * i) & eqByte(2 * i + 1))
    val eq32 = (0 until 2).map(i => eq16(2 * i) & eq16(2 * i + 1))
    val eq64 = eq32(0) & eq32(1)
    val elemEq = (0 until 8).map { i =>
      val lo = sew.asBits.bit(0).?(if i < 4 then eq16(i) else false.B, eqByte(i))
      val hi = sew.asBits.bit(0).?(if i == 0 then eq64 else false.B, if i < 2 then eq32(i) else false.B)
      sew.asBits.bit(1).?(hi, lo)
    }

    def topSign(x: Referable[UInt]): Seq[Referable[Bool]] =
      val b = x.asBits
      (0 until 8).map { i =>
        val s8 = b.bit(i * 8 + 7)
        val s16 = if i < 4 then b.bit(i * 16 + 15) else false.B
        val s32 = if i < 2 then b.bit(i * 32 + 31) else false.B
        val s64 = if i == 0 then b.bit(63) else false.B
        val lo = sew.asBits.bit(0).?(s16, s8)
        val hi = sew.asBits.bit(0).?(s64, s32)
        sew.asBits.bit(1).?(hi, lo)
      }
    val aSignE = topSign(reqReg.vs2)
    val bSignE = topSign(reqReg.vs1)
    val rSignE = topSign(aluAddSum)

    val elemLt = (0 until 8).map { i =>
      val ltU = !aluElemCout(i)
      val ltS = (aSignE(i) =/= bSignE(i)).?(aSignE(i), ltU)
      reqReg.signed.?(ltS, ltU)
    }
    val ltPerByte = elemBroadcastToBytes(elemLt, sew)
    val maskPerByte = elemBroadcastToBytes((0 until 8).map(i => reqReg.mask.asBits.bit(i)), sew)
    val minRes = packBits((0 until 8).map(b => ltPerByte(b).?(aBytes(b).asBits, bBytes(b).asBits)))
    val maxRes = packBits((0 until 8).map(b => ltPerByte(b).?(bBytes(b).asBits, aBytes(b).asBits)))
    val mergeRes = packBits((0 until 8).map(b => maskPerByte(b).?(bBytes(b).asBits, aBytes(b).asBits)))

    val cmpMask = packMask8((0 until 8).map { i =>
      ((op === Madc.U(7)) & aluElemCout(i)) |
        ((op === Msbc.U(7)) & !aluElemCout(i)) |
        ((op === Mseq.U(7)) & elemEq(i)) |
        ((op === Msne.U(7)) & !elemEq(i)) |
        ((op === Mslt.U(7)) & elemLt(i)) |
        ((op === Msle.U(7)) & (elemLt(i) | elemEq(i))) |
        ((op === Msgt.U(7)) & !elemLt(i) & !elemEq(i))
    })

    // Saturating add/sub (Sadd / Ssub) from aluAdd
    val satOvfE = (0 until 8).map { i =>
      val sOvf = decIsSsub.?((aSignE(i) =/= bSignE(i)) & (rSignE(i) =/= aSignE(i)),
        (aSignE(i) === bSignE(i)) & (rSignE(i) =/= aSignE(i)))
      val uOvf = decIsSsub.?(!aluElemCout(i), aluElemCout(i))
      reqReg.signed.?(sOvf, uOvf)
    }
    val satOvfByte = elemBroadcastToBytes(satOvfE, sew)
    val aSignByte = elemBroadcastToBytes(aSignE, sew)
    val satRes = packBits((0 until 8).map { b =>
      val isTop = if b == 7 then true.B else !links(b)
      val intMinB = isTop.?(0x80.B(8), 0x00.B(8))
      val intMaxB = isTop.?(0x7f.B(8), 0xff.B(8))
      val sClamp = aSignByte(b).?(intMinB, intMaxB)
      val uClamp = decIsSsub.?(0x00.B(8), 0xff.B(8))
      satOvfByte(b).?(reqReg.signed.?(sClamp, uClamp), sBytes(b))
    })
    val satAddSubFlag = orTreeBool((0 until 8).map(i => regElemEn(i) & satOvfE(i)))

    // Averaging add/sub right-shift-by-1 and rounding bit prep (rounded in sShiftRnd)
    val avgShifted = packBits((0 until 8).map { b =>
      val isTop = if b == 7 then true.B else !links(b)
      val aS = aBytes(b).asBits.bit(7)
      val bS = bBytes(b).asBits.bit(7)
      val cOut = aluByteCout(b)
      val topBit = decIsAsub.?(
        reqReg.signed.?(aS ^ (!bS) ^ cOut, !cOut),
        reqReg.signed.?(aS ^ bS ^ cOut, cOut)
      )
      val hiBit = if b == 7 then topBit else isTop.?(topBit, sBytes(b + 1).bit(0))
      hiBit.asBits ## sBytes(b).bits(7, 1)
    })
    val avgInc = (0 until 8).map { i =>
      val b0 = sBytes(i).bit(0)
      val b1 = sBytes(i).bit(1)
      val b0_16 = if i < 4 then sBytes(2 * i).bit(0) else false.B
      val b1_16 = if i < 4 then sBytes(2 * i).bit(1) else false.B
      val b0_32 = if i < 2 then sBytes(4 * i).bit(0) else false.B
      val b1_32 = if i < 2 then sBytes(4 * i).bit(1) else false.B
      val b0_64 = if i == 0 then sBytes(0).bit(0) else false.B
      val b1_64 = if i == 0 then sBytes(0).bit(1) else false.B
      val bit0 = sew.asBits.bit(1).?(sew.asBits.bit(0).?(b0_64, b0_32), sew.asBits.bit(0).?(b0_16, b0))
      val bit1 = sew.asBits.bit(1).?(sew.asBits.bit(0).?(b1_64, b1_32), sew.asBits.bit(0).?(b1_16, b1))
      vxrmRoundBit0(bit1, bit0, reqReg.vxrm)
    }

    // Narrowing shift pack (Nsrl / Nsra)
    val narrPack8 = packBits((0 until 4).map(i => rshLo.asBits.bits(i * 16 + 7, i * 16)) ++
      (0 until 4).map(i => rshHi.asBits.bits(i * 16 + 7, i * 16)))
    val narrPack16 = packBits((0 until 2).map(i => rshLo.asBits.bits(i * 32 + 15, i * 32)) ++
      (0 until 2).map(i => rshHi.asBits.bits(i * 32 + 15, i * 32)))
    val narrPack32 = (rshHi.asBits.bits(31, 0) ## rshLo.asBits.bits(31, 0)).asUInt
    val narrShiftRes = selSew3(sew, narrPack8, narrPack16, narrPack32, 64)

    // Zvbb datapath (O(log N) hierarchical CLZ/CTZ, narrow popcount, bit/byte reverse, shared rotate/wsll)
    val aBits = reqReg.vs2.asBits
    val bBits = reqReg.vs1.asBits
    val andnRes = (aBits & ~bBits).asUInt
    val brev8 = packBits((0 until 8).map { bi =>
      (0 until 8).map(k => aBits.bit(bi * 8 + k).asBits).reduce(_ ## _)
    })
    def revBytesInWord(src: Referable[Bits]): Referable[UInt] =
      val bs = (0 until 8).map(i => src.bits(i * 8 + 7, i * 8))
      val r16 = packBits(Seq(bs(1), bs(0), bs(3), bs(2), bs(5), bs(4), bs(7), bs(6)))
      val r32 = packBits(Seq(bs(3), bs(2), bs(1), bs(0), bs(7), bs(6), bs(5), bs(4)))
      val r64 = packBits(bs.reverse)
      selSew4(sew, src.asUInt, r16, r32, r64, 64)
    val rev8Res = revBytesInWord(aBits)
    val brevRes = revBytesInWord(brev8.asBits)

    val clzSrc = (op === Ctz.U(7)).?(brevRes.asBits, aBits)
    val clz8Tree = (0 until 8).map(i => clzTree(clzSrc.bits(i * 8 + 7, i * 8), 8))
    val clz16Tree = (0 until 4).map { i =>
      val (zHi, cHi) = clz8Tree(2 * i + 1)
      val (zLo, cLo) = clz8Tree(2 * i)
      (zHi & zLo, zHi.asBits ## zHi.?(cLo, cHi))
    }
    val clz32Tree = (0 until 2).map { i =>
      val (zHi, cHi) = clz16Tree(2 * i + 1)
      val (zLo, cLo) = clz16Tree(2 * i)
      (zHi & zLo, zHi.asBits ## zHi.?(cLo, cHi))
    }
    val clz64Tree =
      val (zHi, cHi) = clz32Tree(1)
      val (zLo, cLo) = clz32Tree(0)
      (zHi & zLo, zHi.asBits ## zHi.?(cLo, cHi))
    val clzCtzRes = selSew4(
      sew,
      packBits(clz8Tree.map((z, c) => clzPack(z, c, 8, 3))),
      packBits(clz16Tree.map((z, c) => clzPack(z, c, 16, 4))),
      packBits(clz32Tree.map((z, c) => clzPack(z, c, 32, 5))),
      clzPack(clz64Tree._1, clz64Tree._2, 64, 6).asUInt,
      64
    )

    val popByte4 = (0 until 8).map { bi =>
      val p0 = (0.B(1) ## aBits.bit(bi * 8 + 0).asBits).asUInt + (0.B(1) ## aBits.bit(bi * 8 + 1).asBits).asUInt
      val p1 = (0.B(1) ## aBits.bit(bi * 8 + 2).asBits).asUInt + (0.B(1) ## aBits.bit(bi * 8 + 3).asBits).asUInt
      val p2 = (0.B(1) ## aBits.bit(bi * 8 + 4).asBits).asUInt + (0.B(1) ## aBits.bit(bi * 8 + 5).asBits).asUInt
      val p3 = (0.B(1) ## aBits.bit(bi * 8 + 6).asBits).asUInt + (0.B(1) ## aBits.bit(bi * 8 + 7).asBits).asUInt
      val q0 = ((0.B(1) ## p0.asBits.bits(1, 0)).asUInt + (0.B(1) ## p1.asBits.bits(1, 0)).asUInt).asBits.bits(2, 0)
      val q1 = ((0.B(1) ## p2.asBits.bits(1, 0)).asUInt + (0.B(1) ## p3.asBits.bits(1, 0)).asUInt).asBits.bits(2, 0)
      ((0.B(1) ## q0).asUInt + (0.B(1) ## q1).asUInt).asBits.bits(3, 0).asUInt
    }
    val pop16_5 = (0 until 4).map(i => ((0.B(1) ## popByte4(2 * i).asBits).asUInt + (0.B(1) ## popByte4(2 * i + 1).asBits).asUInt).asBits.bits(4, 0).asUInt)
    val pop32_6 = (0 until 2).map(i => ((0.B(1) ## pop16_5(2 * i).asBits).asUInt + (0.B(1) ## pop16_5(2 * i + 1).asBits).asUInt).asBits.bits(5, 0).asUInt)
    val pop64_7 = ((0.B(1) ## pop32_6(0).asBits).asUInt + (0.B(1) ## pop32_6(1).asBits).asUInt).asBits.bits(6, 0)
    val cpopRes = selSew4(
      sew,
      packBits(popByte4.map(p => 0.B(4) ## p.asBits)),
      packBits(pop16_5.map(p => 0.B(11) ## p.asBits)),
      packBits(pop32_6.map(p => 0.B(26) ## p.asBits)),
      (0.B(57) ## pop64_7).asUInt,
      64
    )
    val rotRes = (lshLo.asBits | rshLo.asBits).asUInt
    val extRes = computeExt(reqReg)

    // Split fastLo: late-arriving aluAdd results bypass the wide non-adder one-hot mux
    val isAluAddOut = (op === Add.U(7)) | (op === Sub.U(7)) | (op === Rsub.U(7)) |
      (op === Adc.U(7)) | (op === Sbc.U(7)) | decIsWadd
    val isMinOp = op === Min.U(7)
    val isMaxOp = op === Max.U(7)
    val useAluAddLo = isAluAddOut | isMinOp | isMaxOp | decIsSatAddSub
    val aluAddOut = decIsSatAddSub.?(satRes, isMinOp.?(minRes, isMaxOp.?(maxRes, aluAddSum)))
    val fastOther = oneHotMux(Seq(
      (op === And.U(7), (aBits & bBits).asUInt),
      (op === Or.U(7), (aBits | bBits).asUInt),
      (op === Xor.U(7), (aBits ^ bBits).asUInt),
      ((op === Sll.U(7)) | decIsWsll, lshLo),
      ((op === Srl.U(7)) | (op === Sra.U(7)), rshLo),
      (op === Merge.U(7), mergeRes),
      (op === Mv.U(7), reqReg.vs1),
      (decIsExt, extRes),
      (decIsNarrShift, narrShiftRes),
      (op === Andn.U(7), andnRes),
      (op === Brev8.U(7), brev8),
      (op === Rev8.U(7), rev8Res),
      (op === Brev.U(7), brevRes),
      ((op === Clz.U(7)) | (op === Ctz.U(7)), clzCtzRes),
      (op === Cpop.U(7), cpopRes),
      (decIsRol | decIsRor, rotRes)
    ), 64)
    val fastLo = useAluAddLo.?(aluAddOut, fastOther)
    val fastHi = decIsWadd.?(hiAddSum, decIsWsll.?(lshHi, 0.U(64)))
    val fastSat = decIsSatAddSub & satAddSubFlag

    // Shared 2x 32x32 segmented Dadda multiplier tiles (reused across sExec and sMul64Cross)
    val mulA = decIsMaddSub.?(reqReg.vd, reqReg.vs2)
    val mulB = reqReg.vs1
    val isCross = state === sMul64Cross
    val t0X = mulA.asBits.bits(31, 0).asUInt
    val t0Y = isCross.?(mulB.asBits.bits(63, 32).asUInt, mulB.asBits.bits(31, 0).asUInt)
    val t1X = mulA.asBits.bits(63, 32).asUInt
    val t1Y = (isCross | (valid.bit(0) & isSew64)).?(mulB.asBits.bits(31, 0).asUInt, mulB.asBits.bits(63, 32).asUInt)
    val t0SgnA = !isSew64 & decSgnA
    val t0SgnB = isCross.?(decSgnB, !isSew64 & decSgnB)
    val t1SgnA = decSgnA
    val t1SgnB = isCross.?(false.B, decSgnB)

    val (ntSLo0, ntCLo0, ntSHi0, ntCHi0, ntQ01S0, ntQ01C0, ntQ10S0, ntQ10C0) =
      mulTile32(t0X, t0Y, isSew8, isSew16, t0SgnA, t0SgnB, isWide32)
    val (ntSLo1, ntCLo1, ntSHi1, ntCHi1, ntQ01S1, ntQ01C1, ntQ10S1, ntQ10C1) =
      mulTile32(t1X, t1Y, isSew8, isSew16, t1SgnA, t1SgnB, isWide32)

    // Shared 2x 64-bit tile combiners (used in sMul64Cross, sMul64Fin, and sMulComb for SEW < 64)
    val combineSew = valid.bit(1).?(tileSew, sew)
    val comb0 = combineTile32(mulSLo0, mulCLo0, mulSHi0, mulCHi0, mulQ01S0, mulQ01C0, mulQ10S0, mulQ10C0, combineSew === 0.U(2), combineSew.asBits.bit(1))
    val comb1 = combineTile32(mulSLo1, mulCLo1, mulSHi1, mulCHi1, mulQ01S1, mulQ01C1, mulQ10S1, mulQ10C1, combineSew === 0.U(2), combineSew.asBits.bit(1))

    // SEW=64 96-bit 3:2 CSA + Kogge-Stone CPA final sum: mulProd({HH,LL}) + (ext96(LH) << 32) + (ext96(HL) << 32)
    val lh64 = (mulSHi0.asBits ## mulSLo0.asBits).asUInt
    val hl64 = (mulSHi1.asBits ## mulSLo1.asBits).asUInt
    val lhExt96 = (decSgnB & lh64.asBits.bit(63)).?(0xffffffffL.B(32), 0.B(32)) ## lh64.asBits
    val hlExt96 = (decSgnA & hl64.asBits.bit(63)).?(0xffffffffL.B(32), 0.B(32)) ## hl64.asBits
    val (m64S, m64C) = csa32(mulProd.asBits.bits(127, 32), lhExt96, hlExt96, 96)
    val mul64Hi96 = ksAdd(m64S, m64C, 96)
    val prod64Full = (mul64Hi96 ## mulProd.asBits.bits(31, 0)).asUInt

    // sShiftRnd Nclip overflow & saturation (from dedicated srIncLoRes / srIncHiRes)
    val nclipWide = Reg(UInt(128))
    when(state === sShiftRnd) { nclipWide := (srIncHiRes.asBits ## srIncLoRes.asBits).asUInt }
    def nclipFor(w: Int): (Referable[UInt], Referable[Bool]) =
      val w2 = w * 2
      val count = 64 / w
      val intMax = ((BigInt(1) << (w - 1)) - 1).B(w)
      val intMin = (BigInt(1) << (w - 1)).B(w)
      val uMax = ((BigInt(1) << w) - 1).B(w)
      val elems = Seq.newBuilder[Referable[Bits]]
      val sats = Seq.newBuilder[Referable[Bool]]
      for i <- 0 until count do
        val r = nclipWide.asBits.bits(i * w2 + w2 - 1, i * w2)
        val uOvf = r.bits(w2 - 1, w) =/= 0.B(w)
        val signBit = r.bit(w2 - 1)
        val upper = r.bits(w2 - 2, w - 1)
        val sPosOvf = !signBit & (upper =/= 0.B(w))
        val sNegOvf = signBit & (upper =/= uMax)
        val sOvf = sPosOvf | sNegOvf
        val clipU = uOvf.?(uMax, r.bits(w - 1, 0))
        val clipS = sPosOvf.?(intMax, sNegOvf.?(intMin, r.bits(w - 1, 0)))
        elems += reqReg.signed.?(clipS, clipU)
        sats += (elemEnBits(i) & reqReg.signed.?(sOvf, uOvf))
      (packBits(elems.result()), orTreeBool(sats.result()))
    val (nc8, ncSat8) = nclipFor(8)
    val (nc16, ncSat16) = nclipFor(16)
    val (nc32, ncSat32) = nclipFor(32)
    val nclipRes = selSew3(sew, nc8, nc16, nc32, 64)
    val nclipSat = sew.asBits.bit(1).?(ncSat32, sew.asBits.bit(0).?(ncSat16, ncSat8))

    // sMulPost result selection (Smul uses dedicated smulIncRes; MAC/WMAC use postAddSum/hiAddSum)
    val smulOvfByte = elemBroadcastToBytes(smulOvf, sew)
    val smulRes = packBits((0 until 8).map { b =>
      val isTop = if b == 7 then true.B else !links(b)
      val intMaxB = isTop.?(0x7f.B(8), 0xff.B(8))
      smulOvfByte(b).?(intMaxB, smulIncRes.asBits.bits(b * 8 + 7, b * 8))
    })
    val smulSatFlag = decIsSmul & orTreeBool((0 until 8).map(i => elemEnBits(i) & smulOvf(i)))
    val isSingleMac = decIsMaddSub | decIsMaccSac
    val mulPostLo = oneHotMux(Seq(
      (decIsWideMul & decIsWmac, postAddSum),
      (decIsWideMul & !decIsWmac, mulProd.asBits.bits(63, 0).asUInt),
      (!decIsWideMul & decIsMulh, pHi64),
      (!decIsWideMul & isSingleMac, postAddSum),
      (!decIsWideMul & decIsSmul, smulRes),
      (!decIsWideMul & !decIsMulh & !isSingleMac & !decIsSmul, pLo64)
    ), 64)
    val mulPostHi = decIsWideMul.?(decIsWmac.?(hiAddSum, mulProd.asBits.bits(127, 64).asUInt), 0.U(64))

    // Divider prepare (uses aluAdd = -vs2, hiAdd = -vs1 in sExec)
    val negAE = (0 until 8).map(i => reqReg.signed & aSignE(i))
    val negBE = (0 until 8).map(i => reqReg.signed & bSignE(i))
    val negAByte = elemBroadcastToBytes(negAE, sew)
    val negBByte = elemBroadcastToBytes(negBE, sew)
    val divAbsA = packBits((0 until 8).map(b => negAByte(b).?(aluAddSum.asBits.bits(b * 8 + 7, b * 8), aBytes(b).asBits)))
    val divAbsB = packBits((0 until 8).map(b => negBByte(b).?(hiAddSum.asBits.bits(b * 8 + 7, b * 8), bBytes(b).asBits)))

    val bZeroByte = (0 until 8).map(b => bBytes(b) === 0.U(8))
    val bOnesByte = (0 until 8).map(b => bBytes(b) === 0xff.U(8))
    val aZeroByte = (0 until 8).map(b => aBytes(b) === 0.U(8))
    val aMsbByte = (0 until 8).map(b => aBytes(b) === 0x80.U(8))
    def hierAnd(bs: Seq[Referable[Bool]]): Seq[Referable[Bool]] =
      val h16 = (0 until 4).map(i => bs(2 * i) & bs(2 * i + 1))
      val h32 = (0 until 2).map(i => h16(2 * i) & h16(2 * i + 1))
      val h64 = h32(0) & h32(1)
      (0 until 8).map { i =>
        val lo = sew.asBits.bit(0).?(if i < 4 then h16(i) else false.B, bs(i))
        val hi = sew.asBits.bit(0).?(if i == 0 then h64 else false.B, if i < 2 then h32(i) else false.B)
        sew.asBits.bit(1).?(hi, lo)
      }
    val divBZeroE = hierAnd(bZeroByte)
    val divBOnesE = hierAnd(bOnesByte)
    val divAIntMinE = (0 until 8).map { i =>
      val m8 = aMsbByte(i)
      val m16 = if i < 4 then aMsbByte(2 * i + 1) & aZeroByte(2 * i) else false.B
      val m32 = if i < 2 then aMsbByte(4 * i + 3) & aZeroByte(4 * i + 2) & aZeroByte(4 * i + 1) & aZeroByte(4 * i) else false.B
      val m64 = if i == 0 then aMsbByte(7) & (0 until 7).map(aZeroByte).reduce(_ & _) else false.B
      val lo = sew.asBits.bit(0).?(m16, m8)
      val hi = sew.asBits.bit(0).?(m64, m32)
      sew.asBits.bit(1).?(hi, lo)
    }
    val divOvfE = (0 until 8).map(i => reqReg.signed & divAIntMinE(i) & divBOnesE(i))
    val divNegQE = (0 until 8).map(i => reqReg.signed & (negAE(i) ^ negBE(i)) & !divBZeroE(i) & !divOvfE(i))
    val divNegRE = (0 until 8).map(i => reqReg.signed & negAE(i) & !divBZeroE(i) & !divOvfE(i))

    // Unified segmented restoring divider iteration (dedicated flat 6-level segKsAdd64)
    val remBytes = (0 until 8).map(b => divRem.asBits.bits(b * 8 + 7, b * 8))
    val quotBytes = (0 until 8).map(b => divQuot.asBits.bits(b * 8 + 7, b * 8))
    val qTopE = (0 until 8).map { i =>
      val q8 = quotBytes(i).bit(7)
      val q16 = if i < 4 then quotBytes(2 * i + 1).bit(7) else false.B
      val q32 = if i < 2 then quotBytes(4 * i + 3).bit(7) else false.B
      val q64 = if i == 0 then quotBytes(7).bit(7) else false.B
      val lo = sew.asBits.bit(0).?(q16, q8)
      val hi = sew.asBits.bit(0).?(q64, q32)
      sew.asBits.bit(1).?(hi, lo)
    }
    val qTopForLowByte = elemToByteCin(qTopE, sew)
    val trialLo = packBits((0 until 8).map { b =>
      val isLow = if b == 0 then true.B else !links(b - 1)
      val bit0 = if b == 0 then qTopForLowByte(0) else isLow.?(qTopForLowByte(b), remBytes(b - 1).bit(7))
      remBytes(b).bits(6, 0) ## bit0.asBits
    })
    val (divDiff, _, divSubCout) = segKsAdd64(trialLo, (~divDivisor.asBits).asUInt, Seq.fill(8)(true.B), sew)
    val remTopE = topSign(divRem)
    val divSubE = (0 until 8).map(i => remTopE(i) | divSubCout(i))
    val divSubByte = elemBroadcastToBytes(divSubE, sew)
    val divSubForLow = elemToByteCin(divSubE, sew)
    val nextDivRem = packBits((0 until 8).map { b =>
      divSubByte(b).?(divDiff.asBits.bits(b * 8 + 7, b * 8), trialLo.asBits.bits(b * 8 + 7, b * 8))
    })
    val nextDivQuot = packBits((0 until 8).map { b =>
      val isLow = if b == 0 then true.B else !links(b - 1)
      val bit0 = if b == 0 then divSubForLow(0) else isLow.?(divSubForLow(b), quotBytes(b - 1).bit(7))
      quotBytes(b).bits(6, 0) ## bit0.asBits
    })

    // Dedicated 1-cycle sDivFin post-processing (from postAddSum = -divFinRaw)
    val divFinNegMask = decIsRem.?(divNegRF, divNegQF)
    val divFinNegB = elemBroadcastToBytes((0 until 8).map(i => divFinNegMask.asBits.bit(i)), sew)
    val divFinZeroB = elemBroadcastToBytes((0 until 8).map(i => divZeroF.asBits.bit(i)), sew)
    val divFinOvfB = elemBroadcastToBytes((0 until 8).map(i => divOvfF.asBits.bit(i)), sew)
    val divFinRes = packBits((0 until 8).map { b =>
      val isTop = if b == 7 then true.B else !links(b)
      val sgnB = divFinNegB(b).?(postAddSum.asBits.bits(b * 8 + 7, b * 8), divFinRaw.asBits.bits(b * 8 + 7, b * 8))
      val qB = divFinZeroB(b).?(0xff.B(8), divFinOvfB(b).?(isTop.?(0x80.B(8), 0x00.B(8)), sgnB))
      val rB = divFinZeroB(b).?(aBytes(b).asBits, divFinOvfB(b).?(0x00.B(8), sgnB))
      decIsRem.?(rB, qB)
    })

    // Direct low-half extraction for SEW < 64 Mul fast-path from sMulComb -> sResp
    val comb128 = (comb1.asBits ## comb0.asBits).asUInt
    val cLo8 = packBits((0 until 8).map(i => comb128.asBits.bits(i * 16 + 7, i * 16)))
    val cLo16 = packBits((0 until 4).map(i => comb128.asBits.bits(i * 32 + 15, i * 32)))
    val cLo32 = packBits((0 until 2).map(i => comb128.asBits.bits(i * 64 + 31, i * 64)))
    val combMulLo = selSew3(combineSew, cLo8, cLo16, cLo32, 64)

    // Balanced response writeback mux across states
    val wrExecFast = (state === sExec) & !decIsDiv & !decIsMul & !decIsShiftRnd
    val wrClip = state === sClip
    val wrShiftRnd = (state === sShiftRnd) & !decIsNclip
    val wrMulCombFast = (state === sMulComb) & decIsMulOnly & !isSew64
    val wrMulPost = state === sMulPost
    val wrDivFin = state === sDivFin
    val wrResp = wrExecFast | wrShiftRnd | wrClip | wrMulCombFast | wrMulPost | wrDivFin
    val nextRespLo = oneHotMux(Seq(
      (wrExecFast, fastLo),
      (wrShiftRnd, srIncLoRes), (wrClip, nclipRes),
      (wrMulCombFast, combMulLo),
      (wrMulPost, mulPostLo),
      (wrDivFin, divFinRes)
    ), 64)
    val nextRespHi = wrExecFast.?(fastHi, wrMulPost.?(mulPostHi, 0.U(64)))
    val nextRespSat = (wrExecFast & fastSat) | (wrClip & nclipSat) | (wrMulPost & smulSatFlag)

    val nextState = Wire(UInt(4))
    nextState := state
    when((state === sShiftRnd) & decIsNclip) { nextState := sClip }

    // Input registration on idle accept (flush overrides state at register input -> <= 6 gates in->reg)
    when(io.req.valid & io.req.ready) {
      reqReg :<= io.req.bits
      decIsExt := (inOp >= ExtVf2.U(7)) & (inOp <= ExtVf8.U(7))
      decIsWadd := (inOp >= Wadd.U(7)) & (inOp <= WsubW.U(7))
      decIsWaddW := (inOp === WaddW.U(7)) | (inOp === WsubW.U(7))
      decIsWsub := (inOp === Wsub.U(7)) | (inOp === WsubW.U(7))
      decIsNarrShift := inIsNarrShift
      decIsNclip := inIsNclip
      decIsWideShift := inIsNarrShift | inIsNclip | inIsWsll
      decIsAvg := inIsAvg
      decIsAsub := inOp === Asub.U(7)
      decIsShiftRnd := inIsAvg | inIsScaleShift | inIsNclip
      decIsSatAddSub := (inOp === Sadd.U(7)) | (inOp === Ssub.U(7))
      decIsSsub := inOp === Ssub.U(7)
      decIsMulRange := (inOp >= Mul.U(7)) & (inOp <= Wmaccus.U(7))
      decIsMulOnly := inOp === Mul.U(7)
      decIsDiv := isDivOp(inOp)
      decIsMulh := (inOp === Mulh.U(7)) | (inOp === Mulhsu.U(7))
      decIsMaddSub := (inOp === Madd.U(7)) | (inOp === Nmsub.U(7))
      decIsMaccSac := (inOp === Macc.U(7)) | (inOp === Nmsac.U(7))
      decIsSubMac := (inOp === Nmsub.U(7)) | (inOp === Nmsac.U(7))
      decIsWmac := inIsWmac
      decIsWideMul := (inOp === Wmul.U(7)) | (inOp === Wmulsu.U(7)) | inIsWmac
      decIsSmul := inOp === Smul.U(7)
      decIsRem := inOp === Rem.U(7)
      decIsRol := inOp === Rol.U(7)
      decIsRor := inOp === Ror.U(7)
      decIsWsll := inIsWsll
      decAluIsSubA := (inOp === Sub.U(7)) | (inOp === Sbc.U(7)) | (inOp === Msbc.U(7)) | (inOp === Min.U(7)) | (inOp === Max.U(7))
      decAluIsSubB := (inOp === Mslt.U(7)) | (inOp === Msle.U(7)) | (inOp === Msgt.U(7)) | (inOp === Ssub.U(7)) | (inOp === Asub.U(7))
      decAluIsRsub := inOp === Rsub.U(7)
      decAluUseCarry := (inOp === Adc.U(7)) | (inOp === Madc.U(7)) | (inOp === Sbc.U(7)) | (inOp === Msbc.U(7))
      decRshArith := (inOp === Sra.U(7)) | (inOp === Ssra.U(7)) | (inOp === Nsra.U(7)) | (inIsNclip & inSgn)
      decSgnCond := ((inOp === Mulh.U(7)) | (inOp === Wmul.U(7)) | (inOp === Wmacc.U(7))) & inSgn
      decSgnAFixed := (inOp === Mulhsu.U(7)) | (inOp === Wmulsu.U(7)) | (inOp === Wmaccus.U(7)) | (inOp === Smul.U(7))
      decSgnBFixed := (inOp === Wmaccsu.U(7)) | (inOp === Smul.U(7))
      nextState := streaming.?(sIdle, sExec)
    }

    when(wrResp) {
      respBuf.result := nextRespLo
      respBuf.resultHi := nextRespHi
      respBuf.vxsat := nextRespSat
      nextState := sResp
    }

    when(((state === sExec) & decIsMul) | (valid.bit(0) & advance)) {
      mulSLo0 := ntSLo0; mulCLo0 := ntCLo0; mulSHi0 := ntSHi0; mulCHi0 := ntCHi0
      mulQ01S0 := ntQ01S0; mulQ01C0 := ntQ01C0; mulQ10S0 := ntQ10S0; mulQ10C0 := ntQ10C0
      mulSLo1 := ntSLo1; mulCLo1 := ntCLo1; mulSHi1 := ntSHi1; mulCHi1 := ntCHi1
      mulQ01S1 := ntQ01S1; mulQ01C1 := ntQ01C1; mulQ10S1 := ntQ10S1; mulQ10C1 := ntQ10C1
    }
    val crossProducts = for x <- 0 until 4; y <- 0 until (4 - x) yield
      val shift = (x + y) * 8
      val width = math.min(16, 32 - shift)
      val a = io.req.bits.vs2.asBits.bits(8*x + 7, 8*x).asUInt
      val b = io.req.bits.vs1.asBits.bits(32 + 8*y + 7, 32 + 8*y).asUInt
      val product = Reg(Bits(width))
      when(io.req.valid & io.req.ready & streaming) { product := (a * b).asBits.bits(width - 1, 0) }
      (shift, width, product)
    val crossColumns = (0 until 32).map { k =>
      crossProducts.collect { case (shift, width, product) if k >= shift && k < shift + width =>
        product.asBits.bit(k - shift)
      }
    }
    val (crossSum, crossCarry) = daddaReduce(crossColumns, 32)
    val tileCrossSum = Reg(Bits(32))
    val tileCrossCarry = Reg(Bits(32))
    val (accSum, accCarry) = csa32(tileCrossSum.asBits ## 0.B(32), tileCrossCarry.asBits ## 0.B(32), tileAcc.asBits, 64)
    val (lowSum, lowCarry) = csa42(accSum, accCarry, comb1.asBits.bits(31, 0) ## 0.B(32), comb0.asBits, 64)
    val tileMask = Reg(UInt(8))
    val postMask = Reg(UInt(8))
    val tileTag = Reg(UInt(4))
    val postTag = Reg(UInt(4))
    when(advance & valid.bit(0)) {
      tileCrossSum := crossSum
      tileCrossCarry := crossCarry
      tileAdd := aluAddSum
      tileIsAdd := op === Add.U(7)
      tileAcc := (op === Macc.U(7)).?(reqReg.vd, 0.U(64))
      tileSew := sew
      tileMask := regByteMask
      tileTag := reqReg.tag
    }
    when(advance & valid.bit(1)) {
      val mul64 = !tileIsAdd & (tileSew === 3.U(2))
      postValue := tileIsAdd.?(tileAdd, mul64.?(lowSum.asUInt, combMulLo))
      postAcc := mul64.?(lowCarry.asUInt, tileAcc)
      postSew := tileSew
      postMask := tileMask
      postTag := tileTag
    }
    when(advance & valid.bit(2)) {
      respBuf.result := postAddSum
      respBuf.tag := postTag
      respBuf.byteMask := postMask
      respBuf.byteMaskHi := 0.U(8)
      respBuf.resultHi := 0.U(64)
      respBuf.maskResult := 0.U(8)
      respBuf.vxsat := false.B
    }

    when(state === sExec) {
      respBuf.tag := reqReg.tag
      respBuf.byteMask := regByteMask
      respBuf.byteMaskHi := decIsDiv.?(0.U(8), regByteMaskHi)
      respBuf.maskResult := wrExecFast.?(cmpMask, 0.U(8))
      elemEnReg := packMask8(regElemEn)
      when(decIsDiv) {
        divRem := 0.U(64)
        divQuot := divAbsA
        divDivisor := divAbsB
        divZeroF := packMask8(divBZeroE)
        divOvfF := packMask8(divOvfE)
        divNegQF := packMask8(divNegQE)
        divNegRF := packMask8(divNegRE)
        divCnt := selSew4(sew, 8.U(7), 16.U(7), 32.U(7), 64.U(7), 7)
        nextState := sDivLoop
      }.otherwise {
        when(decIsMul) {
          nextState := isSew64.?(sMul64Cross, sMulComb)
        }.otherwise {
          when(decIsShiftRnd) {
            val srLo = decIsAvg.?(avgShifted, rshLo)
            val srHi = decIsNclip.?(rshHi, 0.U(64))
            val srInc = decIsAvg.?(
              packMask8(avgInc),
              decIsNclip.?(
                packMask8(thermIncLo.take(4) ++ thermIncHi.take(4)),
                packMask8(thermIncLo)
              )
            )
            mulProd := (srHi.asBits ## srLo.asBits).asUInt
            shiftIncReg := srInc
            nextState := sShiftRnd
          }
        }
      }
    }

    when(state === sMul64Cross) {
      mulProd := (comb1.asBits ## comb0.asBits).asUInt
      mulSLo0 := ntSLo0; mulCLo0 := ntCLo0; mulSHi0 := ntSHi0; mulCHi0 := ntCHi0
      mulQ01S0 := ntQ01S0; mulQ01C0 := ntQ01C0; mulQ10S0 := ntQ10S0; mulQ10C0 := ntQ10C0
      mulSLo1 := ntSLo1; mulCLo1 := ntCLo1; mulSHi1 := ntSHi1; mulCHi1 := ntCHi1
      mulQ01S1 := ntQ01S1; mulQ01C1 := ntQ01C1; mulQ10S1 := ntQ10S1; mulQ10C1 := ntQ10C1
      nextState := sMul64Fin
    }

    when(state === sMul64Fin) {
      mulSLo0 := comb0.asBits.bits(31, 0).asUInt
      mulSHi0 := comb0.asBits.bits(63, 32).asUInt
      mulSLo1 := comb1.asBits.bits(31, 0).asUInt
      mulSHi1 := comb1.asBits.bits(63, 32).asUInt
      nextState := sMulComb
    }

    when(state === sMulComb) {
      mulProd := isSew64.?(prod64Full, comb128)
      when(!wrMulCombFast) {
        nextState := sMulPost
      }
    }

    when(state === sDivLoop) {
      divRem := nextDivRem
      divQuot := nextDivQuot
      when(divCnt <= 1.U(7)) {
        nextState := sDivFin
      }.otherwise {
        divCnt := (divCnt - 1.U(7)).asBits.bits(6, 0).asUInt
      }
    }

    when(state === sResp) {
      when(io.resp.ready) {
        nextState := sIdle
      }
    }

    state := io.flush.?(sIdle, nextState)
