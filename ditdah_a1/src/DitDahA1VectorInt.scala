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
    val out = Wire(UInt(width))
    out := v64
    when(sew === 0.U(2)) { out := v8 }
    when(sew === 1.U(2)) { out := v16 }
    when(sew === 2.U(2)) { out := v32 }
    out

  private def selSew3(sew: Referable[UInt], v8: Referable[UInt], v16: Referable[UInt],
                      v32: Referable[UInt], width: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val out = Wire(UInt(width))
    out := v32
    when(sew === 0.U(2)) { out := v8 }
    when(sew === 1.U(2)) { out := v16 }
    out

  private def signExtend(x: Referable[UInt], fromW: Int, toW: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val extW = toW - fromW
    val hi = x.asBits.bit(fromW - 1).?(((BigInt(1) << extW) - 1).B(extW), 0.B(extW))
    (hi ## x.asBits).asUInt

  private def zeroExtend(x: Referable[UInt], fromW: Int, toW: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0.B(toW - fromW) ## x.asBits).asUInt

  private def extElem(x: Referable[UInt], fromW: Int, toW: Int, signed: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val extW = toW - fromW
    val hi = (signed & x.asBits.bit(fromW - 1)).?(((BigInt(1) << extW) - 1).B(extW), 0.B(extW))
    (hi ## x.asBits).asUInt

  private def vxrmRoundInc(v: Referable[UInt], shamt: Referable[UInt], vxrm: Referable[UInt], w: Int)
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val shZero = shamt === 0.U(shamt.width)
    val shM1 = (shamt - 1.U(shamt.width)).asBits.bits(shamt.width - 1, 0).asUInt
    val vdBit = (v >> shamt).asBits.bit(0)
    val vdm1 = !shZero & (v >> shM1).asBits.bit(0)
    val lowMask = ((1.U(w) << shM1).asBits.bits(w - 1, 0).asUInt - 1.U(w)).asBits.bits(w - 1, 0)
    val sticky = !shZero & ((v.asBits & lowMask) =/= 0.B(w))
    val rnu = vdm1
    val rne = vdm1 & (sticky | vdBit)
    val rod = !vdBit & (vdm1 | sticky)
    val r = Wire(Bool())
    r := false.B
    when(vxrm === 0.U(2)) { r := rnu }
    when(vxrm === 1.U(2)) { r := rne }
    when(vxrm === 3.U(2)) { r := rod }
    r

  private def vxrmRoundBit0(bit1: Referable[Bool], bit0: Referable[Bool], vxrm: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val r = Wire(Bool())
    r := false.B
    when(vxrm === 0.U(2)) { r := bit0 }
    when(vxrm === 1.U(2)) { r := bit0 & bit1 }
    when(vxrm === 3.U(2)) { r := !bit1 & bit0 }
    r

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

  private def aluLaneWidth(w: Int, op: Referable[UInt], signed: Referable[Bool],
                           carryMask: Referable[Bool], vs1: Referable[UInt], vs2: Referable[UInt],
                           mask: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    import VectorIntOp.*
    val count = 64 / w
    val shBits = Integer.numberOfTrailingZeros(w)
    val results = Seq.newBuilder[Referable[Bits]]
    val mBits = Seq.newBuilder[Referable[Bool]]
    for i <- 0 until count do
      val lo = i * w
      val a = vs2.asBits.bits(lo + w - 1, lo).asUInt
      val b = vs1.asBits.bits(lo + w - 1, lo).asUInt
      val m = mask.asBits.bit(i)
      val cin = (carryMask & m).?(1.U(w + 1), 0.U(w + 1))
      val addAB = ((0.B(1) ## a.asBits).asUInt + (0.B(1) ## b.asBits).asUInt).asBits.bits(w, 0).asUInt
      val addExt = (addAB + cin).asBits.bits(w, 0)
      val subAB = ((0.B(1) ## a.asBits).asUInt - (0.B(1) ## b.asBits).asUInt).asBits.bits(w, 0).asUInt
      val subExt = (subAB - cin).asBits.bits(w, 0)
      val rsubVal = (b - a).asBits.bits(w - 1, 0)
      val sh = b.asBits.bits(shBits - 1, 0).asUInt
      val sllVal = (a << sh).asBits.bits(w - 1, 0)
      val srlVal = (a >> sh).asBits.bits(w - 1, 0)
      val sraVal = (a.asBits.asSInt >> sh).asBits.bits(w - 1, 0)
      val eq = a === b
      val ltU = a < b
      val ltS = (a.asBits.bit(w - 1) =/= b.asBits.bit(w - 1)).?(a.asBits.bit(w - 1), ltU)
      val lt = signed.?(ltS, ltU)
      val minVal = lt.?(a.asBits, b.asBits)
      val maxVal = lt.?(b.asBits, a.asBits)
      val res = Wire(Bits(w))
      res := addExt.bits(w - 1, 0)
      when(op === Sub.U(7)) { res := subExt.bits(w - 1, 0) }
      when(op === Rsub.U(7)) { res := rsubVal }
      when(op === And.U(7)) { res := a.asBits & b.asBits }
      when(op === Or.U(7)) { res := a.asBits | b.asBits }
      when(op === Xor.U(7)) { res := a.asBits ^ b.asBits }
      when(op === Sll.U(7)) { res := sllVal }
      when(op === Srl.U(7)) { res := srlVal }
      when(op === Sra.U(7)) { res := sraVal }
      when(op === Min.U(7)) { res := minVal }
      when(op === Max.U(7)) { res := maxVal }
      when(op === Adc.U(7)) { res := addExt.bits(w - 1, 0) }
      when(op === Sbc.U(7)) { res := subExt.bits(w - 1, 0) }
      when(op === Merge.U(7)) { res := m.?(b.asBits, a.asBits) }
      when(op === Mv.U(7)) { res := b.asBits }
      results += res

      val cmpBit = Wire(Bool())
      cmpBit := false.B
      when(op === Madc.U(7)) { cmpBit := addExt.bit(w) }
      when(op === Msbc.U(7)) { cmpBit := subExt.bit(w) }
      when(op === Mseq.U(7)) { cmpBit := eq }
      when(op === Msne.U(7)) { cmpBit := !eq }
      when(op === Mslt.U(7)) { cmpBit := lt }
      when(op === Msle.U(7)) { cmpBit := lt | eq }
      when(op === Msgt.U(7)) { cmpBit := !lt & !eq }
      mBits += cmpBit
    (packBits(results.result()), packMask8(mBits.result()))

  private def computeAluShiftCmp(req: Referable[VectorIntReq])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val (r8, m8) = aluLaneWidth(8, req.op, req.signed, req.carryMask, req.vs1, req.vs2, req.mask)
    val (r16, m16) = aluLaneWidth(16, req.op, req.signed, req.carryMask, req.vs1, req.vs2, req.mask)
    val (r32, m32) = aluLaneWidth(32, req.op, req.signed, req.carryMask, req.vs1, req.vs2, req.mask)
    val (r64, m64) = aluLaneWidth(64, req.op, req.signed, req.carryMask, req.vs1, req.vs2, req.mask)
    (selSew4(req.sew, r8, r16, r32, r64, 64), selSew4(req.sew, m8, m16, m32, m64, 8))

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
    val out = Wire(UInt(64))
    out := vf8_64
    when(req.op === ExtVf2.U(7)) {
      out := vf2_64
      when(req.sew === 1.U(2)) { out := vf2_16 }
      when(req.sew === 2.U(2)) { out := vf2_32 }
    }
    when(req.op === ExtVf4.U(7)) {
      out := (req.sew === 2.U(2)).?(vf4_32, vf4_64)
    }
    out

  private def wideningAddSubWidth(w: Int, op: Referable[UInt], signed: Referable[Bool],
                                  vs1: Referable[UInt], vs2: Referable[UInt], vs2Hi: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    import VectorIntOp.*
    val w2 = w * 2
    val count = 64 / w
    val half = count / 2
    val wideSrc = (vs2Hi.asBits ## vs2.asBits).asUInt
    val isW = (op === WaddW.U(7)) | (op === WsubW.U(7))
    val isSub = (op === Wsub.U(7)) | (op === WsubW.U(7))
    val elems = (0 until count).map { i =>
      val aNarrow = extElem(vs2.asBits.bits(i * w + w - 1, i * w).asUInt, w, w2, signed)
      val aWide = wideSrc.asBits.bits(i * w2 + w2 - 1, i * w2).asUInt
      val a = isW.?(aWide, aNarrow)
      val b = extElem(vs1.asBits.bits(i * w + w - 1, i * w).asUInt, w, w2, signed)
      val sum = (a + b).asBits.bits(w2 - 1, 0)
      val diff = (a - b).asBits.bits(w2 - 1, 0)
      isSub.?(diff, sum)
    }
    (packBits(elems.take(half)), packBits(elems.drop(half)))

  private def computeWideningAddSub(req: Referable[VectorIntReq])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val (lo8, hi8) = wideningAddSubWidth(8, req.op, req.signed, req.vs1, req.vs2, req.vs2Hi)
    val (lo16, hi16) = wideningAddSubWidth(16, req.op, req.signed, req.vs1, req.vs2, req.vs2Hi)
    val (lo32, hi32) = wideningAddSubWidth(32, req.op, req.signed, req.vs1, req.vs2, req.vs2Hi)
    (selSew3(req.sew, lo8, lo16, lo32, 64), selSew3(req.sew, hi8, hi16, hi32, 64))

  private def fixedPointWidth(w: Int, op: Referable[UInt], signed: Referable[Bool],
                              vxrm: Referable[UInt], vs1: Referable[UInt], vs2: Referable[UInt],
                              elemEn: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[Bool]) =
    import VectorIntOp.*
    val count = 64 / w
    val shBits = Integer.numberOfTrailingZeros(w)
    val intMax = ((BigInt(1) << (w - 1)) - 1).B(w)
    val intMin = (BigInt(1) << (w - 1)).B(w)
    val uMax = ((BigInt(1) << w) - 1).B(w)
    val elems = Seq.newBuilder[Referable[Bits]]
    val sats = Seq.newBuilder[Referable[Bool]]
    for i <- 0 until count do
      val lo = i * w
      val a = vs2.asBits.bits(lo + w - 1, lo).asUInt
      val b = vs1.asBits.bits(lo + w - 1, lo).asUInt
      val aS = a.asBits.bit(w - 1)
      val bS = b.asBits.bit(w - 1)

      // Saturating add / sub
      val uAddExt = ((0.B(1) ## a.asBits).asUInt + (0.B(1) ## b.asBits).asUInt).asBits.bits(w, 0)
      val uSubExt = ((0.B(1) ## a.asBits).asUInt - (0.B(1) ## b.asBits).asUInt).asBits.bits(w, 0)
      val sAddRaw = uAddExt.bits(w - 1, 0)
      val sSubRaw = uSubExt.bits(w - 1, 0)
      val sAddOvf = (aS === bS) & (sAddRaw.bit(w - 1) =/= aS)
      val sSubOvf = (aS =/= bS) & (sSubRaw.bit(w - 1) =/= aS)
      val uAddOvf = uAddExt.bit(w)
      val uSubOvf = uSubExt.bit(w)
      val saddRes = signed.?(sAddOvf.?(aS.?(intMin, intMax), sAddRaw), uAddOvf.?(uMax, sAddRaw))
      val ssubRes = signed.?(sSubOvf.?(aS.?(intMin, intMax), sSubRaw), uSubOvf.?(0.B(w), sSubRaw))
      val saddSat = signed.?(sAddOvf, uAddOvf)
      val ssubSat = signed.?(sSubOvf, uSubOvf)

      // Averaging add / sub (infinite precision in w+1 bits, then roundoff(v, 1))
      val aExt = extElem(a, w, w + 1, signed)
      val bExt = extElem(b, w, w + 1, signed)
      val avgSum = (aExt + bExt).asBits.bits(w, 0)
      val avgDiff = (aExt - bExt).asBits.bits(w, 0)
      val aaddInc = vxrmRoundBit0(avgSum.bit(1), avgSum.bit(0), vxrm)
      val asubInc = vxrmRoundBit0(avgDiff.bit(1), avgDiff.bit(0), vxrm)
      val aaddRes = (avgSum.bits(w, 1).asUInt + aaddInc.?(1.U(w), 0.U(w))).asBits.bits(w - 1, 0)
      val asubRes = (avgDiff.bits(w, 1).asUInt + asubInc.?(1.U(w), 0.U(w))).asBits.bits(w - 1, 0)

      // Scaling right shifts (vssrl / vssra)
      val sh = b.asBits.bits(shBits - 1, 0).asUInt
      val shInc = vxrmRoundInc(a, sh, vxrm, w)
      val srlBase = (a >> sh).asBits.bits(w - 1, 0).asUInt
      val sraBase = (a.asBits.asSInt >> sh).asBits.bits(w - 1, 0).asUInt
      val ssrlRes = (srlBase + shInc.?(1.U(w), 0.U(w))).asBits.bits(w - 1, 0)
      val ssraRes = (sraBase + shInc.?(1.U(w), 0.U(w))).asBits.bits(w - 1, 0)

      val res = Wire(Bits(w))
      res := saddRes
      when(op === Ssub.U(7)) { res := ssubRes }
      when(op === Aadd.U(7)) { res := aaddRes }
      when(op === Asub.U(7)) { res := asubRes }
      when(op === Ssrl.U(7)) { res := ssrlRes }
      when(op === Ssra.U(7)) { res := ssraRes }
      elems += res

      val sat = Wire(Bool())
      sat := false.B
      when(op === Sadd.U(7)) { sat := saddSat }
      when(op === Ssub.U(7)) { sat := ssubSat }
      sats += (elemEn(i) & sat)
    (packBits(elems.result()), sats.result().reduce(_ | _))

  private def computeFixedPoint(req: Referable[VectorIntReq], elemEn: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[Bool]) =
    val (r8, s8) = fixedPointWidth(8, req.op, req.signed, req.vxrm, req.vs1, req.vs2, elemEn)
    val (r16, s16) = fixedPointWidth(16, req.op, req.signed, req.vxrm, req.vs1, req.vs2, elemEn)
    val (r32, s32) = fixedPointWidth(32, req.op, req.signed, req.vxrm, req.vs1, req.vs2, elemEn)
    val (r64, s64) = fixedPointWidth(64, req.op, req.signed, req.vxrm, req.vs1, req.vs2, elemEn)
    val sat = Wire(Bool())
    sat := s64
    when(req.sew === 0.U(2)) { sat := s8 }
    when(req.sew === 1.U(2)) { sat := s16 }
    when(req.sew === 2.U(2)) { sat := s32 }
    (selSew4(req.sew, r8, r16, r32, r64, 64), sat)

  private def narrowShiftClipWidth(w: Int, op: Referable[UInt], signed: Referable[Bool],
                                   vxrm: Referable[UInt], vs1: Referable[UInt], vs2: Referable[UInt],
                                   vs2Hi: Referable[UInt], elemEn: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[Bool]) =
    import VectorIntOp.*
    val w2 = w * 2
    val count = 64 / w
    val shBits = Integer.numberOfTrailingZeros(w2)
    val wideSrc = (vs2Hi.asBits ## vs2.asBits).asUInt
    val intMax = ((BigInt(1) << (w - 1)) - 1).B(w)
    val intMin = (BigInt(1) << (w - 1)).B(w)
    val uMax = ((BigInt(1) << w) - 1).B(w)
    val elems = Seq.newBuilder[Referable[Bits]]
    val sats = Seq.newBuilder[Referable[Bool]]
    for i <- 0 until count do
      val a = wideSrc.asBits.bits(i * w2 + w2 - 1, i * w2).asUInt
      val sh = vs1.asBits.bits(i * w + shBits - 1, i * w).asUInt
      val srlFull = (a >> sh).asBits.bits(w2 - 1, 0).asUInt
      val sraFull = (a.asBits.asSInt >> sh).asBits.bits(w2 - 1, 0).asUInt
      val inc = vxrmRoundInc(a, sh, vxrm, w2)
      val roundedU = (srlFull + inc.?(1.U(w2), 0.U(w2))).asBits.bits(w2 - 1, 0)
      val roundedS = (sraFull + inc.?(1.U(w2), 0.U(w2))).asBits.bits(w2 - 1, 0)

      val uOvf = roundedU.bits(w2 - 1, w) =/= 0.B(w)
      val signBit = roundedS.bit(w2 - 1)
      val upperBits = roundedS.bits(w2 - 2, w - 1)
      val sPosOvf = !signBit & (upperBits =/= 0.B(w))
      val sNegOvf = signBit & (upperBits =/= uMax)
      val sOvf = sPosOvf | sNegOvf

      val clipU = uOvf.?(uMax, roundedU.bits(w - 1, 0))
      val clipS = sPosOvf.?(intMax, sNegOvf.?(intMin, roundedS.bits(w - 1, 0)))
      val clipRes = signed.?(clipS, clipU)
      val clipSat = signed.?(sOvf, uOvf)

      val res = Wire(Bits(w))
      res := srlFull.asBits.bits(w - 1, 0)
      when(op === Nsra.U(7)) { res := sraFull.asBits.bits(w - 1, 0) }
      when(op === Nclip.U(7)) { res := clipRes }
      elems += res
      sats += (elemEn(i) & (op === Nclip.U(7)) & clipSat)
    (packBits(elems.result()), sats.result().reduce(_ | _))

  private def computeNarrowShiftClip(req: Referable[VectorIntReq], elemEn: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[Bool]) =
    val (r8, s8) = narrowShiftClipWidth(8, req.op, req.signed, req.vxrm, req.vs1, req.vs2, req.vs2Hi, elemEn)
    val (r16, s16) = narrowShiftClipWidth(16, req.op, req.signed, req.vxrm, req.vs1, req.vs2, req.vs2Hi, elemEn)
    val (r32, s32) = narrowShiftClipWidth(32, req.op, req.signed, req.vxrm, req.vs1, req.vs2, req.vs2Hi, elemEn)
    val sat = Wire(Bool())
    sat := s32
    when(req.sew === 0.U(2)) { sat := s8 }
    when(req.sew === 1.U(2)) { sat := s16 }
    (selSew3(req.sew, r8, r16, r32, 64), sat)

  private def clzElem(x: Referable[Bits], w: Int)
      (using Arena, Context, Block, InstanceContext): Referable[Bits] =
    val cnt = Wire(UInt(w))
    cnt := w.U(w)
    for i <- 0 until w do
      when(x.bit(i)) { cnt := (w - 1 - i).U(w) }
    cnt.asBits

  private def rotateWidth(w: Int, vs1: Referable[UInt], vs2: Referable[UInt], isLeft: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val count = 64 / w
    val shBits = Integer.numberOfTrailingZeros(w)
    val elems = (0 until count).map { i =>
      val lo = i * w
      val a = vs2.asBits.bits(lo + w - 1, lo).asUInt
      val sh = vs1.asBits.bits(lo + shBits - 1, lo).asUInt
      val comp = (0.U(shBits) - sh).asBits.bits(shBits - 1, 0).asUInt
      val rol = (a << sh).asBits.bits(w - 1, 0) | (a >> comp).asBits.bits(w - 1, 0)
      val ror = (a >> sh).asBits.bits(w - 1, 0) | (a << comp).asBits.bits(w - 1, 0)
      isLeft.?(rol, ror)
    }
    packBits(elems)

  private def wsllWidth(w: Int, vs1: Referable[UInt], vs2: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val w2 = w * 2
    val count = 64 / w
    val half = count / 2
    val shBits = Integer.numberOfTrailingZeros(w2)
    val elems = (0 until count).map { i =>
      val a = zeroExtend(vs2.asBits.bits(i * w + w - 1, i * w).asUInt, w, w2)
      val sh = vs1.asBits.bits(i * w + shBits - 1, i * w).asUInt
      (a << sh).asBits.bits(w2 - 1, 0)
    }
    (packBits(elems.take(half)), packBits(elems.drop(half)))

  private def computeZvbb(req: Referable[VectorIntReq])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    import VectorIntOp.*
    val a = req.vs2.asBits
    val b = req.vs1.asBits
    val andn = (a & ~b).asUInt

    // Bit-reverse within each byte
    val brev8Bytes = (0 until 8).map { byteIdx =>
      (0 until 8).map(bitIdx => a.bit(byteIdx * 8 + bitIdx).asBits).reduce(_ ## _)
    }
    val brev8 = packBits(brev8Bytes)

    // Byte-reverse within each SEW element
    def revBytesInWord(src: Referable[Bits]): Referable[UInt] =
      val bs = (0 until 8).map(i => src.bits(i * 8 + 7, i * 8))
      val r16 = packBits(Seq(bs(1), bs(0), bs(3), bs(2), bs(5), bs(4), bs(7), bs(6)))
      val r32 = packBits(Seq(bs(3), bs(2), bs(1), bs(0), bs(7), bs(6), bs(5), bs(4)))
      val r64 = packBits(bs.reverse)
      selSew4(req.sew, src.asUInt, r16, r32, r64, 64)

    val rev8 = revBytesInWord(a)
    val brev = revBytesInWord(brev8.asBits)

    // Constant-latency CLZ / CTZ (CTZ = CLZ(brev(a)))
    val clzSrc = (req.op === Ctz.U(7)).?(brev.asBits, a)
    val clz8 = packBits((0 until 8).map(i => clzElem(clzSrc.bits(i * 8 + 7, i * 8), 8)))
    val clz16 = packBits((0 until 4).map(i => clzElem(clzSrc.bits(i * 16 + 15, i * 16), 16)))
    val clz32 = packBits((0 until 2).map(i => clzElem(clzSrc.bits(i * 32 + 31, i * 32), 32)))
    val clz64 = clzElem(clzSrc, 64).asUInt
    val clzCtz = selSew4(req.sew, clz8, clz16, clz32, clz64, 64)

    // Hierarchical constant-latency popcount
    def sumTree(xs: Seq[Referable[UInt]], w: Int): Referable[UInt] =
      if xs.size == 1 then xs.head
      else (sumTree(xs.take(xs.size / 2), w) + sumTree(xs.drop(xs.size / 2), w)).asBits.bits(w - 1, 0).asUInt
    val popByte = (0 until 8).map { bi =>
      sumTree((0 until 8).map(k => a.bit(bi * 8 + k).?(1.U(8), 0.U(8))), 8)
    }
    val pop8 = packBits(popByte.map(_.asBits))
    val pop16 = packBits((0 until 4).map { i =>
      val s = (zeroExtend(popByte(2 * i), 8, 16) + zeroExtend(popByte(2 * i + 1), 8, 16)).asBits.bits(15, 0)
      s
    })
    val pop32 = packBits((0 until 2).map { i =>
      val s0 = (zeroExtend(popByte(4 * i), 8, 32) + zeroExtend(popByte(4 * i + 1), 8, 32)).asBits.bits(31, 0).asUInt
      val s1 = (zeroExtend(popByte(4 * i + 2), 8, 32) + zeroExtend(popByte(4 * i + 3), 8, 32)).asBits.bits(31, 0).asUInt
      (s0 + s1).asBits.bits(31, 0)
    })
    val pop64 = sumTree(popByte.map(p => zeroExtend(p, 8, 64)), 64)
    val cpop = selSew4(req.sew, pop8, pop16, pop32, pop64, 64)

    // Constant-latency rotate left / right
    val isLeft = req.op === Rol.U(7)
    val rot = selSew4(
      req.sew,
      rotateWidth(8, req.vs1, req.vs2, isLeft),
      rotateWidth(16, req.vs1, req.vs2, isLeft),
      rotateWidth(32, req.vs1, req.vs2, isLeft),
      rotateWidth(64, req.vs1, req.vs2, isLeft),
      64
    )

    // Widening shift left logical
    val (wsLo8, wsHi8) = wsllWidth(8, req.vs1, req.vs2)
    val (wsLo16, wsHi16) = wsllWidth(16, req.vs1, req.vs2)
    val (wsLo32, wsHi32) = wsllWidth(32, req.vs1, req.vs2)
    val wsLo = selSew3(req.sew, wsLo8, wsLo16, wsLo32, 64)
    val wsHi = selSew3(req.sew, wsHi8, wsHi16, wsHi32, 64)

    val lo = Wire(UInt(64))
    lo := andn
    when(req.op === Brev8.U(7)) { lo := brev8 }
    when(req.op === Rev8.U(7)) { lo := rev8 }
    when(req.op === Brev.U(7)) { lo := brev }
    when((req.op === Clz.U(7)) | (req.op === Ctz.U(7))) { lo := clzCtz }
    when(req.op === Cpop.U(7)) { lo := cpop }
    when((req.op === Rol.U(7)) | (req.op === Ror.U(7))) { lo := rot }
    when(req.op === Wsll.U(7)) { lo := wsLo }
    val hi = (req.op === Wsll.U(7)).?(wsHi, 0.U(64))
    (lo, hi)

  // Constant-latency SIMD multiply partial products (all SEW widths, zero early-exit)
  private def mulPartialProducts(req: Referable[VectorIntReq])
      (using Arena, Context, Block, InstanceContext):
      (Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt]) =
    import VectorIntOp.*
    val op = req.op
    val isMaddSub = (op === Madd.U(7)) | (op === Nmsub.U(7))
    // Left operand (A) and right operand (B) with exact signedness per RVV 1.0:
    // - Mulhsu / Wmulsu: A = vs2 (signed), B = vs1 (unsigned)
    // - Wmaccsu: vs1 is signed, vs2 is unsigned -> A = vs2 (unsigned), B = vs1 (signed)
    // - Wmaccus: rs1 (vs1) is unsigned, vs2 is signed -> A = vs2 (signed), B = vs1 (unsigned)
    // - Madd / Nmsub: A = vd, B = vs1
    val mulA = isMaddSub.?(req.vd, req.vs2)
    val mulB = req.vs1
    val sgnA = ((op === Mulh.U(7)) & req.signed) | (op === Mulhsu.U(7)) |
      ((op === Wmul.U(7)) & req.signed) | (op === Wmulsu.U(7)) |
      ((op === Wmacc.U(7)) & req.signed) | (op === Wmaccus.U(7)) | (op === Smul.U(7))
    val sgnB = ((op === Mulh.U(7)) & req.signed) |
      ((op === Wmul.U(7)) & req.signed) |
      ((op === Wmacc.U(7)) & req.signed) | (op === Wmaccsu.U(7)) | (op === Smul.U(7))

    def simdMulSmall(w: Int): Referable[UInt] =
      val count = 64 / w
      val w2 = w * 2
      val prods = (0 until count).map { i =>
        val lo = i * w
        val a = mulA.asBits.bits(lo + w - 1, lo).asUInt
        val b = mulB.asBits.bits(lo + w - 1, lo).asUInt
        val uProd = (a * b).asBits.bits(w2 - 1, 0)
        val aNeg = sgnA & a.asBits.bit(w - 1)
        val bNeg = sgnB & b.asBits.bit(w - 1)
        val corr0 = (0.U(w) - aNeg.?(b, 0.U(w))).asBits.bits(w - 1, 0).asUInt
        val corr = (corr0 - bNeg.?(a, 0.U(w))).asBits.bits(w - 1, 0).asUInt
        val hiFixed = (uProd.bits(w2 - 1, w).asUInt + corr).asBits.bits(w - 1, 0)
        hiFixed ## uProd.bits(w - 1, 0)
      }
      packBits(prods)

    val prod8 = simdMulSmall(8)
    val prod16 = simdMulSmall(16)
    val prod32 = simdMulSmall(32)

    val aLo = mulA.asBits.bits(31, 0).asUInt
    val aHi = mulA.asBits.bits(63, 32).asUInt
    val bLo = mulB.asBits.bits(31, 0).asUInt
    val bHi = mulB.asBits.bits(63, 32).asUInt
    val ll = (aLo * bLo).asBits.bits(63, 0).asUInt
    val lh = (aLo * bHi).asBits.bits(63, 0).asUInt
    val hl = (aHi * bLo).asBits.bits(63, 0).asUInt
    val hh = (aHi * bHi).asBits.bits(63, 0).asUInt
    val corr64a = (0.U(64) - (sgnA & mulA.asBits.bit(63)).?(mulB, 0.U(64))).asBits.bits(63, 0).asUInt
    val corr64 = (corr64a - (sgnB & mulB.asBits.bit(63)).?(mulA, 0.U(64))).asBits.bits(63, 0).asUInt
    val smallProd = selSew3(req.sew, prod8, prod16, prod32, 128)
    (smallProd.asBits.bits(63, 0).asUInt, smallProd.asBits.bits(127, 64).asUInt, ll, lh, hl, hh, corr64)

  // Constant-latency multiply combine + MAC + vsmul rounding/saturation
  private def mulCombine(op: Referable[UInt], sew: Referable[UInt], vxrm: Referable[UInt],
                         vs1: Referable[UInt], vs2: Referable[UInt], vs2Hi: Referable[UInt], vd: Referable[UInt],
                         smallLo: Referable[UInt], smallHi: Referable[UInt],
                         ll: Referable[UInt], lh: Referable[UInt], hl: Referable[UInt],
                         hh: Referable[UInt], corr64: Referable[UInt], elemEn: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt], Referable[Bool]) =
    import VectorIntOp.*
    val mid = (0.B(64) ## lh.asBits).asUInt + (0.B(64) ## hl.asBits).asUInt
    val low = (0.B(64) ## ll.asBits).asUInt + (mid.asBits.bits(95, 0) ## 0.B(32)).asUInt
    val high = ((hh + corr64).asBits.bits(63, 0) ## 0.B(64)).asUInt
    val prod64 = (low + high).asBits.bits(127, 0).asUInt
    val prod128 = (sew === 3.U(2)).?(prod64, (smallHi.asBits ## smallLo.asBits).asUInt)

    val isMulh = (op === Mulh.U(7)) | (op === Mulhsu.U(7))
    val isMaddSub = (op === Madd.U(7)) | (op === Nmsub.U(7))
    val isMaccSac = (op === Macc.U(7)) | (op === Nmsac.U(7))
    val isSubMac = (op === Nmsub.U(7)) | (op === Nmsac.U(7))
    val isWmac = (op === Wmacc.U(7)) | (op === Wmaccsu.U(7)) | (op === Wmaccus.U(7))
    val isWideMul = (op === Wmul.U(7)) | (op === Wmulsu.U(7)) | isWmac
    val acc128 = (vs2Hi.asBits ## vd.asBits).asUInt

    def singleWidthFor(w: Int): (Referable[UInt], Referable[Bool]) =
      val w2 = w * 2
      val count = 64 / w
      val intMin = (BigInt(1) << (w - 1)).U(w)
      val intMax = ((BigInt(1) << (w - 1)) - 1).B(w)
      val elems = Seq.newBuilder[Referable[Bits]]
      val sats = Seq.newBuilder[Referable[Bool]]
      for i <- 0 until count do
        val p = prod128.asBits.bits(i * w2 + w2 - 1, i * w2).asUInt
        val pLo = p.asBits.bits(w - 1, 0).asUInt
        val pHi = p.asBits.bits(w2 - 1, w)
        val addend = isMaddSub.?(vs2.asBits.bits(i * w + w - 1, i * w).asUInt, vd.asBits.bits(i * w + w - 1, i * w).asUInt)
        val macVal = isSubMac.?((addend - pLo).asBits.bits(w - 1, 0), (addend + pLo).asBits.bits(w - 1, 0))
        // vsmul: roundoff_signed(vs2 * vs1, SEW - 1), saturates iff vs2 == INT_MIN && vs1 == INT_MIN
        val a = vs2.asBits.bits(i * w + w - 1, i * w).asUInt
        val b = vs1.asBits.bits(i * w + w - 1, i * w).asUInt
        val smulOvf = (a === intMin) & (b === intMin)
        val smulInc = vxrmRoundInc(p, (w - 1).U(Integer.numberOfTrailingZeros(w2)), vxrm, w2)
        val smulShifted = p.asBits.bits(w2 - 2, w - 1).asUInt
        val smulRounded = (smulShifted + smulInc.?(1.U(w), 0.U(w))).asBits.bits(w - 1, 0)
        val smulVal = smulOvf.?(intMax, smulRounded)

        val res = Wire(Bits(w))
        res := pLo.asBits
        when(isMulh) { res := pHi }
        when(isMaddSub | isMaccSac) { res := macVal }
        when(op === Smul.U(7)) { res := smulVal }
        elems += res
        sats += (elemEn(i) & (op === Smul.U(7)) & smulOvf)
      (packBits(elems.result()), sats.result().reduce(_ | _))

    def wideMulFor(w: Int): (Referable[UInt], Referable[UInt]) =
      val w2 = w * 2
      val count = 64 / w
      val half = count / 2
      val elems = (0 until count).map { i =>
        val p = prod128.asBits.bits(i * w2 + w2 - 1, i * w2).asUInt
        val acc = acc128.asBits.bits(i * w2 + w2 - 1, i * w2).asUInt
        val sum = (p + acc).asBits.bits(w2 - 1, 0)
        isWmac.?(sum, p.asBits)
      }
      (packBits(elems.take(half)), packBits(elems.drop(half)))

    val (s8, sat8) = singleWidthFor(8)
    val (s16, sat16) = singleWidthFor(16)
    val (s32, sat32) = singleWidthFor(32)
    val (s64, sat64) = singleWidthFor(64)
    val singleRes = selSew4(sew, s8, s16, s32, s64, 64)
    val sat = Wire(Bool())
    sat := sat64
    when(sew === 0.U(2)) { sat := sat8 }
    when(sew === 1.U(2)) { sat := sat16 }
    when(sew === 2.U(2)) { sat := sat32 }

    val (wLo8, wHi8) = wideMulFor(8)
    val (wLo16, wHi16) = wideMulFor(16)
    val (wLo32, wHi32) = wideMulFor(32)
    val wideLo = selSew3(sew, wLo8, wLo16, wLo32, 64)
    val wideHi = selSew3(sew, wHi8, wHi16, wHi32, 64)

    (isWideMul.?(wideLo, singleRes), isWideMul.?(wideHi, 0.U(64)), sat)

  private def divPrepareWidth(w: Int, signed: Referable[Bool], vs2: Referable[UInt], vs1: Referable[UInt])
      (using Arena, Context, Block, InstanceContext):
      (Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt], Referable[UInt]) =
    val count = 64 / w
    val intMin = (BigInt(1) << (w - 1)).U(w)
    val negOne = ((BigInt(1) << w) - 1).U(w)
    val absAs = Seq.newBuilder[Referable[Bits]]
    val absBs = Seq.newBuilder[Referable[Bits]]
    val zeroFlags = Seq.newBuilder[Referable[Bool]]
    val ovfFlags = Seq.newBuilder[Referable[Bool]]
    val negQFlags = Seq.newBuilder[Referable[Bool]]
    val negRFlags = Seq.newBuilder[Referable[Bool]]
    for i <- 0 until count do
      val lo = i * w
      val a = vs2.asBits.bits(lo + w - 1, lo).asUInt
      val b = vs1.asBits.bits(lo + w - 1, lo).asUInt
      val negA = signed & a.asBits.bit(w - 1)
      val negB = signed & b.asBits.bit(w - 1)
      val absA = negA.?((0.U(w) - a).asBits.bits(w - 1, 0), a.asBits)
      val absB = negB.?((0.U(w) - b).asBits.bits(w - 1, 0), b.asBits)
      val bZero = b === 0.U(w)
      val ovf = signed & (a === intMin) & (b === negOne)
      absAs += absA
      absBs += absB
      zeroFlags += bZero
      ovfFlags += ovf
      negQFlags += (signed & (negA ^ negB) & !bZero & !ovf)
      negRFlags += (signed & negA & !bZero & !ovf)
    (packBits(absAs.result()), packBits(absBs.result()),
     packMask8(zeroFlags.result()), packMask8(ovfFlags.result()),
     packMask8(negQFlags.result()), packMask8(negRFlags.result()))

  private def divIterWidth(w: Int, rem: Referable[UInt], quot: Referable[UInt], div: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val count = 64 / w
    val nextRems = Seq.newBuilder[Referable[Bits]]
    val nextQuots = Seq.newBuilder[Referable[Bits]]
    for i <- 0 until count do
      val lo = i * w
      val r = rem.asBits.bits(lo + w - 1, lo)
      val q = quot.asBits.bits(lo + w - 1, lo)
      val d = div.asBits.bits(lo + w - 1, lo)
      val trial = (r ## q.bit(w - 1).asBits).asUInt
      val divisor = (0.B(1) ## d).asUInt
      val sub = trial >= divisor
      val nRem = sub.?((trial - divisor).asBits.bits(w - 1, 0), trial.asBits.bits(w - 1, 0))
      val nQuot = q.bits(w - 2, 0) ## sub.asBits
      nextRems += nRem
      nextQuots += nQuot
    (packBits(nextRems.result()), packBits(nextQuots.result()))

  private def divFinishWidth(w: Int, isRem: Referable[Bool], rem: Referable[UInt], quot: Referable[UInt],
                             origA: Referable[UInt], zeroF: Referable[UInt], ovfF: Referable[UInt],
                             negQF: Referable[UInt], negRF: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val count = 64 / w
    val allOnes = ((BigInt(1) << w) - 1).B(w)
    val intMin = (BigInt(1) << (w - 1)).B(w)
    val elems = (0 until count).map { i =>
      val lo = i * w
      val q = quot.asBits.bits(lo + w - 1, lo).asUInt
      val r = rem.asBits.bits(lo + w - 1, lo).asUInt
      val a = origA.asBits.bits(lo + w - 1, lo)
      val qSigned = negQF.asBits.bit(i).?((0.U(w) - q).asBits.bits(w - 1, 0), q.asBits)
      val rSigned = negRF.asBits.bit(i).?((0.U(w) - r).asBits.bits(w - 1, 0), r.asBits)
      val qFinal = zeroF.asBits.bit(i).?(allOnes, ovfF.asBits.bit(i).?(intMin, qSigned))
      val rFinal = zeroF.asBits.bit(i).?(a, ovfF.asBits.bit(i).?(0.B(w), rSigned))
      isRem.?(rFinal, qFinal)
    }
    packBits(elems)

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorIntIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    import VectorIntOp.*

    val sIdle = 0.U(2)
    val sMulComb = 1.U(2)
    val sDivLoop = 2.U(2)
    val sResp = 3.U(2)

    val state = RegInit(sIdle)
    val reqReg = Reg(new VectorIntReq)
    val respBuf = Reg(new VectorIntResp)

    // Constant-latency multiply pipeline registers
    val mulSmallLo = Reg(UInt(64))
    val mulSmallHi = Reg(UInt(64))
    val mulLL = Reg(UInt(64))
    val mulLH = Reg(UInt(64))
    val mulHL = Reg(UInt(64))
    val mulHH = Reg(UInt(64))
    val mulCorr64 = Reg(UInt(64))

    // Iterative restoring divider registers (only used by Div/Rem)
    val divRem = Reg(UInt(64))
    val divQuot = Reg(UInt(64))
    val divDivisor = Reg(UInt(64))
    val divZeroF = Reg(UInt(8))
    val divOvfF = Reg(UInt(8))
    val divNegQF = Reg(UInt(8))
    val divNegRF = Reg(UInt(8))
    val divCnt = RegInit(0.U(7))

    io.req.ready := (state === sIdle) & !io.flush
    io.resp.valid := (state === sResp) & !io.flush
    io.resp.bits :<= respBuf

    // Combinational 1-cycle datapath for all non-mul / non-div operations
    val r = io.req.bits
    val (reqElemEn, reqByteMask, reqByteMaskHi) = computeElemEnables(r)
    val (aluRes, aluMask) = computeAluShiftCmp(r)
    val extRes = computeExt(r)
    val (waddLo, waddHi) = computeWideningAddSub(r)
    val (fpRes, fpSat) = computeFixedPoint(r, reqElemEn)
    val (narrRes, narrSat) = computeNarrowShiftClip(r, reqElemEn)
    val (zvbbLo, zvbbHi) = computeZvbb(r)

    val isExtOp = (r.op >= ExtVf2.U(7)) & (r.op <= ExtVf8.U(7))
    val isWaddOp = (r.op >= Wadd.U(7)) & (r.op <= WsubW.U(7))
    val isNarrOp = (r.op === Nsrl.U(7)) | (r.op === Nsra.U(7)) | (r.op === Nclip.U(7))
    val isFpOp = (r.op === Sadd.U(7)) | (r.op === Ssub.U(7)) | (r.op === Aadd.U(7)) |
      (r.op === Asub.U(7)) | (r.op === Ssrl.U(7)) | (r.op === Ssra.U(7))
    val isZvbbOp = (r.op >= Andn.U(7)) & (r.op <= Wsll.U(7))

    val fastLo = Wire(UInt(64))
    val fastHi = Wire(UInt(64))
    val fastSat = Wire(Bool())
    fastLo := aluRes
    fastHi := 0.U(64)
    fastSat := false.B
    when(isExtOp) { fastLo := extRes }
    when(isWaddOp) { fastLo := waddLo; fastHi := waddHi }
    when(isNarrOp) { fastLo := narrRes; fastSat := narrSat }
    when(isFpOp) { fastLo := fpRes; fastSat := fpSat }
    when(isZvbbOp) { fastLo := zvbbLo; fastHi := zvbbHi }

    // Multiply partial products on request arrival
    val (pSmLo, pSmHi, pLL, pLH, pHL, pHH, pCorr64) = mulPartialProducts(r)

    // Divider setup on request arrival
    val (dA8, dB8, dZ8, dO8, dQ8, dR8) = divPrepareWidth(8, r.signed, r.vs2, r.vs1)
    val (dA16, dB16, dZ16, dO16, dQ16, dR16) = divPrepareWidth(16, r.signed, r.vs2, r.vs1)
    val (dA32, dB32, dZ32, dO32, dQ32, dR32) = divPrepareWidth(32, r.signed, r.vs2, r.vs1)
    val (dA64, dB64, dZ64, dO64, dQ64, dR64) = divPrepareWidth(64, r.signed, r.vs2, r.vs1)

    when(io.req.valid & io.req.ready) {
      reqReg :<= r
      when(isDivOp(r.op)) {
        divRem := 0.U(64)
        divQuot := selSew4(r.sew, dA8, dA16, dA32, dA64, 64)
        divDivisor := selSew4(r.sew, dB8, dB16, dB32, dB64, 64)
        divZeroF := selSew4(r.sew, dZ8, dZ16, dZ32, dZ64, 8)
        divOvfF := selSew4(r.sew, dO8, dO16, dO32, dO64, 8)
        divNegQF := selSew4(r.sew, dQ8, dQ16, dQ32, dQ64, 8)
        divNegRF := selSew4(r.sew, dR8, dR16, dR32, dR64, 8)
        divCnt := selSew4(r.sew, 8.U(7), 16.U(7), 32.U(7), 64.U(7), 7)
        respBuf.tag := r.tag
        respBuf.byteMask := reqByteMask
        respBuf.byteMaskHi := 0.U(8)
        respBuf.maskResult := 0.U(8)
        respBuf.vxsat := false.B
        state := sDivLoop
      }.otherwise {
        when(isMulOp(r.op)) {
          mulSmallLo := pSmLo
          mulSmallHi := pSmHi
          mulLL := pLL
          mulLH := pLH
          mulHL := pHL
          mulHH := pHH
          mulCorr64 := pCorr64
          respBuf.tag := r.tag
          respBuf.byteMask := reqByteMask
          respBuf.byteMaskHi := reqByteMaskHi
          respBuf.maskResult := 0.U(8)
          state := sMulComb
        }.otherwise {
          respBuf.tag := r.tag
          respBuf.result := fastLo
          respBuf.resultHi := fastHi
          respBuf.maskResult := aluMask
          respBuf.byteMask := reqByteMask
          respBuf.byteMaskHi := reqByteMaskHi
          respBuf.vxsat := fastSat
          state := sResp
        }
      }
    }

    // Constant-latency multiply second cycle
    val (regElemEn, _, _) = computeElemEnables(reqReg)
    val (mulResLo, mulResHi, mulSat) = mulCombine(
      reqReg.op, reqReg.sew, reqReg.vxrm, reqReg.vs1, reqReg.vs2, reqReg.vs2Hi, reqReg.vd,
      mulSmallLo, mulSmallHi, mulLL, mulLH, mulHL, mulHH, mulCorr64, regElemEn
    )
    when(state === sMulComb) {
      respBuf.result := mulResLo
      respBuf.resultHi := mulResHi
      respBuf.vxsat := mulSat
      state := sResp
    }

    // Iterative restoring divider loop
    val (nRem8, nQuot8) = divIterWidth(8, divRem, divQuot, divDivisor)
    val (nRem16, nQuot16) = divIterWidth(16, divRem, divQuot, divDivisor)
    val (nRem32, nQuot32) = divIterWidth(32, divRem, divQuot, divDivisor)
    val (nRem64, nQuot64) = divIterWidth(64, divRem, divQuot, divDivisor)
    val nextDivRem = selSew4(reqReg.sew, nRem8, nRem16, nRem32, nRem64, 64)
    val nextDivQuot = selSew4(reqReg.sew, nQuot8, nQuot16, nQuot32, nQuot64, 64)
    val isRemOp = reqReg.op === Rem.U(7)
    val fin8 = divFinishWidth(8, isRemOp, nextDivRem, nextDivQuot, reqReg.vs2, divZeroF, divOvfF, divNegQF, divNegRF)
    val fin16 = divFinishWidth(16, isRemOp, nextDivRem, nextDivQuot, reqReg.vs2, divZeroF, divOvfF, divNegQF, divNegRF)
    val fin32 = divFinishWidth(32, isRemOp, nextDivRem, nextDivQuot, reqReg.vs2, divZeroF, divOvfF, divNegQF, divNegRF)
    val fin64 = divFinishWidth(64, isRemOp, nextDivRem, nextDivQuot, reqReg.vs2, divZeroF, divOvfF, divNegQF, divNegRF)

    when(state === sDivLoop) {
      divRem := nextDivRem
      divQuot := nextDivQuot
      when(divCnt <= 1.U(7)) {
        respBuf.result := selSew4(reqReg.sew, fin8, fin16, fin32, fin64, 64)
        respBuf.resultHi := 0.U(64)
        respBuf.vxsat := false.B
        state := sResp
      }.otherwise {
        divCnt := (divCnt - 1.U(7)).asBits.bits(6, 0).asUInt
      }
    }

    when(state === sResp) {
      when(io.resp.valid & io.resp.ready) {
        state := sIdle
      }
    }

    when(io.flush) {
      state := sIdle
    }
