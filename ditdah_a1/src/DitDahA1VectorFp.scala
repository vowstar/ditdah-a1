// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

object VectorFpOp:
  val Add        = 0
  val Sub        = 1
  val RSub       = 2
  val Mul        = 3
  val Div        = 4
  val RDiv       = 5
  val Sqrt       = 6
  val Rsqrt7     = 7
  val Rec7       = 8
  val Macc       = 9
  val Nmacc      = 10
  val Msac       = 11
  val Nmsac      = 12
  val Madd       = 13
  val Nmadd      = 14
  val Msub       = 15
  val Nmsub      = 16
  val AddW       = 17
  val SubW       = 18
  val Min        = 19
  val Max        = 20
  val Sgnj       = 21
  val Sgnjn      = 22
  val Sgnjx      = 23
  val Class      = 24
  val CmpEq      = 25
  val CmpNe      = 26
  val CmpLt      = 27
  val CmpLe      = 28
  val CmpGt      = 29
  val CmpGe      = 30
  val CvtXuF     = 31
  val CvtXF      = 32
  val CvtFXu     = 33
  val CvtFX      = 34
  val CvtRtzXuF  = 35
  val CvtRtzXF   = 36
  val CvtFF      = 37
  val CvtRodFF   = 38
  val Merge      = 39
  val MoveBits   = 40
  val CvtBf16W   = 41
  val CvtBf16N   = 42
  val WmaccBf16  = 43

  // High-level execution kind for VectorTop / VectorPerm routing
  val KindLane       = 0
  val KindReduction  = 1
  val KindMvFS       = 2
  val KindMvSF       = 3
  val KindSlide1Up   = 4
  val KindSlide1Down = 5

  // Check NaN-boxing of an FLEN=64 scalar FP operand at SEW=16/32 and splat across 64 bits.
  def unboxAndSplat(fpScalar: Referable[UInt], sew: Referable[UInt], isBf16: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val boxed16 = fpScalar.asBits.bits(63, 16) === BigInt("ffffffffffff", 16).B(48)
    val nan16 = isBf16.?(BigInt("7fc0", 16).B(16), BigInt("7e00", 16).B(16))
    val val16 = boxed16.?(fpScalar.asBits.bits(15, 0), nan16)
    val splat16 = (val16 ## val16 ## val16 ## val16).asUInt
    val boxed32 = fpScalar.asBits.bits(63, 32) === BigInt("ffffffff", 16).B(32)
    val val32 = boxed32.?(fpScalar.asBits.bits(31, 0), BigInt("7fc00000", 16).B(32))
    val splat32 = (val32 ## val32).asUInt
    (sew === 1.U(2)).?(splat16, (sew === 2.U(2)).?(splat32, fpScalar))

case class DecodedVectorFp(
  isFpOpcode: Referable[Bool],
  legal: Referable[Bool],
  op: Referable[UInt],
  kind: Referable[UInt],
  isScalarVf: Referable[Bool],
  widening: Referable[Bool],
  narrowing: Referable[Bool],
  wideVs2: Referable[Bool],
  readsVs1: Referable[Bool],
  readsVs2: Referable[Bool],
  readsVd: Referable[Bool],
  writesMask: Referable[Bool],
  writesFpr: Referable[Bool],
  isWidenRed: Referable[Bool],
  isMerge: Referable[Bool]
)

object VectorFpDecode:
  private def regAligned(reg: Referable[UInt], lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val ok = Wire(Bool())
    ok := true.B
    when(lmul === 1.U(3)) { ok := !reg.asBits.bit(0) }
    when(lmul === 2.U(3)) { ok := reg.asBits.bits(1, 0) === 0.B(2) }
    when(lmul === 3.U(3)) { ok := reg.asBits.bits(2, 0) === 0.B(3) }
    ok

  private def wideLmulOf(lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val out = Wire(UInt(3))
    out := 0.U(3)
    when(lmul === 5.U(3)) { out := 6.U(3) }
    when(lmul === 6.U(3)) { out := 7.U(3) }
    when(lmul === 7.U(3)) { out := 0.U(3) }
    when(lmul === 0.U(3)) { out := 1.U(3) }
    when(lmul === 1.U(3)) { out := 2.U(3) }
    when(lmul === 2.U(3)) { out := 3.U(3) }
    out

  private def decodeCvt(funct6: Referable[Bits], vs1: Referable[UInt], isFvv: Referable[Bool],
      sew: Referable[UInt], parameter: DitDahA1Parameter)
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt], Referable[Bool], Referable[Bool], Referable[Bool]) =
    val isCvt = isFvv & (funct6 === 0x12.B(6))
    val hit = Wire(Bool())
    val op = Wire(UInt(6))
    val wid = Wire(Bool())
    val nar = Wire(Bool())
    val sewOk = Wire(Bool())
    hit := false.B
    op := VectorFpOp.CvtXuF.U(6)
    wid := false.B
    nar := false.B
    sewOk := false.B

    val sewFp = (sew === 2.U(3)) | (sew === 3.U(3)) | (parameter.enableZvfh.B & (sew === 1.U(3)))
    val sewWidenFp = (sew === 2.U(3)) | (parameter.enableZvfh.B & (sew === 1.U(3)))
    val sewIntToFp = (sew === 1.U(3)) | (sew === 2.U(3)) | (parameter.enableZvfh.B & (sew === 0.U(3)))
    val sewZvfhmin = (sew === 2.U(3)) | ((parameter.enableZvfhmin || parameter.enableZvfh).B & (sew === 1.U(3)))
    val sewBf16 = parameter.enableZvfbfmin.B & (sew === 1.U(3))

    when(isCvt) {
      // Single-width vfcvt.* (SEW=16 if Zvfh, 32, 64)
      when(vs1 === 0x00.U(5)) { hit := true.B; op := VectorFpOp.CvtXuF.U(6);    sewOk := sewFp }
      when(vs1 === 0x01.U(5)) { hit := true.B; op := VectorFpOp.CvtXF.U(6);     sewOk := sewFp }
      when(vs1 === 0x02.U(5)) { hit := true.B; op := VectorFpOp.CvtFXu.U(6);    sewOk := sewFp }
      when(vs1 === 0x03.U(5)) { hit := true.B; op := VectorFpOp.CvtFX.U(6);     sewOk := sewFp }
      when(vs1 === 0x06.U(5)) { hit := true.B; op := VectorFpOp.CvtRtzXuF.U(6); sewOk := sewFp }
      when(vs1 === 0x07.U(5)) { hit := true.B; op := VectorFpOp.CvtRtzXF.U(6);  sewOk := sewFp }
      // Widening vfwcvt.* (dest = 2*SEW)
      when(vs1 === 0x08.U(5)) { hit := true.B; op := VectorFpOp.CvtXuF.U(6);    wid := true.B; sewOk := sewWidenFp }
      when(vs1 === 0x09.U(5)) { hit := true.B; op := VectorFpOp.CvtXF.U(6);     wid := true.B; sewOk := sewWidenFp }
      when(vs1 === 0x0a.U(5)) { hit := true.B; op := VectorFpOp.CvtFXu.U(6);    wid := true.B; sewOk := sewIntToFp }
      when(vs1 === 0x0b.U(5)) { hit := true.B; op := VectorFpOp.CvtFX.U(6);     wid := true.B; sewOk := sewIntToFp }
      when(vs1 === 0x0c.U(5)) { hit := true.B; op := VectorFpOp.CvtFF.U(6);     wid := true.B; sewOk := sewZvfhmin }
      when(vs1 === 0x0d.U(5)) { hit := true.B; op := VectorFpOp.CvtBf16W.U(6);  wid := true.B; sewOk := sewBf16 }
      when(vs1 === 0x0e.U(5)) { hit := true.B; op := VectorFpOp.CvtRtzXuF.U(6); wid := true.B; sewOk := sewWidenFp }
      when(vs1 === 0x0f.U(5)) { hit := true.B; op := VectorFpOp.CvtRtzXF.U(6);  wid := true.B; sewOk := sewWidenFp }
      // Narrowing vfncvt.* (src = 2*SEW)
      when(vs1 === 0x10.U(5)) { hit := true.B; op := VectorFpOp.CvtXuF.U(6);    nar := true.B; sewOk := sewIntToFp }
      when(vs1 === 0x11.U(5)) { hit := true.B; op := VectorFpOp.CvtXF.U(6);     nar := true.B; sewOk := sewIntToFp }
      when(vs1 === 0x12.U(5)) { hit := true.B; op := VectorFpOp.CvtFXu.U(6);    nar := true.B; sewOk := sewWidenFp }
      when(vs1 === 0x13.U(5)) { hit := true.B; op := VectorFpOp.CvtFX.U(6);     nar := true.B; sewOk := sewWidenFp }
      when(vs1 === 0x14.U(5)) { hit := true.B; op := VectorFpOp.CvtFF.U(6);     nar := true.B; sewOk := sewZvfhmin }
      when(vs1 === 0x15.U(5)) { hit := true.B; op := VectorFpOp.CvtRodFF.U(6);  nar := true.B; sewOk := sewWidenFp }
      when(vs1 === 0x16.U(5)) { hit := true.B; op := VectorFpOp.CvtRtzXuF.U(6); nar := true.B; sewOk := sewIntToFp }
      when(vs1 === 0x17.U(5)) { hit := true.B; op := VectorFpOp.CvtRtzXF.U(6);  nar := true.B; sewOk := sewIntToFp }
      when(vs1 === 0x1d.U(5)) { hit := true.B; op := VectorFpOp.CvtBf16N.U(6);  nar := true.B; sewOk := sewBf16 }
    }
    (hit, op, wid, nar, sewOk)

  private def decodePrimary(funct6: Referable[Bits], isFvv: Referable[Bool], isFvf: Referable[Bool],
      vs1: Referable[UInt], vs2: Referable[UInt], vm: Referable[Bool], sew: Referable[UInt],
      parameter: DitDahA1Parameter)
      (using Arena, Context, Block, InstanceContext) =
    val hit        = Wire(Bool());    hit        := false.B
    val op         = Wire(UInt(6));   op         := VectorFpOp.Add.U(6)
    val kind       = Wire(UInt(3));   kind       := VectorFpOp.KindLane.U(3)
    val wid        = Wire(Bool());    wid        := false.B
    val wideVs2    = Wire(Bool());    wideVs2    := false.B
    val readsVs1   = Wire(Bool());    readsVs1   := isFvv
    val readsVs2   = Wire(Bool());    readsVs2   := true.B
    val readsVd    = Wire(Bool());    readsVd    := false.B
    val writesMask = Wire(Bool());    writesMask := false.B
    val writesFpr  = Wire(Bool());    writesFpr  := false.B
    val isWidenRed = Wire(Bool());    isWidenRed := false.B
    val isMerge    = Wire(Bool());    isMerge    := false.B
    val sewFp      = (sew === 2.U(3)) | (sew === 3.U(3)) | (parameter.enableZvfh.B & (sew === 1.U(3)))
    val sewWidenFp = (sew === 2.U(3)) | (parameter.enableZvfh.B & (sew === 1.U(3)))
    val sewBf16Wma = parameter.enableZvfbfwma.B & (sew === 1.U(3))
    val sewOk      = Wire(Bool());    sewOk      := sewFp

    val both = isFvv | isFvf
    when(both) {
      when(funct6 === 0x00.B(6)) { hit := true.B; op := VectorFpOp.Add.U(6) }
      when(funct6 === 0x02.B(6)) { hit := true.B; op := VectorFpOp.Sub.U(6) }
      when(funct6 === 0x04.B(6)) { hit := true.B; op := VectorFpOp.Min.U(6) }
      when(funct6 === 0x06.B(6)) { hit := true.B; op := VectorFpOp.Max.U(6) }
      when(funct6 === 0x08.B(6)) { hit := true.B; op := VectorFpOp.Sgnj.U(6) }
      when(funct6 === 0x09.B(6)) { hit := true.B; op := VectorFpOp.Sgnjn.U(6) }
      when(funct6 === 0x0a.B(6)) { hit := true.B; op := VectorFpOp.Sgnjx.U(6) }
      when(funct6 === 0x18.B(6)) { hit := true.B; op := VectorFpOp.CmpEq.U(6); writesMask := true.B }
      when(funct6 === 0x19.B(6)) { hit := true.B; op := VectorFpOp.CmpLe.U(6); writesMask := true.B }
      when(funct6 === 0x1b.B(6)) { hit := true.B; op := VectorFpOp.CmpLt.U(6); writesMask := true.B }
      when(funct6 === 0x1c.B(6)) { hit := true.B; op := VectorFpOp.CmpNe.U(6); writesMask := true.B }
      when(funct6 === 0x20.B(6)) { hit := true.B; op := VectorFpOp.Div.U(6) }
      when(funct6 === 0x24.B(6)) { hit := true.B; op := VectorFpOp.Mul.U(6) }
      when(funct6 === 0x28.B(6)) { hit := true.B; op := VectorFpOp.Madd.U(6);  readsVd := true.B }
      when(funct6 === 0x29.B(6)) { hit := true.B; op := VectorFpOp.Nmadd.U(6); readsVd := true.B }
      when(funct6 === 0x2a.B(6)) { hit := true.B; op := VectorFpOp.Msub.U(6);  readsVd := true.B }
      when(funct6 === 0x2b.B(6)) { hit := true.B; op := VectorFpOp.Nmsub.U(6); readsVd := true.B }
      when(funct6 === 0x2c.B(6)) { hit := true.B; op := VectorFpOp.Macc.U(6);  readsVd := true.B }
      when(funct6 === 0x2d.B(6)) { hit := true.B; op := VectorFpOp.Nmacc.U(6); readsVd := true.B }
      when(funct6 === 0x2e.B(6)) { hit := true.B; op := VectorFpOp.Msac.U(6);  readsVd := true.B }
      when(funct6 === 0x2f.B(6)) { hit := true.B; op := VectorFpOp.Nmsac.U(6); readsVd := true.B }
      // Widening arithmetic & FMA (SEW=16->32 if Zvfh, SEW=32->64)
      when(funct6 === 0x30.B(6)) { hit := true.B; op := VectorFpOp.Add.U(6);   wid := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x32.B(6)) { hit := true.B; op := VectorFpOp.Sub.U(6);   wid := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x34.B(6)) { hit := true.B; op := VectorFpOp.AddW.U(6);  wid := true.B; wideVs2 := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x36.B(6)) { hit := true.B; op := VectorFpOp.SubW.U(6);  wid := true.B; wideVs2 := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x38.B(6)) { hit := true.B; op := VectorFpOp.Mul.U(6);   wid := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x3b.B(6)) { hit := true.B; op := VectorFpOp.WmaccBf16.U(6); wid := true.B; readsVd := true.B; sewOk := sewBf16Wma }
      when(funct6 === 0x3c.B(6)) { hit := true.B; op := VectorFpOp.Macc.U(6);  wid := true.B; readsVd := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x3d.B(6)) { hit := true.B; op := VectorFpOp.Nmacc.U(6); wid := true.B; readsVd := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x3e.B(6)) { hit := true.B; op := VectorFpOp.Msac.U(6);  wid := true.B; readsVd := true.B; sewOk := sewWidenFp }
      when(funct6 === 0x3f.B(6)) { hit := true.B; op := VectorFpOp.Nmsac.U(6); wid := true.B; readsVd := true.B; sewOk := sewWidenFp }
    }
    when(isFvf) {
      when(funct6 === 0x0e.B(6)) { hit := true.B; op := VectorFpOp.MoveBits.U(6); kind := VectorFpOp.KindSlide1Up.U(3) }
      when(funct6 === 0x0f.B(6)) { hit := true.B; op := VectorFpOp.MoveBits.U(6); kind := VectorFpOp.KindSlide1Down.U(3) }
      when((funct6 === 0x10.B(6)) & vm & (vs2 === 0.U(5))) {
        hit := true.B; op := VectorFpOp.MoveBits.U(6); kind := VectorFpOp.KindMvSF.U(3); readsVs2 := false.B
      }
      when((funct6 === 0x17.B(6)) & !vm) {
        hit := true.B; op := VectorFpOp.Merge.U(6); isMerge := true.B
      }
      when((funct6 === 0x17.B(6)) & vm & (vs2 === 0.U(5))) {
        hit := true.B; op := VectorFpOp.Merge.U(6); readsVs2 := false.B
      }
      when(funct6 === 0x1d.B(6)) { hit := true.B; op := VectorFpOp.CmpGt.U(6); writesMask := true.B }
      when(funct6 === 0x1f.B(6)) { hit := true.B; op := VectorFpOp.CmpGe.U(6); writesMask := true.B }
      when(funct6 === 0x21.B(6)) { hit := true.B; op := VectorFpOp.RDiv.U(6) }
      when(funct6 === 0x27.B(6)) { hit := true.B; op := VectorFpOp.RSub.U(6) }
    }
    when(isFvv) {
      // Reductions
      when(funct6 === 0x01.B(6)) { hit := true.B; op := VectorFpOp.Add.U(6); kind := VectorFpOp.KindReduction.U(3) }
      when(funct6 === 0x03.B(6)) { hit := true.B; op := VectorFpOp.Add.U(6); kind := VectorFpOp.KindReduction.U(3) }
      when(funct6 === 0x05.B(6)) { hit := true.B; op := VectorFpOp.Min.U(6); kind := VectorFpOp.KindReduction.U(3) }
      when(funct6 === 0x07.B(6)) { hit := true.B; op := VectorFpOp.Max.U(6); kind := VectorFpOp.KindReduction.U(3) }
      when(funct6 === 0x31.B(6)) {
        hit := true.B; op := VectorFpOp.AddW.U(6); kind := VectorFpOp.KindReduction.U(3); isWidenRed := true.B; sewOk := sewWidenFp
      }
      when(funct6 === 0x33.B(6)) {
        hit := true.B; op := VectorFpOp.AddW.U(6); kind := VectorFpOp.KindReduction.U(3); isWidenRed := true.B; sewOk := sewWidenFp
      }
      // vfmv.f.s
      when((funct6 === 0x10.B(6)) & vm & (vs1 === 0.U(5))) {
        hit := true.B; op := VectorFpOp.MoveBits.U(6); kind := VectorFpOp.KindMvFS.U(3); readsVs1 := false.B; writesFpr := true.B
      }
      // Unary FP ops (funct6 = 0x13)
      when(funct6 === 0x13.B(6)) {
        readsVs1 := false.B
        when(vs1 === 0x00.U(5)) { hit := true.B; op := VectorFpOp.Sqrt.U(6) }
        when(vs1 === 0x04.U(5)) { hit := true.B; op := VectorFpOp.Rsqrt7.U(6) }
        when(vs1 === 0x05.U(5)) { hit := true.B; op := VectorFpOp.Rec7.U(6) }
        when(vs1 === 0x10.U(5)) { hit := true.B; op := VectorFpOp.Class.U(6) }
      }
    }
    (hit, op, kind, wid, wideVs2, readsVs1, readsVs2, readsVd, writesMask, writesFpr, isWidenRed, isMerge, sewOk)

  private def checkOverlap(vd: Referable[UInt], vs1: Referable[UInt], vs2: Referable[UInt],
      lmul: Referable[UInt], wideLmul: Referable[UInt], vm: Referable[Bool],
      kind: Referable[UInt], wid: Referable[Bool], nar: Referable[Bool], wideVs2: Referable[Bool],
      readsVs1: Referable[Bool], readsVs2: Referable[Bool], readsVd: Referable[Bool],
      writesMask: Referable[Bool], isWidenRed: Referable[Bool], vstartZero: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val isRed      = kind === VectorFpOp.KindReduction.U(3)
    val isMvFS     = kind === VectorFpOp.KindMvFS.U(3)
    val isMvSF     = kind === VectorFpOp.KindMvSF.U(3)
    val isSlide1Up = kind === VectorFpOp.KindSlide1Up.U(3)

    val lmulNotM8 = lmul =/= 3.U(3)
    val emulOk    = (!(wid | nar)) | lmulNotM8

    val vdAlignOk  = isRed | isMvFS | isMvSF | writesMask |
      wid.?(regAligned(vd, wideLmul), regAligned(vd, lmul))
    val vs2AlignOk = !readsVs2 | isMvFS |
      (wideVs2 | nar).?(regAligned(vs2, wideLmul), regAligned(vs2, lmul))
    val vs1AlignOk = !readsVs1 | isRed | regAligned(vs1, lmul)

    // Masked destination cannot overlap v0 unless writing mask or reduction scalar
    val maskOverlapBad = !vm & !writesMask & !isRed & (vd === 0.U(5))
    // vfslide1up.vf destination cannot overlap vs2
    val slideOverlapBad = isSlide1Up & (vd === vs2)
    // Non-memory FP instructions require vstart == 0
    val vstartBad = !vstartZero

    // Widening / narrowing source-dest overlap rules (RVV 1.0 Section 5.2)
    val nRegs = Wire(UInt(4))
    nRegs := 1.U(4)
    when(lmul === 1.U(3)) { nRegs := 2.U(4) }
    when(lmul === 2.U(3)) { nRegs := 4.U(4) }
    when(lmul === 3.U(3)) { nRegs := 8.U(4) }
    val lmulGe1 = lmul <= 3.U(3)

    val vd6   = (0.B(1) ## vd.asBits).asUInt
    val vs1_6 = (0.B(1) ## vs1.asBits).asUInt
    val vs2_6 = (0.B(1) ## vs2.asBits).asUInt
    val nRegs6 = (0.B(2) ## nRegs.asBits).asUInt

    val vdWideHi6   = (vd6 + nRegs6).asBits.bits(5, 0).asUInt
    val vs2WideHi6 = (vs2_6 + nRegs6).asBits.bits(5, 0).asUInt
    val mixedVs = wideVs2 & readsVs1 & ((vs1 === vs2) | (lmulGe1 & (vs1_6 === vs2WideHi6)))
    val mixedSeed = isWidenRed & (vs1_6 >= vs2_6) & (vs1_6 < vs2WideHi6)
    val mixedAcc = wid & readsVd & lmulGe1 & ((vs2_6 === vdWideHi6) | (readsVs1 & (vs1_6 === vdWideHi6)))
    val maskSourceBad = !vm & ((readsVs1 & (vs1 === 0.U(5))) | (readsVs2 & (vs2 === 0.U(5))))
    val wVs2Bad     = wid & !wideVs2 & readsVs2 & lmulGe1.?((vs2_6 >= vd6) & (vs2_6 < vdWideHi6), vs2 === vd)
    val wVs1Bad     = wid & readsVs1 & lmulGe1.?((vs1_6 >= vd6) & (vs1_6 < vdWideHi6), vs1 === vd)
    val vs2WideEnd6 = (vs2WideHi6 + nRegs6).asBits.bits(5, 0).asUInt
    val nVs2Bad     = nar & lmulGe1 & (vd6 >= vs2WideHi6) & (vd6 < vs2WideEnd6)
    val lmulGt1     = (lmul >= 1.U(3)) & (lmul <= 3.U(3))
    val maskVs2Bad  = writesMask & lmulGt1 & (vd6 > vs2_6) & (vd6 < vs2WideHi6)
    val maskVs1Bad  = writesMask & readsVs1 & lmulGt1 & (vd6 > vs1_6) & (vd6 < (vs1_6 + nRegs6).asBits.bits(5, 0).asUInt)

    emulOk & vdAlignOk & vs2AlignOk & vs1AlignOk &
      !mixedVs & !mixedSeed & !mixedAcc & !maskSourceBad & !maskOverlapBad & !slideOverlapBad & !vstartBad &
      !wVs2Bad & !wVs1Bad & !nVs2Bad & !maskVs2Bad & !maskVs1Bad

  def decode(parameter: DitDahA1Parameter, insn: Referable[UInt],
      vtype: Referable[UInt], frm: Referable[UInt], fpEnabled: Referable[Bool],
      vstartZero: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): DecodedVectorFp =
    val bits   = insn.asBits
    val opcode = bits.bits(6, 0)
    val vd     = bits.bits(11, 7).asUInt
    val funct3 = bits.bits(14, 12)
    val vs1    = bits.bits(19, 15).asUInt
    val vs2    = bits.bits(24, 20).asUInt
    val vm     = bits.bit(25)
    val funct6 = bits.bits(31, 26)

    val isOpV = opcode === 0x57.B(7)
    val isFvv = isOpV & (funct3 === 1.B(3))
    val isFvf = isOpV & (funct3 === 5.B(3))
    val isFpOpcode = isFvv | isFvf

    val vill = vtype.asBits.bit(63)
    val sew  = vtype.asBits.bits(5, 3).asUInt
    val lmul = vtype.asBits.bits(2, 0).asUInt
    val wideLmul = wideLmulOf(lmul)

    val (cvtHit, cvtOp, cvtWid, cvtNar, cvtSewOk) =
      decodeCvt(funct6, vs1, isFvv, sew, parameter)
    val (pHit, pOp, pKind, pWid, pWideVs2, pReadsVs1, pReadsVs2, pReadsVd,
      pWritesMask, pWritesFpr, pIsWidenRed, pIsMerge, pSewOk) =
      decodePrimary(funct6, isFvv, isFvf, vs1, vs2, vm, sew, parameter)

    val hit        = cvtHit | pHit
    val op         = cvtHit.?(cvtOp, pOp)
    val kind       = cvtHit.?(VectorFpOp.KindLane.U(3), pKind)
    val wid        = cvtHit.?(cvtWid, pWid)
    val nar        = cvtHit.?(cvtNar, false.B)
    val wideVs2    = cvtHit.?(cvtNar, pWideVs2)
    val readsVs1   = cvtHit.?(false.B, pReadsVs1)
    val readsVs2   = cvtHit.?(true.B, pReadsVs2)
    val readsVd    = cvtHit.?(false.B, pReadsVd)
    val writesMask = cvtHit.?(false.B, pWritesMask)
    val writesFpr  = cvtHit.?(false.B, pWritesFpr)
    val isWidenRed = cvtHit.?(false.B, pIsWidenRed)
    val isMerge    = cvtHit.?(false.B, pIsMerge)
    val sewOk      = cvtHit.?(cvtSewOk, pSewOk)

    val overlapOk = checkOverlap(vd, vs1, vs2, lmul, wideLmul, vm, kind, wid, nar,
      wideVs2, readsVs1, readsVs2, readsVd, writesMask, isWidenRed, vstartZero)
    val legal = hit & fpEnabled & !vill & (frm <= 4.U(3)) & sewOk & overlapOk

    DecodedVectorFp(
      isFpOpcode = isFpOpcode,
      legal      = legal,
      op         = op,
      kind       = kind,
      isScalarVf = isFvf,
      widening   = wid,
      narrowing  = nar,
      wideVs2    = wideVs2,
      readsVs1   = readsVs1,
      readsVs2   = readsVs2,
      readsVd    = readsVd,
      writesMask = writesMask,
      writesFpr  = writesFpr,
      isWidenRed = isWidenRed,
      isMerge    = isMerge
    )

case class DitDahA1VectorFpuParameters(
  ZVFHMIN: Int = 1,
  ZVFH: Int = 0,
  ZVFBFMIN: Int = 0,
  ZVFBFWMA: Int = 0
) extends VerilogParameter

@generator
object DitDahA1VectorFpu
    extends VerilogWrapper[DitDahA1Parameter, DitDahA1NoLayers, DitDahA1VectorFpIO, DitDahA1NoProbe, DitDahA1VectorFpuParameters]:
  def verilogModuleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorFpu"
  def verilogParameter(parameter: DitDahA1Parameter): DitDahA1VectorFpuParameters =
    DitDahA1VectorFpuParameters(
      if parameter.enableZvfhmin || parameter.enableZvfh then 1 else 0,
      if parameter.enableZvfh then 1 else 0,
      if parameter.enableZvfbfmin then 1 else 0,
      if parameter.enableZvfbfwma then 1 else 0
    )

@generator
object DitDahA1VectorFmaOnly
    extends VerilogWrapper[DitDahA1Parameter, DitDahA1NoLayers, DitDahA1VectorFpIO, DitDahA1NoProbe, DitDahA1VectorFpuParameters]:
  def verilogModuleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorFmaOnly"
  def verilogParameter(parameter: DitDahA1Parameter): DitDahA1VectorFpuParameters =
    DitDahA1VectorFpuParameters(
      if parameter.enableZvfhmin || parameter.enableZvfh then 1 else 0,
      if parameter.enableZvfh then 1 else 0,
      if parameter.enableZvfbfmin then 1 else 0,
      if parameter.enableZvfbfwma then 1 else 0
    )

@generator
object DitDahA1VectorFp
    extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorFpIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorFp"

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorFpIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val core = DitDahA1VectorFpu.instantiate(parameter)
    core.io.clock := io.clock
    core.io.reset := io.reset
    core.io.flush := io.flush
    core.io.req :<>= io.req
    io.resp :<>= core.io.resp
    DitDahA1VectorFormal.vectorFpTiming(parameter, io)
