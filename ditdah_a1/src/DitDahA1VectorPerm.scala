// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

object VectorPermOp:
  // Mask-register logical (8)
  val Vmand = 0
  val Vmnand = 1
  val Vmandn = 2
  val Vmxor = 3
  val Vmor = 4
  val Vmnor = 5
  val Vmorn = 6
  val Vmxnor = 7
  // Mask pop/first/set-flag/iota/id (7)
  val Vcpop = 8
  val Vfirst = 9
  val Vmsbf = 10
  val Vmsof = 11
  val Vmsif = 12
  val Viota = 13
  val Vid = 14
  // Integer scalar-lane-0 & whole-register moves (6)
  val VmvXS = 15
  val VmvSX = 16
  val Vmv1r = 17
  val Vmv2r = 18
  val Vmv4r = 19
  val Vmv8r = 20
  // Integer slides (6)
  val VslideupVx = 21
  val VslideupVi = 22
  val VslidedownVx = 23
  val VslidedownVi = 24
  val Vslide1upVx = 25
  val Vslide1downVx = 26
  // Gather & compress (5)
  val VrgatherVv = 27
  val VrgatherVx = 28
  val VrgatherVi = 29
  val Vrgatherei16Vv = 30
  val VcompressVm = 31
  // Integer reductions (10)
  val Vredsum = 32
  val Vredand = 33
  val Vredor = 34
  val Vredxor = 35
  val Vredminu = 36
  val Vredmin = 37
  val Vredmaxu = 38
  val Vredmax = 39
  val Vwredsumu = 40
  val Vwredsum = 41
  // Floating-point reductions (6, sequenced via fpRedReq/fpRedResp)
  val Vfredusum = 42
  val Vfredosum = 43
  val Vfredmin = 44
  val Vfredmax = 45
  val Vfwredusum = 46
  val Vfwredosum = 47

  // Scalar FP reduction sub-operation encoding driven on fpRedReq.bits.op
  val FpRedAdd = 0
  val FpRedMin = 1
  val FpRedMax = 2

  case class DecodeResult(
    matched: Referable[Bool],
    legal: Referable[Bool],
    op: Referable[UInt],
    widening: Referable[Bool],
    ordered: Referable[Bool],
    masked: Referable[Bool],
    isFpRed: Referable[Bool]
  )

  private def regAligned(reg: Referable[UInt], lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val ok = Wire(Bool())
    ok := true.B
    when(lmul === 1.U(3)) { ok := !reg.asBits.bit(0) }
    when(lmul === 2.U(3)) { ok := reg.asBits.bits(1, 0) === 0.B(2) }
    when(lmul === 3.U(3)) { ok := reg.asBits.bits(2, 0) === 0.B(3) }
    ok

  private def groupRegs(lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val n = Wire(UInt(6))
    n := 1.U(6)
    when(lmul === 1.U(3)) { n := 2.U(6) }
    when(lmul === 2.U(3)) { n := 4.U(6) }
    when(lmul === 3.U(3)) { n := 8.U(6) }
    n

  private def groupsOverlap(a: Referable[UInt], lmulA: Referable[UInt], b: Referable[UInt], lmulB: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val a6 = (0.B(1) ## a.asBits).asUInt
    val b6 = (0.B(1) ## b.asBits).asUInt
    val aEnd = (a6 + groupRegs(lmulA)).asBits.bits(5, 0).asUInt
    val bEnd = (b6 + groupRegs(lmulB)).asBits.bits(5, 0).asUInt
    (a6 < bEnd) & (b6 < aEnd)

  private def regInGroup(reg: Referable[UInt], base: Referable[UInt], lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    groupsOverlap(reg, 0.U(3), base, lmul)

  def decode(
    instruction: Referable[UInt],
    vill: Referable[Bool],
    sew: Referable[UInt],
    lmul: Referable[UInt],
    vstartNonZero: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext): DecodeResult =
    val insn = instruction.asBits
    val opcode = insn.bits(6, 0)
    val vd = insn.bits(11, 7).asUInt
    val f3 = insn.bits(14, 12)
    val vs1 = insn.bits(19, 15).asUInt
    val vs2 = insn.bits(24, 20).asUInt
    val vm = insn.bit(25)
    val f6 = insn.bits(31, 26)
    val isOpV = opcode === 0x57.B(7)
    val isOpiVv = isOpV & (f3 === 0.B(3))
    val isOpmVv = isOpV & (f3 === 2.B(3))
    val isOpiVi = isOpV & (f3 === 3.B(3))
    val isOpiVx = isOpV & (f3 === 4.B(3))
    val isOpmVx = isOpV & (f3 === 6.B(3))

    val baseOk = !vill & !vstartNonZero
    val vdAlign = regAligned(vd, lmul)
    val vs2Align = regAligned(vs2, lmul)
    val vs1Align = regAligned(vs1, lmul)
    val maskDestOk = vm | (vd =/= 0.U(5))

    // Index EMUL for vrgatherei16.vv: signed(lmul) + 1 - sew in [-3..3]
    val sLmul = (lmul.asBits.bit(2).?(1.B(1), 0.B(1)) ## lmul.asBits).asSInt
    val sSew = (0.B(2) ## sew.asBits.bits(1, 0)).asSInt
    val sEmul16 = ((sLmul + 1.S(4)) - sSew).asBits.bits(3, 0).asSInt
    val emul16Ok = (sEmul16 >= (-3).S(4)) & (sEmul16 <= 3.S(4))
    val emul16U3 = sEmul16.asBits.bits(2, 0).asUInt

    val matched = Wire(Bool())
    val legal = Wire(Bool())
    val op = Wire(UInt(6))
    val widening = Wire(Bool())
    val ordered = Wire(Bool())
    val isFpRed = Wire(Bool())
    matched := false.B
    legal := false.B
    op := 0.U(6)
    widening := false.B
    ordered := false.B
    isFpRed := false.B

    // 1. Mask-register logical (8): f3=2, f6=0x18..0x1f, vm=1
    when(isOpmVv & (f6.asUInt >= 0x18.U(6)) & (f6.asUInt <= 0x1f.U(6))) {
      matched := true.B
      legal := baseOk & vm
      when(f6 === 0x18.B(6)) { op := Vmandn.U(6) }
      when(f6 === 0x19.B(6)) { op := Vmand.U(6) }
      when(f6 === 0x1a.B(6)) { op := Vmor.U(6) }
      when(f6 === 0x1b.B(6)) { op := Vmxor.U(6) }
      when(f6 === 0x1c.B(6)) { op := Vmorn.U(6) }
      when(f6 === 0x1d.B(6)) { op := Vmnand.U(6) }
      when(f6 === 0x1e.B(6)) { op := Vmnor.U(6) }
      when(f6 === 0x1f.B(6)) { op := Vmxnor.U(6) }
    }

    // 2. VWXUNARY0: vmv.x.s, vcpop.m, vfirst.m (f3=2, f6=0x10)
    when(isOpmVv & (f6 === 0x10.B(6))) {
      when(vs1 === 0x00.U(5)) {
        matched := true.B; op := VmvXS.U(6); legal := baseOk & vm
      }
      when(vs1 === 0x10.U(5)) {
        matched := true.B; op := Vcpop.U(6); legal := baseOk
      }
      when(vs1 === 0x11.U(5)) {
        matched := true.B; op := Vfirst.U(6); legal := baseOk
      }
    }

    // 3. VMUNARY0: vmsbf.m, vmsof.m, vmsif.m, viota.m, vid.v (f3=2, f6=0x14)
    when(isOpmVv & (f6 === 0x14.B(6))) {
      when((vs1 === 0x01.U(5)) | (vs1 === 0x02.U(5)) | (vs1 === 0x03.U(5))) {
        matched := true.B
        when(vs1 === 0x01.U(5)) { op := Vmsbf.U(6) }
        when(vs1 === 0x02.U(5)) { op := Vmsof.U(6) }
        when(vs1 === 0x03.U(5)) { op := Vmsif.U(6) }
        legal := baseOk & (vd =/= vs2) & maskDestOk
      }
      when(vs1 === 0x10.U(5)) {
        matched := true.B; op := Viota.U(6)
        legal := baseOk & vdAlign & !regInGroup(vs2, vd, lmul) & maskDestOk
      }
      when((vs1 === 0x11.U(5)) & (vs2 === 0.U(5))) {
        matched := true.B; op := Vid.U(6)
        legal := baseOk & vdAlign & maskDestOk
      }
    }

    // 4. vmv.s.x (f3=6, f6=0x10, vs2=0, vm=1)
    when(isOpmVx & (f6 === 0x10.B(6)) & (vs2 === 0.U(5))) {
      matched := true.B; op := VmvSX.U(6); legal := baseOk & vm
    }

    // 5. Whole-register moves vmv{1,2,4,8}r.v (f3=3, f6=0x27, vm=1, simm5 in {0,1,3,7})
    when(isOpiVi & (f6 === 0x27.B(6))) {
      when(vs1 === 0.U(5)) {
        matched := true.B; op := Vmv1r.U(6); legal := baseOk & vm
      }
      when(vs1 === 1.U(5)) {
        matched := true.B; op := Vmv2r.U(6)
        legal := baseOk & vm & !vd.asBits.bit(0) & !vs2.asBits.bit(0)
      }
      when(vs1 === 3.U(5)) {
        matched := true.B; op := Vmv4r.U(6)
        legal := baseOk & vm & (vd.asBits.bits(1, 0) === 0.B(2)) & (vs2.asBits.bits(1, 0) === 0.B(2))
      }
      when(vs1 === 7.U(5)) {
        matched := true.B; op := Vmv8r.U(6)
        legal := baseOk & vm & (vd.asBits.bits(2, 0) === 0.B(3)) & (vs2.asBits.bits(2, 0) === 0.B(3))
      }
    }

    // 6. Integer slides (6)
    when((isOpiVx | isOpiVi) & (f6 === 0x0e.B(6))) {
      matched := true.B; op := isOpiVx.?(VslideupVx.U(6), VslideupVi.U(6))
      legal := baseOk & vdAlign & vs2Align & (vd =/= vs2) & maskDestOk
    }
    when((isOpiVx | isOpiVi) & (f6 === 0x0f.B(6))) {
      matched := true.B; op := isOpiVx.?(VslidedownVx.U(6), VslidedownVi.U(6))
      legal := baseOk & vdAlign & vs2Align & maskDestOk
    }
    when(isOpmVx & (f6 === 0x0e.B(6))) {
      matched := true.B; op := Vslide1upVx.U(6)
      legal := baseOk & vdAlign & vs2Align & (vd =/= vs2) & maskDestOk
    }
    when(isOpmVx & (f6 === 0x0f.B(6))) {
      matched := true.B; op := Vslide1downVx.U(6)
      legal := baseOk & vdAlign & vs2Align & maskDestOk
    }

    // 7. Gather & compress (5)
    when(isOpiVv & (f6 === 0x0c.B(6))) {
      matched := true.B; op := VrgatherVv.U(6)
      legal := baseOk & vdAlign & vs2Align & vs1Align & (vd =/= vs2) & (vd =/= vs1) & maskDestOk
    }
    when((isOpiVx | isOpiVi) & (f6 === 0x0c.B(6))) {
      matched := true.B; op := isOpiVx.?(VrgatherVx.U(6), VrgatherVi.U(6))
      legal := baseOk & vdAlign & vs2Align & (vd =/= vs2) & maskDestOk
    }
    when(isOpiVv & (f6 === 0x0e.B(6))) {
      matched := true.B; op := Vrgatherei16Vv.U(6)
      legal := baseOk & emul16Ok & vdAlign & vs2Align & regAligned(vs1, emul16U3) &
        (vd =/= vs2) & !groupsOverlap(vd, lmul, vs1, emul16U3) & maskDestOk
    }
    when(isOpmVv & (f6 === 0x17.B(6))) {
      matched := true.B; op := VcompressVm.U(6)
      legal := baseOk & vm & vdAlign & vs2Align & (vd =/= vs2) & !regInGroup(vs1, vd, lmul)
    }

    // 8. Integer reductions (10)
    when(isOpmVv & (f6.asUInt <= 0x07.U(6))) {
      matched := true.B
      op := (Vredsum.U(6) + f6.asUInt).asBits.bits(5, 0).asUInt
      legal := baseOk & vs2Align
    }
    when(isOpiVv & ((f6 === 0x30.B(6)) | (f6 === 0x31.B(6)))) {
      matched := true.B
      op := (f6 === 0x30.B(6)).?(Vwredsumu.U(6), Vwredsum.U(6))
      widening := true.B
      legal := baseOk & (sew < 3.U(2)) & vs2Align
    }

    DecodeResult(matched, legal, op, widening, ordered, !vm, isFpRed)

@generator
object DitDahA1VectorPerm extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorPermIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorPerm"

  private val AllOnes64 = (BigInt(1) << 64) - 1

  private def computeVlmax(vlen: Int, sew: Referable[UInt], lmul: Referable[UInt], vlBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val base = Wire(UInt(vlBits))
    base := (vlen / 8).U(vlBits)
    when(sew === 1.U(2)) { base := (vlen / 16).U(vlBits) }
    when(sew === 2.U(2)) { base := (vlen / 32).U(vlBits) }
    when(sew === 3.U(2)) { base := (vlen / 64).U(vlBits) }
    val vlmax = Wire(UInt(vlBits))
    vlmax := base
    when(lmul === 1.U(3)) { vlmax := (base.asBits.bits(vlBits - 2, 0) ## 0.B(1)).asUInt }
    when(lmul === 2.U(3)) { vlmax := (base.asBits.bits(vlBits - 3, 0) ## 0.B(2)).asUInt }
    when(lmul === 3.U(3)) { vlmax := (base.asBits.bits(vlBits - 4, 0) ## 0.B(3)).asUInt }
    when(lmul === 7.U(3)) { vlmax := (0.B(1) ## base.asBits.bits(vlBits - 1, 1)).asUInt }
    when(lmul === 6.U(3)) { vlmax := (0.B(2) ## base.asBits.bits(vlBits - 1, 2)).asUInt }
    when(lmul === 5.U(3)) { vlmax := (0.B(3) ## base.asBits.bits(vlBits - 1, 3)).asUInt }
    vlmax

  private def maskLogic64(op: Referable[UInt], vs2: Referable[UInt], vs1: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val a = vs2.asBits
    val b = vs1.asBits
    val out = Wire(UInt(64))
    out := (a & b).asUInt
    when(op === VectorPermOp.Vmnand.U(6)) { out := (~(a & b)).asUInt }
    when(op === VectorPermOp.Vmandn.U(6)) { out := (a & ~b).asUInt }
    when(op === VectorPermOp.Vmxor.U(6)) { out := (a ^ b).asUInt }
    when(op === VectorPermOp.Vmor.U(6)) { out := (a | b).asUInt }
    when(op === VectorPermOp.Vmnor.U(6)) { out := (~(a | b)).asUInt }
    when(op === VectorPermOp.Vmorn.U(6)) { out := (a | ~b).asUInt }
    when(op === VectorPermOp.Vmxnor.U(6)) { out := (~(a ^ b)).asUInt }
    out

  private def popcount64(word: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val b = word.asBits
    def sumTree(xs: Seq[Referable[UInt]]): Referable[UInt] =
      if xs.size == 1 then xs.head
      else (sumTree(xs.take(xs.size / 2)) + sumTree(xs.drop(xs.size / 2))).asBits.bits(6, 0).asUInt
    sumTree((0 until 64).map(i => b.bit(i).?(1.U(7), 0.U(7))))

  private def ctz64(word: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val b = word.asBits
    val out = Wire(UInt(6))
    out := 0.U(6)
    for i <- (0 until 64).reverse do
      when(b.bit(i)) { out := i.U(6) }
    out

  private def maskScan64(op: Referable[UInt], eff: Referable[UInt], seenOne: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val effZero = eff === 0.U(64)
    val negEff = ((~eff.asBits).asUInt + 1.U(64)).asBits.bits(63, 0)
    val firstOne = (eff.asBits & negEff).asUInt
    val beforeFirst = effZero.?(AllOnes64.U(64), (firstOne - 1.U(64)).asBits.bits(63, 0).asUInt)
    val inclFirst = (beforeFirst.asBits | firstOne.asBits).asUInt
    val raw = Wire(UInt(64))
    raw := beforeFirst
    when(op === VectorPermOp.Vmsof.U(6)) { raw := firstOne }
    when(op === VectorPermOp.Vmsif.U(6)) { raw := inclFirst }
    seenOne.?(0.U(64), raw)

  private def vlMask64(wordIdx: Referable[UInt], vl: Referable[UInt], vlBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val base = Wire(UInt(vlBits))
    val wPad = vlBits - wordIdx.width - 6
    val wordBaseRaw =
      if wPad > 0 then (0.B(wPad) ## wordIdx.asBits ## 0.B(6)).asUInt
      else (wordIdx.asBits ## 0.B(6)).asUInt
    base := wordBaseRaw.asBits.bits(vlBits - 1, 0).asUInt
    val diff = (vl - base).asBits.bits(vlBits - 1, 0).asUInt
    val rem = diff.asBits.bits(5, 0).asUInt
    val partial = ((1.U(64) << rem).asBits.bits(63, 0).asUInt - 1.U(64)).asBits.bits(63, 0).asUInt
    val out = Wire(UInt(64))
    out := 0.U(64)
    when(vl > base) {
      out := (diff >= 64.U(vlBits)).?(AllOnes64.U(64), partial)
    }
    out

  private def mask64ToByteMask(mask64: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until 8).map { b =>
      (mask64.asBits.bits(b * 8 + 7, b * 8) =/= 0.B(8)).asBits
    }.reverse.reduce(_ ## _).asUInt

  private def v0WordSelect(v0Mask: Referable[UInt], wordIdx: Referable[UInt], vlenWords: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val out = Wire(UInt(64))
    out := v0Mask.asBits.bits(63, 0).asUInt
    for w <- 1 until vlenWords do
      when(wordIdx === w.U(wordIdx.width)) {
        out := v0Mask.asBits.bits(w * 64 + 63, w * 64).asUInt
      }
    out

  private def sewByteMask(eew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val m = Wire(UInt(8))
    m := 0x01.U(8)
    when(eew === 1.U(2)) { m := 0x03.U(8) }
    when(eew === 2.U(2)) { m := 0x0f.U(8) }
    when(eew === 3.U(2)) { m := 0xff.U(8) }
    m

  private def maskToSew(value: Referable[UInt], eew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val b = value.asBits
    val out = Wire(UInt(64))
    out := value
    when(eew === 0.U(2)) { out := (0.B(56) ## b.bits(7, 0)).asUInt }
    when(eew === 1.U(2)) { out := (0.B(48) ## b.bits(15, 0)).asUInt }
    when(eew === 2.U(2)) { out := (0.B(32) ## b.bits(31, 0)).asUInt }
    out

  private def extractElem(word: Referable[UInt], byteInWord: Referable[UInt], eew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val bitShift = (byteInWord.asBits ## 0.B(3)).asUInt
    val shifted = (word >> bitShift).asBits.bits(63, 0).asUInt
    maskToSew(shifted, eew)

  private def sextElem(value: Referable[UInt], eew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val b = value.asBits
    val s8 = (b.bit(7).?(((BigInt(1) << 56) - 1).B(56), 0.B(56)) ## b.bits(7, 0)).asUInt
    val s16 = (b.bit(15).?(((BigInt(1) << 48) - 1).B(48), 0.B(48)) ## b.bits(15, 0)).asUInt
    val s32 = (b.bit(31).?(((BigInt(1) << 32) - 1).B(32), 0.B(32)) ## b.bits(31, 0)).asUInt
    val out = Wire(UInt(64))
    out := value
    when(eew === 0.U(2)) { out := s8 }
    when(eew === 1.U(2)) { out := s16 }
    when(eew === 2.U(2)) { out := s32 }
    out

  private def intReduceOp(
    op: Referable[UInt],
    sew: Referable[UInt],
    acc: Referable[UInt],
    elem: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val destSew = ((op === VectorPermOp.Vwredsumu.U(6)) | (op === VectorPermOp.Vwredsum.U(6))).?(
      (sew + 1.U(2)).asBits.bits(1, 0).asUInt,
      sew
    )
    val a = maskToSew(acc, destSew)
    val b = maskToSew(elem, sew)
    val aSext = sextElem(a, sew).asBits.asSInt
    val bSext = sextElem(b, sew).asBits.asSInt
    val sumSingle = maskToSew((a + b).asBits.bits(63, 0).asUInt, sew)
    val sumWideU = maskToSew((a + b).asBits.bits(63, 0).asUInt, destSew)
    val sumWideS = maskToSew((a + sextElem(b, sew)).asBits.bits(63, 0).asUInt, destSew)
    val out = Wire(UInt(64))
    out := sumSingle
    when(op === VectorPermOp.Vredand.U(6)) { out := maskToSew((a.asBits & b.asBits).asUInt, sew) }
    when(op === VectorPermOp.Vredor.U(6)) { out := maskToSew((a.asBits | b.asBits).asUInt, sew) }
    when(op === VectorPermOp.Vredxor.U(6)) { out := maskToSew((a.asBits ^ b.asBits).asUInt, sew) }
    when(op === VectorPermOp.Vredminu.U(6)) { out := (a < b).?(a, b) }
    when(op === VectorPermOp.Vredmin.U(6)) { out := (aSext < bSext).?(a, b) }
    when(op === VectorPermOp.Vredmaxu.U(6)) { out := (b < a).?(a, b) }
    when(op === VectorPermOp.Vredmax.U(6)) { out := (bSext < aSext).?(a, b) }
    when(op === VectorPermOp.Vwredsumu.U(6)) { out := sumWideU }
    when(op === VectorPermOp.Vwredsum.U(6)) { out := sumWideS }
    out

  private def mapElemToVrf(
    baseReg: Referable[UInt],
    elemIdx: Referable[UInt],
    eew: Referable[UInt],
    lanes: Int,
    lanesShift: Int,
    wordsShift: Int,
    addrBits: Int,
    vstartBits: Int
  )(using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt], Referable[UInt]) =
    val byteOff = Wire(UInt(vstartBits))
    byteOff := elemIdx
    when(eew === 1.U(2)) { byteOff := (elemIdx.asBits.bits(vstartBits - 2, 0) ## 0.B(1)).asUInt }
    when(eew === 2.U(2)) { byteOff := (elemIdx.asBits.bits(vstartBits - 3, 0) ## 0.B(2)).asUInt }
    when(eew === 3.U(2)) { byteOff := (elemIdx.asBits.bits(vstartBits - 4, 0) ## 0.B(3)).asUInt }
    val byteInWord = byteOff.asBits.bits(2, 0).asUInt
    val wordTotal = byteOff.asBits.bits(vstartBits - 1, 3).asUInt
    val wBits = vstartBits - 3
    val lane =
      if lanes == 1 then 0.U(1)
      else wordTotal.asBits.bits(lanesShift - 1, 0).asUInt
    val beat =
      if lanesShift == 0 then wordTotal
      else wordTotal.asBits.bits(wBits - 1, lanesShift).asUInt
    val beatExt = (0.B(2) ## beat.asBits).asUInt
    val baseAddr =
      if wordsShift == 0 then baseReg
      else (baseReg.asBits ## 0.B(wordsShift)).asUInt
    val laneAddr = (baseAddr + beatExt).asBits.bits(addrBits - 1, 0).asUInt
    (lane, laneAddr, byteInWord)

  private def mapWordToVrf(
    baseReg: Referable[UInt],
    wordIdx: Referable[UInt],
    lanes: Int,
    lanesShift: Int,
    wordsShift: Int,
    addrBits: Int,
    vlenWordBits: Int
  )(using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val wLo = wordIdx.asBits.bits(vlenWordBits - 1, 0).asUInt
    val lane =
      if lanes == 1 then 0.U(1)
      else wLo.asBits.bits(lanesShift - 1, 0).asUInt
    val baseAddr =
      if wordsShift == 0 then baseReg
      else (baseReg.asBits ## 0.B(wordsShift)).asUInt
    val laneAddr =
      if wordsShift == 0 then baseAddr
      else
        val beatRaw =
          if lanesShift == 0 then wLo
          else wLo.asBits.bits(vlenWordBits - 1, lanesShift).asUInt
        val beatExt = (0.B(5) ## beatRaw.asBits).asUInt
        (baseAddr + beatExt).asBits.bits(addrBits - 1, 0).asUInt
    (lane, laneAddr)

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorPermIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lanes = parameter.vectorLanes
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val laneIdxBits = math.max(1, lanesShift)
    val wordsPerReg = parameter.vectorWordsPerRegPerLane
    val wordsShift = Integer.numberOfTrailingZeros(wordsPerReg)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val vlen = parameter.vectorVlen
    val vlenWords = vlen / 64
    val vlenWordBits = Integer.numberOfTrailingZeros(vlenWords)
    val groupBeatBits = parameter.vectorGroupBeatBits

    // FSM states
    val sIdle = 0.U(5)
    val sBeatRdReq = 1.U(5)
    val sBeatRdWait = 2.U(5)
    val sBeatWr = 3.U(5)
    val sSingleRdReq = 4.U(5)
    val sSingleRdWait = 5.U(5)
    val sSingleWr = 6.U(5)
    val sVmvXSDone = 7.U(5)
    val sMaskWordLoop = 8.U(5)
    val sMaskWordGotVs2 = 9.U(5)
    val sMaskWordGotVd = 10.U(5)
    val sGatherScalarGot = 11.U(5)
    val sElemLoop = 12.U(5)
    val sMaskBufGot = 13.U(5)
    val sGatherIdxGot = 14.U(5)
    val sElemWriteFromRd = 15.U(5)
    val sCompressGotData = 16.U(5)
    val sElemAdvance = 17.U(5)
    val sRedInitGot = 18.U(5)
    val sRedLoop = 19.U(5)
    val sRedElemGot = 20.U(5)
    val sFpRedReq = 21.U(5)
    val sFpRedResp = 22.U(5)
    val sDone = 23.U(5)
    val sResp = 24.U(5)

    val state = RegInit(sIdle)
    val reqBuf = Reg(new VectorPermReq(parameter))
    val vlmaxReg = RegInit(0.U(vlBits))
    val respBuf = Reg(new VectorPermResp(parameter))
    val flushed = RegInit(false.B)
    val didWriteVrf = RegInit(false.B)

    // Beat-parallel state (vmv{1,2,4,8}r.v and mask-register logical)
    val beatIdx = RegInit(0.U(groupBeatBits))
    val totalBeats = RegInit(0.U(groupBeatBits + 1))
    val beatSub = RegInit(0.U(2))
    val rdSent = Seq.fill(lanes)(RegInit(false.B))
    val rdGot = Seq.fill(lanes)(RegInit(false.B))
    val wrSent = Seq.fill(lanes)(RegInit(false.B))
    val bufA = Seq.fill(lanes)(Reg(UInt(64)))

    // Element / word sequencer state
    val wordIdx = RegInit(0.U(vlenWordBits + 1))
    val elemIdx = RegInit(0.U(vlBits))
    val dstIdx = RegInit(0.U(vlBits))
    val maskWordBuf = RegInit(0.U(64))
    val maskWordLoaded = RegInit(false.B)
    val seenOne = RegInit(false.B)
    val acc = RegInit(0.U(64))
    val fflagsAcc = RegInit(0.U(5))
    val tempVal = RegInit(0.U(64))
    val tempInRange = RegInit(false.B)

    // Single-lane VRF access subroutine registers
    val singleLane = RegInit(0.U(laneIdxBits))
    val singleAddr = RegInit(0.U(addrBits))
    val singleByteOff = RegInit(0.U(3))
    val singleWrData = RegInit(0.U(64))
    val singleWrMask = RegInit(0.U(8))
    val singleDoWrite = RegInit(false.B)
    val singleNextState = RegInit(sIdle)
    val singleRdWord = RegInit(0.U(64))

    // Default tie-offs for all VRF ports
    for l <- 0 until lanes do
      io.vrfRead(l).req.valid := false.B
      io.vrfRead(l).req.bits.addr := 0.U(addrBits)
      io.vrfRead(l).resp.ready := state === sIdle
      io.vrfWrite(l).req.valid := false.B
      io.vrfWrite(l).req.bits.addr := 0.U(addrBits)
      io.vrfWrite(l).req.bits.data := 0.U(64)
      io.vrfWrite(l).req.bits.byteMask := 0.U(8)

    // FP reduction port tie-offs and request wiring
    val fpRedOp = Wire(UInt(6))
    fpRedOp := VectorPermOp.FpRedAdd.U(6)
    when(reqBuf.op === VectorPermOp.Vfredmin.U(6)) { fpRedOp := VectorPermOp.FpRedMin.U(6) }
    when(reqBuf.op === VectorPermOp.Vfredmax.U(6)) { fpRedOp := VectorPermOp.FpRedMax.U(6) }
    val redDestSew = reqBuf.widening.?((reqBuf.sew + 1.U(2)).asBits.bits(1, 0).asUInt, reqBuf.sew)

    io.fpRedReq.valid := (state === sFpRedReq) & !flushed
    io.fpRedReq.bits.tag := 0.U(4)
    io.fpRedReq.bits.op := fpRedOp
    io.fpRedReq.bits.sew := reqBuf.sew
    io.fpRedReq.bits.frm := reqBuf.frm
    io.fpRedReq.bits.widening := reqBuf.widening
    io.fpRedReq.bits.narrowing := false.B
    io.fpRedReq.bits.masked := false.B
    io.fpRedReq.bits.vs1 := acc
    io.fpRedReq.bits.vs2 := tempVal
    io.fpRedReq.bits.vs2Hi := 0.U(64)
    io.fpRedReq.bits.vd := acc
    io.fpRedReq.bits.mask := 1.U(4)
    io.fpRedReq.bits.elemActive := 1.U(4)
    io.fpRedReq.bits.byteMask := sewByteMask(redDestSew)
    io.fpRedReq.bits.byteMaskHi := 0.U(8)
    io.fpRedResp.ready := (state === sFpRedResp) | (state === sIdle)

    io.req.ready := (state === sIdle) & !io.flush
    io.resp.valid := (state === sResp) & !flushed
    io.resp.bits :<= respBuf

    // Op classifications on latched reqBuf.op
    val op = reqBuf.op
    val isMaskLogic = op <= VectorPermOp.Vmxnor.U(6)
    val isWholeMove = (op >= VectorPermOp.Vmv1r.U(6)) & (op <= VectorPermOp.Vmv8r.U(6))
    val isSlideUp = (op === VectorPermOp.VslideupVx.U(6)) | (op === VectorPermOp.VslideupVi.U(6))
    val isSlideDown = (op === VectorPermOp.VslidedownVx.U(6)) | (op === VectorPermOp.VslidedownVi.U(6))
    val isSlide1Up = op === VectorPermOp.Vslide1upVx.U(6)
    val isSlide1Down = op === VectorPermOp.Vslide1downVx.U(6)
    val isGatherScalar = (op === VectorPermOp.VrgatherVx.U(6)) | (op === VectorPermOp.VrgatherVi.U(6))
    val isGatherVec = (op === VectorPermOp.VrgatherVv.U(6)) | (op === VectorPermOp.Vrgatherei16Vv.U(6))
    val isIntRed = (op >= VectorPermOp.Vredsum.U(6)) & (op <= VectorPermOp.Vwredsum.U(6))
    val isFpRed = op >= VectorPermOp.Vfredusum.U(6)
    val isScalarRes = (op === VectorPermOp.Vcpop.U(6)) | (op === VectorPermOp.Vfirst.U(6)) | (op === VectorPermOp.VmvXS.U(6))

    val vlmax64 = (0.B(64 - vlBits) ## vlmaxReg.asBits).asUInt
    val elemIdxLo = elemIdx.asBits.bits(vstartBits - 1, 0).asUInt
    val elemIdx64 = (0.B(64 - vlBits) ## elemIdx.asBits).asUInt
    val elemActive = !reqBuf.masked | (reqBuf.v0Mask >> elemIdxLo).asBits.bit(0)
    val imm5U64 = (0.B(59) ## reqBuf.vs1.asBits).asUInt

    def baseLaneAddr(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt

    def startElemRead(baseReg: Referable[UInt], idxLo: Referable[UInt], eew: Referable[UInt], next: Referable[UInt])
        (using Block): Unit =
      val (ln, ad, bo) = mapElemToVrf(baseReg, idxLo, eew, lanes, lanesShift, wordsShift, addrBits, vstartBits)
      singleLane := ln
      singleAddr := ad
      singleByteOff := bo
      singleNextState := next
      state := sSingleRdReq

    def startElemWrite(
      baseReg: Referable[UInt],
      idxLo: Referable[UInt],
      eew: Referable[UInt],
      data: Referable[UInt],
      doWr: Referable[Bool],
      next: Referable[UInt]
    )(using Block): Unit =
      val (ln, ad, bo) = mapElemToVrf(baseReg, idxLo, eew, lanes, lanesShift, wordsShift, addrBits, vstartBits)
      val bitShift = (bo.asBits ## 0.B(3)).asUInt
      val shData = (data << bitShift).asBits.bits(63, 0).asUInt
      val shMask = (sewByteMask(eew) << bo).asBits.bits(7, 0).asUInt
      singleLane := ln
      singleAddr := ad
      singleByteOff := bo
      singleWrData := shData
      singleWrMask := shMask
      singleDoWrite := doWr
      singleNextState := next
      state := sSingleWr

    def startWordRead(baseReg: Referable[UInt], wIdx: Referable[UInt], next: Referable[UInt])(using Block): Unit =
      val (ln, ad) = mapWordToVrf(baseReg, wIdx, lanes, lanesShift, wordsShift, addrBits, vlenWordBits)
      singleLane := ln
      singleAddr := ad
      singleByteOff := 0.U(3)
      singleNextState := next
      state := sSingleRdReq

    // =========================================================================
    // Dispatch from sIdle
    // =========================================================================
    when(io.req.valid & io.req.ready) {
      val r = io.req.bits
      val rVlmax = computeVlmax(vlen, r.sew, r.lmul, vlBits)
      reqBuf :<= r
      vlmaxReg := rVlmax
      flushed := false.B
      didWriteVrf := false.B
      beatIdx := 0.U(groupBeatBits)
      beatSub := 0.U(2)
      wordIdx := 0.U(vlenWordBits + 1)
      elemIdx := 0.U(vlBits)
      dstIdx := 0.U(vlBits)
      maskWordLoaded := false.B
      seenOne := false.B
      acc := 0.U(64)
      fflagsAcc := 0.U(5)
      for l <- 0 until lanes do
        rdSent(l) := false.B; rdGot(l) := false.B; wrSent(l) := false.B

      when(r.vstart =/= 0.U(vstartBits)) {
        respBuf.tag := r.tag
        respBuf.hasScalar := false.B
        respBuf.scalarResult := 0.U(64)
        respBuf.fflags := 0.U(5)
        respBuf.setVsDirty := false.B
        respBuf.fault := true.B
        respBuf.cause := 2.U(64)
        respBuf.tval := 0.U(64)
        state := sResp
      }.otherwise {
        val rop = r.op
        val rVlZero = r.vl === 0.U(vlBits)
        val rWhole = (rop >= VectorPermOp.Vmv1r.U(6)) & (rop <= VectorPermOp.Vmv8r.U(6))
        val rMaskLog = rop <= VectorPermOp.Vmxnor.U(6)
        val rMaskWord = (rop >= VectorPermOp.Vcpop.U(6)) & (rop <= VectorPermOp.Vmsif.U(6))
        val rGatherSc = (rop === VectorPermOp.VrgatherVx.U(6)) | (rop === VectorPermOp.VrgatherVi.U(6))
        val rRed = rop >= VectorPermOp.Vredsum.U(6)

        when(rWhole) {
          val nr = Wire(UInt(4))
          nr := 1.U(4)
          when(rop === VectorPermOp.Vmv2r.U(6)) { nr := 2.U(4) }
          when(rop === VectorPermOp.Vmv4r.U(6)) { nr := 4.U(4) }
          when(rop === VectorPermOp.Vmv8r.U(6)) { nr := 8.U(4) }
          totalBeats := (if wordsShift == 0 then nr else (nr.asBits ## 0.B(wordsShift)).asUInt)
          state := sBeatRdReq
        }.otherwise {
          when(rMaskLog) {
            totalBeats := wordsPerReg.U(groupBeatBits + 1)
            state := sBeatRdReq
          }.otherwise {
            when(rop === VectorPermOp.VmvXS.U(6)) {
              singleLane := 0.U(laneIdxBits)
              singleAddr := baseLaneAddr(r.vs2)
              singleByteOff := 0.U(3)
              singleNextState := sVmvXSDone
              state := sSingleRdReq
            }.otherwise {
              when(rop === VectorPermOp.VmvSX.U(6)) {
                singleLane := 0.U(laneIdxBits)
                singleAddr := baseLaneAddr(r.vd)
                singleByteOff := 0.U(3)
                singleWrData := r.scalar
                singleWrMask := sewByteMask(r.sew)
                singleDoWrite := !rVlZero
                singleNextState := sDone
                state := sSingleWr
              }.otherwise {
                when(rMaskWord) {
                  when(rVlZero & (rop >= VectorPermOp.Vmsbf.U(6))) {
                    state := sDone
                  }.otherwise {
                    state := sMaskWordLoop
                  }
                }.otherwise {
                  when(rVlZero) {
                    state := sDone
                  }.otherwise {
                    when(rGatherSc) {
                      val gIdx = (rop === VectorPermOp.VrgatherVx.U(6)).?(r.scalar, (0.B(59) ## r.vs1.asBits).asUInt)
                      val rVlmax64 = (0.B(64 - vlBits) ## rVlmax.asBits).asUInt
                      val inR = gIdx < rVlmax64
                      val clamped = inR.?(gIdx.asBits.bits(vstartBits - 1, 0).asUInt, 0.U(vstartBits))
                      tempInRange := inR
                      startElemRead(r.vs2, clamped, r.sew, sGatherScalarGot)
                    }.otherwise {
                      when(rRed) {
                        singleLane := 0.U(laneIdxBits)
                        singleAddr := baseLaneAddr(r.vs1)
                        singleByteOff := 0.U(3)
                        singleNextState := sRedInitGot
                        state := sSingleRdReq
                      }.otherwise {
                        state := sElemLoop
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }

    // =========================================================================
    // Beat-Parallel Path: vmv{1,2,4,8}r.v and Mask-Register Logical (12 DIEL)
    // =========================================================================
    val beatExt = (0.B(addrBits - groupBeatBits) ## beatIdx.asBits).asUInt
    val beatVs2Addr = (baseLaneAddr(reqBuf.vs2) + beatExt).asBits.bits(addrBits - 1, 0).asUInt
    val beatVs1Addr = (baseLaneAddr(reqBuf.vs1) + beatExt).asBits.bits(addrBits - 1, 0).asUInt
    val beatVdAddr = (baseLaneAddr(reqBuf.vd) + beatExt).asBits.bits(addrBits - 1, 0).asUInt
    val beatRdAddr = (beatSub === 0.U(2)).?(beatVs2Addr, (beatSub === 1.U(2)).?(beatVs1Addr, beatVdAddr))

    def laneBeatGlobalWord(l: Int)(using Block): Referable[UInt] =
      if wordsShift == 0 then l.U(vlenWordBits)
      else if lanesShift == 0 then beatIdx.asBits.bits(wordsShift - 1, 0).asUInt
      else (beatIdx.asBits.bits(wordsShift - 1, 0) ## l.U(lanesShift).asBits).asUInt

    when(state === sBeatRdReq) {
      for l <- 0 until lanes do
        io.vrfRead(l).req.valid := !rdSent(l)
        io.vrfRead(l).req.bits.addr := beatRdAddr
        when(io.vrfRead(l).req.valid & io.vrfRead(l).req.ready) { rdSent(l) := true.B }
        io.vrfRead(l).resp.ready := true.B
        when(io.vrfRead(l).resp.valid & !rdGot(l)) {
          val wData = io.vrfRead(l).resp.bits.data
          val bMask = vlMask64(laneBeatGlobalWord(l), reqBuf.vl, vlBits)
          when(beatSub === 0.U(2)) { bufA(l) := wData }
          when(beatSub === 1.U(2)) { bufA(l) := maskLogic64(op, bufA(l), wData) }
          when(beatSub === 2.U(2)) { bufA(l) := ((bufA(l).asBits & bMask.asBits) | (wData.asBits & ~bMask.asBits)).asUInt }
          rdGot(l) := true.B
        }
      val allSent = (0 until lanes).map(l => rdSent(l) | (io.vrfRead(l).req.valid & io.vrfRead(l).req.ready)).reduce(_ & _)
      when(allSent) { state := sBeatRdWait }
    }

    when(state === sBeatRdWait) {
      for l <- 0 until lanes do
        io.vrfRead(l).resp.ready := true.B
        when(io.vrfRead(l).resp.valid & !rdGot(l)) {
          val wData = io.vrfRead(l).resp.bits.data
          val bMask = vlMask64(laneBeatGlobalWord(l), reqBuf.vl, vlBits)
          when(beatSub === 0.U(2)) { bufA(l) := wData }
          when(beatSub === 1.U(2)) { bufA(l) := maskLogic64(op, bufA(l), wData) }
          when(beatSub === 2.U(2)) { bufA(l) := ((bufA(l).asBits & bMask.asBits) | (wData.asBits & ~bMask.asBits)).asUInt }
          rdGot(l) := true.B
        }
      val allGot = (0 until lanes).map(l => rdGot(l) | io.vrfRead(l).resp.valid).reduce(_ & _)
      when(allGot) {
        for l <- 0 until lanes do
          rdSent(l) := false.B
          rdGot(l) := false.B
          wrSent(l) := false.B
        when(isMaskLogic & (beatSub < 2.U(2))) {
          beatSub := (beatSub + 1.U(2)).asBits.bits(1, 0).asUInt
          state := sBeatRdReq
        }.otherwise {
          state := sBeatWr
        }
      }
    }

    when(state === sBeatWr) {
      for l <- 0 until lanes do
        val bMask = isWholeMove.?(0xff.U(8), mask64ToByteMask(vlMask64(laneBeatGlobalWord(l), reqBuf.vl, vlBits)))
        io.vrfWrite(l).req.valid := !wrSent(l) & (bMask =/= 0.U(8))
        io.vrfWrite(l).req.bits.addr := beatVdAddr
        io.vrfWrite(l).req.bits.data := bufA(l)
        io.vrfWrite(l).req.bits.byteMask := bMask
        when(io.vrfWrite(l).req.valid & io.vrfWrite(l).req.ready) {
          wrSent(l) := true.B
          didWriteVrf := true.B
        }
      val allWr = (0 until lanes).map(l => wrSent(l) | !io.vrfWrite(l).req.valid | io.vrfWrite(l).req.ready).reduce(_ & _)
      when(allWr) {
        val nextBeatExt = ((0.B(1) ## beatIdx.asBits).asUInt + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        when(nextBeatExt >= totalBeats) {
          state := sDone
        }.otherwise {
          beatIdx := nextBeatExt.asBits.bits(groupBeatBits - 1, 0).asUInt
          beatSub := 0.U(2)
          for l <- 0 until lanes do
            rdSent(l) := false.B
            rdGot(l) := false.B
            wrSent(l) := false.B
          state := sBeatRdReq
        }
      }
    }

    // =========================================================================
    // Shared Single-Lane VRF Read / Write Subroutines
    // =========================================================================
    when(state === sSingleRdReq) {
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else singleLane === l.U(laneIdxBits)
        io.vrfRead(l).req.valid := sel
        io.vrfRead(l).req.bits.addr := singleAddr
        when(sel & io.vrfRead(l).req.ready) { state := sSingleRdWait }
    }

    when(state === sSingleRdWait) {
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else singleLane === l.U(laneIdxBits)
        io.vrfRead(l).resp.ready := sel
        when(sel & io.vrfRead(l).resp.valid) {
          singleRdWord := io.vrfRead(l).resp.bits.data
          state := singleNextState
        }
    }

    when(state === sSingleWr) {
      when(!singleDoWrite) {
        state := singleNextState
      }.otherwise {
        for l <- 0 until lanes do
          val sel = if lanes == 1 then true.B else singleLane === l.U(laneIdxBits)
          io.vrfWrite(l).req.valid := sel
          io.vrfWrite(l).req.bits.addr := singleAddr
          io.vrfWrite(l).req.bits.data := singleWrData
          io.vrfWrite(l).req.bits.byteMask := singleWrMask
          when(sel & io.vrfWrite(l).req.ready) {
            didWriteVrf := true.B
            state := singleNextState
          }
      }
    }

    // =========================================================================
    // vmv.x.s Completion
    // =========================================================================
    when(state === sVmvXSDone) {
      acc := sextElem(singleRdWord, reqBuf.sew)
      state := sDone
    }

    // =========================================================================
    // Mask Word Scan: vcpop.m, vfirst.m, vmsbf.m, vmsof.m, vmsif.m
    // =========================================================================
    when(state === sMaskWordLoop) {
      val wordBaseVl = (wordIdx.asBits ## 0.B(6)).asUInt
      when((wordIdx >= vlenWords.U(vlenWordBits + 1)) | (wordBaseVl >= reqBuf.vl)) {
        when((op === VectorPermOp.Vfirst.U(6)) & !seenOne) {
          acc := AllOnes64.U(64)
        }
        state := sDone
      }.otherwise {
        startWordRead(reqBuf.vs2, wordIdx, sMaskWordGotVs2)
      }
    }

    when(state === sMaskWordGotVs2) {
      val wLo = wordIdx.asBits.bits(vlenWordBits - 1, 0).asUInt
      val v0W = v0WordSelect(reqBuf.v0Mask, wLo, vlenWords)
      val vlW = vlMask64(wLo, reqBuf.vl, vlBits)
      val activeW = (reqBuf.masked.?(v0W.asBits, AllOnes64.B(64)) & vlW.asBits).asUInt
      val eff = (singleRdWord.asBits & activeW.asBits).asUInt
      when(op === VectorPermOp.Vcpop.U(6)) {
        val pop = (0.B(57) ## popcount64(eff).asBits).asUInt
        acc := (acc + pop).asBits.bits(63, 0).asUInt
        wordIdx := (wordIdx + 1.U(vlenWordBits + 1)).asBits.bits(vlenWordBits, 0).asUInt
        state := sMaskWordLoop
      }.otherwise {
        when(op === VectorPermOp.Vfirst.U(6)) {
          when(!seenOne & (eff =/= 0.U(64))) {
            seenOne := true.B
            val idxPos = (0.B(58 - vlenWordBits) ## wLo.asBits ## ctz64(eff).asBits).asUInt
            acc := idxPos
          }
          wordIdx := (wordIdx + 1.U(vlenWordBits + 1)).asBits.bits(vlenWordBits, 0).asUInt
          state := sMaskWordLoop
        }.otherwise {
          tempVal := maskScan64(op, eff, seenOne)
          seenOne := seenOne | (eff =/= 0.U(64))
          startWordRead(reqBuf.vd, wordIdx, sMaskWordGotVd)
        }
      }
    }

    when(state === sMaskWordGotVd) {
      val wLo = wordIdx.asBits.bits(vlenWordBits - 1, 0).asUInt
      val v0W = v0WordSelect(reqBuf.v0Mask, wLo, vlenWords)
      val vlW = vlMask64(wLo, reqBuf.vl, vlBits)
      val activeW = (reqBuf.masked.?(v0W.asBits, AllOnes64.B(64)) & vlW.asBits).asUInt
      val blended = ((tempVal.asBits & activeW.asBits) | (singleRdWord.asBits & ~activeW.asBits)).asUInt
      val bmask = mask64ToByteMask(activeW)
      val (ln, ad) = mapWordToVrf(reqBuf.vd, wordIdx, lanes, lanesShift, wordsShift, addrBits, vlenWordBits)
      singleLane := ln
      singleAddr := ad
      singleByteOff := 0.U(3)
      singleWrData := blended
      singleWrMask := bmask
      singleDoWrite := bmask =/= 0.U(8)
      singleNextState := sMaskWordLoop
      wordIdx := (wordIdx + 1.U(vlenWordBits + 1)).asBits.bits(vlenWordBits, 0).asUInt
      state := sSingleWr
    }

    // =========================================================================
    // Element Sequencer: viota, vid, vcompress, slides (6), gathers (4)
    // =========================================================================
    when(state === sGatherScalarGot) {
      val elemVal = extractElem(singleRdWord, singleByteOff, reqBuf.sew)
      tempVal := tempInRange.?(elemVal, 0.U(64))
      state := sElemLoop
    }

    when(state === sMaskBufGot) {
      maskWordBuf := singleRdWord
      maskWordLoaded := true.B
      state := sElemLoop
    }

    when(state === sElemLoop) {
      when(elemIdx >= reqBuf.vl) {
        state := sDone
      }.otherwise {
        when(op === VectorPermOp.Vid.U(6)) {
          startElemWrite(reqBuf.vd, elemIdxLo, reqBuf.sew, elemIdx64, elemActive, sElemAdvance)
        }.otherwise {
          when((op === VectorPermOp.Viota.U(6)) | (op === VectorPermOp.VcompressVm.U(6))) {
            when(!maskWordLoaded) {
              val maskReg = (op === VectorPermOp.Viota.U(6)).?(reqBuf.vs2, reqBuf.vs1)
              val wIdx = (0.B(1) ## elemIdxLo.asBits.bits(vstartBits - 1, 6)).asUInt
              startWordRead(maskReg, wIdx, sMaskBufGot)
            }.otherwise {
              val bitInWord = elemIdxLo.asBits.bits(5, 0).asUInt
              val srcBit = (maskWordBuf >> bitInWord).asBits.bit(0)
              when(op === VectorPermOp.Viota.U(6)) {
                startElemWrite(reqBuf.vd, elemIdxLo, reqBuf.sew, acc, elemActive, sElemAdvance)
                when(elemActive & srcBit) {
                  acc := (acc + 1.U(64)).asBits.bits(63, 0).asUInt
                }
              }.otherwise {
                // vcompress.vm
                when(!srcBit) {
                  val nextE = (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
                  elemIdx := nextE
                  when(nextE.asBits.bits(5, 0) === 0.B(6)) { maskWordLoaded := false.B }
                }.otherwise {
                  startElemRead(reqBuf.vs2, elemIdxLo, reqBuf.sew, sCompressGotData)
                }
              }
            }
          }.otherwise {
            when(isGatherScalar) {
              startElemWrite(reqBuf.vd, elemIdxLo, reqBuf.sew, tempVal, elemActive, sElemAdvance)
            }.otherwise {
              when(isGatherVec) {
                val idxEew = (op === VectorPermOp.Vrgatherei16Vv.U(6)).?(1.U(2), reqBuf.sew)
                startElemRead(reqBuf.vs1, elemIdxLo, idxEew, sGatherIdxGot)
              }.otherwise {
                // Slides (6 DIEL opcodes: always read vs2 to keep constant data-independent latency)
                val slideOff = ((op === VectorPermOp.VslideupVx.U(6)) | (op === VectorPermOp.VslidedownVx.U(6)))
                  .?(reqBuf.scalar, imm5U64)
                val slideOffLo = slideOff.asBits.bits(vlBits - 1, 0).asUInt
                val upOk = elemIdx64 >= slideOff
                val upSrc = (elemIdx - slideOffLo).asBits.bits(vstartBits - 1, 0).asUInt
                val downSum = ((0.B(1) ## elemIdx.asBits).asUInt + (0.B(1) ## slideOffLo.asBits).asUInt).asBits.bits(vlBits, 0).asUInt
                val vlmaxExt = (0.B(1) ## vlmaxReg.asBits).asUInt
                val downOk = (slideOff < vlmax64) & (downSum < vlmaxExt)
                val downSrc = downSum.asBits.bits(vstartBits - 1, 0).asUInt
                val s1UpOk = elemIdx =/= 0.U(vlBits)
                val s1UpSrc = (elemIdx - 1.U(vlBits)).asBits.bits(vstartBits - 1, 0).asUInt
                val s1DownNext = (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
                val s1DownOk = s1DownNext < reqBuf.vl
                val s1DownSrc = s1DownNext.asBits.bits(vstartBits - 1, 0).asUInt

                val inRange = Wire(Bool())
                val srcElem = Wire(UInt(vstartBits))
                inRange := upOk
                srcElem := upOk.?(upSrc, 0.U(vstartBits))
                when(isSlideDown) {
                  inRange := downOk
                  srcElem := downOk.?(downSrc, 0.U(vstartBits))
                }
                when(isSlide1Up) {
                  inRange := s1UpOk
                  srcElem := s1UpOk.?(s1UpSrc, 0.U(vstartBits))
                }
                when(isSlide1Down) {
                  inRange := s1DownOk
                  srcElem := s1DownOk.?(s1DownSrc, 0.U(vstartBits))
                }
                tempInRange := inRange
                startElemRead(reqBuf.vs2, srcElem, reqBuf.sew, sElemWriteFromRd)
              }
            }
          }
        }
      }
    }

    when(state === sGatherIdxGot) {
      val idxEew = (op === VectorPermOp.Vrgatherei16Vv.U(6)).?(1.U(2), reqBuf.sew)
      val idxVal = extractElem(singleRdWord, singleByteOff, idxEew)
      val inRange = idxVal < vlmax64
      val srcElem = inRange.?(idxVal.asBits.bits(vstartBits - 1, 0).asUInt, 0.U(vstartBits))
      tempInRange := inRange
      startElemRead(reqBuf.vs2, srcElem, reqBuf.sew, sElemWriteFromRd)
    }

    when(state === sElemWriteFromRd) {
      val rdElem = extractElem(singleRdWord, singleByteOff, reqBuf.sew)
      val wrData = Wire(UInt(64))
      val doWr = Wire(Bool())
      wrData := tempInRange.?(rdElem, 0.U(64))
      doWr := elemActive
      when(isSlideUp) {
        wrData := rdElem
        doWr := elemActive & tempInRange
      }
      when(isSlide1Up | isSlide1Down) {
        wrData := tempInRange.?(rdElem, reqBuf.scalar)
        doWr := elemActive
      }
      startElemWrite(reqBuf.vd, elemIdxLo, reqBuf.sew, wrData, doWr, sElemAdvance)
    }

    when(state === sCompressGotData) {
      val rdElem = extractElem(singleRdWord, singleByteOff, reqBuf.sew)
      val dstLo = dstIdx.asBits.bits(vstartBits - 1, 0).asUInt
      dstIdx := (dstIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
      startElemWrite(reqBuf.vd, dstLo, reqBuf.sew, rdElem, true.B, sElemAdvance)
    }

    when(state === sElemAdvance) {
      val nextE = (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
      elemIdx := nextE
      when(nextE.asBits.bits(5, 0) === 0.B(6)) { maskWordLoaded := false.B }
      state := sElemLoop
    }

    // =========================================================================
    // Reductions: Integer (10) and FP Sequencer Hookup (6)
    // =========================================================================
    when(state === sRedInitGot) {
      acc := extractElem(singleRdWord, 0.U(3), redDestSew)
      elemIdx := 0.U(vlBits)
      state := sRedLoop
    }

    when(state === sRedLoop) {
      when(elemIdx >= reqBuf.vl) {
        singleLane := 0.U(laneIdxBits)
        singleAddr := baseLaneAddr(reqBuf.vd)
        singleByteOff := 0.U(3)
        singleWrData := acc
        singleWrMask := sewByteMask(redDestSew)
        singleDoWrite := true.B
        singleNextState := sDone
        state := sSingleWr
      }.otherwise {
        when(!elemActive) {
          elemIdx := (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        }.otherwise {
          startElemRead(reqBuf.vs2, elemIdxLo, reqBuf.sew, sRedElemGot)
        }
      }
    }

    when(state === sRedElemGot) {
      val elemVal = extractElem(singleRdWord, singleByteOff, reqBuf.sew)
      when(isIntRed) {
        acc := intReduceOp(op, reqBuf.sew, acc, elemVal)
        elemIdx := (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        state := sRedLoop
      }.otherwise {
        tempVal := elemVal
        state := sFpRedReq
      }
    }

    when(state === sFpRedReq) {
      when(io.fpRedReq.valid & io.fpRedReq.ready) {
        state := sFpRedResp
      }
    }

    when(state === sFpRedResp) {
      when(io.fpRedResp.valid) {
        when(flushed) {
          flushed := false.B
          state := sIdle
        }.otherwise {
          acc := io.fpRedResp.bits.result
          fflagsAcc := (fflagsAcc.asBits | io.fpRedResp.bits.fflags.asBits).asUInt
          elemIdx := (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
          state := sRedLoop
        }
      }
    }

    // =========================================================================
    // Response & Flush
    // =========================================================================
    when(state === sDone) {
      respBuf.tag := reqBuf.tag
      respBuf.hasScalar := isScalarRes
      respBuf.scalarResult := acc
      respBuf.fflags := fflagsAcc
      respBuf.setVsDirty := didWriteVrf
      respBuf.fault := false.B
      respBuf.cause := 0.U(64)
      respBuf.tval := 0.U(64)
      state := sResp
    }

    when(state === sResp) {
      when(io.resp.valid & io.resp.ready) {
        state := sIdle
      }
    }

    when(io.flush) {
      when(state === sFpRedResp) {
        flushed := true.B
      }.otherwise {
        flushed := false.B
        state := sIdle
      }
    }
