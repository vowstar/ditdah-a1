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

  private class SingleAccess(laneBits: Int, addrBits: Int, stateBits: Int) extends Bundle:
    val valid = Aligned(Bool())
    val lane = Aligned(UInt(laneBits))
    val addr = Aligned(UInt(addrBits))
    val byteOff = Aligned(UInt(3))
    val sew = Aligned(UInt(2))
    val next = Aligned(UInt(stateBits))
    val data = Aligned(UInt(64))
    val byteMask = Aligned(UInt(8))
    val write = Aligned(Bool())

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
      (using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    (0 until 4).map { group =>
      // Compress each weight column to two bits before the final addition.
      var columns = Vector.tabulate[Vector[Referable[Bool]]](5)(i =>
        if i == 0 then (0 until 16).map(i => word.asBits.bit(group * 16 + i)).toVector else Vector.empty
      )
      for height <- Seq(13, 9, 6, 4, 3, 2) do
        var carries = Vector.empty[Referable[Bool]]
        columns = columns.map { column =>
          var bits = column
          var sums = carries
          carries = Vector.empty
          while bits.size + sums.size > height do
            val a = bits(0)
            val b = bits(1)
            val parity = a ^ b
            if bits.size + sums.size == height + 1 then
              sums :+= parity
              carries :+= a & b
              bits = bits.drop(2)
            else
              val c = bits(2)
              sums :+= parity ^ c
              carries :+= (a & b) | (parity & c)
              bits = bits.drop(3)
          sums ++ bits
        }
      val rows = (0 until 2).map { row =>
        columns.reverse.map[Referable[Bits]](_.lift(row).getOrElse(false.B).asBits).reduce(_ ## _).asUInt
      }
      (rows(0) + rows(1)).asBits.bits(4, 0).asUInt
    }

  private def ctz64(word: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    def find(bits: Referable[Bits]): (Referable[Bool], Referable[Bits]) =
      if bits.width == 2 then
        (bits.bit(0) | bits.bit(1), (!bits.bit(0)).asBits)
      else
        val half = bits.width / 2
        val (loAny, loIdx) = find(bits.bits(half - 1, 0))
        val (hiAny, hiIdx) = find(bits.bits(bits.width - 1, half))
        (loAny | hiAny, (!loAny).asBits ## loAny.?(loIdx, hiIdx))
    find(word.asBits)._2.asUInt

  private def maskScan64(op: Referable[UInt], eff: Referable[UInt], seenOne: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val inclusive = (0 until 6).foldLeft[Referable[Bits]](eff.asBits) { (prefix, level) =>
      val offset = 1 << level
      prefix | (prefix.bits(63 - offset, 0) ## 0.B(offset))
    }
    val exclusive = inclusive.bits(62, 0) ## 0.B(1)
    val onlyFirst = op === VectorPermOp.Vmsof.U(6)
    val includeFirst = op === VectorPermOp.Vmsif.U(6)
    val beforeOrAt = ~exclusive & (onlyFirst.?(eff.asBits, AllOnes64.B(64)))
    val before = ~inclusive
    seenOne.?(0.B(64), (onlyFirst | includeFirst).?(beforeOrAt, before)).asUInt

  private def vlMask64(wordIdx: Referable[UInt], vl: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    // Subtracting a word-aligned base leaves the low six bits unchanged.
    val limitWord = vl.asBits.bits(vl.width - 1, 6).asUInt
    val rem = vl.asBits.bits(5, 0).asUInt
    val full = wordIdx < limitWord
    val partial = wordIdx === limitWord
    (0 until 64).reverse.map { i =>
      (full | (partial & (rem > i.U(6)))).asBits
    }.reduce(_ ## _).asUInt

  private def mask64ToByteMask(mask64: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until 8).map { b =>
      (mask64.asBits.bits(b * 8 + 7, b * 8) =/= 0.B(8)).asBits
    }.reverse.reduce(_ ## _).asUInt

  private def v0WordSelect(v0Mask: Referable[UInt], wordIdx: Referable[UInt], vlenWords: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until vlenWords).map { w =>
      (wordIdx === w.U(wordIdx.width)).?(
        v0Mask.asBits.bits(w * 64 + 63, w * 64),
        0.B(64)
      )
    }.reduce(_ | _).asUInt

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
    val low = eew.asBits.bit(0)
    val high = eew.asBits.bit(1)
    val hi32 = (low & high).?(b.bits(63, 32), 0.B(32))
    val hi16 = high.?(b.bits(31, 16), 0.B(16))
    val hi8 = (low | high).?(b.bits(15, 8), 0.B(8))
    (hi32 ## hi16 ## hi8 ## b.bits(7, 0)).asUInt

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
    elem: Referable[UInt],
    sumElem: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): (Seq[Referable[UInt]], Referable[UInt]) =
    val a = acc.asBits
    val b = elem.asBits
    val bytes = (0 until 8).map(i => (a.bits(8 * i + 7, 8 * i), b.bits(8 * i + 7, 8 * i)))
    // Register byte sums and carry-outs before resolving carries across bytes.
    val sums = bytes.indices.map { i =>
      bytes(i)._1.asUInt + sumElem.asBits.bits(8 * i + 7, 8 * i).asUInt
    }
    val equal = bytes.map { case (x, y) => x === y }
    val lessUnsigned = bytes.indices.map { i =>
      val (x, y) = bytes(i)
      (equal.drop(i + 1) :+ (x.asUInt < y.asUInt)).reduce(_ & _)
    }.reduce(_ | _)
    val aSign = sextElem(acc, sew).asBits.bit(63)
    val bSign = sextElem(elem, sew).asBits.bit(63)
    val signed = (op === VectorPermOp.Vredmin.U(6)) | (op === VectorPermOp.Vredmax.U(6))
    val maximum = (op === VectorPermOp.Vredmaxu.U(6)) | (op === VectorPermOp.Vredmax.U(6))
    val minimum = (op === VectorPermOp.Vredminu.U(6)) | (op === VectorPermOp.Vredmin.U(6))
    val less = (signed & (aSign ^ bSign)).?(aSign, lessUnsigned)
    val selected = (less ^ maximum).?(a, b)
    val result = (minimum | maximum).?(selected, 0.B(64)) |
      (op === VectorPermOp.Vredand.U(6)).?(a & b, 0.B(64)) |
      (op === VectorPermOp.Vredor.U(6)).?(a | b, 0.B(64)) |
      (op === VectorPermOp.Vredxor.U(6)).?(a ^ b, 0.B(64))
    (sums, result.asUInt)

  private def finishReductionSum(partials: Seq[Referable[UInt]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val propagate = partials.map(_.asBits.bits(7, 0) === 0xff.B(8))
    partials.indices.reverse.map[Referable[Bits]] { i =>
      val low = partials(i).asBits.bits(7, 0)
      if i == 0 then low
      else
        val carry = (0 until i).map { j =>
          (propagate.slice(j + 1, i) :+ partials(j).asBits.bit(8)).reduce(_ & _)
        }.reduce(_ | _)
        (low.asUInt + carry.asBits.asUInt).asBits.bits(7, 0)
    }.reduce(_ ## _).asUInt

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

    // One-hot FSM states
    val stateBits = 27
    def stateBit(index: Int) = (1 << index).U(stateBits)
    val sIdle = stateBit(0)
    val sBeatRdReq = stateBit(1)
    val sBeatRdWait = stateBit(2)
    val sBeatWr = stateBit(3)
    val sSingleRdReq = stateBit(4)
    val sSingleRdWait = stateBit(5)
    val sSingleWr = stateBit(6)
    val sVmvXSDone = stateBit(7)
    val sMaskWordLoop = stateBit(8)
    val sMaskWordGotVs2 = stateBit(9)
    val sMaskWordGotVd = stateBit(10)
    val sGatherScalarGot = stateBit(11)
    val sElemLoop = stateBit(12)
    val sMaskBufGot = stateBit(13)
    val sGatherIdxGot = stateBit(14)
    val sElemWriteFromRd = stateBit(15)
    val sCompressGotData = stateBit(16)
    val sElemAdvance = stateBit(17)
    val sRedInitGot = stateBit(18)
    val sRedLoop = stateBit(19)
    val sRedElemGot = stateBit(20)
    val sFpRedReq = stateBit(21)
    val sFpRedResp = stateBit(22)
    val sDone = stateBit(23)
    val sResp = stateBit(24)
    val sMaskAccumulate = stateBit(25)
    val sRedIntFinish = stateBit(26)

    val state = RegInit(sIdle)
    val transitions = Seq.newBuilder[Referable[Bits]]
    val accesses = Seq.newBuilder[Wire[SingleAccess]]

    def stateIs(current: Referable[UInt])(using Block): Referable[Bool] =
      (state.asBits & current.asBits) =/= 0.B(stateBits)

    def inState(current: Referable[UInt])(body: (Block, Wire[UInt], Wire[SingleAccess]) ?=> Unit)(using Block): Unit =
      val active = stateIs(current)
      val next = Wire(UInt(stateBits))
      val access = Wire(new SingleAccess(laneIdxBits, addrBits, stateBits))
      next := current
      access.valid := false.B
      access.lane := 0.U(laneIdxBits)
      access.addr := 0.U(addrBits)
      access.byteOff := 0.U(3)
      access.sew := 0.U(2)
      access.next := 0.U(stateBits)
      access.data := 0.U(64)
      access.byteMask := 0.U(8)
      access.write := false.B
      when(active) { body(using summon[Block], next, access) }
      transitions += active.?(next.asBits, 0.B(stateBits))
      accesses += access

    def currentNext(using next: Wire[UInt]): Wire[UInt] = next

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
    val beatVlMask = Seq.fill(lanes)(Reg(UInt(64)))
    val beatByteMask = Seq.fill(lanes)(Reg(UInt(8)))
    val beatWriteLane = Seq.fill(lanes)(Reg(Bool()))
    val beatVs2Addr = Reg(UInt(addrBits))
    val beatVs1Addr = Reg(UInt(addrBits))
    val beatVdAddr = Reg(UInt(addrBits))
    val beatRdAddr = Reg(UInt(addrBits))

    // Element / word sequencer state
    val wordIdx = RegInit(0.U(vlenWordBits + 1))
    val elemIdx = RegInit(0.U(vlBits))
    val advanceElem = Wire(Bool())
    advanceElem := false.B
    val dstIdx = RegInit(0.U(vlBits))
    val slideIdx = Reg(UInt(vlBits + 1))
    val slideOffsetFits = Reg(Bool())
    val maskWordBuf = RegInit(0.U(64))
    val maskWordLoaded = RegInit(false.B)
    val seenOne = RegInit(false.B)
    val activeWord = Reg(UInt(64))
    val maskedWord = Reg(UInt(64))
    val scannedWord = Reg(UInt(64))
    val firstIndex = Reg(UInt(vstartBits))
    val wordPops = Seq.fill(4)(Reg(UInt(5)))
    val maskCount = RegInit(0.U(vlBits))
    val maskCount64 = (0.B(64 - vlBits) ## maskCount.asBits).asUInt
    val acc = RegInit(0.U(64))
    val fflagsAcc = RegInit(0.U(5))
    val gatherScalar = Reg(UInt(64))
    val redElem = Reg(UInt(64))
    val redPartials = Seq.fill(8)(Reg(UInt(9)))
    val redLogic = Reg(UInt(64))
    val tempInRange = RegInit(false.B)

    // Single-lane VRF access subroutine registers
    val singleLane = RegInit(0.U(laneIdxBits))
    val singleAddr = RegInit(0.U(addrBits))
    val singleByteOff = Reg(UInt(3))
    val singleReadSew = Reg(UInt(2))
    val singleWrData = RegInit(0.U(64))
    val singleWrMask = RegInit(0.U(8))
    val singleDoWrite = RegInit(false.B)
    val singleNextState = RegInit(sIdle)
    val singleRdWord = Reg(UInt(64))
    val singleRdElem = Reg(UInt(64))

    // Default tie-offs for all VRF ports
    for l <- 0 until lanes do
      io.vrfRead(l).req.valid := false.B
      io.vrfRead(l).req.bits.addr := 0.U(addrBits)
      io.vrfRead(l).resp.ready := stateIs(sIdle)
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

    io.fpRedReq.valid := stateIs(sFpRedReq) & !flushed
    io.fpRedReq.bits.tag := 0.U(4)
    io.fpRedReq.bits.op := fpRedOp
    io.fpRedReq.bits.sew := reqBuf.sew
    io.fpRedReq.bits.frm := reqBuf.frm
    io.fpRedReq.bits.widening := reqBuf.widening
    io.fpRedReq.bits.narrowing := false.B
    io.fpRedReq.bits.masked := false.B
    io.fpRedReq.bits.vs1 := acc
    io.fpRedReq.bits.vs2 := redElem
    io.fpRedReq.bits.vs2Hi := 0.U(64)
    io.fpRedReq.bits.vd := acc
    io.fpRedReq.bits.mask := 1.U(4)
    io.fpRedReq.bits.elemActive := 1.U(4)
    io.fpRedReq.bits.byteMask := sewByteMask(redDestSew)
    io.fpRedReq.bits.byteMaskHi := 0.U(8)
    io.fpRedResp.ready := stateIs(sFpRedResp) | stateIs(sIdle)

    io.req.ready := stateIs(sIdle) & !io.flush
    io.resp.valid := stateIs(sResp) & !flushed
    io.resp.bits :<= respBuf

    // Op classifications on latched reqBuf.op
    val op = reqBuf.op
    val isMaskLogic = op <= VectorPermOp.Vmxnor.U(6)
    val isSlideUp = (op === VectorPermOp.VslideupVx.U(6)) | (op === VectorPermOp.VslideupVi.U(6))
    val isSlideDown = (op === VectorPermOp.VslidedownVx.U(6)) | (op === VectorPermOp.VslidedownVi.U(6))
    val isSlide1Up = op === VectorPermOp.Vslide1upVx.U(6)
    val isSlide1Down = op === VectorPermOp.Vslide1downVx.U(6)
    val isGatherScalar = (op === VectorPermOp.VrgatherVx.U(6)) | (op === VectorPermOp.VrgatherVi.U(6))
    val isGatherVec = (op === VectorPermOp.VrgatherVv.U(6)) | (op === VectorPermOp.Vrgatherei16Vv.U(6))
    val isIntRed = (op >= VectorPermOp.Vredsum.U(6)) & (op <= VectorPermOp.Vwredsum.U(6))
    val isFpRed = op >= VectorPermOp.Vfredusum.U(6)
    val isScalarRes = (op === VectorPermOp.Vcpop.U(6)) | (op === VectorPermOp.Vfirst.U(6)) | (op === VectorPermOp.VmvXS.U(6))

    val elemIdxLo = elemIdx.asBits.bits(vstartBits - 1, 0).asUInt
    val elemIdx64 = (0.B(64 - vlBits) ## elemIdx.asBits).asUInt
    val elemActive = !reqBuf.masked | (reqBuf.v0Mask >> elemIdxLo).asBits.bit(0)

    def baseLaneAddr(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt

    def issueSingleRead(
      lane: Referable[UInt],
      addr: Referable[UInt],
      byteOff: Referable[UInt],
      sew: Referable[UInt],
      next: Referable[UInt]
    )(using Block, Wire[UInt], Wire[SingleAccess]): Unit =
      val access = summon[Wire[SingleAccess]]
      access.valid := true.B
      access.lane := lane
      access.addr := addr
      access.byteOff := byteOff
      access.sew := sew
      access.next := next
      currentNext := sSingleRdReq

    def issueSingleWrite(
      lane: Referable[UInt],
      addr: Referable[UInt],
      data: Referable[UInt],
      mask: Referable[UInt],
      doWrite: Referable[Bool],
      next: Referable[UInt]
    )(using Block, Wire[UInt], Wire[SingleAccess]): Unit =
      val access = summon[Wire[SingleAccess]]
      access.valid := true.B
      access.lane := lane
      access.addr := addr
      access.data := data
      access.byteMask := mask
      access.write := doWrite
      access.next := next
      currentNext := sSingleWr

    def startElemRead(
      baseReg: Referable[UInt],
      idxLo: Referable[UInt],
      eew: Referable[UInt],
      next: Referable[UInt],
      inRange: Referable[Bool]
    )(using Block, Wire[UInt], Wire[SingleAccess]): Unit =
      val (ln, ad, bo) = mapElemToVrf(baseReg, idxLo, eew, lanes, lanesShift, wordsShift, addrBits, vstartBits)
      issueSingleRead(inRange.?(ln, 0.U(laneIdxBits)), inRange.?(ad, baseLaneAddr(baseReg)),
        inRange.?(bo, 0.U(3)), eew, next)

    def startElemWrite(
      baseReg: Referable[UInt],
      idxLo: Referable[UInt],
      eew: Referable[UInt],
      data: Referable[UInt],
      doWr: Referable[Bool],
      next: Referable[UInt]
    )(using Block, Wire[UInt], Wire[SingleAccess]): Unit =
      val (ln, ad, bo) = mapElemToVrf(baseReg, idxLo, eew, lanes, lanesShift, wordsShift, addrBits, vstartBits)
      val bitShift = (bo.asBits ## 0.B(3)).asUInt
      val shData = (data << bitShift).asBits.bits(63, 0).asUInt
      val shMask = (sewByteMask(eew) << bo).asBits.bits(7, 0).asUInt
      issueSingleWrite(ln, ad, shData, shMask, doWr, next)

    def startWordRead(baseReg: Referable[UInt], wIdx: Referable[UInt], next: Referable[UInt])
        (using Block, Wire[UInt], Wire[SingleAccess]): Unit =
      val (ln, ad) = mapWordToVrf(baseReg, wIdx, lanes, lanesShift, wordsShift, addrBits, vlenWordBits)
      issueSingleRead(ln, ad, 0.U(3), 3.U(2), next)

    // =========================================================================
    // Dispatch from sIdle
    // =========================================================================
    inState(sIdle) {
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
        maskCount := 0.U(vlBits)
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
          currentNext := sResp
        }.otherwise {
          val rop = r.op
          val rVlZero = r.vl === 0.U(vlBits)
          val rWhole = (rop >= VectorPermOp.Vmv1r.U(6)) & (rop <= VectorPermOp.Vmv8r.U(6))
          val rMaskLog = rop <= VectorPermOp.Vmxnor.U(6)
          val rMaskWord = (rop >= VectorPermOp.Vcpop.U(6)) & (rop <= VectorPermOp.Vmsif.U(6))
          val rGatherSc = (rop === VectorPermOp.VrgatherVx.U(6)) | (rop === VectorPermOp.VrgatherVi.U(6))
          val rRed = rop >= VectorPermOp.Vredsum.U(6)

          val slideUp = (rop === VectorPermOp.VslideupVx.U(6)) | (rop === VectorPermOp.VslideupVi.U(6))
          val slideByScalar = (rop === VectorPermOp.VslideupVx.U(6)) | (rop === VectorPermOp.VslidedownVx.U(6))
          val slideOneUp = rop === VectorPermOp.Vslide1upVx.U(6)
          val slideOneDown = rop === VectorPermOp.Vslide1downVx.U(6)
          val offset = slideByScalar.?(r.scalar.asBits.bits(vlBits - 1, 0), 0.B(vlBits - 5) ## r.vs1.asBits)
          // Advance the source index alongside the destination index.
          val offsetExt = (0.B(1) ## offset).asUInt
          val negativeOffset = (0.U(vlBits + 1) - offsetExt).asBits.bits(vlBits, 0).asUInt
          slideIdx := slideUp.?(negativeOffset, offsetExt)
          when(slideOneUp | slideOneDown) {
            slideIdx := slideOneUp.?(((BigInt(1) << (vlBits + 1)) - 1).U(vlBits + 1), 1.U(vlBits + 1))
          }
          slideOffsetFits := !slideByScalar | (r.scalar.asBits.bits(63, vlBits) === 0.B(64 - vlBits))

          val scalarMoveOut = rop === VectorPermOp.VmvXS.U(6)
          val scalarMoveIn = rop === VectorPermOp.VmvSX.U(6)
          val maskScalar = (rop === VectorPermOp.Vcpop.U(6)) | (rop === VectorPermOp.Vfirst.U(6))
          currentNext := sElemLoop
          when(rVlZero) { currentNext := sDone }
          when(rMaskWord & (!rVlZero | maskScalar)) { currentNext := sMaskWordLoop }
          when(rWhole | rMaskLog) {
            beatVs2Addr := baseLaneAddr(r.vs2)
            beatVs1Addr := baseLaneAddr(r.vs1)
            beatVdAddr := baseLaneAddr(r.vd)
            beatRdAddr := baseLaneAddr(r.vs2)
            val nr = Wire(UInt(4))
            nr := 1.U(4)
            when(rop === VectorPermOp.Vmv2r.U(6)) { nr := 2.U(4) }
            when(rop === VectorPermOp.Vmv4r.U(6)) { nr := 4.U(4) }
            when(rop === VectorPermOp.Vmv8r.U(6)) { nr := 8.U(4) }
            totalBeats := (if wordsShift == 0 then nr else (nr.asBits ## 0.B(wordsShift)).asUInt)
            currentNext := sBeatRdReq
          }
          when(scalarMoveOut) {
            issueSingleRead(0.U(laneIdxBits), baseLaneAddr(r.vs2), 0.U(3), r.sew, sVmvXSDone)
          }
          when(scalarMoveIn) {
            issueSingleWrite(0.U(laneIdxBits), baseLaneAddr(r.vd), r.scalar, sewByteMask(r.sew), !rVlZero, sDone)
          }
          when(rGatherSc & !rVlZero) {
            val scalarIndex = rop === VectorPermOp.VrgatherVx.U(6)
            val gIdx = scalarIndex.?(r.scalar.asBits.bits(vlBits - 1, 0), 0.B(vlBits - 5) ## r.vs1.asBits)
            val fits = !scalarIndex | (r.scalar.asBits.bits(63, vlBits) === 0.B(64 - vlBits))
            val inRange = fits & (gIdx.asUInt < rVlmax)
            tempInRange := inRange
            startElemRead(r.vs2, gIdx.bits(vstartBits - 1, 0).asUInt, r.sew, sGatherScalarGot, inRange)
          }
          when(rRed & !rVlZero) {
            issueSingleRead(0.U(laneIdxBits), baseLaneAddr(r.vs1), 0.U(3),
              r.widening.?((r.sew + 1.U(2)).asBits.bits(1, 0).asUInt, r.sew), sRedInitGot)
          }
        }
      }
    }

    // =========================================================================
    // Beat-Parallel Path: vmv{1,2,4,8}r.v and Mask-Register Logical (12 DIEL)
    // =========================================================================
    def laneBeatGlobalWord(l: Int)(using Block): Referable[UInt] =
      if wordsShift == 0 then l.U(vlenWordBits)
      else if lanesShift == 0 then beatIdx.asBits.bits(wordsShift - 1, 0).asUInt
      else (beatIdx.asBits.bits(wordsShift - 1, 0) ## l.U(lanesShift).asBits).asUInt

    val beatReading = stateIs(sBeatRdReq) | stateIs(sBeatRdWait)
    for l <- 0 until lanes do
      when(beatReading) {
        io.vrfRead(l).resp.ready := true.B
        when(io.vrfRead(l).resp.valid & !rdGot(l)) {
          val wData = io.vrfRead(l).resp.bits.data
          val bMask = beatVlMask(l).asBits
          when(beatSub === 0.U(2)) { bufA(l) := wData }
          when(beatSub === 1.U(2)) { bufA(l) := maskLogic64(op, bufA(l), wData) }
          when(beatSub === 2.U(2)) { bufA(l) := ((bufA(l).asBits & bMask) | (wData.asBits & ~bMask)).asUInt }
          rdGot(l) := true.B
        }
      }

    inState(sBeatRdReq) {
      for l <- 0 until lanes do
        io.vrfRead(l).req.valid := !rdSent(l)
        io.vrfRead(l).req.bits.addr := beatRdAddr
        when(io.vrfRead(l).req.valid & io.vrfRead(l).req.ready) { rdSent(l) := true.B }
      val allSent = (0 until lanes).map(l => rdSent(l) | (io.vrfRead(l).req.valid & io.vrfRead(l).req.ready)).reduce(_ & _)
      when(allSent) { currentNext := sBeatRdWait }
    }

    inState(sBeatRdWait) {
      when(beatSub === 0.U(2)) {
        for l <- 0 until lanes do
          val mask = vlMask64(laneBeatGlobalWord(l), reqBuf.vl)
          val bytes = (0 until 8).reverse.map(b => mask.asBits.bit(b * 8).asBits).reduce(_ ## _)
          beatVlMask(l) := mask
          beatByteMask(l) := isMaskLogic.?(bytes.asUInt, 0xff.U(8))
          beatWriteLane(l) := !isMaskLogic | mask.asBits.bit(0)
      }
      val allGot = (0 until lanes).map(l => rdGot(l) | io.vrfRead(l).resp.valid).reduce(_ & _)
      when(allGot) {
        for l <- 0 until lanes do
          rdSent(l) := false.B
          rdGot(l) := false.B
          wrSent(l) := false.B
        when(isMaskLogic & (beatSub < 2.U(2))) {
          beatSub := (beatSub + 1.U(2)).asBits.bits(1, 0).asUInt
          beatRdAddr := (beatSub === 0.U(2)).?(beatVs1Addr, beatVdAddr)
          currentNext := sBeatRdReq
        }.otherwise {
          currentNext := sBeatWr
        }
      }
    }

    inState(sBeatWr) {
      for l <- 0 until lanes do
        io.vrfWrite(l).req.valid := !wrSent(l) & beatWriteLane(l)
        io.vrfWrite(l).req.bits.addr := beatVdAddr
        io.vrfWrite(l).req.bits.data := bufA(l)
        io.vrfWrite(l).req.bits.byteMask := beatByteMask(l)
        when(io.vrfWrite(l).req.valid & io.vrfWrite(l).req.ready) {
          wrSent(l) := true.B
          didWriteVrf := true.B
        }
      val allWr = (0 until lanes).map(l => wrSent(l) | !io.vrfWrite(l).req.valid | io.vrfWrite(l).req.ready).reduce(_ & _)
      when(allWr) {
        val nextBeatExt = ((0.B(1) ## beatIdx.asBits).asUInt + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        when(nextBeatExt >= totalBeats) {
          currentNext := sDone
        }.otherwise {
          beatIdx := nextBeatExt.asBits.bits(groupBeatBits - 1, 0).asUInt
          beatSub := 0.U(2)
          val nextVs2Addr = (beatVs2Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          beatVs2Addr := nextVs2Addr
          beatVs1Addr := (beatVs1Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          beatVdAddr := (beatVdAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          beatRdAddr := nextVs2Addr
          for l <- 0 until lanes do
            rdSent(l) := false.B
            rdGot(l) := false.B
            wrSent(l) := false.B
          currentNext := sBeatRdReq
        }
      }
    }

    // =========================================================================
    // Shared Single-Lane VRF Read / Write Subroutines
    // =========================================================================
    inState(sSingleRdReq) {
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else singleLane === l.U(laneIdxBits)
        io.vrfRead(l).req.valid := sel
        io.vrfRead(l).req.bits.addr := singleAddr
        when(sel & io.vrfRead(l).req.ready) { currentNext := sSingleRdWait }
    }

    inState(sSingleRdWait) {
      val lanesSelected = (0 until lanes).map(l => if lanes == 1 then true.B else singleLane === l.U(laneIdxBits))
      val arrivals = lanesSelected.zipWithIndex.map { case (sel, l) =>
        io.vrfRead(l).resp.ready := sel
        sel & io.vrfRead(l).resp.valid
      }
      when(arrivals.reduce(_ | _)) {
        val data = lanesSelected.zipWithIndex.map { case (sel, l) =>
          sel.?(io.vrfRead(l).resp.bits.data.asBits, 0.B(64))
        }.reduce(_ | _).asUInt
        singleRdWord := data
        singleRdElem := extractElem(data, singleByteOff, singleReadSew)
        maskedWord := (data.asBits & activeWord.asBits).asUInt
        currentNext := singleNextState
      }
    }

    inState(sSingleWr) {
      when(!singleDoWrite) {
        currentNext := singleNextState
      }.otherwise {
        for l <- 0 until lanes do
          val sel = if lanes == 1 then true.B else singleLane === l.U(laneIdxBits)
          io.vrfWrite(l).req.valid := sel
          io.vrfWrite(l).req.bits.addr := singleAddr
          io.vrfWrite(l).req.bits.data := singleWrData
          io.vrfWrite(l).req.bits.byteMask := singleWrMask
          when(sel & io.vrfWrite(l).req.ready) {
            didWriteVrf := true.B
            currentNext := singleNextState
          }
      }
    }

    // =========================================================================
    // vmv.x.s Completion
    // =========================================================================
    inState(sVmvXSDone) {
      acc := sextElem(singleRdElem, reqBuf.sew)
      currentNext := sDone
    }

    // =========================================================================
    // Mask Word Scan: vcpop.m, vfirst.m, vmsbf.m, vmsof.m, vmsif.m
    // =========================================================================
    inState(sMaskWordLoop) {
      val wordBaseVl = (wordIdx.asBits ## 0.B(6)).asUInt
      when((wordIdx >= vlenWords.U(vlenWordBits + 1)) | (wordBaseVl >= reqBuf.vl)) {
        currentNext := sDone
      }.otherwise {
        val wLo = wordIdx.asBits.bits(vlenWordBits - 1, 0).asUInt
        val v0W = v0WordSelect(reqBuf.v0Mask, wLo, vlenWords)
        val vlW = vlMask64(wLo, reqBuf.vl)
        activeWord := (reqBuf.masked.?(v0W.asBits, AllOnes64.B(64)) & vlW.asBits).asUInt
        startWordRead(reqBuf.vs2, wordIdx, sMaskWordGotVs2)
      }
    }

    inState(sMaskWordGotVs2) {
      val wLo = wordIdx.asBits.bits(vlenWordBits - 1, 0).asUInt
      val eff = maskedWord
      when(op === VectorPermOp.Vcpop.U(6)) {
        wordPops.zip(popcount64(eff)).foreach { case (reg, count) => reg := count }
        currentNext := sMaskAccumulate
      }.otherwise {
        when(op === VectorPermOp.Vfirst.U(6)) {
          when(!seenOne & (eff =/= 0.U(64))) {
            seenOne := true.B
            firstIndex := (wLo.asBits ## ctz64(eff).asBits).asUInt
          }
          wordIdx := (wordIdx + 1.U(vlenWordBits + 1)).asBits.bits(vlenWordBits, 0).asUInt
          currentNext := sMaskWordLoop
        }.otherwise {
          scannedWord := maskScan64(op, eff, seenOne)
          seenOne := seenOne | (eff =/= 0.U(64))
          startWordRead(reqBuf.vd, wordIdx, sMaskWordGotVd)
        }
      }
    }

    inState(sMaskAccumulate) {
      val pop = wordPops.map { count => (0.B(2) ## count.asBits).asUInt }.reduce[Referable[UInt]] { (a, b) =>
        (a + b).asBits.bits(6, 0).asUInt
      }
      maskCount := (maskCount + pop).asBits.bits(vlBits - 1, 0).asUInt
      wordIdx := (wordIdx + 1.U(vlenWordBits + 1)).asBits.bits(vlenWordBits, 0).asUInt
      currentNext := sMaskWordLoop
    }

    inState(sMaskWordGotVd) {
      val blended = ((scannedWord.asBits & activeWord.asBits) | (singleRdWord.asBits & ~activeWord.asBits)).asUInt
      val bmask = mask64ToByteMask(activeWord)
      val (ln, ad) = mapWordToVrf(reqBuf.vd, wordIdx, lanes, lanesShift, wordsShift, addrBits, vlenWordBits)
      issueSingleWrite(ln, ad, blended, bmask, bmask =/= 0.U(8), sMaskWordLoop)
      wordIdx := (wordIdx + 1.U(vlenWordBits + 1)).asBits.bits(vlenWordBits, 0).asUInt
    }

    // =========================================================================
    // Element Sequencer: viota, vid, vcompress, slides (6), gathers (4)
    // =========================================================================
    inState(sGatherScalarGot) {
      gatherScalar := tempInRange.?(singleRdElem, 0.U(64))
      currentNext := sElemLoop
    }

    inState(sMaskBufGot) {
      maskWordBuf := singleRdWord
      maskWordLoaded := true.B
      currentNext := sElemLoop
    }

    inState(sElemLoop) {
      when(elemIdx >= reqBuf.vl) {
        currentNext := sDone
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
                startElemWrite(reqBuf.vd, elemIdxLo, reqBuf.sew, maskCount64, elemActive, sElemAdvance)
                when(elemActive & srcBit) {
                  maskCount := (maskCount + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
                }
              }.otherwise {
                // vcompress.vm
                when(!srcBit) {
                  advanceElem := true.B
                }.otherwise {
                  startElemRead(reqBuf.vs2, elemIdxLo, reqBuf.sew, sCompressGotData, true.B)
                }
              }
            }
          }.otherwise {
            when(isGatherScalar) {
              startElemWrite(reqBuf.vd, elemIdxLo, reqBuf.sew, gatherScalar, elemActive, sElemAdvance)
            }.otherwise {
              when(isGatherVec) {
                val idxEew = (op === VectorPermOp.Vrgatherei16Vv.U(6)).?(1.U(2), reqBuf.sew)
                startElemRead(reqBuf.vs1, elemIdxLo, idxEew, sGatherIdxGot, true.B)
              }.otherwise {
                // Slides (6 DIEL opcodes: always read vs2 to keep constant data-independent latency)
                val upInRange = !slideIdx.asBits.bit(vlBits)
                val downInRange = slideIdx < isSlide1Down.?(reqBuf.vl, vlmaxReg)
                val inRange = slideOffsetFits & (isSlideDown | isSlide1Down).?(downInRange, upInRange)
                val srcElem = slideIdx.asBits.bits(vstartBits - 1, 0).asUInt
                tempInRange := inRange
                startElemRead(reqBuf.vs2, srcElem, reqBuf.sew, sElemWriteFromRd, inRange)
              }
            }
          }
        }
      }
    }

    inState(sGatherIdxGot) {
      val idxVal = singleRdElem
      val inRange = idxVal < (0.B(64 - vlBits) ## vlmaxReg.asBits).asUInt
      val srcElem = idxVal.asBits.bits(vstartBits - 1, 0).asUInt
      tempInRange := inRange
      startElemRead(reqBuf.vs2, srcElem, reqBuf.sew, sElemWriteFromRd, inRange)
    }

    inState(sElemWriteFromRd) {
      val rdElem = singleRdElem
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

    inState(sCompressGotData) {
      val rdElem = singleRdElem
      val dstLo = dstIdx.asBits.bits(vstartBits - 1, 0).asUInt
      dstIdx := (dstIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
      startElemWrite(reqBuf.vd, dstLo, reqBuf.sew, rdElem, true.B, sElemAdvance)
    }

    inState(sElemAdvance) {
      advanceElem := true.B
      slideIdx := (slideIdx + 1.U(vlBits + 1)).asBits.bits(vlBits, 0).asUInt
      currentNext := sElemLoop
    }

    // =========================================================================
    // Reductions: Integer (10) and FP Sequencer Hookup (6)
    // =========================================================================
    inState(sRedInitGot) {
      acc := singleRdElem
      currentNext := sRedLoop
    }

    inState(sRedLoop) {
      when(elemIdx >= reqBuf.vl) {
        issueSingleWrite(0.U(laneIdxBits), baseLaneAddr(reqBuf.vd), acc, sewByteMask(redDestSew), true.B, sDone)
      }.otherwise {
        when(!elemActive) {
          advanceElem := true.B
        }.otherwise {
          startElemRead(reqBuf.vs2, elemIdxLo, reqBuf.sew, sRedElemGot, true.B)
        }
      }
    }

    inState(sRedElemGot) {
      when(isIntRed) {
        val widenSigned = op === VectorPermOp.Vwredsum.U(6)
        val sumElem = widenSigned.?(sextElem(singleRdElem, reqBuf.sew), singleRdElem)
        val (partials, logical) = intReduceOp(op, reqBuf.sew, acc, singleRdElem, sumElem)
        redPartials.zip(partials).foreach { case (reg, partial) => reg := partial }
        redLogic := logical
        currentNext := sRedIntFinish
      }.otherwise {
        redElem := singleRdElem
        currentNext := sFpRedReq
      }
    }

    inState(sRedIntFinish) {
      val add = (op === VectorPermOp.Vredsum.U(6)) | (op === VectorPermOp.Vwredsumu.U(6)) |
        (op === VectorPermOp.Vwredsum.U(6))
      val result = add.?(finishReductionSum(redPartials), redLogic)
      acc := maskToSew(result, redDestSew)
      advanceElem := true.B
      currentNext := sRedLoop
    }

    inState(sFpRedReq) {
      when(io.fpRedReq.valid & io.fpRedReq.ready) {
        currentNext := sFpRedResp
      }
    }

    inState(sFpRedResp) {
      when(io.fpRedResp.valid) {
        when(flushed) {
          flushed := false.B
          currentNext := sIdle
        }.otherwise {
          acc := io.fpRedResp.bits.result
          fflagsAcc := (fflagsAcc.asBits | io.fpRedResp.bits.fflags.asBits).asUInt
          advanceElem := true.B
          currentNext := sRedLoop
        }
      }
    }

    // =========================================================================
    // Response & Flush
    // =========================================================================
    inState(sDone) {
      respBuf.tag := reqBuf.tag
      respBuf.hasScalar := isScalarRes
      val first = seenOne.?((0.B(64 - vstartBits) ## firstIndex.asBits).asUInt, AllOnes64.U(64))
      respBuf.scalarResult := acc
      when(op === VectorPermOp.Vcpop.U(6)) { respBuf.scalarResult := maskCount64 }
      when(op === VectorPermOp.Vfirst.U(6)) { respBuf.scalarResult := first }
      respBuf.fflags := fflagsAcc
      respBuf.setVsDirty := didWriteVrf
      respBuf.fault := false.B
      respBuf.cause := 0.U(64)
      respBuf.tval := 0.U(64)
      currentNext := sResp
    }

    inState(sResp) {
      when(io.resp.valid & io.resp.ready) {
        currentNext := sIdle
      }
    }

    when(advanceElem) {
      val nextElem = (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
      elemIdx := nextElem
      when(nextElem.asBits.bits(5, 0) === 0.B(6)) { maskWordLoaded := false.B }
    }

    val singleAccesses = accesses.result()
    when(singleAccesses.map[Referable[Bool]](_.valid).reduce(_ | _)) {
      singleLane := singleAccesses.map[Referable[Bits]](_.lane.asBits).reduce(_ | _).asUInt
      singleAddr := singleAccesses.map[Referable[Bits]](_.addr.asBits).reduce(_ | _).asUInt
      singleByteOff := singleAccesses.map[Referable[Bits]](_.byteOff.asBits).reduce(_ | _).asUInt
      singleReadSew := singleAccesses.map[Referable[Bits]](_.sew.asBits).reduce(_ | _).asUInt
      singleNextState := singleAccesses.map[Referable[Bits]](_.next.asBits).reduce(_ | _).asUInt
      singleWrData := singleAccesses.map[Referable[Bits]](_.data.asBits).reduce(_ | _).asUInt
      singleWrMask := singleAccesses.map[Referable[Bits]](_.byteMask.asBits).reduce(_ | _).asUInt
      singleDoWrite := singleAccesses.map[Referable[Bool]](_.write).reduce(_ | _)
    }

    state := transitions.result().reduce(_ | _).asUInt

    when(io.flush) {
      when(stateIs(sFpRedResp)) {
        flushed := true.B
      }.otherwise {
        flushed := false.B
        state := sIdle
      }
    }
