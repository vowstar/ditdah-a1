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

    val dataMaskOk = maskDestOk & (vm | (vs2 =/= 0.U(5)))

    // 6. Integer slides (6)
    when((isOpiVx | isOpiVi) & (f6 === 0x0e.B(6))) {
      matched := true.B; op := isOpiVx.?(VslideupVx.U(6), VslideupVi.U(6))
      legal := baseOk & vdAlign & vs2Align & (vd =/= vs2) & dataMaskOk
    }
    when((isOpiVx | isOpiVi) & (f6 === 0x0f.B(6))) {
      matched := true.B; op := isOpiVx.?(VslidedownVx.U(6), VslidedownVi.U(6))
      legal := baseOk & vdAlign & vs2Align & dataMaskOk
    }
    when(isOpmVx & (f6 === 0x0e.B(6))) {
      matched := true.B; op := Vslide1upVx.U(6)
      legal := baseOk & vdAlign & vs2Align & (vd =/= vs2) & dataMaskOk
    }
    when(isOpmVx & (f6 === 0x0f.B(6))) {
      matched := true.B; op := Vslide1downVx.U(6)
      legal := baseOk & vdAlign & vs2Align & dataMaskOk
    }

    // 7. Gather & compress (5)
    val gatherMaskOk = dataMaskOk & (vm | (vs1 =/= 0.U(5)))
    when(isOpiVv & (f6 === 0x0c.B(6))) {
      matched := true.B; op := VrgatherVv.U(6)
      legal := baseOk & vdAlign & vs2Align & vs1Align & (vd =/= vs2) & (vd =/= vs1) & gatherMaskOk
    }
    when((isOpiVx | isOpiVi) & (f6 === 0x0c.B(6))) {
      matched := true.B; op := isOpiVx.?(VrgatherVx.U(6), VrgatherVi.U(6))
      legal := baseOk & vdAlign & vs2Align & (vd =/= vs2) & dataMaskOk
    }
    when(isOpiVv & (f6 === 0x0e.B(6))) {
      matched := true.B; op := Vrgatherei16Vv.U(6)
      legal := baseOk & emul16Ok & vdAlign & vs2Align & regAligned(vs1, emul16U3) &
        (vd =/= vs2) & !groupsOverlap(vd, lmul, vs1, emul16U3) & gatherMaskOk &
        ((sew === 1.U(2)) | !groupsOverlap(vs2, lmul, vs1, emul16U3))
    }
    when(isOpmVv & (f6 === 0x17.B(6))) {
      matched := true.B; op := VcompressVm.U(6)
      legal := baseOk & vm & vdAlign & vs2Align & (vd =/= vs2) & !regInGroup(vs1, vd, lmul) & !regInGroup(vs1, vs2, lmul)
    }

    // 8. Integer reductions (10)
    val redSourcesOk = vs2Align & (vm | ((vs1 =/= 0.U(5)) & (vs2 =/= 0.U(5))))
    when(isOpmVv & (f6.asUInt <= 0x07.U(6))) {
      matched := true.B
      op := (Vredsum.U(6) + f6.asUInt).asBits.bits(5, 0).asUInt
      legal := baseOk & redSourcesOk
    }
    when(isOpiVv & ((f6 === 0x30.B(6)) | (f6 === 0x31.B(6)))) {
      matched := true.B
      op := (f6 === 0x30.B(6)).?(Vwredsumu.U(6), Vwredsum.U(6))
      widening := true.B
      legal := baseOk & (sew < 3.U(2)) & redSourcesOk & !regInGroup(vs1, vs2, lmul)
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
    val dlenBytes = 8 * lanes
    val dlenByteShift = Integer.numberOfTrailingZeros(dlenBytes)
    val nMaskBeats = math.max(1, vlen / (64 * lanes))
    val maskBeatBits = math.max(1, Integer.numberOfTrailingZeros(nMaskBeats))
    val maxWinElems = math.max(dlenBytes, math.min(64, 4 * dlenBytes))
    val gatherIdxW = Integer.numberOfTrailingZeros(maxWinElems)
    def gatherWinBeatsForSew(sewIdx: Int): Int =
      math.max(1, math.min(4, maxWinElems / (dlenBytes >> sewIdx)))

    // One-hot FSM states (with compact 4-bit binary sub-state inside sParallel)
    val stateBits = 20
    def stateBit(index: Int) = (BigInt(1) << index).U(stateBits)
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
    val sGatherIdxGot = stateBit(13)
    val sElemWriteFromRd = stateBit(14)
    val sElemAdvance = stateBit(15)
    val sDone = stateBit(16)
    val sResp = stateBit(17)
    val sParallel = stateBit(18)
    val sWhole = stateBit(19)

    val pMaskLoad = 0.U(4)
    val pMaskPop1 = 1.U(4)
    val pMaskPop2 = 2.U(4)
    val pIotaPrep = 3.U(4)
    val pGenWr = 4.U(4)
    val pRedStream = 5.U(4)
    val pRedTree = 6.U(4)
    val pRedIntra1 = 7.U(4)
    val pRedIntra2 = 8.U(4)
    val pRedFoldInit = 9.U(4)
    val pSlidePrime = 10.U(4)
    val pSlideStream = 11.U(4)
    val pCompStream = 12.U(4)
    val pCompFlush = 13.U(4)
    val pGatherLoad = 14.U(4)
    val pGatherStream = 15.U(4)
    val parState = RegInit(0.U(4))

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
    val didWriteVrf = RegInit(false.B)

    // Whole-register and mask-register addressing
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
    val slideOffsetFits = Reg(Bool())
    val seenOne = RegInit(false.B)
    val activeWord = Reg(UInt(64))
    val maskedWord = Reg(UInt(64))
    val scannedWord = Reg(UInt(64))
    val firstIndex = Reg(UInt(vstartBits))
    val maskCount = RegInit(0.U(vlBits))
    val maskCount64 = (0.B(64 - vlBits) ## maskCount.asBits).asUInt
    val acc = RegInit(0.U(64))
    val gatherScalar = Reg(UInt(64))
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

    // Shared parallel beat-streaming state
    val parMaskWords = Seq.fill(vlenWords)(Reg(UInt(64)))
    val parMaskFull = parMaskWords.reverse.map[Referable[Bits]](_.asBits).reduce(_ ## _).asUInt
    val parMaskAddr = Reg(UInt(addrBits))
    val parMaskNext = Reg(UInt(4))
    val parMaskBeat = RegInit(0.U(maskBeatBits + 1))
    val parLastBeat = Reg(UInt(groupBeatBits))
    val parGroupBeats = Reg(UInt(groupBeatBits + 1))
    val parRdBeat = RegInit(0.U(groupBeatBits + 1))
    val parWrBeat = RegInit(0.U(groupBeatBits + 1))
    val parRdIssuedAll = RegInit(false.B)
    val parRdOutCnt = RegInit(0.U(2))
    val parRdInFlight = parRdOutCnt =/= 0.U(2)
    val parRdSent = Seq.fill(lanes)(RegInit(false.B))
    val parRdGot = Seq.fill(lanes)(RegInit(false.B))
    val parRdBuf = Seq.fill(lanes)(Reg(UInt(64)))
    val parWrValid = RegInit(false.B)
    val parWrAddr = Reg(UInt(addrBits))
    val parWrData = Seq.fill(lanes)(Reg(UInt(64)))
    val parWrMask = Seq.fill(lanes)(Reg(UInt(8)))
    val parWrLaneAct = Seq.fill(lanes)(RegInit(false.B))
    val parWrSent = Seq.fill(lanes)(RegInit(false.B))

    // Parallel mask pop/first, iota, reductions, slides, compress, gather registers
    val regIsParMaskLoad = RegInit(false.B)
    val regIsParMaskPop = RegInit(false.B)
    val regIsParIota = RegInit(false.B)
    val regIsParComp = RegInit(false.B)
    val regIsParGen = RegInit(false.B)
    val regIsParSlide = RegInit(false.B)
    val regIsParGather = RegInit(false.B)
    val regIsGatherSc = RegInit(false.B)
    val regUseDualGather = RegInit(false.B)
    val regGatherCurLim = RegInit(0.U(3))
    val regIsIntRed = RegInit(false.B)
    val regDirectSum = RegInit(false.B)
    val regIsWidenSgn = RegInit(false.B)
    val regRedDestSew = RegInit(0.U(2))
    val redVs2Addr = Reg(UInt(addrBits))
    val redInitPending = RegInit(false.B)
    val parPopLanes = Seq.fill(lanes)(Reg(UInt(7)))
    val parFirstAny = Seq.fill(lanes)(Reg(Bool()))
    val parFirstCtz = Seq.fill(lanes)(Reg(UInt(6)))
    val iotaPhase = RegInit(false.B)
    val iotaEffMReg = Seq.fill(dlenBytes)(Reg(Bool()))
    val iotaRanks = Seq.fill(dlenBytes)(Reg(UInt(dlenByteShift + 1)))
    val iotaPop = Reg(UInt(dlenByteShift + 1))
    val iotaBeatActive = Seq.fill(dlenBytes)(Reg(Bool()))
    val parTreeStep = RegInit(0.U(3))
    val redIntraByte = RegInit(false.B)
    val redLaneAcc = Seq.fill(lanes)(Reg(UInt(64)))
    val redStageValid = RegInit(false.B)
    val redStageLast = RegInit(false.B)
    val redStageWord = Seq.fill(lanes)(Reg(UInt(64)))
    val redWidenPipeValid = RegInit(false.B)
    val redWidenPipe = Seq.fill(lanes)(Reg(UInt(64)))
    val redConsumedBeat = RegInit(0.U(groupBeatBits + 1))
    val redBytesReg = Seq.fill(dlenBytes)(Reg(Bool()))
    val redInitLoaded = RegInit(false.B)
    val redInitSent = RegInit(false.B)
    val slideOffElem = Reg(UInt(vlBits))
    val slideBeatDelta = Reg(UInt(groupBeatBits + 1))
    val slideByteShift = Reg(UInt(dlenByteShift))
    val slideHasShift = RegInit(false.B)
    val slidePrimeAddr = Reg(UInt(addrBits))
    val slideReqBeat = Reg(UInt(groupBeatBits + 2))
    val slideReqAddr = Reg(UInt(addrBits))
    val slidePrev = Seq.fill(lanes)(Reg(UInt(64)))
    val slidePipeValid = RegInit(false.B)
    val slidePipeBeat = Reg(UInt(groupBeatBits))
    val slidePipeLo = Seq.fill(lanes)(Reg(UInt(64)))
    val slidePipeHi = Seq.fill(lanes)(Reg(UInt(64)))
    val slideCurBeat = RegInit(0.U(groupBeatBits + 1))
    val compP0Valid = RegInit(false.B)
    val compP0Bytes = Seq.fill(dlenBytes)(Reg(UInt(8)))
    val compP0Keep = Seq.fill(dlenBytes)(Reg(Bool()))
    val compP1Valid = RegInit(false.B)
    val compP1Bytes = Seq.fill(dlenBytes)(Reg(UInt(8)))
    val compP1Valids = Seq.fill(2)(Seq.fill(dlenBytes)(Reg(Bool())))
    val compP1Shifts = Seq.fill(2)(Seq.fill(dlenBytes)(Reg(UInt(dlenByteShift))))
    val compP1KBytes = Seq.fill(2)(Reg(UInt(dlenByteShift + 1)))
    val compP1Head = RegInit(false.B)
    val compP1Tail = RegInit(false.B)
    val compP2Valid = RegInit(false.B)
    val compP2Bytes = Seq.fill(dlenBytes)(Reg(UInt(8)))
    val compP2KBytes = Reg(UInt(dlenByteShift + 1))
    val compPackBuf = Seq.fill(dlenBytes)(Reg(UInt(8)))
    val compPackFill = RegInit(0.U(dlenByteShift + 1))
    val compRdDone = RegInit(false.B)
    val compConsumed = RegInit(0.U(groupBeatBits + 1))
    val gatherSrcBuf = Seq.fill(4)(Seq.fill(lanes)(Reg(UInt(64))))
    val gatherWinBase = RegInit(0.U(groupBeatBits + 1))
    val gatherWinPass = RegInit(0.U(vlBits))
    val gatherWinBeats = Reg(UInt(3))
    val gatherLoadCnt = RegInit(0.U(3))
    val gatherLoadRecv = RegInit(0.U(3))
    val gatherSrcAddr = Reg(UInt(addrBits))
    val gatherIdxAddr = Reg(UInt(addrBits))
    val gatherSrcIssueDone = RegInit(false.B)
    val gatherOddSrcAddr = Option.when(lanes >= 8)(Reg(UInt(addrBits)))
    val gatherOddIdxAddr = Option.when(lanes >= 8)(Reg(UInt(addrBits)))
    val gatherOddSrcDone = Option.when(lanes >= 8)(RegInit(false.B))
    val gatherP1Valid = RegInit(false.B)
    val gatherP1Beat = Reg(UInt(groupBeatBits))
    val gatherP1RelIdx = Seq.fill(dlenBytes)(Reg(UInt(gatherIdxW)))
    val gatherP1InWin = Seq.fill(dlenBytes)(Reg(Bool()))
    val gatherP1Active = Seq.fill(dlenBytes)(Reg(Bool()))
    val gatherConsumed = RegInit(0.U(groupBeatBits + 1))
    val gatherIdxBuf = Option.when(lanes >= 8)(Seq.fill(4)(Seq.fill(lanes)(Reg(UInt(64)))))
    val gatherIdxActive = Option.when(lanes >= 8)(RegInit(false.B))
    val gatherIdxRdBeat = Option.when(lanes >= 8)(RegInit(0.U(3)))
    val gatherIdxRecv = Option.when(lanes >= 8)(RegInit(0.U(3)))
    val gatherIdxEvenIss = Option.when(lanes >= 8)(RegInit(0.U(3)))
    val gatherIdxEvenRecv = Option.when(lanes >= 8)(RegInit(0.U(3)))
    val gatherIdxOddIss = Option.when(lanes >= 8)(RegInit(0.U(3)))
    val gatherIdxOddRecv = Option.when(lanes >= 8)(RegInit(0.U(3)))
    val gatherIdxArrived = Option.when(lanes >= 8)(RegInit(0.B(4)))
    val gatherIdxOutCnt = Option.when(lanes >= 8)(RegInit(0.U(2)))
    val gatherIdxSent = Option.when(lanes >= 8)(Seq.fill(lanes)(RegInit(false.B)))
    val gatherIdxGot = Option.when(lanes >= 8)(Seq.fill(lanes)(RegInit(false.B)))
    val gatherIdxRdBuf = Option.when(lanes >= 8)(Seq.fill(lanes)(Reg(UInt(64))))

    // Shared parallel read/write handshake control wires
    val parRdWant = Wire(Bool()); parRdWant := false.B
    val parRdAddr = Wire(UInt(addrBits)); parRdAddr := 0.U(addrBits)
    val parRdAccept = Wire(Bool()); parRdAccept := true.B
    val parWrPush = Wire(Bool()); parWrPush := false.B
    val parWrPushAddr = Wire(UInt(addrBits)); parWrPushAddr := 0.U(addrBits)
    val parWrPushData = Seq.fill(lanes)(Wire(UInt(64)))
    val parWrPushMask = Seq.fill(lanes)(Wire(UInt(8)))
    for l <- 0 until lanes do
      parWrPushData(l) := 0.U(64)
      parWrPushMask(l) := 0.U(8)

    val directRedWrActive = Wire(Bool()); directRedWrActive := false.B
    val directRedDone = Wire(Bool()); directRedDone := false.B
    val directRedAddr = Wire(UInt(addrBits)); directRedAddr := 0.U(addrBits)
    val directRedData = Wire(UInt(64)); directRedData := 0.U(64)

    def balAnd(xs: Seq[Referable[Bool]])(using Block): Referable[Bool] =
      if xs.size == 1 then xs.head else balAnd(xs.grouped(2).map(g => if g.size == 2 then g(0) & g(1) else g(0)).toSeq)
    def balOr(xs: Seq[Referable[Bool]])(using Block): Referable[Bool] =
      if xs.size == 1 then xs.head else balOr(xs.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq)

    // Default tie-offs for all VRF ports
    val inParState = stateIs(sParallel) | stateIs(sWhole)
    val parRdRespAll = parRdInFlight & balAnd((0 until lanes).map(l => parRdGot(l) | io.vrfRead(l).resp.valid))
    val parRdFire = inParState & parRdRespAll & parRdAccept
    val parRdData = (0 until lanes).map(l => parRdGot(l).?(parRdBuf(l), io.vrfRead(l).resp.bits.data))
    val parRdSentAny = balOr(parRdSent)
    val parRdGotAny = balOr(parRdGot)
    val parRdCanIssue = inParState & parRdWant &
      ((parRdOutCnt === 0.U(2)) |
        ((parRdOutCnt === 1.U(2)) & !parRdSentAny & !parRdGotAny) |
        ((parRdOutCnt === 2.U(2)) & parRdFire & !parRdSentAny & !parRdGotAny))
    val parRdReqAll = parRdCanIssue & balAnd((0 until lanes).map(l => parRdSent(l) | io.vrfRead(l).req.ready))
    val parWrDone = !parWrValid | balAnd((0 until lanes).map(l => parWrSent(l) | !parWrLaneAct(l) | io.vrfWrite(l).req.ready))

    val parWrDrive = inParState | stateIs(sDone)
    for l <- 0 until lanes do
      io.vrfRead(l).req.valid := !io.flush & (parRdCanIssue & !parRdSent(l))
      io.vrfRead(l).req.bits.addr := parRdAddr
      io.vrfRead(l).resp.ready := stateIs(sIdle) | (inParState & parRdInFlight & !parRdGot(l))
      if l == 0 then
        io.vrfWrite(l).req.valid := !io.flush & ((parWrDrive & parWrValid & !parWrSent(l) & parWrLaneAct(l)) | directRedWrActive)
        io.vrfWrite(l).req.bits.addr := directRedWrActive.?(directRedAddr, parWrAddr)
        io.vrfWrite(l).req.bits.data := directRedWrActive.?(directRedData, parWrData(l))
        io.vrfWrite(l).req.bits.byteMask := directRedWrActive.?(0x0f.U(8), parWrMask(l))
      else
        io.vrfWrite(l).req.valid := !io.flush & (parWrDrive & parWrValid & !parWrSent(l) & parWrLaneAct(l))
        io.vrfWrite(l).req.bits.addr := parWrAddr
        io.vrfWrite(l).req.bits.data := parWrData(l)
        io.vrfWrite(l).req.bits.byteMask := parWrMask(l)

    val parIdxRdWant = Wire(Bool()); parIdxRdWant := false.B
    val parIdxRdAddr = Wire(UInt(addrBits)); parIdxRdAddr := 0.U(addrBits)
    val parIdxRdReqAll = Wire(Bool()); parIdxRdReqAll := false.B
    val parIdxRdFire = Wire(Bool()); parIdxRdFire := false.B
    val parIdxRdData = Seq.fill(lanes)(Wire(UInt(64)))
    for l <- 0 until lanes do parIdxRdData(l) := 0.U(64)
    io.vrfRead2.foreach { r2 =>
      val outCnt = gatherIdxOutCnt.get
      val inFlight = outCnt =/= 0.U(2)
      val sent = gatherIdxSent.get
      val got = gatherIdxGot.get
      val buf = gatherIdxRdBuf.get
      val respAll = inFlight & balAnd((0 until lanes).map(l => got(l) | r2(l).resp.valid))
      val fire = inParState & respAll
      val sentAny = balOr(sent)
      val gotAny = balOr(got)
      val canIss = inParState & parIdxRdWant &
        ((outCnt === 0.U(2)) |
          ((outCnt === 1.U(2)) & !sentAny & !gotAny) |
          ((outCnt === 2.U(2)) & fire & !sentAny & !gotAny))
      val reqAll = canIss & balAnd((0 until lanes).map(l => sent(l) | r2(l).req.ready))
      parIdxRdReqAll := reqAll
      parIdxRdFire := fire
      for l <- 0 until lanes do
        r2(l).req.valid := !io.flush & (canIss & !sent(l))
        r2(l).req.bits.addr := parIdxRdAddr
        r2(l).resp.ready := stateIs(sIdle) | (inParState & inFlight & !got(l))
        parIdxRdData(l) := got(l).?(buf(l), r2(l).resp.bits.data)
      when(inParState) {
        outCnt := ((outCnt + reqAll.?(1.U(2), 0.U(2))) - fire.?(1.U(2), 0.U(2))).asBits.bits(1, 0).asUInt
        when(reqAll) {
          for l <- 0 until lanes do sent(l) := false.B
        }.otherwise {
          for l <- 0 until lanes do when(r2(l).req.valid & r2(l).req.ready) { sent(l) := true.B }
        }
        when(fire) {
          for l <- 0 until lanes do got(l) := false.B
        }.otherwise {
          for l <- 0 until lanes do when(r2(l).resp.valid & r2(l).resp.ready) {
            got(l) := true.B
            buf(l) := r2(l).resp.bits.data
          }
        }
      }
    }

    when(inParState) {
      parRdOutCnt := ((parRdOutCnt + parRdReqAll.?(1.U(2), 0.U(2))) - parRdFire.?(1.U(2), 0.U(2))).asBits.bits(1, 0).asUInt
      when(parRdReqAll) {
        for l <- 0 until lanes do parRdSent(l) := false.B
      }.otherwise {
        when(parRdCanIssue) {
          for l <- 0 until lanes do
            when(io.vrfRead(l).req.valid & io.vrfRead(l).req.ready) { parRdSent(l) := true.B }
        }
      }
      when(parRdFire) {
        for l <- 0 until lanes do parRdGot(l) := false.B
      }.otherwise {
        when(parRdInFlight) {
          for l <- 0 until lanes do
            when(io.vrfRead(l).resp.valid & !parRdGot(l)) {
              parRdGot(l) := true.B
              parRdBuf(l) := io.vrfRead(l).resp.bits.data
            }
        }
      }
    }
    when(parWrDrive) {
      when(parWrValid) {
        for l <- 0 until lanes do
          when(io.vrfWrite(l).req.valid & io.vrfWrite(l).req.ready) {
            parWrSent(l) := true.B
            didWriteVrf := true.B
          }
      }
      when(parWrPush) {
        parWrValid := true.B
        parWrAddr := parWrPushAddr
        for l <- 0 until lanes do
          parWrData(l) := parWrPushData(l)
          parWrMask(l) := parWrPushMask(l)
          parWrLaneAct(l) := parWrPushMask(l) =/= 0.U(8)
          parWrSent(l) := false.B
      }.otherwise {
        when(parWrDone) {
          parWrValid := false.B
          for l <- 0 until lanes do parWrSent(l) := false.B
        }
      }
    }

    // FP reduction port tie-offs (FP reductions execute in VectorFp)
    io.fpRedReq.valid := false.B
    io.fpRedReq.bits.tag := 0.U(4)
    io.fpRedReq.bits.op := 0.U(6)
    io.fpRedReq.bits.sew := 0.U(2)
    io.fpRedReq.bits.frm := 0.U(3)
    io.readIdle := false.B
    io.fpRedReq.bits.widening := false.B
    io.fpRedReq.bits.narrowing := false.B
    io.fpRedReq.bits.masked := false.B
    io.fpRedReq.bits.vs1 := 0.U(64)
    io.fpRedReq.bits.vs2 := 0.U(64)
    io.fpRedReq.bits.vs2Hi := 0.U(64)
    io.fpRedReq.bits.vd := 0.U(64)
    io.fpRedReq.bits.mask := 0.U(4)
    io.fpRedReq.bits.elemActive := 0.U(4)
    io.fpRedReq.bits.byteMask := 0.U(8)
    io.fpRedReq.bits.byteMaskHi := 0.U(8)
    io.fpRedResp.ready := true.B

    // A cancelled read still owns its untagged response, including partial beats.
    def outstanding(port: Referable[VectorVrfReadPort])(using Block): Referable[Bool] =
      val count = RegInit(0.U(2))
      val sent = port.req.valid & port.req.ready
      val received = port.resp.valid & port.resp.ready
      val pending = count =/= 0.U(2)
      when(sent & !received) { count := (count + 1.U(2)).asBits.bits(1, 0).asUInt }
      when(!sent & received & pending) { count := (count - 1.U(2)).asBits.bits(1, 0).asUInt }
      pending
    val pendingReads = balOr((0 until lanes).flatMap { l =>
      Seq(outstanding(io.vrfRead(l))) ++ io.vrfRead2.map(r => outstanding(r(l)))
    })
    io.req.ready := (stateIs(sIdle) | (stateIs(sDone) & parWrDone & io.resp.ready)) & !io.flush & !pendingReads

    // Op classifications on latched reqBuf.op
    val op = reqBuf.op
    val isSlideUp = (op === VectorPermOp.VslideupVx.U(6)) | (op === VectorPermOp.VslideupVi.U(6))
    val isSlideDown = (op === VectorPermOp.VslidedownVx.U(6)) | (op === VectorPermOp.VslidedownVi.U(6))
    val isSlide1Up = op === VectorPermOp.Vslide1upVx.U(6)
    val isSlide1Down = op === VectorPermOp.Vslide1downVx.U(6)
    val isGatherScalar = (op === VectorPermOp.VrgatherVx.U(6)) | (op === VectorPermOp.VrgatherVi.U(6))
    val isSumRed = (op === VectorPermOp.Vredsum.U(6)) | (op === VectorPermOp.Vwredsumu.U(6)) | (op === VectorPermOp.Vwredsum.U(6))
    val isScalarRes = (op === VectorPermOp.Vcpop.U(6)) | (op === VectorPermOp.Vfirst.U(6)) | (op === VectorPermOp.VmvXS.U(6))

    val elemIdxLo = elemIdx.asBits.bits(vstartBits - 1, 0).asUInt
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
    // Dispatch from sIdle (and back-to-back from sDone)
    // =========================================================================
    def acceptDispatch()(using Block, Wire[UInt], Wire[SingleAccess]): Unit =
      val r = io.req.bits
      val rVlmax = computeVlmax(vlen, r.sew, r.lmul, vlBits)
      reqBuf :<= r
      vlmaxReg := rVlmax
      didWriteVrf := false.B
      beatIdx := 0.U(groupBeatBits)
      beatSub := 0.U(2)
      wordIdx := 0.U(vlenWordBits + 1)
      elemIdx := 0.U(vlBits)
      seenOne := false.B
      acc := 0.U(64)
      maskCount := 0.U(vlBits)
      for l <- 0 until lanes do
        rdSent(l) := false.B; rdGot(l) := false.B; wrSent(l) := false.B
        parRdSent(l) := false.B; parRdGot(l) := false.B; parWrSent(l) := false.B
      parMaskBeat := 0.U(maskBeatBits + 1)
      parRdBeat := 0.U(groupBeatBits + 1)
      parWrBeat := 0.U(groupBeatBits + 1)
      parRdIssuedAll := false.B
      parRdOutCnt := 0.U(2)
      parWrValid := false.B
      iotaPhase := false.B
      parTreeStep := 0.U(3)
      redIntraByte := false.B
      redStageValid := false.B
      redStageLast := false.B
      redWidenPipeValid := false.B
      redConsumedBeat := 0.U(groupBeatBits + 1)
      redInitLoaded := false.B
      redInitSent := false.B
      gatherIdxActive.foreach(_ := false.B)
      gatherIdxRdBeat.foreach(_ := 0.U(3))
      gatherIdxRecv.foreach(_ := 0.U(3))
      gatherIdxEvenIss.foreach(_ := 0.U(3))
      gatherIdxEvenRecv.foreach(_ := 0.U(3))
      gatherIdxOddIss.foreach(_ := 0.U(3))
      gatherIdxOddRecv.foreach(_ := 0.U(3))
      gatherIdxArrived.foreach(_ := 0.B(4))
      gatherIdxOutCnt.foreach(_ := 0.U(2))
      gatherIdxSent.foreach(_.foreach(_ := false.B))
      gatherIdxGot.foreach(_.foreach(_ := false.B))
      slidePipeValid := false.B
      slideCurBeat := 0.U(groupBeatBits + 1)
      compP0Valid := false.B
      compP1Valid := false.B
      compP1Head := false.B
      compP1Tail := false.B
      compP2Valid := false.B
      compPackFill := 0.U(dlenByteShift + 1)
      compRdDone := false.B
      compConsumed := 0.U(groupBeatBits + 1)
      for bi <- 0 until dlenBytes do compPackBuf(bi) := 0.U(8)
      gatherWinBase := 0.U(groupBeatBits + 1)
      gatherWinPass := 0.U(vlBits)
      gatherLoadCnt := 0.U(3)
      gatherLoadRecv := 0.U(3)
      gatherP1Valid := false.B
      gatherConsumed := 0.U(groupBeatBits + 1)

      when((r.vstart =/= 0.U(vstartBits)) | (r.op > VectorPermOp.Vwredsum.U(6))) {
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
          val rLastBeat = VectorPermPar.computeLastBeat(r.vl, r.sew, dlenByteShift, vlBits, groupBeatBits)
          parLastBeat := rLastBeat
          val rEmulRegs = Wire(UInt(4))
          rEmulRegs := 1.U(4)
          when(r.lmul === 1.U(3)) { rEmulRegs := 2.U(4) }
          when(r.lmul === 2.U(3)) { rEmulRegs := 4.U(4) }
          when(r.lmul === 3.U(3)) { rEmulRegs := 8.U(4) }
          val rGroupBeats = (if wordsShift == 0 then (0.B(groupBeatBits + 1 - 4) ## rEmulRegs.asBits).asUInt
            else (rEmulRegs.asBits ## 0.B(wordsShift)).asBits.bits(groupBeatBits, 0).asUInt)
          parGroupBeats := rGroupBeats

          val rWhole = (rop >= VectorPermOp.Vmv1r.U(6)) & (rop <= VectorPermOp.Vmv8r.U(6))
          val rMaskLog = rop <= VectorPermOp.Vmxnor.U(6)
          val rMaskPopFirst = (rop === VectorPermOp.Vcpop.U(6)) | (rop === VectorPermOp.Vfirst.U(6))
          val rMaskScan = (rop >= VectorPermOp.Vmsbf.U(6)) & (rop <= VectorPermOp.Vmsif.U(6))
          val rGatherSc = (rop === VectorPermOp.VrgatherVx.U(6)) | (rop === VectorPermOp.VrgatherVi.U(6))
          val rGatherPar = (rop === VectorPermOp.VrgatherVv.U(6)) |
            ((rop === VectorPermOp.Vrgatherei16Vv.U(6)) & (r.sew === 1.U(2)))
          val rIntRed = (rop >= VectorPermOp.Vredsum.U(6)) & (rop <= VectorPermOp.Vwredsum.U(6))
          val rDirectSum = ((rop === VectorPermOp.Vredsum.U(6)) | (rop === VectorPermOp.Vwredsumu.U(6)) | (rop === VectorPermOp.Vwredsum.U(6))) & !r.widening
          regDirectSum := rDirectSum
          redVs2Addr := baseLaneAddr(r.vs2)
          redInitPending := (if lanes >= 8 then !rDirectSum else true.B)
          val rRedDestSew = r.widening.?((r.sew + 1.U(2)).asBits.bits(1, 0).asUInt, r.sew)

          val slideUp = (rop === VectorPermOp.VslideupVx.U(6)) | (rop === VectorPermOp.VslideupVi.U(6))
          val slideDown = (rop === VectorPermOp.VslidedownVx.U(6)) | (rop === VectorPermOp.VslidedownVi.U(6))
          val slideByScalar = (rop === VectorPermOp.VslideupVx.U(6)) | (rop === VectorPermOp.VslidedownVx.U(6))
          val slideOneUp = rop === VectorPermOp.Vslide1upVx.U(6)
          val slideOneDown = rop === VectorPermOp.Vslide1downVx.U(6)
          val rIsSlide = slideUp | slideDown | slideOneUp | slideOneDown
          val rawOff = slideByScalar.?(r.scalar.asBits.bits(vlBits - 1, 0), 0.B(vlBits - 5) ## r.vs1.asBits).asUInt
          val rOffElem = (slideOneUp | slideOneDown).?(1.U(vlBits), rawOff)
          val rFitsHi = !slideByScalar | (r.scalar.asBits.bits(63, vlBits) === 0.B(64 - vlBits))
          val rSlideFits = (slideOneUp | slideOneDown) | (rFitsHi & (rOffElem < rVlmax))
          slideOffElem := rOffElem
          slideOffsetFits := rSlideFits
          val offExt = (0.B(3) ## rOffElem.asBits).asUInt
          val offBytes = VectorPermPar.muxTreeUInt(r.sew, Seq(
            offExt,
            (offExt.asBits.bits(vlBits + 1, 0) ## 0.B(1)).asUInt,
            (offExt.asBits.bits(vlBits, 0) ## 0.B(2)).asUInt,
            (offExt.asBits.bits(vlBits - 1, 0) ## 0.B(3)).asUInt
          ))
          val rByteShift = offBytes.asBits.bits(dlenByteShift - 1, 0).asUInt
          val rBeatDeltaRaw = offBytes.asBits.bits(vlBits + 2, dlenByteShift).asUInt
          val rBeatDelta =
            if rBeatDeltaRaw.width >= groupBeatBits + 1 then rBeatDeltaRaw.asBits.bits(groupBeatBits, 0).asUInt
            else (0.B(groupBeatBits + 1 - rBeatDeltaRaw.width) ## rBeatDeltaRaw.asBits).asUInt
          slideBeatDelta := rBeatDelta
          slideByteShift := rByteShift
          val rHasShift = rByteShift =/= 0.U(dlenByteShift)
          slideHasShift := rHasShift
          val rSbW = groupBeatBits + 2
          val rDeltaExt = (0.B(1) ## rBeatDelta.asBits).asUInt
          val rIsUp = slideUp | slideOneUp
          val rUpPrime = (0.U(rSbW) - rDeltaExt - 1.U(rSbW)).asBits.bits(rSbW - 1, 0).asUInt
          val rPrimeB = rIsUp.?(rUpPrime, rDeltaExt)
          val rUpInit = (0.U(rSbW) - rDeltaExt).asBits.bits(rSbW - 1, 0).asUInt
          val rDnInit = (rDeltaExt + rHasShift.?(1.U(rSbW), 0.U(rSbW))).asBits.bits(rSbW - 1, 0).asUInt
          val rInitB = rIsUp.?(rUpInit, rDnInit)
          def rSlideSafe(sb: Referable[UInt]): Referable[UInt] =
            val neg = sb.asBits.bit(rSbW - 1)
            val mag = sb.asBits.bits(rSbW - 2, 0).asUInt
            val bExt =
              if mag.width >= addrBits then mag.asBits.bits(addrBits - 1, 0).asUInt
              else (0.B(addrBits - mag.width) ## mag.asBits).asUInt
            val baseA = baseLaneAddr(r.vs2)
            (!neg & (mag < rGroupBeats)).?((baseA + bExt).asBits.bits(addrBits - 1, 0).asUInt, baseA)
          slidePrimeAddr := rSlideSafe(rPrimeB)
          slideReqBeat := rInitB
          slideReqAddr := rSlideSafe(rInitB)

          val preMaskV0Pop = rMaskPopFirst & (r.vs2 === 0.U(5))
          for w <- 0 until vlenWords do
            val rawW = r.v0Mask.asBits.bits(w * 64 + 63, w * 64)
            parMaskWords(w) := preMaskV0Pop.?((rawW & vlMask64(w.U(vlenWordBits), r.vl).asBits).asUInt, rawW.asUInt)

          val rIsVid = rop === VectorPermOp.Vid.U(6)
          val rIsViota = rop === VectorPermOp.Viota.U(6)
          val rIsComp = rop === VectorPermOp.VcompressVm.U(6)
          when(rIsComp & !rVlZero & (r.vs1 === 0.U(5))) {
            val b0Act = (0 until dlenBytes).map(k => (k.U(vlBits) < r.vl) & r.v0Mask.asBits.bit(k))
            val b0Bytes = VectorPermPar.elemToByteFlags(b0Act, r.sew, lanes)
            for b <- 0 until dlenBytes do compP0Keep(b) := b0Bytes(b)
            compP0Valid := true.B
          }
          regIsParMaskPop := rMaskPopFirst
          regIsParIota := rIsViota
          regIsParComp := rIsComp
          regIsParMaskLoad := rMaskPopFirst | rIsViota | rIsComp
          regIsParGen := rIsVid | rIsViota | rGatherSc
          regIsParSlide := rIsSlide
          regIsParGather := rGatherPar
          regIsGatherSc := rGatherSc
          regIsIntRed := rIntRed
          regIsWidenSgn := rop === VectorPermOp.Vwredsum.U(6)
          regRedDestSew := rRedDestSew

          val scalarMoveOut = rop === VectorPermOp.VmvXS.U(6)
          val scalarMoveIn = rop === VectorPermOp.VmvSX.U(6)
          val goWholeMask = rWhole | rMaskLog
          val goMaskPop = rMaskPopFirst & !rVlZero
          val goVid = rIsVid & !rVlZero
          val goViota = rIsViota & !rVlZero
          val goSlide = rIsSlide & !rVlZero
          val goComp = rIsComp & !rVlZero
          val goGatherPar = rGatherPar & !rVlZero
          val goIntRed = rIntRed & !rVlZero
          val goParDirect = goMaskPop | goVid | goViota | goSlide | goComp | goGatherPar | goIntRed
          val goMaskScan = rMaskScan & !rVlZero
          val goGatherSc = rGatherSc & !rVlZero
          val goSingleRd = scalarMoveOut | goGatherSc
          val goSingleWr = scalarMoveIn
          val goDone = rVlZero & !goWholeMask & !scalarMoveOut & !scalarMoveIn
          val goElem = (rop === VectorPermOp.Vrgatherei16Vv.U(6)) & (r.sew =/= 1.U(2)) & !rVlZero

          // Flat mutually exclusive next-state and parallel sub-state encoding (<= 5 LUT6)
          currentNext := (
            rWhole.?(sWhole.asBits, 0.B(stateBits)) |
            rMaskLog.?(sBeatRdReq.asBits, 0.B(stateBits)) |
            goParDirect.?(sParallel.asBits, 0.B(stateBits)) |
            goMaskScan.?(sMaskWordLoop.asBits, 0.B(stateBits)) |
            goSingleRd.?(sSingleRdReq.asBits, 0.B(stateBits)) |
            goSingleWr.?(sSingleWr.asBits, 0.B(stateBits)) |
            goDone.?(sDone.asBits, 0.B(stateBits)) |
            goElem.?(sElemLoop.asBits, 0.B(stateBits))
          ).asUInt

          val needMaskRd = (goMaskPop & (r.vs2 =/= 0.U(5))) | (goViota & (r.vs2 =/= 0.U(5))) | (goComp & (r.vs1 =/= 0.U(5)))
          val slideHasSh = rByteShift =/= 0.U(dlenByteShift)
          parState := (
            needMaskRd.?(pMaskLoad.asBits, 0.B(4)) |
            (goMaskPop & (r.vs2 === 0.U(5))).?(pMaskPop1.asBits, 0.B(4)) |
            goVid.?(pGenWr.asBits, 0.B(4)) |
            (goViota & (r.vs2 === 0.U(5))).?(pIotaPrep.asBits, 0.B(4)) |
            (goSlide & slideHasSh).?(pSlidePrime.asBits, 0.B(4)) |
            (goSlide & !slideHasSh).?(pSlideStream.asBits, 0.B(4)) |
            (goComp & (r.vs1 === 0.U(5))).?(pCompStream.asBits, 0.B(4)) |
            goGatherPar.?(pGatherLoad.asBits, 0.B(4)) |
            goIntRed.?(pRedStream.asBits, 0.B(4))
          ).asUInt
          parMaskAddr := baseLaneAddr(goComp.?(r.vs1, r.vs2))
          parMaskNext := (
            goMaskPop.?(pMaskPop1.asBits, 0.B(4)) |
            goViota.?(pIotaPrep.asBits, 0.B(4)) |
            goComp.?(pCompStream.asBits, 0.B(4))
          ).asUInt

          when(goGatherPar) {
            val gwb = if dlenBytes == 8 then 4.U(3)
              else VectorPermPar.muxTreeUInt(r.sew, (0 until 4).map(s => gatherWinBeatsForSew(s).U(3)))
            val gwbExt = (0.B(groupBeatBits + 1 - 3) ## gwb.asBits).asUInt
            val initCurLim = (rGroupBeats < gwbExt).?(rGroupBeats.asBits.bits(2, 0).asUInt, gwb)
            gatherWinBeats := gwb
            regUseDualGather := (if lanes >= 8 then (rGroupBeats <= gwbExt) & (rGroupBeats <= 4.U(groupBeatBits + 1)) & (rLastBeat <= 3.U(groupBeatBits)) else false.B)
            regGatherCurLim := initCurLim
            gatherSrcAddr := baseLaneAddr(r.vs2)
            gatherIdxAddr := baseLaneAddr(r.vs1)
            gatherSrcIssueDone := false.B
            gatherOddSrcAddr.foreach(_ := (baseLaneAddr(r.vs2) + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt)
            gatherOddIdxAddr.foreach(_ := (baseLaneAddr(r.vs1) + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt)
            gatherOddSrcDone.foreach(_ := initCurLim <= 1.U(3))
          }
          when(goWholeMask) {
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
          }
          val scalarIndex = rop === VectorPermOp.VrgatherVx.U(6)
          val gIdx = scalarIndex.?(r.scalar.asBits.bits(vlBits - 1, 0), 0.B(vlBits - 5) ## r.vs1.asBits)
          val gFits = !scalarIndex | (r.scalar.asBits.bits(63, vlBits) === 0.B(64 - vlBits))
          val gInRange = gFits & (gIdx.asUInt < rVlmax)
          val (gLn, gAd, gBo) = mapElemToVrf(r.vs2, gIdx.bits(vstartBits - 1, 0).asUInt, r.sew, lanes, lanesShift, wordsShift, addrBits, vstartBits)
          when(goGatherSc) { tempInRange := gInRange }
          when(goIntRed) {
            val idW = VectorPermPar.identityWord64(rop, rRedDestSew)
            for l <- 0 until lanes do redLaneAcc(l) := idW
          }
          val sAccess = summon[Wire[SingleAccess]]
          when(goSingleRd | goSingleWr) {
            sAccess.valid := true.B
            sAccess.lane := goGatherSc.?(gLn, 0.U(laneIdxBits))
            sAccess.addr := (
              scalarMoveOut.?(baseLaneAddr(r.vs2).asBits, 0.B(addrBits)) |
              scalarMoveIn.?(baseLaneAddr(r.vd).asBits, 0.B(addrBits)) |
              goGatherSc.?(gAd.asBits, 0.B(addrBits))
            ).asUInt
            sAccess.byteOff := goGatherSc.?(gBo, 0.U(3))
            sAccess.sew := r.sew
            sAccess.next := (
              scalarMoveOut.?(sVmvXSDone.asBits, 0.B(stateBits)) |
              scalarMoveIn.?(sDone.asBits, 0.B(stateBits)) |
              goGatherSc.?(sGatherScalarGot.asBits, 0.B(stateBits))
            ).asUInt
            sAccess.data := r.scalar
            sAccess.byteMask := sewByteMask(r.sew)
            sAccess.write := scalarMoveIn & !rVlZero
          }
        }

    inState(sIdle) {
      when(io.req.valid & io.req.ready) { acceptDispatch() }
    }

    // =========================================================================
    // Whole-register moves ignore VL and transfer every byte.
    // =========================================================================
    inState(sWhole) {
      parRdWant := parRdBeat < totalBeats
      parRdAddr := beatVs2Addr
      parRdAccept := parWrDone
      when(parRdReqAll) {
        parRdBeat := (parRdBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        beatVs2Addr := (beatVs2Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
      }
      when(parRdFire) {
        parWrPush := true.B
        parWrPushAddr := beatVdAddr
        for l <- 0 until lanes do
          parWrPushData(l) := parRdData(l)
          parWrPushMask(l) := 0xff.U(8)
        val next = (parWrBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        parWrBeat := next
        beatVdAddr := (beatVdAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
        when(next === totalBeats) { currentNext := sDone }
      }
    }

    // Mask-register logic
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
        io.vrfRead(l).req.valid := !io.flush & (!rdSent(l))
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
          beatByteMask(l) := bytes.asUInt
          beatWriteLane(l) := mask.asBits.bit(0)
      }
      val allGot = (0 until lanes).map(l => rdGot(l) | io.vrfRead(l).resp.valid).reduce(_ & _)
      when(allGot) {
        for l <- 0 until lanes do
          rdSent(l) := false.B
          rdGot(l) := false.B
          wrSent(l) := false.B
        when(beatSub < 2.U(2)) {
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
        io.vrfWrite(l).req.valid := !io.flush & (!wrSent(l) & beatWriteLane(l))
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
      val clampGather = regIsGatherSc & !tempInRange
      val effLane = clampGather.?(0.U(laneIdxBits), singleLane)
      val effAddr = clampGather.?(baseLaneAddr(reqBuf.vs2), singleAddr)
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else effLane === l.U(laneIdxBits)
        io.vrfRead(l).req.valid := !io.flush & (sel)
        io.vrfRead(l).req.bits.addr := effAddr
        when(sel & io.vrfRead(l).req.ready) { currentNext := sSingleRdWait }
    }

    inState(sSingleRdWait) {
      val clampGather = regIsGatherSc & !tempInRange
      val effLane = clampGather.?(0.U(laneIdxBits), singleLane)
      val lanesSelected = (0 until lanes).map(l => if lanes == 1 then true.B else effLane === l.U(laneIdxBits))
      val arrivals = lanesSelected.zipWithIndex.map { case (sel, l) =>
        io.vrfRead(l).resp.ready := sel
        sel & io.vrfRead(l).resp.valid
      }
      when(arrivals.reduce(_ | _)) {
        val data = lanesSelected.zipWithIndex.map { case (sel, l) =>
          sel.?(io.vrfRead(l).resp.bits.data.asBits, 0.B(64))
        }.reduce(_ | _).asUInt
        val ext = extractElem(data, singleByteOff, singleReadSew)
        singleRdWord := data
        singleRdElem := ext
        maskedWord := (data.asBits & activeWord.asBits).asUInt
        when(singleNextState === sVmvXSDone) {
          acc := sextElem(ext, reqBuf.sew)
          currentNext := sDone
        }.otherwise {
          currentNext := singleNextState
        }
      }
    }

    inState(sSingleWr) {
      when(!singleDoWrite) {
        currentNext := singleNextState
      }.otherwise {
        for l <- 0 until lanes do
          val sel = if lanes == 1 then true.B else singleLane === l.U(laneIdxBits)
          io.vrfWrite(l).req.valid := !io.flush & (sel)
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
    // Mask Word Scan: vmsbf.m, vmsof.m, vmsif.m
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
      val eff = maskedWord
      scannedWord := maskScan64(op, eff, seenOne)
      seenOne := seenOne | (eff =/= 0.U(64))
      startWordRead(reqBuf.vd, wordIdx, sMaskWordGotVd)
    }

    inState(sMaskWordGotVd) {
      val blended = ((scannedWord.asBits & activeWord.asBits) | (singleRdWord.asBits & ~activeWord.asBits)).asUInt
      val bmask = mask64ToByteMask(activeWord)
      val (ln, ad) = mapWordToVrf(reqBuf.vd, wordIdx, lanes, lanesShift, wordsShift, addrBits, vlenWordBits)
      issueSingleWrite(ln, ad, blended, bmask, bmask =/= 0.U(8), sMaskWordLoop)
      wordIdx := (wordIdx + 1.U(vlenWordBits + 1)).asBits.bits(vlenWordBits, 0).asUInt
    }

    // =========================================================================
    // Element Sequencer: vrgather scalar setup and vrgatherei16.vv (sew != 1)
    // =========================================================================
    inState(sGatherScalarGot) {
      gatherScalar := VectorPermPar.splat64(tempInRange.?(singleRdElem, 0.U(64)), reqBuf.sew)
      parState := pGenWr
      currentNext := sParallel
    }

    inState(sElemLoop) {
      when(elemIdx >= reqBuf.vl) {
        currentNext := sDone
      }.otherwise {
        startElemRead(reqBuf.vs1, elemIdxLo, 1.U(2), sGatherIdxGot, true.B)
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
      val wrData = tempInRange.?(singleRdElem, 0.U(64))
      startElemWrite(reqBuf.vd, elemIdxLo, reqBuf.sew, wrData, elemActive, sElemAdvance)
    }

    inState(sElemAdvance) {
      advanceElem := true.B
      currentNext := sElemLoop
    }

    // =========================================================================
    // Parallel Engines: Mask Pop/First, Iota/Vid/GatherSc, Int Red, Slides, Compress, GatherVV
    // =========================================================================
    def addBeatAddr(baseReg: Referable[UInt], beatOff: Referable[UInt])(using Block): Referable[UInt] =
      val bExt =
        if beatOff.width >= addrBits then beatOff.asBits.bits(addrBits - 1, 0).asUInt
        else (0.B(addrBits - beatOff.width) ## beatOff.asBits).asUInt
      (baseLaneAddr(baseReg) + bExt).asBits.bits(addrBits - 1, 0).asUInt

    def slideSafeAddr(signedBeat: Referable[UInt])(using Block): Referable[UInt] =
      val w = signedBeat.width
      val neg = signedBeat.asBits.bit(w - 1)
      val mag = signedBeat.asBits.bits(w - 2, 0).asUInt
      val inGrp = !neg & (mag < parGroupBeats)
      inGrp.?(addBeatAddr(reqBuf.vs2, mag), baseLaneAddr(reqBuf.vs2))

    inState(sParallel) {
      val parLastExt = (0.B(1) ## parLastBeat.asBits).asUInt

      // Shared beat-active and mask extraction (1 instance reused across all parallel ops)
      val compNextBeat = (parRdBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits - 1, 0).asUInt
      val compPrepBeat = compP0Valid.?(compNextBeat, 0.U(groupBeatBits))
      val sharedBeat = (
        (parState === pIotaPrep).?(parWrBeat.asBits.bits(groupBeatBits - 1, 0), 0.B(groupBeatBits)) |
        (parState === pGenWr).?(parWrBeat.asBits.bits(groupBeatBits - 1, 0), 0.B(groupBeatBits)) |
        (parState === pRedStream).?(redConsumedBeat.asBits.bits(groupBeatBits - 1, 0), 0.B(groupBeatBits)) |
        (parState === pSlideStream).?(slidePipeBeat.asBits, 0.B(groupBeatBits)) |
        (parState === pCompStream).?(compPrepBeat.asBits, 0.B(groupBeatBits)) |
        (parState === pGatherStream).?(gatherConsumed.asBits.bits(groupBeatBits - 1, 0), 0.B(groupBeatBits))
      ).asUInt
      val sharedBeatAct = VectorPermPar.computeBeatActive(lanes, vlBits, groupBeatBits, sharedBeat, reqBuf.sew, reqBuf.vl)
      val sharedV0M = VectorPermPar.extractBeatMask(vlen, lanes, reqBuf.v0Mask, sharedBeat, reqBuf.sew, groupBeatBits)
      val sharedSrcM = VectorPermPar.extractBeatMask(vlen, lanes, parMaskFull, sharedBeat, reqBuf.sew, groupBeatBits)
      val sharedActiveEn = (0 until dlenBytes).map(i => sharedBeatAct(i) & (!reqBuf.masked | sharedV0M(i)))
      val sharedActiveBytes = VectorPermPar.elemToByteFlags(sharedActiveEn, reqBuf.sew, lanes)

      // Shared prefix-sum driven exclusively by registered bits (<= 7 LUT6)
      val compElemKeep = (0 until dlenBytes).map(i => sharedBeatAct(i) & sharedSrcM(i))
      val compByteKeep = VectorPermPar.elemToByteFlags(compElemKeep, reqBuf.sew, lanes)
      val prefixIn = (0 until dlenBytes).map(i => regIsParIota.?(iotaEffMReg(i), compP0Keep(i)))
      val (sharedRanks, sharedPop) = VectorPermPar.prefixSumBits(prefixIn)

      // Shared per-lane integer reduction units (reused across stream, tree, intra, and init fold)
      val directSum = regDirectSum
      val redUnitSew = (parState === pRedStream).?(reqBuf.sew, regRedDestSew)
      val redOpA = (0 until lanes).map { l =>
        val a = Wire(UInt(64))
        a := redLaneAcc(l)
        if l == 0 then
          when(parState === pRedFoldInit) { a := acc }
        if lanes > 1 && l < lanes / 2 then
          when(parState === pRedTree) { a := redLaneAcc(2 * l) }
        a
      }
      val redOpB = (0 until lanes).map { l =>
        val b = Wire(UInt(64))
        b := redStageWord(l)
        if l == 0 then
          val hi32 = (0.B(32) ## redLaneAcc(0).asBits.bits(63, 32)).asUInt
          val hi16 = (0.B(48) ## redLaneAcc(0).asBits.bits(31, 16)).asUInt
          val hi8 = (0.B(56) ## redLaneAcc(0).asBits.bits(15, 8)).asUInt
          when(parState === pRedIntra1) { b := hi32 }
          when(parState === pRedIntra2) { b := redIntraByte.?(hi8, hi16) }
          when(parState === pRedFoldInit) { b := redLaneAcc(0) }
        if lanes > 1 && l < lanes / 2 then
          when(parState === pRedTree) { b := redLaneAcc(2 * l + 1) }
        b
      }
      val redUnitOut = (0 until lanes).map(l => VectorPermPar.segReduce64(op, redUnitSew, redOpA(l), redOpB(l)))
      val redUnitWrEn = Seq.fill(lanes)(Wire(Bool()))
      val redAltWrEn = Seq.fill(lanes)(Wire(Bool()))
      val redAltWrVal = Seq.fill(lanes)(Wire(UInt(64)))
      for l <- 0 until lanes do
        redUnitWrEn(l) := false.B
        redAltWrEn(l) := false.B
        redAltWrVal(l) := 0.U(64)
      val parNextTable = Seq.fill(16)(Wire(UInt(4)))
      val parRdAddrTable = Seq.fill(16)(Wire(UInt(addrBits)))
      val parWrPushTable = Seq.fill(16)(Wire(Bool()))
      val parWrAddrTable = Seq.fill(16)(Wire(UInt(addrBits)))
      val parWrDataTable = Seq.fill(lanes)(Seq.fill(16)(Wire(UInt(64))))
      val parWrMaskTable = Seq.fill(lanes)(Seq.fill(16)(Wire(UInt(8))))
      for i <- 0 until 16 do
        parNextTable(i) := parState
        parRdAddrTable(i) := 0.U(addrBits)
        parWrPushTable(i) := false.B
        parWrAddrTable(i) := 0.U(addrBits)
        for l <- 0 until lanes do
          parWrDataTable(l)(i) := 0.U(64)
          parWrMaskTable(l)(i) := 0.U(8)

      when(regIsParMaskLoad & (parState === pMaskLoad)) {
        parRdWant := parMaskBeat < nMaskBeats.U(maskBeatBits + 1)
        parRdAddrTable(0) := parMaskAddr
        parRdAccept := true.B
        when(parRdReqAll) {
          parMaskBeat := (parMaskBeat + 1.U(maskBeatBits + 1)).asBits.bits(maskBeatBits, 0).asUInt
          parMaskAddr := (parMaskAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
        }
        when(parRdFire) {
          val wrLo = parWrBeat.asBits.bits(maskBeatBits - 1, 0).asUInt
          val maskedLoad = (0 until lanes).map { l =>
            val wIdx =
              if nMaskBeats == 1 then l.U(vlenWordBits)
              else if lanes == 1 then wrLo.asBits.bits(vlenWordBits - 1, 0).asUInt
              else (wrLo.asBits ## l.U(lanesShift).asBits).asUInt
            val v0W =
              if nMaskBeats == 1 then reqBuf.v0Mask.asBits.bits(l * 64 + 63, l * 64).asUInt
              else VectorPermPar.muxTreeUInt(wrLo, (0 until nMaskBeats).map(b =>
                reqBuf.v0Mask.asBits.bits((b * lanes + l) * 64 + 63, (b * lanes + l) * 64).asUInt))
            val vlW = vlMask64(wIdx, reqBuf.vl)
            val mW = (parRdData(l).asBits & vlW.asBits & reqBuf.masked.?(v0W.asBits, AllOnes64.B(64))).asUInt
            regIsParMaskPop.?(mW, parRdData(l))
          }
          for mb <- 0 until nMaskBeats do
            when(parWrBeat === mb.U(groupBeatBits + 1)) {
              for l <- 0 until lanes do parMaskWords(mb * lanes + l) := maskedLoad(l)
            }
          val nextW = (parWrBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
          when(nextW >= nMaskBeats.U(groupBeatBits + 1)) {
            parMaskBeat := 0.U(maskBeatBits + 1)
            parWrBeat := 0.U(groupBeatBits + 1)
            parNextTable(0) := parMaskNext
          }.otherwise {
            parWrBeat := nextW
          }
        }
      }

      when(regIsParMaskPop & (parState === pMaskPop1)) {
        val mbLo = parMaskBeat.asBits.bits(maskBeatBits - 1, 0).asUInt
        val lanePops = scala.collection.mutable.ArrayBuffer.empty[Referable[UInt]]
        val laneAny = scala.collection.mutable.ArrayBuffer.empty[Referable[Bool]]
        val laneCtz = scala.collection.mutable.ArrayBuffer.empty[Referable[UInt]]
        for l <- 0 until lanes do
          val eff =
            if nMaskBeats == 1 then parMaskWords(l)
            else VectorPermPar.muxTreeUInt(mbLo, (0 until nMaskBeats).map(b => parMaskWords(b * lanes + l)))
          val pops = popcount64(eff).map(c => (0.B(2) ## c.asBits).asUInt)
          val s01 = (pops(0) + pops(1)).asBits.bits(6, 0).asUInt
          val s23 = (pops(2) + pops(3)).asBits.bits(6, 0).asUInt
          val lp = (s01 + s23).asBits.bits(6, 0).asUInt
          parPopLanes(l) := lp
          parFirstAny(l) := eff =/= 0.U(64)
          parFirstCtz(l) := ctz64(eff)
        parNextTable(1) := pMaskPop2
      }

      when(regIsParMaskPop & (parState === pMaskPop2)) {
        val beatSum = if lanes == 8 then VectorPermPar.sum8x7(parPopLanes, vlBits)
        else
          var sumTree: Seq[Referable[UInt]] = parPopLanes.map(c => (0.B(vlBits - 7) ## c.asBits).asUInt)
          while sumTree.size > 1 do
            sumTree = sumTree.grouped(2).map(g =>
              if g.size == 2 then (g(0) + g(1)).asBits.bits(vlBits - 1, 0).asUInt else g(0)
            ).toSeq
          sumTree.head
        maskCount := (maskCount + beatSum).asBits.bits(vlBits - 1, 0).asUInt
        val anyLane = parFirstAny.map[Referable[Bool]](x => x).reduce(_ | _)
        val mbLo = parMaskBeat.asBits.bits(maskBeatBits - 1, 0).asUInt
        val firstWordCtz = Wire(UInt(vstartBits))
        firstWordCtz := 0.U(vstartBits)
        for l <- (lanes - 1) to 0 by -1 do
          val wIdx =
            if nMaskBeats == 1 then l.U(vlenWordBits)
            else if lanes == 1 then mbLo.asBits.bits(vlenWordBits - 1, 0).asUInt
            else (mbLo.asBits ## l.U(lanesShift).asBits).asUInt
          when(parFirstAny(l)) { firstWordCtz := (wIdx.asBits ## parFirstCtz(l).asBits).asUInt }
        when(!seenOne & anyLane) {
          seenOne := true.B
          firstIndex := firstWordCtz
        }
        val nextMb = (parMaskBeat + 1.U(maskBeatBits + 1)).asBits.bits(maskBeatBits, 0).asUInt
        when(nextMb >= nMaskBeats.U(maskBeatBits + 1)) {
          currentNext := sDone
        }.otherwise {
          parMaskBeat := nextMb
          parNextTable(2) := pMaskPop1
        }
      }

      when(regIsParIota & (parState === pIotaPrep)) {
        when(!iotaPhase) {
          for i <- 0 until dlenBytes do
            iotaEffMReg(i) := sharedActiveEn(i) & sharedSrcM(i)
            iotaBeatActive(i) := sharedActiveEn(i)
          iotaPhase := true.B
        }.otherwise {
          for i <- 0 until dlenBytes do iotaRanks(i) := sharedRanks(i)
          iotaPop := sharedPop
          iotaPhase := false.B
          parNextTable(3) := pGenWr
        }
      }

      when(regIsParGen & (parState === pGenWr)) {
        when(parWrDone) {
          when(parWrBeat > parLastExt) {
            currentNext := sDone
          }.otherwise {
            val bIdx = parWrBeat.asBits.bits(groupBeatBits - 1, 0).asUInt
            val iotaBytes = VectorPermPar.elemToByteFlags(iotaBeatActive, reqBuf.sew, lanes)
            val byteEn = (0 until dlenBytes).map(b => regIsParIota.?(iotaBytes(b), sharedActiveBytes(b)))
            val laneMasks = VectorPermPar.byteFlagsToLaneMasks(byteEn, lanes)
            val iotaVals = (0 until dlenBytes).map { i =>
              val rExt = (0.B(vlBits - (dlenByteShift + 1)) ## iotaRanks(i).asBits).asUInt
              (maskCount + rExt).asBits.bits(vlBits - 1, 0).asUInt
            }
            val iotaWords = VectorPermPar.packIotaWords(iotaVals, reqBuf.sew, lanes, vlBits)
            parWrPushTable(4) := true.B
            parWrAddrTable(4) := addBeatAddr(reqBuf.vd, bIdx)
            for l <- 0 until lanes do
              val vidW = VectorPermPar.vidLaneWord(bIdx, l, reqBuf.sew, lanes, groupBeatBits)
              parWrDataTable(l)(4) := regIsParIota.?(iotaWords(l), isGatherScalar.?(gatherScalar, vidW))
              parWrMaskTable(l)(4) := laneMasks(l)
            val nextWr = (parWrBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
            parWrBeat := nextWr
            when(regIsParIota) {
              val popExt = (0.B(vlBits - (dlenByteShift + 1)) ## iotaPop.asBits).asUInt
              maskCount := (maskCount + popExt).asBits.bits(vlBits - 1, 0).asUInt
              when(nextWr <= parLastExt) { parNextTable(4) := pIotaPrep }
            }
          }
        }
      }

      when(regIsIntRed & (parState === pRedStream)) {
        val dualRedInit = if lanes >= 8 then directSum else false.B
        val lastRedRd = (parLastExt + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        val isInitRd = redInitPending
        parRdWant := dualRedInit.?(parRdBeat <= parLastExt, parRdBeat <= lastRedRd)
        parRdAddrTable(5) := isInitRd.?(baseLaneAddr(reqBuf.vs1), redVs2Addr)
        parRdAccept := true.B
        when(parRdReqAll) {
          parRdBeat := (parRdBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
          when(isInitRd) {
            redInitPending := false.B
          }.otherwise {
            redVs2Addr := (redVs2Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          }
        }
        if lanes >= 8 then
          when(dualRedInit) {
            parIdxRdWant := !redInitSent & !redInitLoaded
            parIdxRdAddr := baseLaneAddr(reqBuf.vs1)
            when(parIdxRdReqAll) { redInitSent := true.B }
            when(parIdxRdFire) {
              acc := maskToSew(parIdxRdData(0), regRedDestSew)
              redInitLoaded := true.B
            }
          }
        val initReadyNow = redInitLoaded | (dualRedInit & parIdxRdFire)
        when(redWidenPipeValid) {
          for l <- 0 until lanes do
            redAltWrEn(l) := true.B
            redAltWrVal(l) := VectorPermPar.segAdd64(redLaneAcc(l), redWidenPipe(l), regRedDestSew)
        }
        val directSum32 = if lanes == 8 then directSum & (reqBuf.sew === 2.U(2)) else false.B
        val foldSum32Last = directSum32 & redStageLast
        when(redStageValid) {
          for l <- 0 until lanes do
            when(reqBuf.widening) {
              redWidenPipe(l) := VectorPermPar.widenPairSum64(redStageWord(l), reqBuf.sew, regIsWidenSgn)
            }.otherwise {
              if lanes == 8 then
                when(foldSum32Last) {
                  if l < 2 then
                    val base = l * 4
                    val s32 = VectorPermPar.add12_32_ks(
                      (0 until 4).flatMap(k => Seq(
                        redLaneAcc(base + k).asBits.bits(31, 0).asUInt,
                        redStageWord(base + k).asBits.bits(31, 0).asUInt,
                        redStageWord(base + k).asBits.bits(63, 32).asUInt)))
                    redAltWrEn(l) := true.B
                    redAltWrVal(l) := (0.B(32) ## s32.asBits).asUInt
                }.otherwise {
                  when(directSum32) {
                    val s32 = VectorPermPar.add3_32_ks(
                      redLaneAcc(l).asBits.bits(31, 0).asUInt,
                      redStageWord(l).asBits.bits(31, 0).asUInt,
                      redStageWord(l).asBits.bits(63, 32).asUInt)
                    redAltWrEn(l) := true.B
                    redAltWrVal(l) := (0.B(32) ## s32.asBits).asUInt
                  }.otherwise {
                    redUnitWrEn(l) := true.B
                  }
                }
              else redUnitWrEn(l) := true.B
            }
          redWidenPipeValid := reqBuf.widening
        }.otherwise {
          redWidenPipeValid := false.B
        }
        when(parRdFire) {
          when(!dualRedInit & !redInitLoaded) {
            acc := maskToSew(parRdData(0), regRedDestSew)
            redInitLoaded := true.B
            redStageValid := false.B
            redStageLast := false.B
          }.otherwise {
            val idW = VectorPermPar.identityWord64(op, reqBuf.sew)
            for l <- 0 until lanes do
              redStageWord(l) := VectorPermPar.maskWordWithIdentity(parRdData(l), idW, sharedActiveBytes.slice(l * 8, l * 8 + 8))
            redStageValid := true.B
            redStageLast := redConsumedBeat === parLastExt
            redConsumedBeat := (redConsumedBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
          }
        }.otherwise {
          redStageValid := false.B
          redStageLast := false.B
        }
        when(initReadyNow & (redConsumedBeat > parLastExt) & !parRdInFlight & !parRdFire &
            ((!redStageValid & !redWidenPipeValid) | (redStageValid & !reqBuf.widening & !redWidenPipeValid))) {
          parTreeStep := 0.U(3)
          parNextTable(5) := (if lanes == 1 then (regRedDestSew === 3.U(2)).?(pRedFoldInit, pRedIntra1) else pRedTree)
        }
      }

      when(regIsIntRed & (parState === pRedTree)) {
        if lanes == 8 then
          val sum3 = VectorPermPar.add3_32_ks(
            redLaneAcc(0).asBits.bits(31, 0).asUInt,
            redLaneAcc(1).asBits.bits(31, 0).asUInt,
            acc.asBits.bits(31, 0).asUInt)
          val sum5 = VectorPermPar.add5_32_ks(
            (0 until 4).map(l => redLaneAcc(l).asBits.bits(31, 0).asUInt) :+
            acc.asBits.bits(31, 0).asUInt)
          val dAddr = baseLaneAddr(reqBuf.vd)
          val dWord3 = (0.B(32) ## sum3.asBits).asUInt
          val dWord5 = (0.B(32) ## sum5.asBits).asUInt
          parWrAddrTable(6) := dAddr
          parWrDataTable(0)(6) := directSum.?(dWord3, dWord5)
          parWrMaskTable(0)(6) := 0x0f.U(8)
          when(directSum & (regRedDestSew === 2.U(2))) {
            directRedWrActive := !parWrValid
            directRedAddr := dAddr
            directRedData := dWord3
            when(!parWrValid & io.vrfWrite(0).req.ready) {
              didWriteVrf := true.B
              directRedDone := true.B
              currentNext := io.resp.ready.?(sIdle, sResp)
            }.otherwise {
              parWrPushTable(6) := true.B
              currentNext := sDone
            }
          }.otherwise {
          when(isSumRed & (regRedDestSew === 2.U(2))) {
            when(parTreeStep === 0.U(3)) {
              for k <- 0 until 4 do
                val s32 = VectorPermPar.add4_32_ks(
                  redLaneAcc(2 * k).asBits.bits(31, 0).asUInt,
                  redLaneAcc(2 * k).asBits.bits(63, 32).asUInt,
                  redLaneAcc(2 * k + 1).asBits.bits(31, 0).asUInt,
                  redLaneAcc(2 * k + 1).asBits.bits(63, 32).asUInt)
                redAltWrEn(k) := true.B
                redAltWrVal(k) := (0.B(32) ## s32.asBits).asUInt
              parTreeStep := 1.U(3)
            }.otherwise {
              parWrPushTable(6) := true.B
              currentNext := sDone
            }
          }.otherwise {
            when(parTreeStep === 0.U(3)) {
              for k <- 0 until 4 do redUnitWrEn(k) := true.B
              parTreeStep := 1.U(3)
            }.otherwise {
              when(parTreeStep === 1.U(3)) {
                for k <- 0 until 2 do redUnitWrEn(k) := true.B
                parTreeStep := 2.U(3)
              }.otherwise {
                redUnitWrEn(0) := true.B
                parNextTable(6) := (regRedDestSew === 3.U(2)).?(pRedFoldInit, pRedIntra1)
              }
            }
          }
          }
        else if lanes > 1 then
          for step <- 0 until lanesShift do
            when(parTreeStep === step.U(3)) {
              for k <- 0 until (lanes >> (step + 1)) do redUnitWrEn(k) := true.B
            }
          when(parTreeStep === (lanesShift - 1).U(3)) {
            parNextTable(6) := (regRedDestSew === 3.U(2)).?(pRedFoldInit, pRedIntra1)
          }.otherwise {
            parTreeStep := (parTreeStep + 1.U(3)).asBits.bits(2, 0).asUInt
          }
        else parNextTable(6) := (regRedDestSew === 3.U(2)).?(pRedFoldInit, pRedIntra1)
      }

      when(regIsIntRed & (parState === pRedIntra1)) {
        when(isSumRed & (regRedDestSew === 2.U(2))) {
          val f32 = VectorPermPar.add5_32_ks(
            redLaneAcc(0).asBits.bits(31, 0).asUInt, redLaneAcc(0).asBits.bits(63, 32).asUInt,
            acc.asBits.bits(31, 0).asUInt, 0.U(32), 0.U(32))
          parWrPushTable(7) := true.B
          parWrAddrTable(7) := baseLaneAddr(reqBuf.vd)
          parWrDataTable(0)(7) := (0.B(32) ## f32.asBits).asUInt
          parWrMaskTable(0)(7) := 0x0f.U(8)
          currentNext := sDone
        }.otherwise {
          redUnitWrEn(0) := true.B
          redIntraByte := false.B
          parNextTable(7) := (regRedDestSew <= 1.U(2)).?(pRedIntra2, pRedFoldInit)
        }
      }

      when(regIsIntRed & (parState === pRedIntra2)) {
        redUnitWrEn(0) := true.B
        when((regRedDestSew === 0.U(2)) & !redIntraByte) {
          redIntraByte := true.B
        }.otherwise {
          redIntraByte := false.B
          parNextTable(8) := pRedFoldInit
        }
      }

      for l <- 0 until lanes do
        when(redUnitWrEn(l) | redAltWrEn(l)) {
          redLaneAcc(l) := redAltWrEn(l).?(redAltWrVal(l), redUnitOut(l))
        }

      when(regIsIntRed & (parState === pRedFoldInit)) {
        when(!redIntraByte) {
          redUnitWrEn(0) := true.B
          redIntraByte := true.B
        }.otherwise {
          redIntraByte := false.B
          val finalVal = maskToSew(redLaneAcc(0), regRedDestSew)
          parWrPushTable(9) := true.B
          parWrAddrTable(9) := baseLaneAddr(reqBuf.vd)
          parWrDataTable(0)(9) := finalVal
          parWrMaskTable(0)(9) := sewByteMask(regRedDestSew)
          currentNext := sDone
        }
      }

      when(regIsParSlide & (parState === pSlidePrime)) {
        parRdWant := !parRdIssuedAll
        parRdAddrTable(10) := slidePrimeAddr
        parRdAccept := true.B
        when(parRdReqAll) { parRdIssuedAll := true.B }
        when(parRdFire) {
          for l <- 0 until lanes do slidePrev(l) := parRdData(l)
          parRdIssuedAll := false.B
          parNextTable(10) := pSlideStream
        }
      }

      when(regIsParSlide & (parState === pSlideStream)) {
        val sbW = groupBeatBits + 2
        val pipeReady = !slidePipeValid | parWrDone
        val hasShift = slideHasShift
        parRdAccept := pipeReady
        parRdWant := parRdBeat <= parLastExt
        parRdAddrTable(11) := slideReqAddr
        when(parRdReqAll) {
          val nextSlideB = (slideReqBeat + 1.U(sbW)).asBits.bits(sbW - 1, 0).asUInt
          slideReqBeat := nextSlideB
          slideReqAddr := slideSafeAddr(nextSlideB)
          parRdBeat := (parRdBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        }
        when(parRdFire) {
          slidePipeValid := true.B
          slidePipeBeat := slideCurBeat.asBits.bits(groupBeatBits - 1, 0).asUInt
          for l <- 0 until lanes do
            slidePipeLo(l) := hasShift.?(slidePrev(l), parRdData(l))
            slidePipeHi(l) := hasShift.?(parRdData(l), 0.U(64))
            slidePrev(l) := parRdData(l)
          slideCurBeat := (slideCurBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        }.otherwise {
          when(slidePipeValid & parWrDone) { slidePipeValid := false.B }
        }
        when(slidePipeValid & parWrDone) {
          val rotUp = (0.U(dlenByteShift) - slideByteShift).asBits.bits(dlenByteShift - 1, 0).asUInt
          val rot = ((isSlideUp | isSlide1Up) & hasShift).?(rotUp, slideByteShift)
          val loBytes = VectorPermPar.laneWordsToBytes(slidePipeLo)
          val hiBytes = VectorPermPar.laneWordsToBytes(slidePipeHi)
          val shifted = VectorPermPar.byteFunnelShift(loBytes, hiBytes, rot)
          val vlMinus1 = (reqBuf.vl - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
          val bExt = (0.B(vlBits - groupBeatBits) ## slidePipeBeat.asBits).asUInt
          val elemBase = VectorPermPar.muxTreeUInt(reqBuf.sew, Seq(
            (bExt.asBits.bits(vlBits - dlenByteShift - 1, 0) ## 0.B(dlenByteShift)).asUInt,
            (bExt.asBits.bits(vlBits - dlenByteShift, 0) ## 0.B(dlenByteShift - 1)).asUInt,
            (bExt.asBits.bits(vlBits - dlenByteShift + 1, 0) ## 0.B(dlenByteShift - 2)).asUInt,
            (bExt.asBits.bits(vlBits - dlenByteShift + 2, 0) ## 0.B(dlenByteShift - 3)).asUInt
          ))
          val scSplatBytes = VectorPermPar.laneWordsToBytes(Seq.fill(lanes)(VectorPermPar.splat64(reqBuf.scalar, reqBuf.sew)))
          val elemWrEn = Wire(Vec(dlenBytes, Bool()))
          val elemZero = Wire(Vec(dlenBytes, Bool()))
          val elemUseSc = Wire(Vec(dlenBytes, Bool()))
          for i <- 0 until dlenBytes do
            val dElem = (elemBase + i.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
            val dPlusOff = ((0.B(1) ## dElem.asBits).asUInt + (0.B(1) ## slideOffElem.asBits).asUInt).asBits.bits(vlBits, 0).asUInt
            val upIn = slideOffsetFits & (dElem >= slideOffElem)
            val dnIn = slideOffsetFits & (dPlusOff < (0.B(1) ## vlmaxReg.asBits).asUInt)
            val act = sharedActiveEn(i)
            val s1UpSlot = isSlide1Up & (dElem === 0.U(vlBits))
            val s1DnSlot = isSlide1Down & (dElem === vlMinus1)
            elemWrEn.ref(i) := isSlideUp.?(act & upIn, act)
            elemZero.ref(i) := isSlideDown & !dnIn
            elemUseSc.ref(i) := s1UpSlot | s1DnSlot
          val byteWrEn = VectorPermPar.elemToByteFlags((0 until dlenBytes).map(i => elemWrEn.ref(i)), reqBuf.sew, lanes)
          val byteZero = VectorPermPar.elemToByteFlags((0 until dlenBytes).map(i => elemZero.ref(i)), reqBuf.sew, lanes)
          val byteUseSc = VectorPermPar.elemToByteFlags((0 until dlenBytes).map(i => elemUseSc.ref(i)), reqBuf.sew, lanes)
          val outBytes = (0 until dlenBytes).map { b =>
            byteUseSc(b).?(scSplatBytes(b), byteZero(b).?(0.U(8), shifted(b)))
          }
          val outWords = VectorPermPar.bytesToLaneWords(outBytes, lanes)
          val outMasks = VectorPermPar.byteFlagsToLaneMasks(byteWrEn, lanes)
          parWrPushTable(11) := true.B
          parWrAddrTable(11) := addBeatAddr(reqBuf.vd, slidePipeBeat)
          for l <- 0 until lanes do
            parWrDataTable(l)(11) := outWords(l)
            parWrMaskTable(l)(11) := outMasks(l)
        }
        when((slideCurBeat > parLastExt) & !parRdInFlight & !slidePipeValid & parWrDone) {
          currentNext := sDone
        }
      }

      when(regIsParComp & (parState === pCompStream)) {
        val p2Ready = !compP2Valid | parWrDone
        parRdAccept := p2Ready
        parRdWant := (parRdBeat <= parLastExt) & compP0Valid
        parRdAddrTable(12) := redVs2Addr
        when(!compP0Valid) {
          for b <- 0 until dlenBytes do compP0Keep(b) := compByteKeep(b)
          compP0Valid := true.B
        }
        when(parRdReqAll) {
          for s <- 0 until 2 do
            when(compP1Tail === (s == 1).B) {
              compP1KBytes(s) := sharedPop
              for b <- 0 until dlenBytes do
                compP1Valids(s)(b) := compP0Keep(b)
                compP1Shifts(s)(b) := (b.U(dlenByteShift + 1) - sharedRanks(b)).asBits.bits(dlenByteShift - 1, 0).asUInt
            }
          compP1Tail := !compP1Tail
          for b <- 0 until dlenBytes do compP0Keep(b) := compByteKeep(b)
          parRdBeat := (parRdBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
          redVs2Addr := (redVs2Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
        }
        when(parRdFire) {
          val inBytes = VectorPermPar.laneWordsToBytes(parRdData)
          val curValids = (0 until dlenBytes).map(b => compP1Head.?(compP1Valids(1)(b), compP1Valids(0)(b)))
          val curShifts = (0 until dlenBytes).map(b => compP1Head.?(compP1Shifts(1)(b), compP1Shifts(0)(b)))
          val curKBytes = compP1Head.?(compP1KBytes(1), compP1KBytes(0))
          val (lpB, lpV, _) = VectorPermPar.leftPackStages(inBytes, curValids, curShifts, 0, dlenByteShift)
          compP2Valid := true.B
          compP2KBytes := curKBytes
          for b <- 0 until dlenBytes do compP2Bytes(b) := lpV(b).?(lpB(b), 0.U(8))
          compP1Head := !compP1Head
          compConsumed := (compConsumed + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        }.otherwise {
          when(compP2Valid & parWrDone) { compP2Valid := false.B }
        }
        when(compP2Valid & parWrDone) {
          val (loB, hiB) = VectorPermPar.byteBarrelShiftLeft2B(compP2Bytes, compPackFill.asBits.bits(dlenByteShift - 1, 0).asUInt)
          val merged = (0 until dlenBytes).map(b => (compPackBuf(b).asBits | loB(b).asBits).asUInt)
          val fillExt = (0.B(1) ## compPackFill.asBits).asUInt
          val kExt = (0.B(1) ## compP2KBytes.asBits).asUInt
          val sumFill = (fillExt + kExt).asBits.bits(dlenByteShift + 1, 0).asUInt
          val full = sumFill >= dlenBytes.U(dlenByteShift + 2)
          val lastBeat = (compConsumed > parLastExt) & !parRdInFlight
          val remFill = (sumFill - dlenBytes.U(dlenByteShift + 2)).asBits.bits(dlenByteShift, 0).asUInt
          val compOutWords = VectorPermPar.bytesToLaneWords(merged, lanes)
          val compTailFlg = (0 until dlenBytes).map(b => b.U(dlenByteShift + 2) < sumFill)
          val compTailMasks = VectorPermPar.byteFlagsToLaneMasks(compTailFlg, lanes)
          parWrAddrTable(12) := addBeatAddr(reqBuf.vd, parWrBeat)
          for l <- 0 until lanes do
            parWrDataTable(l)(12) := compOutWords(l)
            parWrMaskTable(l)(12) := full.?(0xff.U(8), compTailMasks(l))
          when(full) {
            parWrPushTable(12) := true.B
            parWrBeat := (parWrBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
            for b <- 0 until dlenBytes do compPackBuf(b) := hiB(b)
            compPackFill := remFill
            when(lastBeat) {
              when(remFill =/= 0.U(dlenByteShift + 1)) { parNextTable(12) := pCompFlush }
                .otherwise { currentNext := sDone }
            }
          }.otherwise {
            when(lastBeat) {
              when(sumFill =/= 0.U(dlenByteShift + 2)) {
                parWrPushTable(12) := true.B
              }
              compPackFill := 0.U(dlenByteShift + 1)
              currentNext := sDone
            }.otherwise {
              for b <- 0 until dlenBytes do compPackBuf(b) := merged(b)
              compPackFill := sumFill.asBits.bits(dlenByteShift, 0).asUInt
            }
          }
        }
        when((compConsumed > parLastExt) & !parRdInFlight & !compP2Valid & parWrDone) {
          when(compPackFill =/= 0.U(dlenByteShift + 1)) {
            parNextTable(12) := pCompFlush
          }.otherwise {
            currentNext := sDone
          }
        }
      }

      when(regIsParComp & (parState === pCompFlush)) {
        when(parWrDone) {
          when(compPackFill =/= 0.U(dlenByteShift + 1)) {
            val outWords = VectorPermPar.bytesToLaneWords(compPackBuf, lanes)
            val flushFlags = (0 until dlenBytes).map(b => b.U(dlenByteShift + 1) < compPackFill)
            val outMasks = VectorPermPar.byteFlagsToLaneMasks(flushFlags, lanes)
            parWrPushTable(13) := true.B
            parWrAddrTable(13) := addBeatAddr(reqBuf.vd, parWrBeat)
            for l <- 0 until lanes do
              parWrDataTable(l)(13) := outWords(l)
              parWrMaskTable(l)(13) := outMasks(l)
            compPackFill := 0.U(dlenByteShift + 1)
            currentNext := sDone
          }.otherwise {
            currentNext := sDone
          }
        }
      }

      val gatherCurLim = regGatherCurLim
      val gatherParLast3 = parLastExt.asBits.bits(2, 0).asUInt
      val useDualGather = regUseDualGather
      val gEvenSrcLim = (0.B(1) ## (gatherCurLim + 1.U(3)).asBits.bits(2, 1)).asUInt
      val gOddSrcLim = (0.B(1) ## gatherCurLim.asBits.bits(2, 1)).asUInt
      val gEvenIdxLim = (0.B(1) ## ((0.B(1) ## gatherParLast3.asBits).asUInt + 2.U(4)).asBits.bits(2, 1)).asUInt
      val gOddIdxLim = (0.B(1) ## ((0.B(1) ## gatherParLast3.asBits).asUInt + 1.U(4)).asBits.bits(2, 1)).asUInt
      if lanes >= 8 then
        io.readIdle := regIsParGather & (parState === pGatherStream) & regUseDualGather &
          !parRdInFlight & (gatherIdxOutCnt.get === 0.U(2)) &
          (gatherIdxEvenIss.get >= gEvenIdxLim) & (gatherIdxOddIss.get >= gOddIdxLim)

      if lanes >= 8 then
        when(regIsParGather & useDualGather & ((parState === pGatherLoad) | (parState === pGatherStream))) {
          val eSrcMore = !gatherSrcIssueDone
          val eIdxMore = gatherIdxEvenIss.get < gEvenIdxLim
          val oSrcMore = !gatherOddSrcDone.get
          val oIdxMore = gatherIdxOddIss.get < gOddIdxLim
          val dualRdA = gatherSrcIssueDone.?(gatherIdxAddr, gatherSrcAddr)
          val dualIdxA = gatherOddSrcDone.get.?(gatherOddIdxAddr.get, gatherOddSrcAddr.get)
          def vrfBank2(a: Referable[UInt])(using Block): Referable[Bits] =
            val b4 = (0.B(1) ## a.asBits.bit(4).asBits).asUInt
            (a.asBits.bits(1, 0).asUInt + a.asBits.bits(3, 2).asUInt + b4).asBits.bits(1, 0)
          val dualBankConflict = if parameter.vectorFmaPipes == 1 then
            (eSrcMore | eIdxMore) & (vrfBank2(dualRdA) === vrfBank2(dualIdxA))
          else false.B
          parRdWant := eSrcMore | eIdxMore
          parRdAddrTable(14) := dualRdA
          parRdAddrTable(15) := dualRdA
          parRdAccept := true.B
          parIdxRdWant := (oSrcMore | oIdxMore) & !dualBankConflict
          parIdxRdAddr := dualIdxA
          when(parRdReqAll) {
            when(eSrcMore) {
              val nextC = (gatherLoadCnt + 1.U(3)).asBits.bits(2, 0).asUInt
              gatherLoadCnt := nextC
              gatherSrcAddr := (gatherSrcAddr + 2.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
              when(nextC >= gEvenSrcLim) { gatherSrcIssueDone := true.B }
            }.otherwise {
              gatherIdxEvenIss.get := (gatherIdxEvenIss.get + 1.U(3)).asBits.bits(2, 0).asUInt
              gatherIdxAddr := (gatherIdxAddr + 2.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
            }
          }
          when(parIdxRdReqAll) {
            when(oSrcMore) {
              val nextO = (gatherIdxRdBeat.get + 1.U(3)).asBits.bits(2, 0).asUInt
              gatherIdxRdBeat.get := nextO
              gatherOddSrcAddr.get := (gatherOddSrcAddr.get + 2.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
              when(nextO >= gOddSrcLim) { gatherOddSrcDone.get := true.B }
            }.otherwise {
              gatherIdxOddIss.get := (gatherIdxOddIss.get + 1.U(3)).asBits.bits(2, 0).asUInt
              gatherOddIdxAddr.get := (gatherOddIdxAddr.get + 2.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
            }
          }
          val setEvenArr = Wire(Bits(4)); setEvenArr := 0.B(4)
          val setOddArr = Wire(Bits(4)); setOddArr := 0.B(4)
          when(parRdFire) {
            when(gatherLoadRecv < gEvenSrcLim) {
              when(!gatherLoadRecv.asBits.bit(0)) {
                for l <- 0 until lanes do gatherSrcBuf(0)(l) := parRdData(l)
              }.otherwise {
                for l <- 0 until lanes do gatherSrcBuf(2)(l) := parRdData(l)
              }
              gatherLoadRecv := (gatherLoadRecv + 1.U(3)).asBits.bits(2, 0).asUInt
            }.otherwise {
              when(!gatherIdxEvenRecv.get.asBits.bit(0)) {
                for l <- 0 until lanes do gatherIdxBuf.get(0)(l) := parRdData(l)
                setEvenArr := 1.B(4)
              }.otherwise {
                for l <- 0 until lanes do gatherIdxBuf.get(2)(l) := parRdData(l)
                setEvenArr := 4.B(4)
              }
              gatherIdxEvenRecv.get := (gatherIdxEvenRecv.get + 1.U(3)).asBits.bits(2, 0).asUInt
            }
          }
          when(parIdxRdFire) {
            when(gatherIdxRecv.get < gOddSrcLim) {
              when(!gatherIdxRecv.get.asBits.bit(0)) {
                for l <- 0 until lanes do gatherSrcBuf(1)(l) := parIdxRdData(l)
              }.otherwise {
                for l <- 0 until lanes do gatherSrcBuf(3)(l) := parIdxRdData(l)
              }
              gatherIdxRecv.get := (gatherIdxRecv.get + 1.U(3)).asBits.bits(2, 0).asUInt
            }.otherwise {
              when(!gatherIdxOddRecv.get.asBits.bit(0)) {
                for l <- 0 until lanes do gatherIdxBuf.get(1)(l) := parIdxRdData(l)
                setOddArr := 2.B(4)
              }.otherwise {
                for l <- 0 until lanes do gatherIdxBuf.get(3)(l) := parIdxRdData(l)
                setOddArr := 8.B(4)
              }
              gatherIdxOddRecv.get := (gatherIdxOddRecv.get + 1.U(3)).asBits.bits(2, 0).asUInt
            }
          }
          gatherIdxArrived.get := gatherIdxArrived.get | setEvenArr | setOddArr
        }

      when(regIsParGather & (parState === pGatherLoad)) {
        val curLim = gatherCurLim
        when(useDualGather) {
          val eRecvNext = (gatherLoadRecv + (parRdFire & (gatherLoadRecv < gEvenSrcLim)).?(1.U(3), 0.U(3))).asBits.bits(2, 0).asUInt
          val oRecvNext = if lanes >= 8 then
            (gatherIdxRecv.get + (parIdxRdFire & (gatherIdxRecv.get < gOddSrcLim)).?(1.U(3), 0.U(3))).asBits.bits(2, 0).asUInt
          else 0.U(3)
          when((eRecvNext >= gEvenSrcLim) & (oRecvNext >= gOddSrcLim)) {
            gatherConsumed := 0.U(groupBeatBits + 1)
            gatherP1Valid := false.B
            parNextTable(14) := pGatherStream
          }
        }.otherwise {
          val loadIssueDone = gatherSrcIssueDone
          val prefetchIdx = loadIssueDone & (parRdBeat <= parLastExt)
          parRdWant := !loadIssueDone | prefetchIdx
          parRdAddrTable(14) := loadIssueDone.?(gatherIdxAddr, gatherSrcAddr)
          parRdAccept := true.B
          when(parRdReqAll) {
            when(!loadIssueDone) {
              val nextC = (gatherLoadCnt + 1.U(3)).asBits.bits(2, 0).asUInt
              gatherLoadCnt := nextC
              gatherSrcAddr := (gatherSrcAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
              when(nextC >= curLim) { gatherSrcIssueDone := true.B }
            }.otherwise {
              parRdBeat := (parRdBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
              gatherIdxAddr := (gatherIdxAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
            }
          }
          when(parRdFire) {
            for s <- 0 until 4 do
              when(gatherLoadRecv === s.U(3)) {
                for l <- 0 until lanes do gatherSrcBuf(s)(l) := parRdData(l)
              }
            val nextRecv = (gatherLoadRecv + 1.U(3)).asBits.bits(2, 0).asUInt
            gatherLoadRecv := nextRecv
            when(nextRecv >= curLim) {
              gatherConsumed := 0.U(groupBeatBits + 1)
              gatherP1Valid := false.B
              parNextTable(14) := pGatherStream
            }
          }
          when((gatherLoadRecv >= curLim) & !parRdInFlight) {
            gatherConsumed := 0.U(groupBeatBits + 1)
            gatherP1Valid := false.B
            parNextTable(14) := pGatherStream
          }
        }
      }

      when(regIsParGather & (parState === pGatherStream)) {
        val gP1Ready = !gatherP1Valid | parWrDone
        when(!useDualGather) {
          parRdAccept := gP1Ready
          parRdWant := parRdBeat <= parLastExt
          parRdAddrTable(15) := gatherIdxAddr
          when(parRdReqAll) {
            parRdBeat := (parRdBeat + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
            gatherIdxAddr := (gatherIdxAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          }
        }
        val (idxBufFire, idxSrcWords): (Referable[Bool], Seq[Referable[UInt]]) = if lanes >= 8 then
          val slot = gatherConsumed.asBits.bits(1, 0).asUInt
          val arrBit = VectorPermPar.muxTreeBool(slot, (0 until 4).map(gatherIdxArrived.get.bit))
          val evenByp = parRdFire & (gatherLoadRecv >= gEvenSrcLim) & !slot.asBits.bit(0) &
            (slot.asBits.bit(1) === gatherIdxEvenRecv.get.asBits.bit(0))
          val oddByp = parIdxRdFire & (gatherIdxRecv.get >= gOddSrcLim) & slot.asBits.bit(0) &
            (slot.asBits.bit(1) === gatherIdxOddRecv.get.asBits.bit(0))
          val fire = useDualGather & gP1Ready & (gatherConsumed <= parLastExt) & (arrBit | evenByp | oddByp)
          val words = (0 until lanes).map { l =>
            val fromBuf = VectorPermPar.muxTreeUInt(slot, (0 until 4).map(s => gatherIdxBuf.get(s)(l)))
            val dualW = evenByp.?(parRdData(l), oddByp.?(parIdxRdData(l), fromBuf))
            useDualGather.?(dualW, parRdData(l))
          }
          (fire, words)
        else (false.B, parRdData)
        val gatherConsumeFire = useDualGather.?(idxBufFire, parRdFire)
        when(gatherConsumeFire) {
          val bIdx = gatherConsumed.asBits.bits(groupBeatBits - 1, 0).asUInt
          val idxBytes = VectorPermPar.laneWordsToBytes(idxSrcWords)

          def decodeElemIdx(bits: Referable[Bits], sewIdx: Int): (Referable[Bool], Referable[UInt]) =
            val w = bits.width
            val hiZero = if w > vlBits then bits.bits(w - 1, vlBits) === 0.B(w - vlBits) else true.B
            val loVal = if w >= vlBits then bits.bits(vlBits - 1, 0).asUInt else (0.B(vlBits - w) ## bits).asUInt
            val inRange = hiZero & (loVal < vlmaxReg)
            val winSh = Integer.numberOfTrailingZeros(gatherWinBeatsForSew(sewIdx) * (dlenBytes >> sewIdx))
            val passHi = if winSh >= vlBits then 0.U(vlBits) else (0.B(winSh) ## loVal.asBits.bits(vlBits - 1, winSh)).asUInt
            val inWin = inRange & (passHi === gatherWinPass)
            val rel =
              if winSh >= gatherIdxW then loVal.asBits.bits(gatherIdxW - 1, 0).asUInt
              else (0.B(gatherIdxW - winSh) ## loVal.asBits.bits(winSh - 1, 0)).asUInt
            (inWin, rel)

          val d8 = (0 until dlenBytes).map(i => decodeElemIdx(idxBytes(i).asBits, 0))
          val d16 = (0 until dlenBytes / 2).map(i => decodeElemIdx(idxBytes(2 * i + 1).asBits ## idxBytes(2 * i).asBits, 1))
          val d32 = (0 until dlenBytes / 4).map { i =>
            val w32 = idxBytes(4 * i + 3).asBits ## idxBytes(4 * i + 2).asBits ## idxBytes(4 * i + 1).asBits ## idxBytes(4 * i).asBits
            decodeElemIdx(w32, 2)
          }
          val d64 = (0 until lanes).map(l => decodeElemIdx(idxSrcWords(l).asBits, 3))

          gatherP1Valid := true.B
          gatherP1Beat := bIdx
          for b <- 0 until dlenBytes do
            gatherP1Active(b) := sharedActiveBytes(b)
            gatherP1InWin(b) := VectorPermPar.muxTreeBool(reqBuf.sew, Seq(d8(b)._1, d16(b / 2)._1, d32(b / 4)._1, d64(b / 8)._1))
            gatherP1RelIdx(b) := VectorPermPar.muxTreeUInt(reqBuf.sew, Seq(d8(b)._2, d16(b / 2)._2, d32(b / 4)._2, d64(b / 8)._2))
          gatherConsumed := (gatherConsumed + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        }.otherwise {
          when(gatherP1Valid & parWrDone) { gatherP1Valid := false.B }
        }
        val gatherNoRdInFlight = !parRdInFlight & gatherIdxOutCnt.map(_ === 0.U(2)).getOrElse(true.B)
        when(gatherP1Valid & parWrDone) {
          val wrWords = VectorPermPar.gatherCrossbar(gatherSrcBuf, reqBuf.sew, gatherP1RelIdx, gatherP1InWin, lanes)
          val firstPass = gatherWinPass === 0.U(vlBits)
          val wrFlags = (0 until dlenBytes).map(b => gatherP1Active(b) & (firstPass | gatherP1InWin(b)))
          val wrMasks = VectorPermPar.byteFlagsToLaneMasks(wrFlags, lanes)
          parWrPushTable(15) := true.B
          parWrAddrTable(15) := addBeatAddr(reqBuf.vd, gatherP1Beat)
          for l <- 0 until lanes do
            parWrDataTable(l)(15) := wrWords(l)
            parWrMaskTable(l)(15) := wrMasks(l)
          when((gatherConsumed > parLastExt) & gatherNoRdInFlight) {
            val nextBase = (gatherWinBase + (0.B(groupBeatBits + 1 - 3) ## gatherWinBeats.asBits).asUInt).asBits.bits(groupBeatBits, 0).asUInt
            when(nextBase < parGroupBeats) {
              val nextRem = (parGroupBeats - nextBase).asBits.bits(groupBeatBits, 0).asUInt
              val gwbExt = (0.B(groupBeatBits + 1 - 3) ## gatherWinBeats.asBits).asUInt
              gatherWinBase := nextBase
              gatherWinPass := (gatherWinPass + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
              regUseDualGather := false.B
              regGatherCurLim := (nextRem < gwbExt).?(nextRem.asBits.bits(2, 0).asUInt, gatherWinBeats)
              parRdBeat := 0.U(groupBeatBits + 1)
              gatherLoadCnt := 0.U(3)
              gatherLoadRecv := 0.U(3)
              gatherSrcAddr := addBeatAddr(reqBuf.vs2, nextBase)
              gatherIdxAddr := baseLaneAddr(reqBuf.vs1)
              gatherSrcIssueDone := false.B
              parNextTable(15) := pGatherLoad
            }.otherwise {
              currentNext := sDone
            }
          }
        }
        when((gatherConsumed > parLastExt) & gatherNoRdInFlight & !gatherP1Valid & parWrDone) {
          val nextBase = (gatherWinBase + (0.B(groupBeatBits + 1 - 3) ## gatherWinBeats.asBits).asUInt).asBits.bits(groupBeatBits, 0).asUInt
          when(nextBase < parGroupBeats) {
            val nextRem = (parGroupBeats - nextBase).asBits.bits(groupBeatBits, 0).asUInt
            val gwbExt = (0.B(groupBeatBits + 1 - 3) ## gatherWinBeats.asBits).asUInt
            gatherWinBase := nextBase
            gatherWinPass := (gatherWinPass + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
            regUseDualGather := false.B
            regGatherCurLim := (nextRem < gwbExt).?(nextRem.asBits.bits(2, 0).asUInt, gatherWinBeats)
            parRdBeat := 0.U(groupBeatBits + 1)
            gatherLoadCnt := 0.U(3)
            gatherLoadRecv := 0.U(3)
            gatherSrcAddr := addBeatAddr(reqBuf.vs2, nextBase)
            gatherIdxAddr := baseLaneAddr(reqBuf.vs1)
            gatherSrcIssueDone := false.B
            parNextTable(15) := pGatherLoad
          }.otherwise {
            currentNext := sDone
          }
        }
      }
      parRdAddr := VectorPermPar.muxTreeUInt(parState, parRdAddrTable)
      parState := VectorPermPar.muxTreeUInt(parState, parNextTable)
      parWrPush := VectorPermPar.muxTreeBool(parState, parWrPushTable)
      parWrPushAddr := VectorPermPar.muxTreeUInt(parState, parWrAddrTable)
      val isGatherWr = parState === pGatherStream
      for l <- 0 until lanes do
        val restData = VectorPermPar.muxTreeUInt(parState, parWrDataTable(l).updated(15, 0.U(64)))
        parWrPushData(l) := isGatherWr.?(parWrDataTable(l)(15), restData)
        parWrPushMask(l) := VectorPermPar.muxTreeUInt(parState, parWrMaskTable(l))
    }

    // =========================================================================
    // Response & Flush
    // =========================================================================
    val doneResp = Wire(new VectorPermResp(parameter))
    doneResp.tag := reqBuf.tag
    doneResp.hasScalar := isScalarRes
    val doneFirst = seenOne.?((0.B(64 - vstartBits) ## firstIndex.asBits).asUInt, AllOnes64.U(64))
    doneResp.scalarResult := (op === VectorPermOp.Vcpop.U(6)).?(maskCount64,
      (op === VectorPermOp.Vfirst.U(6)).?(doneFirst, acc))
    doneResp.fflags := 0.U(5)
    doneResp.setVsDirty := didWriteVrf | parWrValid | directRedDone
    doneResp.fault := false.B
    doneResp.cause := 0.U(64)
    doneResp.tval := 0.U(64)

    io.resp.valid := !io.flush & (stateIs(sResp) | (stateIs(sDone) & parWrDone) | directRedDone)
    io.resp.bits :<= respBuf
    when(stateIs(sDone) | directRedDone) { io.resp.bits :<= doneResp }
    when(directRedDone) { respBuf :<= doneResp }

    inState(sDone) {
      when(parWrDone) {
        respBuf :<= doneResp
        currentNext := io.resp.ready.?(sIdle, sResp)
        when(io.req.valid & io.req.ready) {
          acceptDispatch()
        }
      }
    }

    inState(sResp) {
      when(io.resp.valid & io.resp.ready) {
        currentNext := sIdle
      }
    }

    when(advanceElem) {
      elemIdx := (elemIdx + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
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
      for l <- 0 until lanes do
        io.vrfRead(l).resp.ready := true.B
        io.vrfRead2.foreach(_(l).resp.ready := true.B)
      parRdOutCnt := 0.U(2)
      parWrValid := false.B
      iotaPhase := false.B
      redIntraByte := false.B
      redStageValid := false.B
      redStageLast := false.B
      redWidenPipeValid := false.B
      redInitLoaded := false.B
      gatherIdxActive.foreach(_ := false.B)
      gatherIdxArrived.foreach(_ := 0.B(4))
      gatherIdxOutCnt.foreach(_ := 0.U(2))
      gatherIdxSent.foreach(_.foreach(_ := false.B))
      gatherIdxGot.foreach(_.foreach(_ := false.B))
      slidePipeValid := false.B
      compP0Valid := false.B
      compP1Valid := false.B
      compP1Head := false.B
      compP1Tail := false.B
      compP2Valid := false.B
      gatherP1Valid := false.B
      for l <- 0 until lanes do
        parRdSent(l) := false.B
        parRdGot(l) := false.B
        parWrSent(l) := false.B
      state := sIdle
    }
