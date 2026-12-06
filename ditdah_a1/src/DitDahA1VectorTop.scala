// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}
import scala.collection.mutable.ArrayBuffer

class VectorDecEntry(parameter: DitDahA1Parameter) extends Bundle:
  val disp = Aligned(new VectorDispatch(parameter))
  val engine = Aligned(UInt(3))
  val isVset = Aligned(Bool())
  val vsetVl = Aligned(UInt(parameter.vectorVlBits))
  val vsetVill = Aligned(Bool())
  val vsetVtypeLo = Aligned(UInt(8))
  val noBody = Aligned(Bool())
  val vstartNonZero = Aligned(Bool())
  val lastBeat = Aligned(UInt(parameter.vectorGroupBeatBits))
  val vlMinus1 = Aligned(UInt(parameter.vectorVlBits))
  val intSplatScalar = Aligned(UInt(64))
  val intOp = Aligned(UInt(7))
  val intSigned = Aligned(Bool())
  val intWid = Aligned(Bool())
  val intNar = Aligned(Bool())
  val intWideVs2 = Aligned(Bool())
  val intWideVd = Aligned(Bool())
  val intMaskDest = Aligned(Bool())
  val intCarryMask = Aligned(Bool())
  val intNeedsVs1 = Aligned(Bool())
  val intNeedsVs2 = Aligned(Bool())
  val intNeedsVd = Aligned(Bool())
  val intExtShift = Aligned(UInt(2))
  val fpOp = Aligned(UInt(6))
  val fpKind = Aligned(UInt(3))
  val fpScalarVf = Aligned(Bool())
  val fpWid = Aligned(Bool())
  val fpNar = Aligned(Bool())
  val fpWideVs2 = Aligned(Bool())
  val fpRdVs1 = Aligned(Bool())
  val fpRdVs2 = Aligned(Bool())
  val fpRdVd = Aligned(Bool())
  val fpWrMask = Aligned(Bool())
  val fpWidenRed = Aligned(Bool())
  val fpIsMerge = Aligned(Bool())
  val permOp = Aligned(UInt(6))
  val permWid = Aligned(Bool())
  val lsuIsStore = Aligned(Bool())
  val lsuMode = Aligned(UInt(2))
  val lsuFof = Aligned(Bool())
  val lsuWhole = Aligned(Bool())
  val lsuMaskMem = Aligned(Bool())
  val lsuNf = Aligned(UInt(3))
  val lsuDataEew = Aligned(UInt(2))
  val lsuIndexEew = Aligned(UInt(2))
  val lsuMasked = Aligned(Bool())
  val lsuStrideS2 = Aligned(Bool())
  val lsuEmulLog2 = Aligned(UInt(2))
  val canStream = Aligned(Bool())
  val streamClass = Aligned(UInt(2))

@generator
object DitDahA1VectorTop extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorTopIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorTop"

  private val EngIllegal = 0
  private val EngVset    = 1
  private val EngLsu     = 2
  private val EngFp      = 3
  private val EngPerm    = 4
  private val EngInt     = 5

  private def balancedOr(xs: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if xs.isEmpty then false.B
    else
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
      cur.head

  private def balancedAnd(xs: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if xs.isEmpty then true.B
    else
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) & g(1) else g(0)).toSeq
      cur.head

  private def balancedOrUInt(width: Int, entries: Seq[(Referable[Bool], Int)])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val bits: Seq[Referable[Bits]] = (0 until width).map { b =>
      val matching = entries.collect { case (c, v) if ((v >> b) & 1) != 0 => c }
      balancedOr(matching).asBits
    }
    bits.reverse.reduce(_ ## _).asUInt

  private def oneHotOrUInt(width: Int, entries: Seq[(Referable[Bool], Referable[UInt])])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if entries.isEmpty then 0.U(width)
    else if entries.size == 1 then entries.head._2
    else
      val gated = entries.map { case (c, v) => c.?(v, 0.U(width)).asBits }
      var cur = gated
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
      cur.head.asUInt

  private def muxTreeUInt(sel: Referable[UInt], items: Seq[Referable[UInt]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if items.size == 1 then items.head
    else
      var cur = items
      var bitIdx = 0
      while cur.size > 1 do
        val s = sel.asBits.bit(bitIdx)
        cur = cur.grouped(2).map(g => if g.size == 2 then s.?(g(1), g(0)) else g(0)).toSeq
        bitIdx += 1
      cur.head

  private def muxTreeBool(sel: Referable[UInt], items: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if items.size == 1 then items.head
    else
      var cur = items
      var bitIdx = 0
      while cur.size > 1 do
        val s = sel.asBits.bit(bitIdx)
        cur = cur.grouped(2).map(g => if g.size == 2 then s.?(g(1), g(0)) else g(0)).toSeq
        bitIdx += 1
      cur.head

  private def lutUInt(sel: Referable[UInt], width: Int, table: Seq[Int])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    muxTreeUInt(sel, table.map(_.U(width)))

  private def lutBool(sel: Referable[UInt], table: Seq[Boolean])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    muxTreeBool(sel, table.map(_.B))

  private def selectWord64(vlen: Int, mask: Referable[UInt], wordIdx: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val nWords = vlen / 64
    val words = (0 until nWords).map(w => mask.asBits.bits(w * 64 + 63, w * 64).asUInt)
    if nWords == 1 then words.head else muxTreeUInt(wordIdx, words)

  private def selectBit64(word: Referable[UInt], bitIdx: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    muxTreeBool(bitIdx, (0 until 64).map(b => word.asBits.bit(b)))

  private def selectMaskBit(vlen: Int, mask: Referable[UInt], idx: Referable[UInt], vstartBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val nWords = vlen / 64
    val word = if nWords == 1 then mask
      else selectWord64(vlen, mask, idx.asBits.bits(vstartBits - 1, 6).asUInt)
    selectBit64(word, idx.asBits.bits(5, 0).asUInt)

  private def shiftRightResize(x: Referable[UInt], xBits: Int, sh: Int, outBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if sh >= xBits then 0.U(outBits)
    else
      val rem = xBits - sh
      if rem >= outBits then x.asBits.bits(sh + outBits - 1, sh).asUInt
      else (0.B(outBits - rem) ## x.asBits.bits(xBits - 1, sh)).asUInt

  private def extractBeatMask(
      vlen: Int, lanes: Int, maskSrc: Referable[UInt],
      beatIdx: Referable[UInt], cSew: Referable[UInt], groupBeatBits: Int)
      (using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    val nWords = vlen / 64
    val wIdxBits = Integer.numberOfTrailingZeros(nWords)

    def selectChunk(chunkBits: Int): Referable[UInt] =
      if chunkBits >= 64 then
        val nChunks = vlen / chunkBits
        if nChunks == 1 then maskSrc
        else
          val selBits = Integer.numberOfTrailingZeros(nChunks)
          val chunks = (0 until nChunks).map(i => maskSrc.asBits.bits((i + 1) * chunkBits - 1, i * chunkBits).asUInt)
          val sel = if selBits <= groupBeatBits then beatIdx.asBits.bits(selBits - 1, 0).asUInt
            else (0.B(selBits - groupBeatBits) ## beatIdx.asBits).asUInt
          muxTreeUInt(sel, chunks)
      else
        val sh = Integer.numberOfTrailingZeros(64 / chunkBits)
        val word64 = if nWords == 1 then maskSrc
          else selectWord64(vlen, maskSrc, shiftRightResize(beatIdx, groupBeatBits, sh, wIdxBits))
        val nSlices = 64 / chunkBits
        val slices = (0 until nSlices).map(i => word64.asBits.bits((i + 1) * chunkBits - 1, i * chunkBits).asUInt)
        val sel = if sh <= groupBeatBits then beatIdx.asBits.bits(sh - 1, 0).asUInt
          else (0.B(sh - groupBeatBits) ## beatIdx.asBits).asUInt
        muxTreeUInt(sel, slices)

    val s0 = selectChunk(8 * lanes)
    val s1 = selectChunk(4 * lanes)
    val s2 = selectChunk(2 * lanes)
    val s3 = selectChunk(1 * lanes)

    (0 until lanes).map { l =>
      val m0 = s0.asBits.bits(8 * l + 7, 8 * l).asUInt
      val m1 = (0.B(4) ## s1.asBits.bits(4 * l + 3, 4 * l)).asUInt
      val m2 = (0.B(6) ## s2.asBits.bits(2 * l + 1, 2 * l)).asUInt
      val m3 = (0.B(7) ## s3.asBits.bit(l).asBits).asUInt
      muxTreeUInt(cSew, Seq(m0, m1, m2, m3))
    }

  private def computeBeatActive(
      lanes: Int, vlBits: Int, groupBeatBits: Int,
      beatIdx: Referable[UInt], cSew: Referable[UInt], vl: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
    val dlenShift = Integer.numberOfTrailingZeros(8 * lanes)
    val perSew = (0 until 4).map { s =>
      val sh = dlenShift - s
      val hiBits = vlBits - sh
      val vlHi = vl.asBits.bits(vlBits - 1, sh)
      val hiAboveZero = if hiBits > groupBeatBits then
        vlHi.bits(hiBits - 1, groupBeatBits) === 0.B(hiBits - groupBeatBits)
      else true.B
      val vlHiLo = if hiBits >= groupBeatBits then
        vlHi.bits(groupBeatBits - 1, 0).asUInt
      else
        (0.B(groupBeatBits - hiBits) ## vlHi).asUInt
      val lt = !hiAboveZero | (beatIdx < vlHiLo)
      val eq = hiAboveZero & (beatIdx === vlHiLo)
      val loPad = if sh == 0 then 0.U(dlenShift)
        else if sh == dlenShift then vl.asBits.bits(sh - 1, 0).asUInt
        else (0.B(dlenShift - sh) ## vl.asBits.bits(sh - 1, 0)).asUInt
      (lt, eq, loPad)
    }
    val beatLt = muxTreeBool(cSew, perSew.map(_._1))
    val beatEq = muxTreeBool(cSew, perSew.map(_._2))
    val vlLoMux = muxTreeUInt(cSew, perSew.map(_._3))
    (0 until 8 * lanes).map(k => beatLt | (beatEq & (k.U(dlenShift) < vlLoMux)))

  private def computeVlmax(vlen: Int, sew: Referable[UInt], lmul: Referable[UInt], vlBits: Int)
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt]) =
    val base = muxTreeUInt(sew.asBits.bits(1, 0).asUInt,
      Seq((vlen / 8).U(vlBits), (vlen / 16).U(vlBits), (vlen / 32).U(vlBits), (vlen / 64).U(vlBits)))
    val shL1 = (base.asBits.bits(vlBits - 2, 0) ## 0.B(1)).asUInt
    val shL2 = (base.asBits.bits(vlBits - 3, 0) ## 0.B(2)).asUInt
    val shL3 = (base.asBits.bits(vlBits - 4, 0) ## 0.B(3)).asUInt
    val shR1 = (0.B(1) ## base.asBits.bits(vlBits - 1, 1)).asUInt
    val shR2 = (0.B(2) ## base.asBits.bits(vlBits - 1, 2)).asUInt
    val shR3 = (0.B(3) ## base.asBits.bits(vlBits - 1, 3)).asUInt
    val vlmax = muxTreeUInt(lmul, Seq(base, shL1, shL2, shL3, base, shR3, shR2, shR1))
    val sewOk = !sew.asBits.bit(2)
    val lmulOk = !lmul.asBits.bit(2) |
      ((lmul === 7.U(3)) & (sew <= 2.U(3))) |
      ((lmul === 6.U(3)) & (sew <= 1.U(3))) |
      ((lmul === 5.U(3)) & (sew === 0.U(3)))
    (sewOk & lmulOk, vlmax)

  private def splat64(value: Referable[UInt], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val b0 = value.asBits.bits(7, 0)
    val h0 = value.asBits.bits(15, 0)
    val w0 = value.asBits.bits(31, 0)
    val rep8 = (b0 ## b0 ## b0 ## b0 ## b0 ## b0 ## b0 ## b0).asUInt
    val rep16 = (h0 ## h0 ## h0 ## h0).asUInt
    val rep32 = (w0 ## w0).asUInt
    muxTreeUInt(sew, Seq(rep8, rep16, rep32, value))

  private def regGroupAligned(reg: Referable[UInt], lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val a1 = !reg.asBits.bit(0)
    val a2 = reg.asBits.bits(1, 0) === 0.B(2)
    val a3 = reg.asBits.bits(2, 0) === 0.B(3)
    muxTreeBool(lmul, Seq(true.B, a1, a2, a3, true.B, true.B, true.B, true.B))

  private def regGroupAligned2(reg: Referable[UInt], emulLog2: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val a1 = !reg.asBits.bit(0)
    val a2 = reg.asBits.bits(1, 0) === 0.B(2)
    val a3 = reg.asBits.bits(2, 0) === 0.B(3)
    muxTreeBool(emulLog2, Seq(true.B, a1, a2, a3))

  private def emulRegs(lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    muxTreeUInt(lmul, Seq(1.U(4), 2.U(4), 4.U(4), 8.U(4), 1.U(4), 1.U(4), 1.U(4), 1.U(4)))

  private def initCommit(parameter: DitDahA1Parameter, commitBuf: Reg[VectorCommit],
      tag: Referable[UInt], rd: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Unit =
    commitBuf.tag := tag
    commitBuf.rdWrite := false.B
    commitBuf.fpWrite.foreach(_ := false.B)
    commitBuf.rd := rd
    commitBuf.scalarResult := 0.U(64)
    commitBuf.writeVtypeVl := false.B
    commitBuf.nextVl := 0.U(parameter.vectorVlBits)
    commitBuf.nextVtype := 0.U(64)
    commitBuf.writeVstart := false.B
    commitBuf.nextVstart := 0.U(parameter.vectorVstartBits)
    commitBuf.setVxsat := false.B
    commitBuf.setVsDirty := false.B
    commitBuf.fpFlags.foreach(_ := 0.U(5))
    commitBuf.setFpDirty.foreach(_ := false.B)
    commitBuf.fault := false.B
    commitBuf.cause := 0.U(64)
    commitBuf.tval := 0.U(64)
    commitBuf.guestValue.foreach(_ := 0.U(62))
    commitBuf.implicitRead.foreach(_ := false.B)
    commitBuf.gva.foreach(_ := false.B)

  private def wordToLaneAndAddr(baseReg: Referable[UInt], wordIdx: Referable[UInt],
      lanes: Int, lanesShift: Int, wordsShift: Int, addrBits: Int, wordBits: Int)
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val base = if wordsShift == 0 then baseReg else (baseReg.asBits ## 0.B(wordsShift)).asUInt
    val lane = if lanes == 1 then 0.U(1) else wordIdx.asBits.bits(lanesShift - 1, 0).asUInt
    val wordDivL = if lanes == 1 then wordIdx else (0.B(lanesShift) ## wordIdx.asBits.bits(wordBits - 1, lanesShift)).asUInt
    val addr = ((base + wordDivL.asBits.bits(addrBits - 1, 0).asUInt).asBits.bits(addrBits - 1, 0)).asUInt
    (lane, addr)

  // ===========================================================================
  // 64-entry LUT Opcode Decoders (1-2 LUT6 per bit, zero serial when chains)
  // ===========================================================================
  private def decodeIntOps(instruction: Referable[UInt], enableZvbb: Boolean)
      (using Arena, Context, Block, InstanceContext): VectorIntDecoded =
    import VectorIntOp.*
    val insn = instruction.asBits
    val isOpV = insn.bits(6, 0) === 0x57.B(7)
    val f3 = insn.bits(14, 12)
    val vs1 = insn.bits(19, 15).asUInt
    val vs2 = insn.bits(24, 20).asUInt
    val vm = insn.bit(25)
    val f6 = insn.bits(31, 26).asUInt
    val isIvv = isOpV & (f3 === 0.B(3))
    val isMvv = isOpV & (f3 === 2.B(3))
    val isIvi = isOpV & (f3 === 3.B(3))
    val isIvx = isOpV & (f3 === 4.B(3))
    val isMvx = isOpV & (f3 === 6.B(3))
    val isOpi = isIvv | isIvx | isIvi
    val isOpm = isMvv | isMvx
    val isUnaryMvv = isMvv & (f6 === 0x12.U(6))

    // OPI tables indexed by f6 (0..63)
    val opiOp = Array.fill(64)(0)
    val opiSgn = Array.fill(64)(false)
    val opiWid = Array.fill(64)(false)
    val opiNar = Array.fill(64)(false)
    val opiWVs2 = Array.fill(64)(false)
    val opiMDst = Array.fill(64)(false)
    val opiNoMask = Array.fill(64)(false)
    val opiUImm = Array.fill(64)(false)
    val opiZvbb = Array.fill(64)(false)
    val opiVIvv = Array.fill(64)(false)
    val opiVIvx = Array.fill(64)(false)
    val opiVIvi = Array.fill(64)(false)

    def putOpi(k: Int, code: Int, ivv: Boolean, ivx: Boolean, ivi: Boolean,
               sgn: Boolean = false, wide: Boolean = false, narr: Boolean = false,
               wVs2: Boolean = false, mDst: Boolean = false, noMask: Boolean = false,
               uImm: Boolean = false, zvbb: Boolean = false): Unit =
      opiOp(k) = code; opiSgn(k) = sgn; opiWid(k) = wide; opiNar(k) = narr
      opiWVs2(k) = wVs2; opiMDst(k) = mDst; opiNoMask(k) = noMask
      opiUImm(k) = uImm; opiZvbb(k) = zvbb
      val ok = !zvbb || enableZvbb
      opiVIvv(k) = ivv && ok; opiVIvx(k) = ivx && ok; opiVIvi(k) = ivi && ok

    putOpi(0x00, Add, true, true, true)
    putOpi(0x01, Andn, true, true, false, zvbb = true)
    putOpi(0x02, Sub, true, true, false)
    putOpi(0x03, Rsub, false, true, true)
    putOpi(0x04, Min, true, true, false)
    putOpi(0x05, Min, true, true, false, sgn = true)
    putOpi(0x06, Max, true, true, false)
    putOpi(0x07, Max, true, true, false, sgn = true)
    putOpi(0x09, And, true, true, true)
    putOpi(0x0a, Or, true, true, true)
    putOpi(0x0b, Xor, true, true, true)
    putOpi(0x10, Adc, true, true, true, noMask = true)
    putOpi(0x11, Madc, true, true, true, mDst = true, noMask = true)
    putOpi(0x12, Sbc, true, true, false, noMask = true)
    putOpi(0x13, Msbc, true, true, false, mDst = true, noMask = true)
    putOpi(0x14, Ror, true, true, true, zvbb = true)
    putOpi(0x15, Rol, true, true, true, zvbb = true)
    putOpi(0x17, Merge, true, true, true, noMask = true)
    putOpi(0x18, Mseq, true, true, true, mDst = true)
    putOpi(0x19, Msne, true, true, true, mDst = true)
    putOpi(0x1a, Mslt, true, true, false, mDst = true)
    putOpi(0x1b, Mslt, true, true, false, sgn = true, mDst = true)
    putOpi(0x1c, Msle, true, true, true, mDst = true)
    putOpi(0x1d, Msle, true, true, true, sgn = true, mDst = true)
    putOpi(0x1e, Msgt, false, true, true, mDst = true)
    putOpi(0x1f, Msgt, false, true, true, sgn = true, mDst = true)
    putOpi(0x20, Sadd, true, true, true)
    putOpi(0x21, Sadd, true, true, true, sgn = true)
    putOpi(0x22, Ssub, true, true, false)
    putOpi(0x23, Ssub, true, true, false, sgn = true)
    putOpi(0x25, Sll, true, true, true, uImm = true)
    putOpi(0x27, Smul, true, true, false, sgn = true)
    putOpi(0x28, Srl, true, true, true, uImm = true)
    putOpi(0x29, Sra, true, true, true, uImm = true)
    putOpi(0x2a, Ssrl, true, true, true, uImm = true)
    putOpi(0x2b, Ssra, true, true, true, uImm = true)
    putOpi(0x2c, Nsrl, true, true, true, narr = true, wVs2 = true, uImm = true)
    putOpi(0x2d, Nsra, true, true, true, narr = true, wVs2 = true, uImm = true)
    putOpi(0x2e, Nclip, true, true, true, narr = true, wVs2 = true, uImm = true)
    putOpi(0x2f, Nclip, true, true, true, sgn = true, narr = true, wVs2 = true, uImm = true)
    putOpi(0x35, Wsll, true, true, true, wide = true, uImm = true, zvbb = true)

    // OPM tables indexed by f6 (0..63)
    val opmOp = Array.fill(64)(0)
    val opmSgn = Array.fill(64)(false)
    val opmWid = Array.fill(64)(false)
    val opmWVs2 = Array.fill(64)(false)
    val opmWVd = Array.fill(64)(false)
    val opmNVd = Array.fill(64)(false)
    val opmVMvv = Array.fill(64)(false)
    val opmVMvx = Array.fill(64)(false)

    def putOpm(k: Int, code: Int, mvv: Boolean, mvx: Boolean,
               sgn: Boolean = false, wide: Boolean = false, wVs2: Boolean = false,
               wVd: Boolean = false, nVd: Boolean = false): Unit =
      opmOp(k) = code; opmSgn(k) = sgn; opmWid(k) = wide
      opmWVs2(k) = wVs2; opmWVd(k) = wVd; opmNVd(k) = nVd
      opmVMvv(k) = mvv; opmVMvx(k) = mvx

    putOpm(0x08, Aadd, true, true)
    putOpm(0x09, Aadd, true, true, sgn = true)
    putOpm(0x0a, Asub, true, true)
    putOpm(0x0b, Asub, true, true, sgn = true)
    putOpm(0x20, Div, true, true)
    putOpm(0x21, Div, true, true, sgn = true)
    putOpm(0x22, Rem, true, true)
    putOpm(0x23, Rem, true, true, sgn = true)
    putOpm(0x24, Mulh, true, true)
    putOpm(0x25, Mul, true, true)
    putOpm(0x26, Mulhsu, true, true)
    putOpm(0x27, Mulh, true, true, sgn = true)
    putOpm(0x29, Madd, true, true, nVd = true)
    putOpm(0x2b, Nmsub, true, true, nVd = true)
    putOpm(0x2d, Macc, true, true, nVd = true)
    putOpm(0x2f, Nmsac, true, true, nVd = true)
    putOpm(0x30, Wadd, true, true, wide = true)
    putOpm(0x31, Wadd, true, true, sgn = true, wide = true)
    putOpm(0x32, Wsub, true, true, wide = true)
    putOpm(0x33, Wsub, true, true, sgn = true, wide = true)
    putOpm(0x34, WaddW, true, true, wide = true, wVs2 = true)
    putOpm(0x35, WaddW, true, true, sgn = true, wide = true, wVs2 = true)
    putOpm(0x36, WsubW, true, true, wide = true, wVs2 = true)
    putOpm(0x37, WsubW, true, true, sgn = true, wide = true, wVs2 = true)
    putOpm(0x38, Wmul, true, true, wide = true)
    putOpm(0x3a, Wmulsu, true, true, wide = true)
    putOpm(0x3b, Wmul, true, true, sgn = true, wide = true)
    putOpm(0x3c, Wmacc, true, true, wide = true, wVd = true, nVd = true)
    putOpm(0x3d, Wmacc, true, true, sgn = true, wide = true, wVd = true, nVd = true)
    putOpm(0x3e, Wmaccus, false, true, wide = true, wVd = true, nVd = true)
    putOpm(0x3f, Wmaccsu, true, true, wide = true, wVd = true, nVd = true)

    // Unary OPMVV (f6=0x12) tables indexed by vs1 (0..31)
    val unOp = Array.fill(32)(0)
    val unSgn = Array.fill(32)(false)
    val unExt = Array.fill(32)(0)
    val unZvbb = Array.fill(32)(false)
    val unVal = Array.fill(32)(false)
    def putUn(k: Int, code: Int, sgn: Boolean = false, ext: Int = 0, zvbb: Boolean = false): Unit =
      unOp(k) = code; unSgn(k) = sgn; unExt(k) = ext; unZvbb(k) = zvbb
      unVal(k) = !zvbb || enableZvbb
    putUn(2, ExtVf8, ext = 3); putUn(3, ExtVf8, sgn = true, ext = 3)
    putUn(4, ExtVf4, ext = 2); putUn(5, ExtVf4, sgn = true, ext = 2)
    putUn(6, ExtVf2, ext = 1); putUn(7, ExtVf2, sgn = true, ext = 1)
    putUn(8, Brev8, zvbb = true); putUn(9, Rev8, zvbb = true); putUn(10, Brev, zvbb = true)
    putUn(12, Clz, zvbb = true); putUn(13, Ctz, zvbb = true); putUn(14, Cpop, zvbb = true)

    val f3Is2 = f3 === 2.B(3)
    val f3IsIvi = f3 === 3.B(3)
    val f3IsOpm = f3.bit(1) & !f3.bit(0)
    val isUnSel = f3Is2 & (f6 === 0x12.U(6))
    val isVrorSel = f3IsIvi & ((f6 === 0x14.U(6)) | (f6 === 0x15.U(6)))
    val isMvSel = (f6 === 0x17.U(6)) & vm & (vs2 === 0.U(5))

    val isVrorVi = isIvi & ((f6 === 0x14.U(6)) | (f6 === 0x15.U(6))) & enableZvbb.B
    val isMv = isOpi & (f6 === 0x17.U(6)) & vm & (vs2 === 0.U(5))
    val opiVmBlock = ((f6 === 0x10.U(6)) | (f6 === 0x12.U(6))) & vm
    val opi17Block = (f6 === 0x17.U(6)) & vm & (vs2 =/= 0.U(5))
    val opiBaseValid = (isIvv & lutBool(f6, opiVIvv.toSeq)) | (isIvx & lutBool(f6, opiVIvx.toSeq)) | (isIvi & lutBool(f6, opiVIvi.toSeq))
    val opiValid = opiBaseValid & !opiVmBlock & !opi17Block
    val opmValid = (isMvv & lutBool(f6, opmVMvv.toSeq)) | (isMvx & lutBool(f6, opmVMvx.toSeq))
    val unValid = isUnaryMvv & lutBool(vs1, unVal.toSeq)

    val opiOpRaw = lutUInt(f6, 7, opiOp.toSeq)
    val opiOpEff = isVrorSel.?(Ror.U(7), isMvSel.?(Mv.U(7), opiOpRaw))
    val op = isUnSel.?(lutUInt(vs1, 7, unOp.toSeq), f3IsOpm.?(lutUInt(f6, 7, opmOp.toSeq), opiOpEff))
    val signed = isUnSel.?(lutBool(vs1, unSgn.toSeq), f3IsOpm.?(lutBool(f6, opmSgn.toSeq), lutBool(f6, opiSgn.toSeq)))
    val widening = f3IsOpm.?(lutBool(f6, opmWid.toSeq), lutBool(f6, opiWid.toSeq))
    val narrowing = !f3IsOpm & lutBool(f6, opiNar.toSeq)
    val wideVs2 = f3IsOpm.?(lutBool(f6, opmWVs2.toSeq), lutBool(f6, opiWVs2.toSeq))
    val wideVd = f3IsOpm & lutBool(f6, opmWVd.toSeq)
    val maskDest = !f3IsOpm & lutBool(f6, opiMDst.toSeq)
    val noExecMask = !f3IsOpm & lutBool(f6, opiNoMask.toSeq)
    val carryMask = !vm & (
      (!f3IsOpm & ((f6 === 0x10.U(6)) | (f6 === 0x11.U(6)))) |
      (!f3IsOpm & !f3IsIvi & ((f6 === 0x12.U(6)) | (f6 === 0x13.U(6))))
    )
    val needsVs1 = isIvv | (isMvv & !isUnaryMvv)
    val needsVs2 = !isMv
    val needsVd = f3IsOpm & lutBool(f6, opmNVd.toSeq)
    val useScalar = isIvx | isMvx
    val useImm = isIvi
    val immZeroExt = isVrorSel | (!f3IsOpm & lutBool(f6, opiUImm.toSeq))
    val extShift = isUnSel.?(lutUInt(vs1, 2, unExt.toSeq), 0.U(2))
    val isZvbb = isUnSel.?(lutBool(vs1, unZvbb.toSeq), !f3IsOpm & lutBool(f6, opiZvbb.toSeq))

    VectorIntDecoded(
      valid = opiValid | opmValid | unValid, op = op, signed = signed,
      widening = widening, narrowing = narrowing, wideVs2 = wideVs2, wideVd = wideVd,
      maskDest = maskDest, noExecMask = noExecMask, carryMask = carryMask,
      needsVs1 = needsVs1, needsVs2 = needsVs2, needsVd = needsVd,
      useScalar = useScalar, useImm = useImm, immZeroExt = immZeroExt,
      isVrorVi = isVrorVi, extShift = extShift, isZvbb = isZvbb
    )

  private final case class FpDecOps(
      isFpOpcode: Referable[Bool], hitWithSew: Referable[Bool],
      op: Referable[UInt], kind: Referable[UInt], isScalarVf: Referable[Bool],
      widening: Referable[Bool], narrowing: Referable[Bool], wideVs2: Referable[Bool],
      readsVs1: Referable[Bool], readsVs2: Referable[Bool], readsVd: Referable[Bool],
      writesMask: Referable[Bool], isWidenRed: Referable[Bool], isMerge: Referable[Bool])

  private def decodeFpDecOps(
      parameter: DitDahA1Parameter, insn: Referable[UInt], vtype: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): FpDecOps =
    import VectorFpOp.*
    val bits = insn.asBits
    val isOpV = bits.bits(6, 0) === 0x57.B(7)
    val f3 = bits.bits(14, 12)
    val vs1 = bits.bits(19, 15).asUInt
    val vs2 = bits.bits(24, 20).asUInt
    val vm = bits.bit(25)
    val f6 = bits.bits(31, 26).asUInt
    val isFvv = isOpV & (f3 === 1.B(3))
    val isFvf = isOpV & (f3 === 5.B(3))
    val isFpOpcode = isFvv | isFvf
    val isCvt = isFvv & (f6 === 0x12.U(6))
    val isUnary = isFvv & (f6 === 0x13.U(6))
    val sew = vtype.asBits.bits(5, 3).asUInt
    val sew32Or64 = (sew === 2.U(3)) | (sew === 3.U(3))
    val sew32Only = sew === 2.U(3)
    val sew16Or32 = (sew === 1.U(3)) | (sew === 2.U(3))
    val sewZvfhmin = sew32Only | (parameter.enableZvfhmin.B & (sew === 1.U(3)))
    val sewCats = Seq(sew32Or64, sew32Only, sew16Or32, sewZvfhmin)

    // Primary f6 tables (64 entries)
    val pOp = Array.fill(64)(0); val pKind = Array.fill(64)(0)
    val pWid = Array.fill(64)(false); val pWVs2 = Array.fill(64)(false)
    val pRVd = Array.fill(64)(false); val pWMask = Array.fill(64)(false)
    val pWRed = Array.fill(64)(false); val pSewCat = Array.fill(64)(0)
    val pVFvv = Array.fill(64)(false); val pVFvf = Array.fill(64)(false)

    def putP(k: Int, op: Int, fvv: Boolean, fvf: Boolean, kind: Int = KindLane,
             wid: Boolean = false, wVs2: Boolean = false, rVd: Boolean = false,
             wMask: Boolean = false, wRed: Boolean = false, sc: Int = 0): Unit =
      pOp(k) = op; pKind(k) = kind; pWid(k) = wid; pWVs2(k) = wVs2
      pRVd(k) = rVd; pWMask(k) = wMask; pWRed(k) = wRed; pSewCat(k) = sc
      pVFvv(k) = fvv; pVFvf(k) = fvf

    putP(0x00, Add, true, true); putP(0x02, Sub, true, true)
    putP(0x04, Min, true, true); putP(0x06, Max, true, true)
    putP(0x08, Sgnj, true, true); putP(0x09, Sgnjn, true, true); putP(0x0a, Sgnjx, true, true)
    putP(0x18, CmpEq, true, true, wMask = true); putP(0x19, CmpLe, true, true, wMask = true)
    putP(0x1b, CmpLt, true, true, wMask = true); putP(0x1c, CmpNe, true, true, wMask = true)
    putP(0x20, Div, true, true); putP(0x24, Mul, true, true)
    putP(0x28, Madd, true, true, rVd = true); putP(0x29, Nmadd, true, true, rVd = true)
    putP(0x2a, Msub, true, true, rVd = true); putP(0x2b, Nmsub, true, true, rVd = true)
    putP(0x2c, Macc, true, true, rVd = true); putP(0x2d, Nmacc, true, true, rVd = true)
    putP(0x2e, Msac, true, true, rVd = true); putP(0x2f, Nmsac, true, true, rVd = true)
    putP(0x30, Add, true, true, wid = true, sc = 1); putP(0x32, Sub, true, true, wid = true, sc = 1)
    putP(0x34, AddW, true, true, wid = true, wVs2 = true, sc = 1)
    putP(0x36, SubW, true, true, wid = true, wVs2 = true, sc = 1)
    putP(0x38, Mul, true, true, wid = true, sc = 1)
    putP(0x3c, Macc, true, true, wid = true, rVd = true, sc = 1)
    putP(0x3d, Nmacc, true, true, wid = true, rVd = true, sc = 1)
    putP(0x3e, Msac, true, true, wid = true, rVd = true, sc = 1)
    putP(0x3f, Nmsac, true, true, wid = true, rVd = true, sc = 1)
    // FVF only
    putP(0x0e, MoveBits, false, true, kind = KindSlide1Up)
    putP(0x0f, MoveBits, false, true, kind = KindSlide1Down)
    putP(0x17, Merge, false, true)
    putP(0x1d, CmpGt, false, true, wMask = true); putP(0x1f, CmpGe, false, true, wMask = true)
    putP(0x21, RDiv, false, true); putP(0x27, RSub, false, true)
    // FVV only
    putP(0x01, Add, true, false, kind = KindReduction)
    putP(0x03, Add, true, false, kind = KindReduction)
    putP(0x05, Min, true, false, kind = KindReduction)
    putP(0x07, Max, true, false, kind = KindReduction)
    putP(0x31, AddW, true, false, kind = KindReduction, wRed = true, sc = 1)
    putP(0x33, AddW, true, false, kind = KindReduction, wRed = true, sc = 1)

    // Cvt vs1 tables (32 entries)
    val cHit = Array.fill(32)(false); val cOp = Array.fill(32)(0)
    val cWid = Array.fill(32)(false); val cNar = Array.fill(32)(false); val cSC = Array.fill(32)(0)
    def putC(k: Int, op: Int, wid: Boolean = false, nar: Boolean = false, sc: Int = 0): Unit =
      cHit(k) = true; cOp(k) = op; cWid(k) = wid; cNar(k) = nar; cSC(k) = sc
    putC(0x00, CvtXuF); putC(0x01, CvtXF); putC(0x02, CvtFXu); putC(0x03, CvtFX)
    putC(0x06, CvtRtzXuF); putC(0x07, CvtRtzXF)
    putC(0x08, CvtXuF, wid = true, sc = 1); putC(0x09, CvtXF, wid = true, sc = 1)
    putC(0x0a, CvtFXu, wid = true, sc = 2); putC(0x0b, CvtFX, wid = true, sc = 2)
    putC(0x0c, CvtFF, wid = true, sc = 3); putC(0x0e, CvtRtzXuF, wid = true, sc = 1); putC(0x0f, CvtRtzXF, wid = true, sc = 1)
    putC(0x10, CvtXuF, nar = true, sc = 2); putC(0x11, CvtXF, nar = true, sc = 2)
    putC(0x12, CvtFXu, nar = true, sc = 1); putC(0x13, CvtFX, nar = true, sc = 1)
    putC(0x14, CvtFF, nar = true, sc = 3); putC(0x15, CvtRodFF, nar = true, sc = 1)
    putC(0x16, CvtRtzXuF, nar = true, sc = 2); putC(0x17, CvtRtzXF, nar = true, sc = 2)

    // Unary vs1 tables (32 entries)
    val uHit = Array.fill(32)(false); val uOp = Array.fill(32)(0)
    uHit(0x00) = true; uOp(0x00) = Sqrt
    uHit(0x04) = true; uOp(0x04) = Rsqrt7
    uHit(0x05) = true; uOp(0x05) = Rec7
    uHit(0x10) = true; uOp(0x10) = Class

    val cMvFS = isFvv & (f6 === 0x10.U(6)) & vm & (vs1 === 0.U(5))
    val cMvSF = isFvf & (f6 === 0x10.U(6)) & vm & (vs2 === 0.U(5))
    val cFmvVF = isFvf & (f6 === 0x17.U(6)) & vm & (vs2 === 0.U(5))
    val isMerge = isFvf & (f6 === 0x17.U(6)) & !vm
    val f17Block = isFvf & (f6 === 0x17.U(6)) & vm & (vs2 =/= 0.U(5))

    val pHit = ((isFvv & lutBool(f6, pVFvv.toSeq)) | (isFvf & lutBool(f6, pVFvf.toSeq))) & !f17Block
    val pSewOk = muxTreeBool(lutUInt(f6, 2, pSewCat.toSeq), sewCats)
    val cvtHit = isCvt & lutBool(vs1, cHit.toSeq)
    val cvtSewOk = muxTreeBool(lutUInt(vs1, 2, cSC.toSeq), sewCats)
    val unHit = isUnary & lutBool(vs1, uHit.toSeq)

    val hitWithSew = (pHit & pSewOk) | (cvtHit & cvtSewOk) | ((unHit | cMvFS | cMvSF) & sew32Or64)
    val op = isCvt.?(lutUInt(vs1, 6, cOp.toSeq),
      isUnary.?(lutUInt(vs1, 6, uOp.toSeq),
        (cMvFS | cMvSF).?(MoveBits.U(6), lutUInt(f6, 6, pOp.toSeq))))
    val kind = cMvFS.?(KindMvFS.U(3), cMvSF.?(KindMvSF.U(3),
      (isCvt | isUnary).?(KindLane.U(3), lutUInt(f6, 3, pKind.toSeq))))
    val wid = isCvt.?(lutBool(vs1, cWid.toSeq), !isUnary & !cMvFS & !cMvSF & lutBool(f6, pWid.toSeq))
    val nar = isCvt & lutBool(vs1, cNar.toSeq)
    val wideVs2 = isCvt.?(nar, !isUnary & !cMvFS & !cMvSF & lutBool(f6, pWVs2.toSeq))
    val readsVs1 = isFvv & !(isCvt | cMvFS | isUnary)
    val readsVs2 = !(cMvSF | cFmvVF)
    val readsVd = !isCvt & !isUnary & !cMvFS & !cMvSF & lutBool(f6, pRVd.toSeq)
    val writesMask = !isCvt & !isUnary & !cMvFS & !cMvSF & lutBool(f6, pWMask.toSeq)
    val isWidenRed = isFvv & !isCvt & !isUnary & !cMvFS & lutBool(f6, pWRed.toSeq)

    FpDecOps(isFpOpcode, hitWithSew, op, kind, isFvf, wid, nar, wideVs2,
      readsVs1, readsVs2, readsVd, writesMask, isWidenRed, isMerge)

  private final case class PermDecOps(
      matched: Referable[Bool], op: Referable[UInt], widening: Referable[Bool],
      cat: Referable[UInt])

  private def decodePermDecOps(instruction: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): PermDecOps =
    import VectorPermOp.*
    val insn = instruction.asBits
    val isOpV = insn.bits(6, 0) === 0x57.B(7)
    val f3 = insn.bits(14, 12)
    val vs1 = insn.bits(19, 15).asUInt
    val vs2 = insn.bits(24, 20).asUInt
    val f6 = insn.bits(31, 26).asUInt
    val isOpiVv = isOpV & (f3 === 0.B(3))
    val isOpmVv = isOpV & (f3 === 2.B(3))
    val isOpiVi = isOpV & (f3 === 3.B(3))
    val isOpiVx = isOpV & (f3 === 4.B(3))
    val isOpmVx = isOpV & (f3 === 6.B(3))

    val isMaskLog = isOpmVv & (f6.asBits.bits(5, 3) === 3.B(3))
    val isIntRed = isOpmVv & (f6.asBits.bits(5, 3) === 0.B(3))
    val maskLogOp = muxTreeUInt(f6.asBits.bits(2, 0).asUInt,
      Seq(Vmandn.U(6), Vmand.U(6), Vmor.U(6), Vmxor.U(6), Vmorn.U(6), Vmnand.U(6), Vmnor.U(6), Vmxnor.U(6)))
    val intRedOp = (1.B(1) ## 0.B(2) ## f6.asBits.bits(2, 0)).asUInt

    // Legal category codes (4 bits, evaluated in sDecode1):
    // 0: vm, 1: true, 2: vd!=vs2 & maskDestOk, 3: vdAlign & !vs2InVd & maskDestOk,
    // 4: vdAlign & maskDestOk, 5: vm & align2, 6: vm & align4, 7: vm & align8,
    // 8: vdAlign & vs2Align & vd!=vs2 & maskDestOk, 9: vdAlign & vs2Align & maskDestOk,
    // 10: gatherVv, 11: gatherEi16, 12: compress, 13: vs2Align, 14: sew<3 & vs2Align
    val cWredU = isOpiVv & (f6 === 0x30.U(6))
    val cWredS = isOpiVv & (f6 === 0x31.U(6))
    val items: Seq[(Referable[Bool], Int, Int)] = Seq(
      (isOpmVv & (f6 === 0x10.U(6)) & (vs1 === 0x00.U(5)), VmvXS, 0),
      (isOpmVv & (f6 === 0x10.U(6)) & (vs1 === 0x10.U(5)), Vcpop, 1),
      (isOpmVv & (f6 === 0x10.U(6)) & (vs1 === 0x11.U(5)), Vfirst, 1),
      (isOpmVv & (f6 === 0x14.U(6)) & (vs1 === 0x01.U(5)), Vmsbf, 2),
      (isOpmVv & (f6 === 0x14.U(6)) & (vs1 === 0x02.U(5)), Vmsof, 2),
      (isOpmVv & (f6 === 0x14.U(6)) & (vs1 === 0x03.U(5)), Vmsif, 2),
      (isOpmVv & (f6 === 0x14.U(6)) & (vs1 === 0x10.U(5)), Viota, 3),
      (isOpmVv & (f6 === 0x14.U(6)) & (vs1 === 0x11.U(5)) & (vs2 === 0.U(5)), Vid, 4),
      (isOpmVx & (f6 === 0x10.U(6)) & (vs2 === 0.U(5)), VmvSX, 0),
      (isOpiVi & (f6 === 0x27.U(6)) & (vs1 === 0.U(5)), Vmv1r, 0),
      (isOpiVi & (f6 === 0x27.U(6)) & (vs1 === 1.U(5)), Vmv2r, 5),
      (isOpiVi & (f6 === 0x27.U(6)) & (vs1 === 3.U(5)), Vmv4r, 6),
      (isOpiVi & (f6 === 0x27.U(6)) & (vs1 === 7.U(5)), Vmv8r, 7),
      (isOpiVx & (f6 === 0x0e.U(6)), VslideupVx, 8),
      (isOpiVi & (f6 === 0x0e.U(6)), VslideupVi, 8),
      (isOpiVx & (f6 === 0x0f.U(6)), VslidedownVx, 9),
      (isOpiVi & (f6 === 0x0f.U(6)), VslidedownVi, 9),
      (isOpmVx & (f6 === 0x0e.U(6)), Vslide1upVx, 8),
      (isOpmVx & (f6 === 0x0f.U(6)), Vslide1downVx, 9),
      (isOpiVv & (f6 === 0x0c.U(6)), VrgatherVv, 10),
      (isOpiVx & (f6 === 0x0c.U(6)), VrgatherVx, 8),
      (isOpiVi & (f6 === 0x0c.U(6)), VrgatherVi, 8),
      (isOpiVv & (f6 === 0x0e.U(6)), Vrgatherei16Vv, 11),
      (isOpmVv & (f6 === 0x17.U(6)), VcompressVm, 12),
      (cWredU, Vwredsumu, 14),
      (cWredS, Vwredsum, 14)
    )
    val matched = balancedOr(Seq(isMaskLog, isIntRed) ++ items.map(_._1))
    val op = isMaskLog.?(maskLogOp, isIntRed.?(intRedOp, balancedOrUInt(6, items.map(x => (x._1, x._2)))))
    val cat = isMaskLog.?(0.U(4), isIntRed.?(13.U(4), balancedOrUInt(4, items.map(x => (x._1, x._3)))))
    PermDecOps(matched, op, cWredU | cWredS, cat)

  private final case class LsuDecOps(
      isLsuOp: Referable[Bool], isStore: Referable[Bool], mode: Referable[UInt],
      fof: Referable[Bool], wholeReg: Referable[Bool], maskMem: Referable[Bool],
      nf: Referable[UInt], encEew: Referable[UInt], dataEew: Referable[UInt],
      indexEew: Referable[UInt], masked: Referable[Bool], strideIsScalar2: Referable[Bool],
      dataEmulLog2: Referable[UInt], emulEncLog2: Referable[UInt], emulEncLegal: Referable[Bool],
      totalDataRegs: Referable[UInt], idxEmulRegs: Referable[UInt],
      isUnitNormal: Referable[Bool], isIndexed: Referable[Bool])

  private def decodeLsuDecOps(disp: Referable[VectorDispatch])
      (using Arena, Context, Block, InstanceContext): LsuDecOps =
    val insn = disp.instruction.asBits
    val opcode = insn.bits(6, 0)
    val f3 = insn.bits(14, 12)
    val vs2 = insn.bits(24, 20).asUInt
    val vm = insn.bit(25)
    val mop = insn.bits(27, 26).asUInt
    val nf = insn.bits(31, 29).asUInt

    val isLoad = opcode === 0x07.B(7)
    val isStore = opcode === 0x27.B(7)
    val f3Vec = (f3 === 0.B(3)) | (f3 === 5.B(3)) | (f3 === 6.B(3)) | (f3 === 7.B(3))
    val isLsuOp = (isLoad | isStore) & f3Vec

    val encEew = balancedOrUInt(2, Seq((f3 === 5.B(3), 1), (f3 === 6.B(3), 2), (f3 === 7.B(3), 3)))
    val isUnit = mop === 0.U(2)
    val isStrided = mop === 2.U(2)
    val isIndexed = mop.asBits.bit(0)
    val isUnitNormal = isUnit & (vs2 === 0.U(5))
    val isWholeReg = isUnit & (vs2 === 8.U(5))
    val isMaskMem = isUnit & (vs2 === 11.U(5))
    val isFof = isUnit & isLoad & (vs2 === 16.U(5))

    val vsew = disp.csr.vtype.asBits.bits(4, 3).asUInt
    val vlmul = disp.csr.vtype.asBits.bits(2, 0).asUInt
    val sLmul = (vlmul.asBits.bit(2).?(3.B(2), 0.B(2)) ## vlmul.asBits).asSInt
    val sEncEew = (0.B(3) ## encEew.asBits).asSInt
    val sVsew = (0.B(3) ## vsew.asBits).asSInt
    val sEmulEnc = ((sLmul + sEncEew) - sVsew).asBits.bits(4, 0).asSInt
    val emulEncLegal = (sEmulEnc >= (-3).S(5)) & (sEmulEnc <= 3.S(5))

    val emulEncLog2 = (sEmulEnc <= 0.S(5)).?(0.U(2), sEmulEnc.asBits.bits(1, 0).asUInt)
    val emulLmulLog2 = (sLmul <= 0.S(5)).?(0.U(2), sLmul.asBits.bits(1, 0).asUInt)
    val dataEmulLog2 = isIndexed.?(emulLmulLog2, emulEncLog2)
    val idxEmulRegs = muxTreeUInt(emulEncLog2, Seq(1.U(4), 2.U(4), 4.U(4), 8.U(4)))
    val nfields = ((0.B(1) ## nf.asBits).asUInt + 1.U(4)).asBits.bits(3, 0).asUInt
    val totalDataRegs = muxTreeUInt(dataEmulLog2, Seq(
      (0.B(3) ## nfields.asBits).asUInt,
      (0.B(2) ## nfields.asBits ## 0.B(1)).asUInt,
      (0.B(1) ## nfields.asBits ## 0.B(2)).asUInt,
      (nfields.asBits ## 0.B(3)).asUInt
    ))
    val dataEew = isIndexed.?(vsew, (isMaskMem | (isWholeReg & isStore)).?(0.U(2), encEew))
    val indexEew = isIndexed.?(encEew, dataEmulLog2)
    val masked = !vm & !isWholeReg & !isMaskMem

    LsuDecOps(isLsuOp, isStore, mop, isFof, isWholeReg, isMaskMem, nf, encEew,
      dataEew, indexEew, masked, isStrided, dataEmulLog2, emulEncLog2, emulEncLegal,
      totalDataRegs, idxEmulRegs, isUnitNormal, isIndexed)

  private def evalLegality(
      vlBits: Int, disp: Reg[VectorDispatch],
      cInsn: Referable[Bits], cVd: Referable[UInt], cVs1: Referable[UInt], cVs2: Referable[UInt],
      cVm: Referable[Bool], cOldVill: Referable[Bool], cOldSew: Referable[UInt],
      cOldLmul: Referable[UInt], cSew: Referable[UInt], cVstartExt: Referable[UInt],
      d0NarrowRegs: Reg[UInt], d0WideEmul: Reg[UInt], d0WideEmulOk: Reg[Bool], d0WideLmulFp: Reg[UInt],
      d0Emul16Ok: Reg[Bool], d0Emul16U3: Reg[UInt], d0Emul16Regs: Reg[UInt],
      d0ExtOk0: Reg[Bool], d0ExtOk1: Reg[Bool], d0ExtOk2: Reg[Bool],
      d0IsVset: Reg[Bool], d0IsVsetivli: Reg[Bool], d0VsetRawLo: Reg[UInt],
      d0VsetNewTypeOk: Reg[Bool], d0VsetNewVlmax: Reg[UInt], d0VsetOldVlmax: Reg[UInt],
      d0VsetAvlHiZero: Reg[Bool], d0VsetAvlLo: Reg[UInt], d0VstartZero: Reg[Bool],
      d0IntValid: Reg[Bool], d0IntUseScalar: Reg[Bool], d0IntImmZext: Reg[Bool], d0IntIsVrorVi: Reg[Bool],
      intWidReg: Reg[Bool], intNarReg: Reg[Bool], intWideVs2Reg: Reg[Bool], intMaskDestReg: Reg[Bool],
      intNeedsVs1Reg: Reg[Bool], intNeedsVs2Reg: Reg[Bool], intExtShiftReg: Reg[UInt],
      d0FpIsOpcode: Reg[Bool], d0FpHitSew: Reg[Bool], fpKindReg: Reg[UInt],
      fpWidReg: Reg[Bool], fpNarReg: Reg[Bool], fpWideVs2Reg: Reg[Bool],
      fpRdVs1Reg: Reg[Bool], fpRdVs2Reg: Reg[Bool], fpWrMaskReg: Reg[Bool],
      d0PermMatched: Reg[Bool], d0PermCat: Reg[UInt],
      d0LsuIsOp: Reg[Bool], lsuIsStoreReg: Reg[Bool], lsuFofReg: Reg[Bool],
      lsuWholeReg: Reg[Bool], lsuMaskMemReg: Reg[Bool], lsuNfReg: Reg[UInt],
      d0LsuEncEew: Reg[UInt], lsuStrideS2Reg: Reg[Bool], lsuEmulLog2Reg: Reg[UInt],
      d0LsuEmulEncLog2: Reg[UInt], d0LsuEmulEncOk: Reg[Bool], d0LsuTotDataRegs: Reg[UInt],
      d0LsuIdxEmulRegs: Reg[UInt], d0LsuIsUnitNorm: Reg[Bool], d0LsuIsIndexed: Reg[Bool])
      (using Arena, Context, Block, InstanceContext)
      : (Referable[UInt], Referable[UInt], Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt]) =
    val keepVlMode = !d0IsVsetivli & (cVs1 === 0.U(5)) & (cVd === 0.U(5))
    val setMaxMode = !d0IsVsetivli & (cVs1 === 0.U(5)) & (cVd =/= 0.U(5))
    val vsetLegal = d0VsetNewTypeOk & (!keepVlMode | (!cOldVill & (d0VsetNewVlmax === d0VsetOldVlmax)))
    val minAvl = (d0VsetAvlHiZero & (d0VsetAvlLo < d0VsetNewVlmax)).?(d0VsetAvlLo, d0VsetNewVlmax)
    val finalVl = vsetLegal.?(keepVlMode.?(disp.csr.vl, setMaxMode.?(d0VsetNewVlmax, minAvl)), 0.U(vlBits))

    val nRegs5 = (0.B(1) ## d0NarrowRegs.asBits).asUInt
    val nRegs6 = (0.B(2) ## d0NarrowRegs.asBits).asUInt
    val vd6 = (0.B(1) ## cVd.asBits).asUInt
    val vs1_6 = (0.B(1) ## cVs1.asBits).asUInt
    val vs2_6 = (0.B(1) ## cVs2.asBits).asUInt
    val vdEnd6 = (vd6 + nRegs6).asBits.bits(5, 0).asUInt
    val vs1End6 = (vs1_6 + nRegs6).asBits.bits(5, 0).asUInt
    val vs2End6 = (vs2_6 + nRegs6).asBits.bits(5, 0).asUInt
    val vs2WideEnd6 = (vs2End6 + nRegs6).asBits.bits(5, 0).asUInt
    val lmulGe1 = cOldLmul <= 3.U(3)
    val lmulGt1 = (cOldLmul >= 1.U(3)) & lmulGe1
    val vdAlL = regGroupAligned(cVd, cOldLmul)
    val vdAlW = regGroupAligned(cVd, d0WideEmul)
    val vs2AlL = regGroupAligned(cVs2, cOldLmul)
    val vs2AlW = regGroupAligned(cVs2, d0WideEmul)
    val vs1AlL = regGroupAligned(cVs1, cOldLmul)
    val vdAlWFp = regGroupAligned(cVd, d0WideLmulFp)
    val vs2AlWFp = regGroupAligned(cVs2, d0WideLmulFp)

    val intLegal = balancedAnd(Seq(
      d0IntValid, !cOldVill, d0VstartZero,
      !(intWidReg | intNarReg) | d0WideEmulOk,
      muxTreeBool(intExtShiftReg, Seq(true.B, d0ExtOk0, d0ExtOk1, d0ExtOk2)),
      intMaskDestReg | intWidReg.?(vdAlW, vdAlL),
      !intNeedsVs2Reg | (intWideVs2Reg | intNarReg).?(vs2AlW, (intExtShiftReg =/= 0.U(2)).?(true.B, vs2AlL)),
      !intNeedsVs1Reg | vs1AlL,
      cVm | intMaskDestReg | (cVd =/= 0.U(5)),
      !(intWidReg & !intWideVs2Reg & intNeedsVs2Reg & (cVs2 === cVd)),
      !(intWidReg & intNeedsVs1Reg & (cVs1 === cVd)),
      !(intNarReg & lmulGe1 & (cVd === ((cVs2 + nRegs5).asBits.bits(4, 0).asUInt))),
      !(intMaskDestReg & lmulGt1 & (cVd > cVs2) & (vd6 < vs2End6)),
      !(intMaskDestReg & intNeedsVs1Reg & lmulGt1 & (cVd > cVs1) & (vd6 < vs1End6))
    ))

    val fpIsRed = fpKindReg === VectorFpOp.KindReduction.U(3)
    val fpIsMvFS = fpKindReg === VectorFpOp.KindMvFS.U(3)
    val fpIsMvSF = fpKindReg === VectorFpOp.KindMvSF.U(3)
    val fpIsSl1U = fpKindReg === VectorFpOp.KindSlide1Up.U(3)
    val fpLegal = balancedAnd(Seq(
      d0FpHitSew, disp.csr.fpEnabled, !cOldVill, disp.csr.frm <= 4.U(3), d0VstartZero,
      !(fpWidReg | fpNarReg) | (cOldLmul =/= 3.U(3)),
      fpIsRed | fpIsMvFS | fpIsMvSF | fpWrMaskReg | fpWidReg.?(vdAlWFp, vdAlL),
      !fpRdVs2Reg | fpIsMvFS | (fpWideVs2Reg | fpNarReg).?(vs2AlWFp, vs2AlL),
      !fpRdVs1Reg | fpIsRed | vs1AlL,
      !(!cVm & !fpWrMaskReg & !fpIsRed & (cVd === 0.U(5))),
      !(fpIsSl1U & (cVd === cVs2)),
      !(fpWidReg & !fpWideVs2Reg & fpRdVs2Reg & lmulGe1.?((vs2_6 >= vd6) & (vs2_6 < vdEnd6), cVs2 === cVd)),
      !(fpWidReg & fpRdVs1Reg & lmulGe1.?((vs1_6 >= vd6) & (vs1_6 < vdEnd6), cVs1 === cVd)),
      !(fpNarReg & lmulGe1 & (vd6 >= vs2End6) & (vd6 < vs2WideEnd6)),
      !(fpWrMaskReg & lmulGt1 & (vd6 > vs2_6) & (vd6 < vs2End6)),
      !(fpWrMaskReg & fpRdVs1Reg & lmulGt1 & (vd6 > vs1_6) & (vd6 < vs1End6))
    ))

    val maskDestOk = cVm | (cVd =/= 0.U(5))
    val vs1E16End6 = (vs1_6 + (0.B(2) ## d0Emul16Regs.asBits).asUInt).asBits.bits(5, 0).asUInt
    val vs2InVd = (vs2_6 >= vd6) & (vs2_6 < vdEnd6)
    val vs1InVd = (vs1_6 >= vd6) & (vs1_6 < vdEnd6)
    val vdVs1E16Ov = (vd6 < vs1E16End6) & (vs1_6 < vdEnd6)
    val permCatOk = muxTreeBool(d0PermCat, Seq(
      cVm,
      true.B,
      (cVd =/= cVs2) & maskDestOk,
      vdAlL & !vs2InVd & maskDestOk,
      vdAlL & maskDestOk,
      cVm & !cVd.asBits.bit(0) & !cVs2.asBits.bit(0),
      cVm & (cVd.asBits.bits(1, 0) === 0.B(2)) & (cVs2.asBits.bits(1, 0) === 0.B(2)),
      cVm & (cVd.asBits.bits(2, 0) === 0.B(3)) & (cVs2.asBits.bits(2, 0) === 0.B(3)),
      vdAlL & vs2AlL & (cVd =/= cVs2) & maskDestOk,
      vdAlL & vs2AlL & maskDestOk,
      vdAlL & vs2AlL & vs1AlL & (cVd =/= cVs2) & (cVd =/= cVs1) & maskDestOk,
      d0Emul16Ok & vdAlL & vs2AlL & regGroupAligned(cVs1, d0Emul16U3) & (cVd =/= cVs2) & !vdVs1E16Ov & maskDestOk,
      cVm & vdAlL & vs2AlL & (cVd =/= cVs2) & !vs1InVd,
      vs2AlL,
      (cSew < 3.U(2)) & vs2AlL,
      false.B
    ))
    val permLegal = d0PermMatched & !cOldVill & d0VstartZero & permCatOk

    val lsuMew = cInsn.bit(28)
    val vd7 = (0.B(2) ## cVd.asBits).asUInt
    val vs2_7 = (0.B(2) ## cVs2.asBits).asUInt
    val lsuVdEnd = (vd7 + d0LsuTotDataRegs).asBits.bits(6, 0).asUInt
    val lsuVs2End = (vs2_7 + (0.B(3) ## d0LsuIdxEmulRegs.asBits).asUInt).asBits.bits(6, 0).asUInt
    val lsuCommonOk = !cOldVill & !lsuMew & d0LsuEmulEncOk & (d0LsuTotDataRegs <= 8.U(7)) &
      regGroupAligned2(cVd, lsuEmulLog2Reg) & (lsuVdEnd <= 32.U(7)) & (lsuIsStoreReg | cVm | (cVd =/= 0.U(5)))
    val idxOverlaps = (vd7 < lsuVs2End) & (vs2_7 < lsuVdEnd)
    val idxOvLegal = lsuIsStoreReg | !idxOverlaps | (
      (lsuNfReg === 0.U(3)) & (
        (cSew === d0LsuEncEew) |
        ((cSew < d0LsuEncEew) & (cVd === cVs2)) |
        ((cSew > d0LsuEncEew) & (lsuEmulLog2Reg > d0LsuEmulEncLog2) & (lsuVs2End === lsuVdEnd))
      )
    )
    val wholeNfOk = (lsuNfReg === 0.U(3)) | (lsuNfReg === 1.U(3)) | (lsuNfReg === 3.U(3)) | (lsuNfReg === 7.U(3))
    val wholeLegal = lsuWholeReg & !lsuMew & wholeNfOk & cVm & (!lsuIsStoreReg | (d0LsuEncEew === 0.U(2))) &
      ((cVd.asBits & (0.B(2) ## lsuNfReg.asBits)).asUInt === 0.U(5))
    val maskMemLegal = lsuMaskMemReg & !cOldVill & !lsuMew & (lsuNfReg === 0.U(3)) & cVm & (d0LsuEncEew === 0.U(2))
    val normalLegal = (d0LsuIsUnitNorm | lsuFofReg | lsuStrideS2Reg) & lsuCommonOk
    val indexedLegal = d0LsuIsIndexed & lsuCommonOk & regGroupAligned2(cVs2, d0LsuEmulEncLog2) & idxOvLegal
    val lsuLegal = d0LsuIsOp & (wholeLegal | maskMemLegal | normalLegal | indexedLegal)

    val vecEn = disp.csr.vectorEnabled
    val selVset = vecEn & d0IsVset
    val selLsu  = vecEn & !d0IsVset & d0LsuIsOp & lsuLegal
    val selFp   = vecEn & !d0IsVset & !d0LsuIsOp & d0FpIsOpcode & fpLegal
    val selPerm = vecEn & !d0IsVset & !d0LsuIsOp & !d0FpIsOpcode & d0PermMatched & permLegal
    val selInt  = vecEn & !d0IsVset & !d0LsuIsOp & !d0FpIsOpcode & !d0PermMatched & intLegal
    val nextEngine = balancedOrUInt(3, Seq(
      (selVset, EngVset), (selLsu, EngLsu), (selFp, EngFp), (selPerm, EngPerm), (selInt, EngInt)))

    val imm5Sext = (cVs1.asBits.bit(4).?(((BigInt(1) << 59) - 1).B(59), 0.B(59)) ## cVs1.asBits).asUInt
    val imm5Zext = (0.B(59) ## cVs1.asBits).asUInt
    val imm6Vror = (0.B(58) ## cInsn.bit(26).asBits ## cVs1.asBits).asUInt
    val intScalarVal = d0IntUseScalar.?(disp.scalar1, d0IntIsVrorVi.?(imm6Vror, d0IntImmZext.?(imm5Zext, imm5Sext)))
    val noBody = (disp.csr.vl === 0.U(vlBits)) | (cVstartExt >= disp.csr.vl)
    (nextEngine, finalVl, !vsetLegal, vsetLegal.?(d0VsetRawLo, 0.U(8)), noBody, splat64(intScalarVal, cSew))

  private def connectDecodePipeline(
      parameter: DitDahA1Parameter,
      dispatch: Referable[Decoupled[VectorDispatch]],
      flush: Referable[Bool],
      decPopIdle: Referable[Bool],
      decPopQ: Referable[Bool])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope)
      : (Referable[Bool], Referable[VectorDecEntry], Referable[Bool], Referable[VectorDecEntry], Referable[Bool]) =
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val vlen = parameter.vectorVlen
    val groupBeatBits = parameter.vectorGroupBeatBits

    val d1Valid = RegInit(false.B)
    val d1Disp = Reg(new VectorDispatch(parameter))

    val d1IsVset         = RegInit(false.B)
    val d1IsVsetivli     = RegInit(false.B)
    val d1VsetRawLo      = RegInit(0.U(8))
    val d1VsetNewTypeOk  = RegInit(false.B)
    val d1VsetNewVlmax   = RegInit(0.U(vlBits))
    val d1VsetOldVlmax   = RegInit(0.U(vlBits))
    val d1VsetAvlHiZero  = RegInit(false.B)
    val d1VsetAvlLo      = RegInit(0.U(vlBits))
    val d1VstartZero     = RegInit(false.B)
    val d1IntValid       = RegInit(false.B)
    val d1IntUseScalar   = RegInit(false.B)
    val d1IntImmZext     = RegInit(false.B)
    val d1IntIsVrorVi    = RegInit(false.B)
    val d1FpIsOpcode     = RegInit(false.B)
    val d1FpHitSew       = RegInit(false.B)
    val d1PermMatched    = RegInit(false.B)
    val d1PermCat        = RegInit(0.U(4))
    val d1LsuIsOp        = RegInit(false.B)
    val d1LsuEncEew      = RegInit(0.U(2))
    val d1LsuEmulEncLog2 = RegInit(0.U(2))
    val d1LsuEmulEncOk   = RegInit(false.B)
    val d1LsuTotDataRegs = RegInit(0.U(7))
    val d1LsuIdxEmulRegs = RegInit(0.U(4))
    val d1LsuIsUnitNorm  = RegInit(false.B)
    val d1LsuIsIndexed   = RegInit(false.B)
    val d1NarrowRegs     = RegInit(1.U(4))
    val d1WideEmul       = RegInit(0.U(3))
    val d1WideEmulOk     = RegInit(false.B)
    val d1WideLmulFp     = RegInit(0.U(3))
    val d1Emul16Ok       = RegInit(false.B)
    val d1Emul16U3       = RegInit(0.U(3))
    val d1Emul16Regs     = RegInit(1.U(4))
    val d1ExtOk0         = RegInit(false.B)
    val d1ExtOk1         = RegInit(false.B)
    val d1ExtOk2         = RegInit(false.B)
    val d1VlMinus1       = RegInit(0.U(vlBits))
    val d1LastBeat       = RegInit(0.U(groupBeatBits))

    val d1IntOp        = RegInit(0.U(7))
    val d1IntSigned    = RegInit(false.B)
    val d1IntWid       = RegInit(false.B)
    val d1IntNar       = RegInit(false.B)
    val d1IntWideVs2   = RegInit(false.B)
    val d1IntWideVd    = RegInit(false.B)
    val d1IntMaskDest  = RegInit(false.B)
    val d1IntCarryMask = RegInit(false.B)
    val d1IntNeedsVs1  = RegInit(false.B)
    val d1IntNeedsVs2  = RegInit(false.B)
    val d1IntNeedsVd   = RegInit(false.B)
    val d1IntExtShift  = RegInit(0.U(2))

    val d1FpOp       = RegInit(0.U(6))
    val d1FpKind     = RegInit(0.U(3))
    val d1FpScalarVf = RegInit(false.B)
    val d1FpWid      = RegInit(false.B)
    val d1FpNar      = RegInit(false.B)
    val d1FpWideVs2  = RegInit(false.B)
    val d1FpRdVs1    = RegInit(false.B)
    val d1FpRdVs2    = RegInit(false.B)
    val d1FpRdVd     = RegInit(false.B)
    val d1FpWrMask   = RegInit(false.B)
    val d1FpWidenRed = RegInit(false.B)
    val d1FpIsMerge  = RegInit(false.B)

    val d1PermOp  = RegInit(0.U(6))
    val d1PermWid = RegInit(false.B)

    val d1LsuIsStore  = RegInit(false.B)
    val d1LsuMode     = RegInit(0.U(2))
    val d1LsuFof      = RegInit(false.B)
    val d1LsuWhole    = RegInit(false.B)
    val d1LsuMaskMem  = RegInit(false.B)
    val d1LsuNf       = RegInit(0.U(3))
    val d1LsuDataEew  = RegInit(0.U(2))
    val d1LsuIndexEew = RegInit(0.U(2))
    val d1LsuMasked   = RegInit(false.B)
    val d1LsuStrideS2 = RegInit(false.B)
    val d1LsuEmulLog2 = RegInit(0.U(2))

    val decQ = Reg(Vec(4, new VectorDecEntry(parameter)))
    val decQHead = RegInit(0.U(2))
    val decQTail = RegInit(0.U(2))
    val decQCount = RegInit(0.U(3))
    val decQEmpty = decQCount === 0.U(3)
    val decQFull = decQCount === 4.U(3)

    val d1CanAdvance = !decQFull
    dispatch.ready := (!d1Valid | d1CanAdvance) & !flush

    // D0 decode logic from registered dispatch.bits
    val d0In = dispatch.bits
    val c0Insn = d0In.instruction.asBits
    val c0Opcode = c0Insn.bits(6, 0)
    val c0Vd = c0Insn.bits(11, 7).asUInt
    val c0Funct3 = c0Insn.bits(14, 12)
    val c0Vs1 = c0Insn.bits(19, 15).asUInt
    val c0Vs2 = c0Insn.bits(24, 20).asUInt
    val c0OldSew = d0In.csr.vtype.asBits.bits(5, 3).asUInt
    val c0OldLmul = d0In.csr.vtype.asBits.bits(2, 0).asUInt
    val c0Sew = d0In.csr.vtype.asBits.bits(4, 3).asUInt

    val isOpV = c0Opcode === 0x57.B(7)
    val isVsetvli = isOpV & (c0Funct3 === 7.B(3)) & !c0Insn.bit(31)
    val isVsetivli = isOpV & (c0Funct3 === 7.B(3)) & (c0Insn.bits(31, 30) === 3.B(2))
    val isVsetvl = isOpV & (c0Funct3 === 7.B(3)) & (c0Insn.bits(31, 25) === 0x40.B(7))
    val isVset = isVsetvli | isVsetivli | isVsetvl
    val rawVtype = isVsetvl.?(d0In.scalar2,
      isVsetivli.?((0.B(54) ## c0Insn.bits(29, 20)).asUInt, (0.B(53) ## c0Insn.bits(30, 20)).asUInt))
    val (newRatioOk, newVlmax) = computeVlmax(vlen, rawVtype.asBits.bits(5, 3).asUInt, rawVtype.asBits.bits(2, 0).asUInt, vlBits)
    val vtypeReservedZero = rawVtype.asBits.bits(63, 8) === 0.B(56)
    val (_, oldVlmax) = computeVlmax(vlen, c0OldSew, c0OldLmul, vlBits)
    val avlVal = isVsetivli.?((0.B(59) ## c0Vs1.asBits).asUInt, d0In.scalar1)
    val avlHiZero = avlVal.asBits.bits(63, vlBits) === 0.B(64 - vlBits)
    val avlLo = avlVal.asBits.bits(vlBits - 1, 0).asUInt

    val intD0 = decodeIntOps(d0In.instruction, parameter.enableZvbb)
    val fpD0 = decodeFpDecOps(parameter, d0In.instruction, d0In.csr.vtype)
    val permD0 = decodePermDecOps(d0In.instruction)
    val lsuD0 = decodeLsuDecOps(d0In)
    val narrowRegs = emulRegs(c0OldLmul)
    val beatsVal = if wordsShift == 0 then narrowRegs else (narrowRegs.asBits ## 0.B(wordsShift)).asUInt

    val d0SLmul = (c0OldLmul.asBits.bit(2).?(1.B(1), 0.B(1)) ## c0OldLmul.asBits).asSInt
    val d0SWideEmul = (d0SLmul + 1.S(4)).asBits.bits(3, 0).asSInt
    val d0WideEmulVal = d0SWideEmul.asBits.bits(2, 0).asUInt
    val d0WideEmulOkVal = (c0OldSew <= 2.U(3)) & (d0SWideEmul <= 3.S(4))
    val d0WideLmulFpVal = muxTreeUInt(c0OldLmul, Seq(1.U(3), 2.U(3), 3.U(3), 0.U(3), 0.U(3), 6.U(3), 7.U(3), 0.U(3)))
    val d0SEmul16 = ((d0SLmul + 1.S(4)) - (0.B(2) ## c0Sew.asBits).asSInt).asBits.bits(3, 0).asSInt
    val d0Emul16OkVal = (d0SEmul16 >= (-3).S(4)) & (d0SEmul16 <= 3.S(4))
    val d0Emul16U3Val = d0SEmul16.asBits.bits(2, 0).asUInt
    val d0Emul16RegsVal = emulRegs(d0Emul16U3Val)
    val d0NRegs5 = (0.B(1) ## narrowRegs.asBits).asUInt
    val d0NRegs6 = (0.B(2) ## narrowRegs.asBits).asUInt
    val d0Vd6 = (0.B(1) ## c0Vd.asBits).asUInt
    val d0Vs2_6 = (0.B(1) ## c0Vs2.asBits).asUInt
    val d0VdEnd6 = (d0Vd6 + d0NRegs6).asBits.bits(5, 0).asUInt
    val d0ExtOks = (1 to 3).map { sh =>
      val sE = (d0SLmul - sh.S(4)).asBits.bits(3, 0).asSInt
      val eU = sE.asBits.bits(2, 0).asUInt
      val sewOk = if sh == 1 then c0OldSew >= 1.U(3) else if sh == 2 then c0OldSew >= 2.U(3) else c0OldSew === 3.U(3)
      val eTop = ((c0Vd + d0NRegs5).asBits.bits(4, 0).asUInt - (0.B(1) ## emulRegs(eU).asBits).asUInt).asBits.bits(4, 0).asUInt
      val ovBad = (c0Vs2 >= c0Vd) & (d0Vs2_6 < d0VdEnd6) & ((sE < 0.S(4)) | (c0Vs2 =/= eTop))
      sewOk & (sE >= (-3).S(4)) & regGroupAligned(c0Vs2, eU) & !ovBad
    }

    // D1 legality evaluation from d1Disp and d1* registers
    val c1Insn = d1Disp.instruction.asBits
    val c1Vd = c1Insn.bits(11, 7).asUInt
    val c1Vs1 = c1Insn.bits(19, 15).asUInt
    val c1Vs2 = c1Insn.bits(24, 20).asUInt
    val c1Vm = c1Insn.bit(25)
    val c1OldVill = d1Disp.csr.vtype.asBits.bit(63)
    val c1OldSew = d1Disp.csr.vtype.asBits.bits(5, 3).asUInt
    val c1OldLmul = d1Disp.csr.vtype.asBits.bits(2, 0).asUInt
    val c1Sew = d1Disp.csr.vtype.asBits.bits(4, 3).asUInt
    val c1VstartExt = (0.B(vlBits - vstartBits) ## d1Disp.csr.vstart.asBits).asUInt

    val (nextEngine, finalVl, vsetVill, vsetVtypeLo, noBody, intSplatVal) = evalLegality(
      vlBits, d1Disp, c1Insn, c1Vd, c1Vs1, c1Vs2, c1Vm, c1OldVill, c1OldSew, c1OldLmul, c1Sew, c1VstartExt,
      d1NarrowRegs, d1WideEmul, d1WideEmulOk, d1WideLmulFp, d1Emul16Ok, d1Emul16U3, d1Emul16Regs,
      d1ExtOk0, d1ExtOk1, d1ExtOk2,
      d1IsVset, d1IsVsetivli, d1VsetRawLo, d1VsetNewTypeOk, d1VsetNewVlmax, d1VsetOldVlmax,
      d1VsetAvlHiZero, d1VsetAvlLo, d1VstartZero,
      d1IntValid, d1IntUseScalar, d1IntImmZext, d1IntIsVrorVi,
      d1IntWid, d1IntNar, d1IntWideVs2, d1IntMaskDest, d1IntNeedsVs1, d1IntNeedsVs2, d1IntExtShift,
      d1FpIsOpcode, d1FpHitSew, d1FpKind, d1FpWid, d1FpNar, d1FpWideVs2, d1FpRdVs1, d1FpRdVs2, d1FpWrMask,
      d1PermMatched, d1PermCat,
      d1LsuIsOp, d1LsuIsStore, d1LsuFof, d1LsuWhole, d1LsuMaskMem, d1LsuNf,
      d1LsuEncEew, d1LsuStrideS2, d1LsuEmulLog2, d1LsuEmulEncLog2, d1LsuEmulEncOk,
      d1LsuTotDataRegs, d1LsuIdxEmulRegs, d1LsuIsUnitNorm, d1LsuIsIndexed)

    val d1FpPar = (nextEngine === EngFp.U(3)) & !noBody &
      (d1FpKind === VectorFpOp.KindLane.U(3)) & !d1FpWid & !d1FpNar & !d1FpWrMask
    val d1IntPar = (nextEngine === EngInt.U(3)) & !noBody &
      VectorIntOp.streams(d1IntOp) & !d1IntWid & !d1IntNar
    val d1FpCont = (d1FpOp <= VectorFpOp.Mul.U(6)) |
      ((d1FpOp >= VectorFpOp.Macc.U(6)) & (d1FpOp <= VectorFpOp.Nmsub.U(6)))

    val d1Entry = Wire(new VectorDecEntry(parameter))
    d1Entry.disp :<= d1Disp
    d1Entry.engine := nextEngine
    d1Entry.isVset := d1Disp.csr.vectorEnabled & d1IsVset
    d1Entry.vsetVl := finalVl
    d1Entry.vsetVill := vsetVill
    d1Entry.vsetVtypeLo := vsetVtypeLo
    d1Entry.noBody := noBody
    d1Entry.vstartNonZero := !d1VstartZero
    d1Entry.lastBeat := d1LastBeat
    d1Entry.vlMinus1 := d1VlMinus1
    d1Entry.intSplatScalar := intSplatVal
    d1Entry.intOp := d1IntOp
    d1Entry.intSigned := d1IntSigned
    d1Entry.intWid := d1IntWid
    d1Entry.intNar := d1IntNar
    d1Entry.intWideVs2 := d1IntWideVs2
    d1Entry.intWideVd := d1IntWideVd
    d1Entry.intMaskDest := d1IntMaskDest
    d1Entry.intCarryMask := d1IntCarryMask
    d1Entry.intNeedsVs1 := d1IntNeedsVs1
    d1Entry.intNeedsVs2 := d1IntNeedsVs2
    d1Entry.intNeedsVd := d1IntNeedsVd
    d1Entry.intExtShift := d1IntExtShift
    d1Entry.fpOp := d1FpOp
    d1Entry.fpKind := d1FpKind
    d1Entry.fpScalarVf := d1FpScalarVf
    d1Entry.fpWid := d1FpWid
    d1Entry.fpNar := d1FpNar
    d1Entry.fpWideVs2 := d1FpWideVs2
    d1Entry.fpRdVs1 := d1FpRdVs1
    d1Entry.fpRdVs2 := d1FpRdVs2
    d1Entry.fpRdVd := d1FpRdVd
    d1Entry.fpWrMask := d1FpWrMask
    d1Entry.fpWidenRed := d1FpWidenRed
    d1Entry.fpIsMerge := d1FpIsMerge
    d1Entry.permOp := d1PermOp
    d1Entry.permWid := d1PermWid
    d1Entry.lsuIsStore := d1LsuIsStore
    d1Entry.lsuMode := d1LsuMode
    d1Entry.lsuFof := d1LsuFof
    d1Entry.lsuWhole := d1LsuWhole
    d1Entry.lsuMaskMem := d1LsuMaskMem
    d1Entry.lsuNf := d1LsuNf
    d1Entry.lsuDataEew := d1LsuDataEew
    d1Entry.lsuIndexEew := d1LsuIndexEew
    d1Entry.lsuMasked := d1LsuMasked
    d1Entry.lsuStrideS2 := d1LsuStrideS2
    d1Entry.lsuEmulLog2 := d1LsuEmulLog2
    d1Entry.canStream := d1FpPar | d1IntPar
    d1Entry.streamClass := d1IntPar.?(1.U(2), d1FpCont.?(0.U(2), 2.U(2)))

    val bypassTake = decQEmpty & d1Valid & decPopIdle
    val pushQ = d1Valid & d1CanAdvance & !bypassTake & !flush
    val popQ = !decQEmpty & (decPopIdle | decPopQ) & !flush
    when(pushQ) {
      decQ.ref(decQTail) :<= d1Entry
      decQTail := (decQTail + 1.U(2)).asBits.bits(1, 0).asUInt
    }
    when(popQ) {
      decQHead := (decQHead + 1.U(2)).asBits.bits(1, 0).asUInt
    }
    val decQPlus1 = (decQCount + 1.U(3)).asBits.bits(2, 0).asUInt
    val decQMinus1 = (decQCount - 1.U(3)).asBits.bits(2, 0).asUInt
    decQCount := (pushQ === popQ).?(decQCount, pushQ.?(decQPlus1, decQMinus1))

    when(d1Valid & d1CanAdvance) { d1Valid := false.B }
    when(dispatch.valid & dispatch.ready & !flush) {
      d1Valid := true.B
      d1Disp :<= d0In
      d1IsVset         := isVset
      d1IsVsetivli     := isVsetivli
      d1VsetRawLo      := rawVtype.asBits.bits(7, 0).asUInt
      d1VsetNewTypeOk  := vtypeReservedZero & newRatioOk
      d1VsetNewVlmax   := newVlmax
      d1VsetOldVlmax   := oldVlmax
      d1VsetAvlHiZero  := avlHiZero
      d1VsetAvlLo      := avlLo
      d1VstartZero     := d0In.csr.vstart === 0.U(vstartBits)
      d1NarrowRegs     := narrowRegs
      d1WideEmul       := d0WideEmulVal
      d1WideEmulOk     := d0WideEmulOkVal
      d1WideLmulFp     := d0WideLmulFpVal
      d1Emul16Ok       := d0Emul16OkVal
      d1Emul16U3       := d0Emul16U3Val
      d1Emul16Regs     := d0Emul16RegsVal
      d1ExtOk0         := d0ExtOks(0)
      d1ExtOk1         := d0ExtOks(1)
      d1ExtOk2         := d0ExtOks(2)
      d1LastBeat       := (beatsVal - 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits - 1, 0).asUInt
      d1VlMinus1       := (d0In.csr.vl - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
      d1IntValid       := intD0.valid
      d1IntOp          := intD0.op
      d1IntSigned      := intD0.signed
      d1IntWid         := intD0.widening
      d1IntNar         := intD0.narrowing
      d1IntWideVs2     := intD0.wideVs2
      d1IntWideVd      := intD0.wideVd
      d1IntMaskDest    := intD0.maskDest
      d1IntCarryMask   := intD0.carryMask
      d1IntNeedsVs1    := intD0.needsVs1
      d1IntNeedsVs2    := intD0.needsVs2
      d1IntNeedsVd     := intD0.needsVd
      d1IntExtShift    := intD0.extShift
      d1IntUseScalar   := intD0.useScalar
      d1IntImmZext     := intD0.immZeroExt
      d1IntIsVrorVi    := intD0.isVrorVi
      d1FpIsOpcode     := fpD0.isFpOpcode
      d1FpHitSew       := fpD0.hitWithSew
      d1FpOp           := fpD0.op
      d1FpKind         := fpD0.kind
      d1FpScalarVf     := fpD0.isScalarVf
      d1FpWid          := fpD0.widening
      d1FpNar          := fpD0.narrowing
      d1FpWideVs2      := fpD0.wideVs2
      d1FpRdVs1        := fpD0.readsVs1
      d1FpRdVs2        := fpD0.readsVs2
      d1FpRdVd         := fpD0.readsVd
      d1FpWrMask       := fpD0.writesMask
      d1FpWidenRed     := fpD0.isWidenRed
      d1FpIsMerge      := fpD0.isMerge
      d1PermMatched    := permD0.matched
      d1PermOp         := permD0.op
      d1PermWid        := permD0.widening
      d1PermCat        := permD0.cat
      d1LsuIsOp        := lsuD0.isLsuOp
      d1LsuIsStore     := lsuD0.isStore
      d1LsuMode        := lsuD0.mode
      d1LsuFof         := lsuD0.fof
      d1LsuWhole       := lsuD0.wholeReg
      d1LsuMaskMem     := lsuD0.maskMem
      d1LsuNf          := lsuD0.nf
      d1LsuEncEew      := lsuD0.encEew
      d1LsuDataEew     := lsuD0.dataEew
      d1LsuIndexEew    := lsuD0.indexEew
      d1LsuMasked      := lsuD0.masked
      d1LsuStrideS2    := lsuD0.strideIsScalar2
      d1LsuEmulLog2    := lsuD0.dataEmulLog2
      d1LsuEmulEncLog2 := lsuD0.emulEncLog2
      d1LsuEmulEncOk   := lsuD0.emulEncLegal
      d1LsuTotDataRegs := lsuD0.totalDataRegs
      d1LsuIdxEmulRegs := lsuD0.idxEmulRegs
      d1LsuIsUnitNorm  := lsuD0.isUnitNormal
      d1LsuIsIndexed   := lsuD0.isIndexed
    }
    when(flush) {
      d1Valid := false.B
      decQHead := 0.U(2)
      decQTail := 0.U(2)
      decQCount := 0.U(3)
    }

    val decHead = Wire(new VectorDecEntry(parameter))
    decHead :<= decQ.ref(decQHead)
    when(decQEmpty) { decHead :<= d1Entry }
    val decValid = !decQEmpty | d1Valid
    val decIdle = !d1Valid & decQEmpty
    (decValid, decHead, !decQEmpty, decQ.ref(decQHead), decIdle)

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorTopIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lanes = parameter.vectorLanes
    val wordsPerReg = parameter.vectorWordsPerRegPerLane
    val wordsShift = Integer.numberOfTrailingZeros(wordsPerReg)
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val laneBits = if lanes == 1 then 1 else lanesShift
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val vlen = parameter.vectorVlen
    val vlenBytes = parameter.vectorVlenBytes
    val groupBeatBits = parameter.vectorGroupBeatBits

    val vrf = DitDahA1VectorVrf.instantiate(parameter)
    vrf.io.clock := io.clock
    vrf.io.reset := io.reset
    val v0Full = vrf.io.v0Full

    val intUnits = Seq.tabulate(lanes) { l =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"int_lane_$l")
      DitDahA1VectorInt.instantiate(parameter)
    }
    val fpUnits = Seq.tabulate(lanes) { l =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"fp_lane_$l")
      DitDahA1VectorFp.instantiate(parameter)
    }
    val perm = DitDahA1VectorPerm.instantiate(parameter)
    val lsu = DitDahA1VectorLsu.instantiate(parameter)

    for l <- 0 until lanes do
      intUnits(l).io.clock := io.clock
      intUnits(l).io.reset := io.reset
      intUnits(l).io.flush := io.flush
      intUnits(l).io.req.valid := false.B
      intUnits(l).io.req.bits.tag := 0.U(4)
      intUnits(l).io.req.bits.op := 0.U(7)
      intUnits(l).io.req.bits.sew := 0.U(2)
      intUnits(l).io.req.bits.vxrm := 0.U(2)
      intUnits(l).io.req.bits.signed := false.B
      intUnits(l).io.req.bits.widening := false.B
      intUnits(l).io.req.bits.narrowing := false.B
      intUnits(l).io.req.bits.masked := false.B
      intUnits(l).io.req.bits.carryMask := false.B
      intUnits(l).io.req.bits.vs1 := 0.U(64)
      intUnits(l).io.req.bits.vs2 := 0.U(64)
      intUnits(l).io.req.bits.vs2Hi := 0.U(64)
      intUnits(l).io.req.bits.vd := 0.U(64)
      intUnits(l).io.req.bits.mask := 0.U(8)
      intUnits(l).io.req.bits.activeMask := 0.U(8)
      intUnits(l).io.resp.ready := false.B

      fpUnits(l).io.clock := io.clock
      fpUnits(l).io.reset := io.reset
      fpUnits(l).io.flush := io.flush
      fpUnits(l).io.req.valid := false.B
      fpUnits(l).io.req.bits.tag := 0.U(4)
      fpUnits(l).io.req.bits.op := 0.U(6)
      fpUnits(l).io.req.bits.sew := 0.U(2)
      fpUnits(l).io.req.bits.frm := 0.U(3)
      fpUnits(l).io.req.bits.widening := false.B
      fpUnits(l).io.req.bits.narrowing := false.B
      fpUnits(l).io.req.bits.masked := false.B
      fpUnits(l).io.req.bits.vs1 := 0.U(64)
      fpUnits(l).io.req.bits.vs2 := 0.U(64)
      fpUnits(l).io.req.bits.vs2Hi := 0.U(64)
      fpUnits(l).io.req.bits.vd := 0.U(64)
      fpUnits(l).io.req.bits.mask := 0.U(4)
      fpUnits(l).io.req.bits.elemActive := 0.U(4)
      fpUnits(l).io.req.bits.byteMask := 0.U(8)
      fpUnits(l).io.req.bits.byteMaskHi := 0.U(8)
      fpUnits(l).io.resp.ready := false.B

    perm.io.clock := io.clock
    perm.io.reset := io.reset
    perm.io.flush := io.flush
    perm.io.req.valid := false.B
    perm.io.resp.ready := false.B
    perm.io.fpRedReq.ready := false.B
    perm.io.fpRedResp.valid := false.B
    perm.io.fpRedResp.bits.tag := 0.U(4)
    perm.io.fpRedResp.bits.result := 0.U(64)
    perm.io.fpRedResp.bits.resultHi := 0.U(64)
    perm.io.fpRedResp.bits.maskResult := 0.U(4)
    perm.io.fpRedResp.bits.byteMask := 0.U(8)
    perm.io.fpRedResp.bits.byteMaskHi := 0.U(8)
    perm.io.fpRedResp.bits.fflags := 0.U(5)

    lsu.io.clock := io.clock
    lsu.io.reset := io.reset
    lsu.io.flush := io.flush
    lsu.io.storeAllowed := io.storeAllowed
    lsu.io.pmp.foreach(_ :<= io.pmp.get)
    io.translation.foreach(_ :<>= lsu.io.translation.get)
    io.wideMem :<>= lsu.io.wideMem
    io.slowMem :<>= lsu.io.slowMem
    lsu.io.req.valid := false.B
    lsu.io.resp.ready := false.B

    // FSM states (6 bits, 0..34)
    val SIdle          = 0
    val SDecode0       = 1
    val SDecode1       = 2
    val SDecode2       = 3
    val SIntMaskRdReq  = 4
    val SIntMaskRdWait = 5
    val SIntRdReq      = 6
    val SIntRdWait     = 7
    val SIntExecReq    = 8
    val SIntExecWait   = 9
    val SIntMaskMerge  = 10
    val SIntWrLo       = 11
    val SIntWrHi       = 12
    val SIntMaskWr     = 13
    val SPermWait      = 14
    val SLsuWait       = 15
    val SCommit        = 16
    val SBeatStream    = 17
    val SBeatDone       = 18
    val SFpRedInitReq  = 19
    val SFpRedInitWait = 20
    val SFpRedStep     = 21
    val SFpRedWait     = 22
    val SFpMvSlide     = 23
    val SFpMvSlideWait = 24
    val NumStates      = 25

    val state = RegInit(SIdle.U(6))
    val nextStateTable = Seq.tabulate(NumStates) { s =>
      val w = Wire(UInt(6)); w := s.U(6); w
    }
    val disp = Reg(new VectorDispatch(parameter))
    val commitBuf = Reg(new VectorCommit(parameter))

    val activeLoaded      = RegInit(false.B)
    val faulted           = RegInit(false.B)
    val curStreamClass    = RegInit(0.U(2))
    val vlMinus1Reg       = RegInit(0.U(vlBits))
    val decEngine         = RegInit(EngIllegal.U(3))
    val decVsetVl         = RegInit(0.U(vlBits))
    val decVsetVill       = RegInit(false.B)
    val decVsetVtypeLo    = RegInit(0.U(8))
    val decNoBody         = RegInit(false.B)
    val decVstartNonZero  = RegInit(false.B)
    val decLastBeat       = RegInit(0.U(groupBeatBits))
    val decCanStreamReg   = RegInit(false.B)
    val intSplatScalarReg = RegInit(0.U(64))

    // Registered integer control
    val intOpReg        = RegInit(0.U(7))
    val intSignedReg    = RegInit(false.B)
    val intWidReg       = RegInit(false.B)
    val intNarReg       = RegInit(false.B)
    val intWideVs2Reg   = RegInit(false.B)
    val intWideVdReg    = RegInit(false.B)
    val intMaskDestReg  = RegInit(false.B)
    val intCarryMaskReg = RegInit(false.B)
    val intNeedsVs1Reg  = RegInit(false.B)
    val intNeedsVs2Reg  = RegInit(false.B)
    val intNeedsVdReg   = RegInit(false.B)
    val intExtShiftReg  = RegInit(0.U(2))

    // Registered perm & LSU control
    val permOpReg       = RegInit(0.U(6))
    val permWidReg      = RegInit(false.B)
    val lsuIsStoreReg   = RegInit(false.B)
    val lsuModeReg      = RegInit(0.U(2))
    val lsuFofReg       = RegInit(false.B)
    val lsuWholeReg     = RegInit(false.B)
    val lsuMaskMemReg   = RegInit(false.B)
    val lsuNfReg        = RegInit(0.U(3))
    val lsuDataEewReg   = RegInit(0.U(2))
    val lsuIndexEewReg  = RegInit(0.U(2))
    val lsuMaskedReg    = RegInit(false.B)
    val lsuStrideS2Reg  = RegInit(false.B)
    val lsuEmulLog2Reg  = RegInit(0.U(2))

    // Shared lane-beat progress registers
    val beatIdx = RegInit(0.U(groupBeatBits))
    val lastBeatReg = RegInit(0.U(groupBeatBits))
    val maskBeatIdx = RegInit(0.U(groupBeatBits))
    val intVxsatAcc = RegInit(false.B)
    val rdSent = Seq.fill(4)(Seq.fill(lanes)(RegInit(false.B)))
    val rdGot = Seq.fill(4)(Seq.fill(lanes)(RegInit(false.B)))
    val rdData = Seq.fill(4)(Seq.fill(lanes)(Reg(UInt(64))))
    val execSent = Seq.fill(lanes)(RegInit(false.B))
    val execGot = Seq.fill(lanes)(RegInit(false.B))
    val resLo = Seq.fill(lanes)(Reg(UInt(64)))
    val resHi = Seq.fill(lanes)(Reg(UInt(64)))
    val resMask = Seq.fill(lanes)(Reg(UInt(8)))
    val resBmaskLo = Seq.fill(lanes)(Reg(UInt(8)))
    val resBmaskHi = Seq.fill(lanes)(Reg(UInt(8)))
    val wrSent = Seq.fill(lanes)(RegInit(false.B))
    val vdMaskBytes = Seq.fill(vlenBytes)(RegInit(0.U(8)))
    val vdMaskDirty = Seq.fill(vlenBytes)(RegInit(false.B))
    val beatV0Mask = Seq.fill(lanes)(RegInit(0.U(8)))
    val beatActMask = Seq.fill(lanes)(RegInit(0.U(8)))
    val fpParActReg = Seq.fill(lanes)(RegInit(0.U(2)))
    val fpParBmReg = Seq.fill(lanes)(RegInit(0.U(8)))

    // Unified registered FP aux VRF port (breaks deep auxRead/auxWrite muxes)
    val fpAuxRdEn    = RegInit(false.B)
    val fpAuxWrEn    = RegInit(false.B)
    val fpAuxLane    = RegInit(0.U(laneBits))
    val fpAuxAddr    = RegInit(0.U(addrBits))
    val fpAuxWrData  = RegInit(0.U(64))
    val fpAuxWrMask  = RegInit(0.U(8))

    // FP decoded control & sequential/reduction/slide1 registers
    val fpOpReg         = RegInit(0.U(6))
    val fpKindReg       = RegInit(0.U(3))
    val fpScalarVfReg   = RegInit(false.B)
    val fpWidReg        = RegInit(false.B)
    val fpNarReg        = RegInit(false.B)
    val fpWideVs2Reg    = RegInit(false.B)
    val fpRdVs1Reg      = RegInit(false.B)
    val fpRdVs2Reg      = RegInit(false.B)
    val fpRdVdReg       = RegInit(false.B)
    val fpWrMaskReg     = RegInit(false.B)
    val fpWidenRedReg   = RegInit(false.B)
    val fpIsMergeReg    = RegInit(false.B)
    val fpFlagsAcc      = RegInit(0.U(5))
    val fpMaskSnap      = RegInit(0.U(vlen))
    val fpTmp           = RegInit(0.U(64))
    val fpElem          = RegInit(0.U(vlBits))
    val fpRedAcc        = RegInit(0.U(64))
    val fpRedPhase      = RegInit(0.U(3))
    val fpSlidePhase    = RegInit(0.U(3))
    val fpCurMaskBit    = RegInit(false.B)
    val fpSlideEdgeReg  = RegInit(false.B)
    val fpSlideSrcOdd   = RegInit(false.B)

    // Output CommitQ[4] FIFO
    val commitQ = Reg(Vec(4, new VectorCommit(parameter)))
    val commitQHead = RegInit(0.U(2))
    val commitQTail = RegInit(0.U(2))
    val commitQCount = RegInit(0.U(3))
    val commitQEmpty = commitQCount === 0.U(3)
    val commitQFull = commitQCount === 4.U(3)
    val commitPush = Wire(Bool()); commitPush := false.B
    val commitPushBits = Wire(new VectorCommit(parameter))
    val idleCommit = Wire(new VectorCommit(parameter))
    val permCommit = Wire(new VectorCommit(parameter))
    val lsuCommit = Wire(new VectorCommit(parameter))
    val streamCommit = Wire(new VectorCommit(parameter))
    commitPushBits :<= commitBuf
    idleCommit :<= commitBuf
    permCommit :<= commitBuf
    lsuCommit :<= commitBuf
    streamCommit :<= commitBuf

    val decPopIdle = Wire(Bool()); decPopIdle := false.B
    val decPopQ = Wire(Bool()); decPopQ := false.B
    val (decValid, decHead, decQOnlyValid, decQOnlyHead, decIdle) =
      connectDecodePipeline(parameter, io.dispatch, io.flush, decPopIdle, decPopQ)
    val streamVs1Addr = RegInit(0.U(addrBits))
    val streamVs2Addr = RegInit(0.U(addrBits))
    val streamVdAddr  = RegInit(0.U(addrBits))

    def loadActiveFrom(e: Referable[VectorDecEntry])(using Block): Unit =
      disp :<= e.disp
      decEngine := e.engine
      decVsetVl := e.vsetVl
      decVsetVill := e.vsetVill
      decVsetVtypeLo := e.vsetVtypeLo
      decNoBody := e.noBody
      decVstartNonZero := e.vstartNonZero
      decLastBeat := e.lastBeat
      decCanStreamReg := e.canStream
      vlMinus1Reg := e.vlMinus1
      intSplatScalarReg := e.intSplatScalar
      intOpReg := e.intOp
      intSignedReg := e.intSigned
      intWidReg := e.intWid
      intNarReg := e.intNar
      intWideVs2Reg := e.intWideVs2
      intWideVdReg := e.intWideVd
      intMaskDestReg := e.intMaskDest
      intCarryMaskReg := e.intCarryMask
      intNeedsVs1Reg := e.intNeedsVs1
      intNeedsVs2Reg := e.intNeedsVs2
      intNeedsVdReg := e.intNeedsVd
      intExtShiftReg := e.intExtShift
      fpOpReg := e.fpOp
      fpKindReg := e.fpKind
      fpScalarVfReg := e.fpScalarVf
      fpWidReg := e.fpWid
      fpNarReg := e.fpNar
      fpWideVs2Reg := e.fpWideVs2
      fpRdVs1Reg := e.fpRdVs1
      fpRdVs2Reg := e.fpRdVs2
      fpRdVdReg := e.fpRdVd
      fpWrMaskReg := e.fpWrMask
      fpWidenRedReg := e.fpWidenRed
      fpIsMergeReg := e.fpIsMerge
      permOpReg := e.permOp
      permWidReg := e.permWid
      lsuIsStoreReg := e.lsuIsStore
      lsuModeReg := e.lsuMode
      lsuFofReg := e.lsuFof
      lsuWholeReg := e.lsuWhole
      lsuMaskMemReg := e.lsuMaskMem
      lsuNfReg := e.lsuNf
      lsuDataEewReg := e.lsuDataEew
      lsuIndexEewReg := e.lsuIndexEew
      lsuMaskedReg := e.lsuMasked
      lsuStrideS2Reg := e.lsuStrideS2
      lsuEmulLog2Reg := e.lsuEmulLog2

    def initCommitWire(dst: Wire[VectorCommit], tag: Referable[UInt], rd: Referable[UInt])(using Block): Unit =
      dst.tag := tag
      dst.rdWrite := false.B
      dst.fpWrite.foreach(_ := false.B)
      dst.rd := rd
      dst.scalarResult := 0.U(64)
      dst.writeVtypeVl := false.B
      dst.nextVl := 0.U(vlBits)
      dst.nextVtype := 0.U(64)
      dst.writeVstart := false.B
      dst.nextVstart := 0.U(vstartBits)
      dst.setVxsat := false.B
      dst.setVsDirty := false.B
      dst.fpFlags.foreach(_ := 0.U(5))
      dst.setFpDirty.foreach(_ := false.B)
      dst.fault := false.B
      dst.cause := 0.U(64)
      dst.tval := 0.U(64)
      dst.guestValue.foreach(_ := 0.U(62))
      dst.implicitRead.foreach(_ := false.B)
      dst.gva.foreach(_ := false.B)

    // Default VRF primary port tie-offs (aux ports driven by single flat mux below)
    for l <- 0 until lanes do
      for p <- 0 until 3 do
        vrf.io.lanes(l).read(p).req.valid := false.B
        vrf.io.lanes(l).read(p).req.bits.addr := 0.U(addrBits)
        vrf.io.lanes(l).read(p).resp.ready := state === SIdle.U(6)
      vrf.io.lanes(l).write.req.valid := false.B
      vrf.io.lanes(l).write.req.bits.addr := 0.U(addrBits)
      vrf.io.lanes(l).write.req.bits.data := 0.U(64)
      vrf.io.lanes(l).write.req.bits.byteMask := 0.U(8)

    def clearBeatTrackers()(using Block): Unit =
      for p <- 0 until 4; l <- 0 until lanes do
        rdSent(p)(l) := false.B
        rdGot(p)(l) := false.B
      for l <- 0 until lanes do
        execSent(l) := false.B
        execGot(l) := false.B
        wrSent(l) := false.B

    // Top-level handshake outputs (zero-cycle bypass when CommitQ is empty)
    io.idle := decIdle & !activeLoaded & commitQEmpty & (state === SIdle.U(6)) & lsu.io.req.ready
    val commitBypass = commitQEmpty & commitPush
    io.commit.valid := (!commitQEmpty | commitPush) & !io.flush
    io.commit.bits :<= commitQ.ref(commitQHead)
    when(commitBypass) { io.commit.bits :<= commitPushBits }

    val commitPop = !commitQEmpty & !io.flush & io.commit.ready
    val commitEnq = commitPush & !io.flush & !(commitQEmpty & io.commit.ready)
    when(commitPush & !io.flush & commitPushBits.fault) { faulted := true.B }
    when(commitEnq) {
      commitQ.ref(commitQTail) :<= commitPushBits
      commitQTail := (commitQTail + 1.U(2)).asBits.bits(1, 0).asUInt
    }
    when(commitPop) { commitQHead := (commitQHead + 1.U(2)).asBits.bits(1, 0).asUInt }
    commitQCount := ((commitQCount + commitEnq.?(1.U(3), 0.U(3))) - commitPop.?(1.U(3), 0.U(3))).asBits.bits(2, 0).asUInt
    when(io.flush) {
      activeLoaded := false.B
      faulted := false.B
      commitQHead := 0.U(2)
      commitQTail := 0.U(2)
      commitQCount := 0.U(3)
    }

    // Shared fields from registered active disp
    val cInsn = disp.instruction.asBits
    val cVd = cInsn.bits(11, 7).asUInt
    val cVs1 = cInsn.bits(19, 15).asUInt
    val cVs2 = cInsn.bits(24, 20).asUInt
    val cVm = cInsn.bit(25)
    val cOldLmul = disp.csr.vtype.asBits.bits(2, 0).asUInt
    val cSew = disp.csr.vtype.asBits.bits(4, 3).asUInt
    val cVstartExt = (0.B(vlBits - vstartBits) ## disp.csr.vstart.asBits).asUInt
    val fpScalarSplat = VectorFpOp.unboxAndSplat(disp.fpScalar.getOrElse(0.U(64)), cSew)

    // Registered LSU & Perm request bit assembly (0-2 gates reg->bb)
    lsu.io.req.bits.tag := disp.tag
    lsu.io.req.bits.retryStore.foreach(_ := disp.retryStore.get)
    lsu.io.req.bits.isStore := lsuIsStoreReg
    lsu.io.req.bits.mode := lsuModeReg
    lsu.io.req.bits.fof := lsuFofReg
    lsu.io.req.bits.wholeReg := lsuWholeReg
    lsu.io.req.bits.maskMem := lsuMaskMemReg
    lsu.io.req.bits.nf := lsuNfReg
    lsu.io.req.bits.dataEew := lsuDataEewReg
    lsu.io.req.bits.indexEew := lsuIndexEewReg
    lsu.io.req.bits.masked := lsuMaskedReg
    lsu.io.req.bits.ta := disp.csr.vtype.asBits.bit(6)
    lsu.io.req.bits.ma := disp.csr.vtype.asBits.bit(7)
    lsu.io.req.bits.vl := disp.csr.vl
    lsu.io.req.bits.vstart := disp.csr.vstart
    lsu.io.req.bits.vd := cVd
    lsu.io.req.bits.vs2 := cVs2
    lsu.io.req.bits.baseAddr := disp.scalar1
    lsu.io.req.bits.stride := lsuStrideS2Reg.?(disp.scalar2, (0.B(62) ## lsuEmulLog2Reg.asBits).asUInt)
    lsu.io.req.bits.v0Mask := v0Full
    lsu.io.req.bits.privilege := disp.privilege
    lsu.io.req.bits.virtualMode.foreach(_ := disp.virtualMode.get)
    lsu.io.req.bits.pointerMask.foreach(_ := disp.pointerMask.get)
    lsu.io.req.bits.virtualPointers.foreach(_ := disp.virtualPointers.get)
    lsu.io.req.bits.debugMode.foreach(_ := disp.debugMode.get)

    perm.io.req.bits.tag := disp.tag
    perm.io.req.bits.op := permOpReg
    perm.io.req.bits.sew := cSew
    perm.io.req.bits.lmul := cOldLmul
    perm.io.req.bits.frm := disp.csr.frm
    perm.io.req.bits.widening := permWidReg
    perm.io.req.bits.ordered := false.B
    perm.io.req.bits.masked := !cVm
    perm.io.req.bits.ta := disp.csr.vtype.asBits.bit(6)
    perm.io.req.bits.ma := disp.csr.vtype.asBits.bit(7)
    perm.io.req.bits.vl := disp.csr.vl
    perm.io.req.bits.vstart := disp.csr.vstart
    perm.io.req.bits.vs1 := cVs1
    perm.io.req.bits.vs2 := cVs2
    perm.io.req.bits.vd := cVd
    perm.io.req.bits.scalar := disp.scalar1
    perm.io.req.bits.v0Mask := v0Full

    def baseLaneAddr(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt

    // Unified commit and aux-port pulse collectors (avoids deep sequential when chains)
    val auxRdSets = ArrayBuffer.empty[Referable[Bool]]
    val auxWrSets = ArrayBuffer.empty[Referable[Bool]]
    val auxAddrWrites = ArrayBuffer.empty[(Referable[Bool], Referable[UInt], Referable[UInt])]
    val auxWrDataWrites = ArrayBuffer.empty[(Referable[Bool], Referable[UInt], Referable[UInt])]
    val stdCommitPulses = ArrayBuffer.empty[Referable[Bool]]
    val stdCommitVxsatPulses = ArrayBuffer.empty[Referable[Bool]]
    val stdCommitFpPulses = ArrayBuffer.empty[Referable[Bool]]
    val stdCommitNoBodyPulses = ArrayBuffer.empty[Referable[Bool]]

    // =========================================================================
    // Active Dispatch from SIdle
    // =========================================================================
    val isIdle = state === SIdle.U(6)
    val launchActive = isIdle & activeLoaded & !io.flush
    val d2FpEn = launchActive & (decEngine === EngFp.U(3))
    val d2FpIsMvFS = fpKindReg === VectorFpOp.KindMvFS.U(3)
    val d2FpIsMvSF = fpKindReg === VectorFpOp.KindMvSF.U(3)
    val d2FpIsRed  = fpKindReg === VectorFpOp.KindReduction.U(3)
    val d2FpIsSl   = (fpKindReg === VectorFpOp.KindSlide1Up.U(3)) | (fpKindReg === VectorFpOp.KindSlide1Down.U(3))
    val d2FpIsSeq  = fpWidReg | fpNarReg | fpWrMaskReg

    val d2FpMvFS   = d2FpEn & d2FpIsMvFS
    val d2FpMvSFNo = d2FpEn & !d2FpIsMvFS & d2FpIsMvSF & (decNoBody | decVstartNonZero)
    val d2FpMvSFDo = d2FpEn & !d2FpIsMvFS & d2FpIsMvSF & !(decNoBody | decVstartNonZero)
    val d2FpNoBody = d2FpEn & !d2FpIsMvFS & !d2FpIsMvSF & decNoBody
    val d2FpBody   = d2FpEn & !d2FpIsMvFS & !d2FpIsMvSF & !decNoBody
    val d2FpRedDo  = d2FpBody & d2FpIsRed
    val d2FpSlDo   = d2FpBody & !d2FpIsRed & d2FpIsSl
    val d2FpSeqDo  = d2FpBody & !d2FpIsRed & !d2FpIsSl & d2FpIsSeq
    val d2FpParDo  = d2FpBody & !d2FpIsRed & !d2FpIsSl & !d2FpIsSeq
    val d2IntNoBody = launchActive & (decEngine === EngInt.U(3)) & decNoBody
    val d2IntBody   = launchActive & (decEngine === EngInt.U(3)) & !decNoBody
    val d2NoBodyCommit = d2FpMvSFNo | d2FpNoBody | d2IntNoBody

    auxRdSets += d2FpMvFS
    auxAddrWrites += ((d2FpMvFS, 0.U(laneBits), baseLaneAddr(cVs2)))
    auxWrSets += d2FpMvSFDo
    auxAddrWrites += ((d2FpMvSFDo, 0.U(laneBits), baseLaneAddr(cVd)))
    auxWrDataWrites += ((d2FpMvSFDo, fpScalarSplat, (cSew === 2.U(2)).?(0x0f.U(8), 0xff.U(8))))
    auxRdSets += d2FpRedDo
    auxAddrWrites += ((d2FpRedDo, 0.U(laneBits), baseLaneAddr(cVs1)))

    val d2FpNext = d2FpIsMvFS.?(SFpMvSlide.U(6),
      d2FpIsMvSF.?((decNoBody | decVstartNonZero).?(SIdle.U(6), SFpMvSlide.U(6)),
        decNoBody.?(SIdle.U(6),
          d2FpIsRed.?(SFpRedInitReq.U(6),
            d2FpIsSl.?(SFpMvSlide.U(6),
              d2FpIsSeq.?(fpWrMaskReg.?(SIntMaskRdReq.U(6), SIntRdReq.U(6)), SBeatStream.U(6)))))))
    val streamInt = VectorIntOp.streams(intOpReg) & !intWidReg & !intNarReg
    val d2IntNext = decNoBody.?(SIdle.U(6), streamInt.?(SBeatStream.U(6),
      intMaskDestReg.?(SIntMaskRdReq.U(6), SIntRdReq.U(6))))

    def loadStreamAddrsFrom(insn: Referable[UInt])(using Block): Unit =
      val b = insn.asBits
      streamVs1Addr := baseLaneAddr(b.bits(19, 15).asUInt)
      streamVs2Addr := baseLaneAddr(b.bits(24, 20).asUInt)
      streamVdAddr  := baseLaneAddr(b.bits(11, 7).asUInt)

    val lsuLaunchFire = Wire(Bool()); lsuLaunchFire := false.B
    val idleVsetDirect = !activeLoaded & decValid & !faulted & decHead.isVset
    val idleVsetReg = activeLoaded & (decEngine === EngVset.U(3))
    val idleIllegal = activeLoaded & (decEngine === EngIllegal.U(3))
    val vRdDirect = decHead.disp.instruction.asBits.bits(11, 7).asUInt
    val idleTag = idleVsetDirect.?(decHead.disp.tag, disp.tag)
    val idleRd = idleVsetDirect.?(vRdDirect, cVd)
    val idleVl = idleVsetDirect.?(decHead.vsetVl, decVsetVl)
    val idleVill = idleVsetDirect.?(decHead.vsetVill, decVsetVill)
    val idleVtypeLo = idleVsetDirect.?(decHead.vsetVtypeLo, decVsetVtypeLo)
    val idleIsVset = idleVsetDirect | idleVsetReg
    initCommitWire(idleCommit, idleTag, idleRd)
    idleCommit.rdWrite := idleIsVset & (idleRd =/= 0.U(5))
    idleCommit.scalarResult := (0.B(64 - vlBits) ## idleVl.asBits).asUInt
    idleCommit.writeVtypeVl := idleIsVset
    idleCommit.nextVl := idleVl
    idleCommit.nextVtype := (idleVill.asBits ## 0.B(55) ## idleVtypeLo.asBits).asUInt
    idleCommit.writeVstart := !idleIllegal
    idleCommit.nextVstart := 0.U(vstartBits)
    idleCommit.setVsDirty := idleIsVset | (!idleIllegal & decVstartNonZero)
    idleCommit.fault := idleIllegal
    idleCommit.cause := idleIllegal.?(2.U(64), 0.U(64))
    idleCommit.tval := idleIllegal.?((0.B(32) ## disp.instruction.asBits).asUInt, 0.U(64))

    when(isIdle & !io.flush) {
      when(!activeLoaded) {
        when(decValid & !faulted) {
          when(decHead.isVset & !commitQFull) {
            decPopIdle := true.B
            commitPush := true.B
          }.otherwise {
            decPopIdle := true.B
            loadActiveFrom(decHead)
            when(decHead.canStream) {
              curStreamClass := decHead.streamClass
              beatIdx := 0.U(groupBeatBits)
              lastBeatReg := decHead.lastBeat
              loadStreamAddrsFrom(decHead.disp.instruction)
              fpFlagsAcc := 0.U(5)
              intVxsatAcc := false.B
              clearBeatTrackers()
              nextStateTable(SIdle) := SBeatStream.U(6)
            }.otherwise {
              activeLoaded := true.B
            }
          }
        }
      }.otherwise {
        when(decEngine === EngIllegal.U(3)) {
          when(!commitQFull) {
            commitPush := true.B
            activeLoaded := false.B
          }
        }
        when(decEngine === EngVset.U(3)) {
          when(!commitQFull) {
            commitPush := true.B
            activeLoaded := false.B
          }
        }
        when(decEngine === EngLsu.U(3)) {
          lsu.io.req.valid := true.B
          when(lsu.io.req.ready) {
            lsuLaunchFire := true.B
            activeLoaded := false.B
            nextStateTable(SIdle) := SLsuWait.U(6)
          }
        }
        when(decEngine === EngPerm.U(3)) {
          perm.io.req.valid := lsu.io.req.ready
          when(lsu.io.req.ready & perm.io.req.ready) {
            activeLoaded := false.B
            nextStateTable(SIdle) := SPermWait.U(6)
          }
        }
        when(d2NoBodyCommit) {
          when(!commitQFull) {
            commitPush := true.B
            activeLoaded := false.B
          }
        }
        when((decEngine === EngFp.U(3)) & !d2NoBodyCommit) {
          fpMaskSnap := v0Full
          fpFlagsAcc := 0.U(5)
          when(d2FpMvFS | d2FpMvSFDo | d2FpSlDo) { fpSlidePhase := 0.U(3) }
          when(d2FpRedDo) { fpElem := 0.U(vlBits); fpRedPhase := 0.U(3) }
          when(d2FpSlDo)  { fpElem := cVstartExt }
          when(d2FpSeqDo) {
            intWidReg := fpWidReg
            intNarReg := fpNarReg
            intWideVs2Reg := fpWideVs2Reg | fpNarReg
            intWideVdReg := fpWidReg & fpRdVdReg
            intMaskDestReg := fpWrMaskReg
            intNeedsVs1Reg := fpRdVs1Reg
            intNeedsVs2Reg := fpRdVs2Reg
            intNeedsVdReg := fpRdVdReg
            intExtShiftReg := 0.U(2)
          }
          when(d2FpParDo | d2FpSeqDo) {
            beatIdx := 0.U(groupBeatBits); lastBeatReg := decLastBeat; clearBeatTrackers()
            loadStreamAddrsFrom(disp.instruction)
            val fpCont = (fpOpReg <= VectorFpOp.Mul.U(6)) | ((fpOpReg >= VectorFpOp.Macc.U(6)) & (fpOpReg <= VectorFpOp.Nmsub.U(6)))
            curStreamClass := fpCont.?(0.U(2), 2.U(2))
          }
          when(d2FpSeqDo) {
            maskBeatIdx := 0.U(groupBeatBits)
            for bi <- 0 until vlenBytes do vdMaskDirty(bi) := false.B
          }
          activeLoaded := false.B
          nextStateTable(SIdle) := d2FpNext
        }
        when((decEngine === EngInt.U(3)) & !d2NoBodyCommit) {
          intVxsatAcc := false.B
          beatIdx := 0.U(groupBeatBits); lastBeatReg := decLastBeat; clearBeatTrackers()
          loadStreamAddrsFrom(disp.instruction)
          curStreamClass := 1.U(2)
          maskBeatIdx := 0.U(groupBeatBits)
          for bi <- 0 until vlenBytes do vdMaskDirty(bi) := false.B
          activeLoaded := false.B
          nextStateTable(SIdle) := d2IntNext
        }
      }
    }

    val beatExtAddr = (0.B(addrBits - groupBeatBits) ## beatIdx.asBits).asUInt
    val wideBeatLoAddr = (0.B(addrBits - groupBeatBits - 1) ## beatIdx.asBits ## 0.B(1)).asUInt
    val wideBeatHiAddr = (0.B(addrBits - groupBeatBits - 1) ## beatIdx.asBits ## 1.B(1)).asUInt
    val vs1LaneAddr = ((baseLaneAddr(cVs1) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vs2LaneAddr = ((baseLaneAddr(cVs2) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vdLaneAddr  = ((baseLaneAddr(cVd) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val intAuxHiAddr = (((intWideVdReg.?(baseLaneAddr(cVd), baseLaneAddr(cVs2))) + wideBeatHiAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val intNeedAuxHi = intWideVs2Reg | intWideVdReg

    // =========================================================================
    // Single Flat VRF Aux Read / Write Arbitration (Perm / Lsu / Int / FpAux)
    // =========================================================================
    val isPermSt = state === SPermWait.U(6)
    val isLsuAux = (state === SLsuWait.U(6)) | !lsu.io.req.ready
    val pipelineAux = parameter.hasNativeVectorMemory || lanes >= 8 || parameter.vectorVlen / parameter.vectorDlen > 2
    val primaryWriteState = Seq(SBeatStream, SIntWrLo, SIntWrHi, SIntMaskWr)
      .map(s => state === s.U(6)).reduce(_ | _)
    val isIntRdSt = state === SIntRdReq.U(6)
    val isIntRdWaitSt = state === SIntRdWait.U(6)
    val isFpAuxRdResp = (state === SFpRedInitWait.U(6)) |
      (state === SFpRedStep.U(6) & (fpRedPhase === 3.U(3))) |
      (state === SFpMvSlide.U(6) & ((d2FpIsMvFS & (fpSlidePhase === 1.U(3))) | (!d2FpIsMvFS & !d2FpIsMvSF & (fpSlidePhase === 2.U(3)))))

    val fpAuxRdReadyVec = Wire(Vec(lanes, Bool()))
    val fpAuxRdValidVec = Wire(Vec(lanes, Bool()))
    val fpAuxRdDataVec = Wire(Vec(lanes, UInt(64)))
    val fpAuxWrReadyVec = Wire(Vec(lanes, Bool()))

    for l <- 0 until lanes do
      val fpLaneHit = if lanes == 1 then true.B else fpAuxLane === l.U(laneBits)
      val intAuxWant = isIntRdSt & intNeedAuxHi & !rdSent(3)(l)
      val auxR = vrf.io.lanes(l).auxRead
      val auxW = vrf.io.lanes(l).auxWrite

      val lsuReader = lsu.io.vrfRead(l)
      val (lsuReadValid, lsuReadAddr, lsuReadReady) = if pipelineAux then
        val pending = RegInit(false.B)
        val address = Reg(UInt(addrBits))
        val available = !pending | auxR.req.ready
        when(isLsuAux & available) {
          pending := lsuReader.req.valid
          when(lsuReader.req.valid) { address := lsuReader.req.bits.addr }
        }
        when(!isLsuAux) { pending := false.B }
        (pending, address, available)
      else (lsuReader.req.valid, lsuReader.req.bits.addr, auxR.req.ready)
      auxR.req.valid := isLsuAux.?(lsuReadValid,
        isPermSt.?(perm.io.vrfRead(l).req.valid,
          intAuxWant | (fpAuxRdEn & fpLaneHit)))
      auxR.req.bits.addr := isLsuAux.?(lsuReadAddr,
        isPermSt.?(perm.io.vrfRead(l).req.bits.addr,
          isIntRdSt.?(intAuxHiAddr, fpAuxAddr)))
      auxR.resp.ready := isLsuAux.?(lsu.io.vrfRead(l).resp.ready,
        isPermSt.?(perm.io.vrfRead(l).resp.ready,
          isIntRdSt | isIntRdWaitSt | (isFpAuxRdResp & fpLaneHit)))

      lsuReader.req.ready := isLsuAux & lsuReadReady
      lsu.io.vrfRead(l).resp.valid := isLsuAux & auxR.resp.valid
      lsu.io.vrfRead(l).resp.bits.data := auxR.resp.bits.data
      perm.io.vrfRead(l).req.ready := isPermSt & auxR.req.ready
      perm.io.vrfRead(l).resp.valid := isPermSt & auxR.resp.valid
      perm.io.vrfRead(l).resp.bits.data := auxR.resp.bits.data

      val grantLsu = if pipelineAux then isLsuAux & !primaryWriteState else isLsuAux
      val lsuWrite = if pipelineAux then lsu.io.vrfWrite(l).req.valid & grantLsu else lsu.io.vrfWrite(l).req.valid
      auxW.req.valid := isLsuAux.?(lsuWrite,
        isPermSt.?(perm.io.vrfWrite(l).req.valid, fpAuxWrEn & fpLaneHit))
      auxW.req.bits.addr := isLsuAux.?(lsu.io.vrfWrite(l).req.bits.addr,
        isPermSt.?(perm.io.vrfWrite(l).req.bits.addr, fpAuxAddr))
      auxW.req.bits.data := isLsuAux.?(lsu.io.vrfWrite(l).req.bits.data,
        isPermSt.?(perm.io.vrfWrite(l).req.bits.data, fpAuxWrData))
      auxW.req.bits.byteMask := isLsuAux.?(lsu.io.vrfWrite(l).req.bits.byteMask,
        isPermSt.?(perm.io.vrfWrite(l).req.bits.byteMask, fpAuxWrMask))

      lsu.io.vrfWrite(l).req.ready := (if pipelineAux then grantLsu else isLsuAux & auxW.req.ready)
      perm.io.vrfWrite(l).req.ready := isPermSt & auxW.req.ready

      fpAuxRdReadyVec(l) := auxR.req.ready
      fpAuxRdValidVec(l) := auxR.resp.valid
      fpAuxRdDataVec(l) := auxR.resp.bits.data
      fpAuxWrReadyVec(l) := auxW.req.ready

    val fpAuxRdReady = if lanes == 1 then fpAuxRdReadyVec(0) else muxTreeBool(fpAuxLane, (0 until lanes).map(fpAuxRdReadyVec(_)))
    val fpAuxRdValid = if lanes == 1 then fpAuxRdValidVec(0) else muxTreeBool(fpAuxLane, (0 until lanes).map(fpAuxRdValidVec(_)))
    val fpAuxRdData = if lanes == 1 then fpAuxRdDataVec(0) else muxTreeUInt(fpAuxLane, (0 until lanes).map(fpAuxRdDataVec(_)))
    val fpAuxWrReady = if lanes == 1 then fpAuxWrReadyVec(0) else muxTreeBool(fpAuxLane, (0 until lanes).map(fpAuxWrReadyVec(_)))

    // =========================================================================
    // Store Beat-0 Pre-Read & Burst Beat Stream on idle vrf.read(0)
    // =========================================================================
    if parameter.vectorReadBursts then
      val preValid = RegInit(false.B)
      val preAddr = Reg(UInt(addrBits))
      val preData = Reg(UInt(parameter.vectorMemBits))
      val prePending = RegInit(false.B)
      val prePendAddr = Reg(UInt(addrBits))
      val prePendBad = RegInit(false.B)
      val storeBeatPend = RegInit(false.B)

      val sbReq = lsu.io.storeBeatReq.get
      val sbResp = lsu.io.storeBeatResp.get
      val inLsuOrIdle = (state === SIdle.U(6)) | (state === SLsuWait.U(6))
      val r0RespValid = vrf.io.lanes(0).read(0).resp.valid
      val r0RespData = (0 until lanes).reverse.map(l => vrf.io.lanes(l).read(0).resp.bits.data.asBits).reduce(_ ## _).asUInt

      val nextVd = decQOnlyHead.disp.instruction.asBits.bits(11, 7).asUInt
      val nextTarget = baseLaneAddr(nextVd)
      val curTarget = baseLaneAddr(cVd)
      val r0Avail = !storeBeatPend | (r0RespValid & sbResp.ready)
      val preWantWait = (state === SLsuWait.U(6)) & decQOnlyValid &
        (decQOnlyHead.engine === EngLsu.U(3)) & decQOnlyHead.lsuIsStore & !sbReq.valid &
        (!preValid | (preAddr =/= nextTarget))
      val preWantIdle = (state === SIdle.U(6)) & activeLoaded &
        (decEngine === EngLsu.U(3)) & lsuIsStoreReg & (!preValid | (preAddr =/= curTarget))
      val specBeat1 = (state === SIdle.U(6)) & activeLoaded &
        (decEngine === EngLsu.U(3)) & lsuIsStoreReg & preValid & (preAddr === curTarget)
      val preTarget = (state === SLsuWait.U(6)).?(nextTarget, curTarget)
      val preNeedReq = (preWantWait | preWantIdle) & !prePending & r0Avail

      sbReq.ready := inLsuOrIdle & r0Avail
      sbResp.valid := storeBeatPend & r0RespValid
      sbResp.bits := r0RespData
      val sbReqFire = inLsuOrIdle & sbReq.valid & r0Avail
      val preReqFire = preNeedReq

      when(inLsuOrIdle) {
        for l <- 0 until lanes do
          val r0 = vrf.io.lanes(l).read(0)
          r0.req.valid := sbReq.valid | preNeedReq | specBeat1
          r0.req.bits.addr := sbReq.valid.?(sbReq.bits, specBeat1.?((curTarget + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt, preTarget))
          r0.resp.ready := storeBeatPend.?(sbResp.ready, true.B)
      }

      val anyWritePreAddr = balancedOr((0 until lanes).map { l =>
        val pW = vrf.io.lanes(l).write.req
        val aW = vrf.io.lanes(l).auxWrite.req
        (pW.valid & pW.ready & (pW.bits.addr === preAddr)) |
          (aW.valid & aW.ready & (aW.bits.addr === preAddr))
      })
      val anyWritePendAddr = balancedOr((0 until lanes).map { l =>
        val pW = vrf.io.lanes(l).write.req
        val aW = vrf.io.lanes(l).auxWrite.req
        (pW.valid & pW.ready & (pW.bits.addr === prePendAddr)) |
          (aW.valid & aW.ready & (aW.bits.addr === prePendAddr))
      })

      when(anyWritePreAddr) { preValid := false.B }
      when(prePending & anyWritePendAddr) { prePendBad := true.B }
      when(prePending & r0RespValid) {
        prePending := false.B
        when(!prePendBad & !anyWritePendAddr) {
          preValid := true.B
          preAddr := prePendAddr
          preData := r0RespData
        }
        prePendBad := false.B
      }
      when(preReqFire) {
        prePending := true.B
        prePendAddr := preTarget
        prePendBad := false.B
      }
      when(storeBeatPend & r0RespValid & sbResp.ready) { storeBeatPend := false.B }
      when(sbReqFire | lsu.io.enterWriteStream.get) { storeBeatPend := true.B }
      when(io.flush) {
        preValid := false.B
        prePending := false.B
        prePendBad := false.B
        storeBeatPend := false.B
      }
      lsu.io.preReadValid.get := preValid & (preAddr === curTarget)
      lsu.io.preReadData.get := preData

    // =========================================================================
    // Engine 1 & 2: Perm & LSU Completion (direct CommitQ push + next-op pop)
    // =========================================================================
    val pr = perm.io.resp.bits
    initCommitWire(permCommit, pr.tag, cVd)
    permCommit.rdWrite := pr.hasScalar & (cVd =/= 0.U(5))
    permCommit.scalarResult := pr.scalarResult
    permCommit.writeVstart := true.B
    permCommit.nextVstart := 0.U(vstartBits)
    permCommit.setVsDirty := pr.setVsDirty | decVstartNonZero
    permCommit.fault := pr.fault
    permCommit.cause := pr.cause
    permCommit.tval := pr.tval

    when(state === SPermWait.U(6)) {
      perm.io.resp.ready := !commitQFull
      when(perm.io.resp.valid & !commitQFull) {
        val r = perm.io.resp.bits
        commitPush := true.B
        when(!r.fault & decQOnlyValid & !faulted) {
          decPopQ := true.B
          loadActiveFrom(decQOnlyHead)
          when(decQOnlyHead.canStream) {
            curStreamClass := decQOnlyHead.streamClass
            beatIdx := 0.U(groupBeatBits)
            lastBeatReg := decQOnlyHead.lastBeat
            loadStreamAddrsFrom(decQOnlyHead.disp.instruction)
            fpFlagsAcc := 0.U(5)
            intVxsatAcc := false.B
            clearBeatTrackers()
            nextStateTable(SPermWait) := SBeatStream.U(6)
          }.otherwise {
            activeLoaded := true.B
            nextStateTable(SPermWait) := SIdle.U(6)
          }
        }.otherwise {
          nextStateTable(SPermWait) := SIdle.U(6)
        }
      }
    }

    val lr = lsu.io.resp.bits
    initCommitWire(lsuCommit, lr.tag, cVd)
    lsuCommit.writeVtypeVl := lr.fofTruncated
    lsuCommit.nextVl := lr.newVl
    lsuCommit.nextVtype := disp.csr.vtype
    lsuCommit.writeVstart := true.B
    lsuCommit.nextVstart := lr.nextVstart
    lsuCommit.setVsDirty := lr.setVsDirty
    lsuCommit.fault := lr.fault
    lsuCommit.cause := lr.cause
    lsuCommit.tval := lr.tval
    lsuCommit.guestValue.foreach(_ := lr.guestValue.get)
    lsuCommit.implicitRead.foreach(_ := lr.implicitRead.get)
    lsuCommit.gva.foreach(_ := lr.gva.get)

    when(state === SLsuWait.U(6)) {
      lsu.io.resp.ready := !commitQFull
      when(lsu.io.resp.valid & !commitQFull) {
        val r = lsu.io.resp.bits
        commitPush := true.B
        when(!r.fault & decQOnlyValid & !faulted) {
          decPopQ := true.B
          loadActiveFrom(decQOnlyHead)
          when(decQOnlyHead.canStream) {
            curStreamClass := decQOnlyHead.streamClass
            beatIdx := 0.U(groupBeatBits)
            lastBeatReg := decQOnlyHead.lastBeat
            loadStreamAddrsFrom(decQOnlyHead.disp.instruction)
            fpFlagsAcc := 0.U(5)
            intVxsatAcc := false.B
            clearBeatTrackers()
            nextStateTable(SLsuWait) := SBeatStream.U(6)
          }.otherwise {
            activeLoaded := true.B
            nextStateTable(SLsuWait) := SIdle.U(6)
          }
        }.otherwise {
          nextStateTable(SLsuWait) := SIdle.U(6)
        }
      }
    }

    // Shared single beat-active + beat-mask computation for Int & FP parallel
    val sharedBeatAct = computeBeatActive(lanes, vlBits, groupBeatBits, beatIdx, cSew, disp.csr.vl)
    val intBeat = decEngine === EngInt.U(3)
    val sharedBeatV0 = extractBeatMask(vlen, lanes, v0Full, beatIdx, cSew, groupBeatBits)

    // =========================================================================
    // Engine 3: Lane-Parallel VectorInt Sequencer
    // =========================================================================
    connectLaneSequencer(parameter, vrf, intUnits, fpUnits, !intBeat, fpOpReg, fpScalarVfReg,
      fpScalarSplat, fpFlagsAcc, stdCommitFpPulses, state, nextStateTable, disp,
      SIntMaskRdReq, SIntMaskRdWait, SIntRdReq, SIntRdWait, SIntExecReq, SIntExecWait,
      SIntMaskMerge, SIntWrLo, SIntWrHi, SIntMaskWr, SCommit,
      beatIdx, lastBeatReg, maskBeatIdx, intVxsatAcc,
      rdSent, rdGot, rdData, execSent, execGot, resLo, resHi, resMask, resBmaskLo, resBmaskHi, wrSent,
      vdMaskBytes, vdMaskDirty, beatV0Mask, beatActMask, sharedBeatV0, sharedBeatAct,
      intOpReg, intSignedReg, intWidReg, intNarReg, intWideVs2Reg, intWideVdReg, intMaskDestReg,
      intCarryMaskReg, intNeedsVs1Reg, intNeedsVs2Reg, intNeedsVdReg, intExtShiftReg, intSplatScalarReg,
      cVd, cVs1, cVs2, cVm, cSew, stdCommitPulses, stdCommitVxsatPulses)

    // =========================================================================
    // Engine 4: Pipelined Vector Streamer (FP & INT back-to-back chaining)
    // =========================================================================
    val streamChainFire = Wire(Bool()); streamChainFire := false.B
    val streamCommitValid = Wire(Bool()); streamCommitValid := false.B
    val streamCommitTag = Wire(UInt(parameter.vectorQueueIdBits)); streamCommitTag := 0.U(parameter.vectorQueueIdBits)
    val streamWriteTag = Wire(UInt(parameter.vectorQueueIdBits)); streamWriteTag := 0.U(parameter.vectorQueueIdBits)
    val streamCommitVd = Wire(UInt(5)); streamCommitVd := 0.U(5)
    val streamCommitFp = Wire(Bool()); streamCommitFp := false.B
    val streamCommitFlags = Wire(UInt(5)); streamCommitFlags := 0.U(5)
    val canStreamChain = decQOnlyValid & !faulted & decQOnlyHead.canStream & (decQOnlyHead.streamClass === curStreamClass) & (curStreamClass =/= 2.U(2))
    connectBeatStream(parameter, vrf, fpUnits, intUnits, intBeat, intOpReg, intSplatScalarReg,
      Seq(intNeedsVs1Reg, intNeedsVs2Reg, intNeedsVdReg), beatActMask, state, nextStateTable, disp,
      SBeatStream, SIdle, io.flush, beatIdx, lastBeatReg, rdSent,
      beatV0Mask, fpParActReg, fpParBmReg, sharedBeatV0, sharedBeatAct,
      fpOpReg, fpScalarVfReg, fpRdVs1Reg, fpRdVs2Reg, fpRdVdReg, fpIsMergeReg, fpFlagsAcc,
      streamVs1Addr, streamVs2Addr, streamVdAddr, fpScalarSplat,
      cVd, cVm, cSew,
      curStreamClass, canStreamChain, decQOnlyHead.lastBeat, commitQFull,
      streamChainFire, streamCommitValid, streamCommitTag, streamWriteTag, streamCommitVd, streamCommitFp, streamCommitFlags)
    when(streamChainFire) {
      decPopQ := true.B
      loadActiveFrom(decQOnlyHead)
      loadStreamAddrsFrom(decQOnlyHead.disp.instruction)
    }
    initCommitWire(streamCommit, streamCommitTag, streamCommitVd)
    streamCommit.writeVstart := true.B
    streamCommit.nextVstart := 0.U(vstartBits)
    streamCommit.setVsDirty := true.B
    streamCommit.fpFlags.foreach(_ := streamCommitFp.?(streamCommitFlags, 0.U(5)))
    streamCommit.setFpDirty.foreach(_ := streamCommitFp & (streamCommitFlags =/= 0.U(5)))
    when(streamCommitValid) { commitPush := true.B }

    connectFpRedAndMisc(parameter, fpUnits(0), state, nextStateTable, disp, commitBuf,
      SFpRedInitReq, SFpRedInitWait, SFpRedStep, SFpRedWait, SFpMvSlide, SFpMvSlideWait, SCommit,
      fpAuxRdReady, fpAuxRdValid, fpAuxRdData, fpAuxWrReady,
      auxRdSets, auxWrSets, auxAddrWrites, auxWrDataWrites,
      fpOpReg, fpKindReg, fpWidenRedReg, fpFlagsAcc, fpMaskSnap, decVstartNonZero, vlMinus1Reg,
      fpElem, fpRedAcc, fpRedPhase, fpSlidePhase, fpTmp, fpCurMaskBit, fpSlideEdgeReg, fpSlideSrcOdd,
      fpScalarSplat, cVd, cVs2, cVm, cSew, stdCommitPulses, stdCommitFpPulses)

    // Balanced SR / one-hot updates for FP aux VRF port registers
    val auxRdSet = balancedOr(auxRdSets.toSeq)
    val auxWrSet = balancedOr(auxWrSets.toSeq)
    fpAuxRdEn := (io.flush | (fpAuxRdEn & fpAuxRdReady)).?(false.B, auxRdSet.?(true.B, fpAuxRdEn))
    fpAuxWrEn := (io.flush | (fpAuxWrEn & fpAuxWrReady)).?(false.B, auxWrSet.?(true.B, fpAuxWrEn))
    when(balancedOr(auxAddrWrites.map(_._1).toSeq)) {
      fpAuxLane := oneHotOrUInt(laneBits, auxAddrWrites.map(e => (e._1, e._2)).toSeq)
      fpAuxAddr := oneHotOrUInt(addrBits, auxAddrWrites.map(e => (e._1, e._3)).toSeq)
    }
    when(balancedOr(auxWrDataWrites.map(_._1).toSeq)) {
      fpAuxWrData := oneHotOrUInt(64, auxWrDataWrites.map(e => (e._1, e._2)).toSeq)
      fpAuxWrMask := oneHotOrUInt(8, auxWrDataWrites.map(e => (e._1, e._3)).toSeq)
    }

    val doStdCommit = balancedOr(stdCommitPulses.toSeq)
    val stdCommitUseVxsat = balancedOr(stdCommitVxsatPulses.toSeq)
    val stdCommitUseFp = balancedOr(stdCommitFpPulses.toSeq)
    val stdCommitDirty = balancedOr(stdCommitNoBodyPulses.toSeq).?(decVstartNonZero, true.B)
    when(doStdCommit) {
      initCommit(parameter, commitBuf, disp.tag, cVd)
      commitBuf.writeVstart := true.B
      commitBuf.nextVstart := 0.U(vstartBits)
      commitBuf.setVxsat := stdCommitUseVxsat & intVxsatAcc
      commitBuf.setVsDirty := stdCommitDirty
      commitBuf.fpFlags.foreach(_ := stdCommitUseFp.?(fpFlagsAcc, 0.U(5)))
      commitBuf.setFpDirty.foreach(_ := stdCommitUseFp & (fpFlagsAcc =/= 0.U(5)))
    }

    when((state === SCommit.U(6)) & !commitQFull) {
      commitPush := true.B
      nextStateTable(SCommit) := SIdle.U(6)
    }

    // Flat 2-level balanced commit payload mux (<= 3 LUT6 reg->out across all geometries)
    val leftCommit = Wire(new VectorCommit(parameter))
    leftCommit :<= idleCommit
    when(state === SPermWait.U(6)) { leftCommit :<= permCommit }
    when(state === SLsuWait.U(6)) { leftCommit :<= lsuCommit }
    val rightCommit = Wire(new VectorCommit(parameter))
    rightCommit :<= commitBuf
    when(state === SBeatStream.U(6)) { rightCommit :<= streamCommit }
    commitPushBits :<= leftCommit
    when((state === SBeatStream.U(6)) | (state === SCommit.U(6))) { commitPushBits :<= rightCommit }

    // Flat balanced 64-entry next-state mux
    val paddedNext = nextStateTable ++ Seq.fill(64 - NumStates)(SIdle.U(6))
    state := io.flush.?(SIdle.U(6), muxTreeUInt(state, paddedNext))

    io.vrfWriteTrace.foreach { tr =>
      val wv = Wire(Vec(lanes, Bool()))
      val wa = Wire(Vec(lanes, UInt(addrBits)))
      val wm = Wire(Vec(lanes, UInt(8)))
      val wd = Wire(Vec(lanes, UInt(64)))
      val av = Wire(Vec(lanes, Bool()))
      val aa = Wire(Vec(lanes, UInt(addrBits)))
      val am = Wire(Vec(lanes, UInt(8)))
      val ad = Wire(Vec(lanes, UInt(64)))
      for l <- 0 until lanes do
        wv(l) := vrf.io.lanes(l).write.req.valid & vrf.io.lanes(l).write.req.ready
        wa(l) := vrf.io.lanes(l).write.req.bits.addr
        wm(l) := vrf.io.lanes(l).write.req.bits.byteMask
        wd(l) := vrf.io.lanes(l).write.req.bits.data
        av(l) := vrf.io.lanes(l).auxWrite.req.valid & vrf.io.lanes(l).auxWrite.req.ready
        aa(l) := vrf.io.lanes(l).auxWrite.req.bits.addr
        am(l) := vrf.io.lanes(l).auxWrite.req.bits.byteMask
        ad(l) := vrf.io.lanes(l).auxWrite.req.bits.data
      tr.writeTag := (state === SBeatStream.U(6)).?(streamWriteTag, disp.tag)
      tr.writeValid := wv.asBits.asUInt
      tr.writeAddr := wa.asBits.asUInt
      tr.writeMask := wm.asBits.asUInt
      tr.writeData := wd.asBits.asUInt
      tr.auxWriteTag := disp.tag
      tr.auxWriteValid := av.asBits.asUInt
      tr.auxWriteAddr := aa.asBits.asUInt
      tr.auxWriteMask := am.asBits.asUInt
      tr.auxWriteData := ad.asBits.asUInt
    }

  private def connectLaneSequencer(
      parameter: DitDahA1Parameter,
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      intUnits: Seq[Instance[DitDahA1VectorIntIO, DitDahA1UnitProbe]],
      fpUnits: Seq[Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe]], fp: Referable[Bool],
      fpOp: Reg[UInt], fpScalarVf: Reg[Bool], fpScalar: Referable[UInt], fpFlags: Reg[UInt],
      stdCommitFpPulses: ArrayBuffer[Referable[Bool]],
      state: Reg[UInt], nextStateTable: Seq[Wire[UInt]], disp: Reg[VectorDispatch],
      SIntMaskRdReq: Int, SIntMaskRdWait: Int, SIntRdReq: Int,
      SIntRdWait: Int, SIntExecReq: Int, SIntExecWait: Int,
      SIntMaskMerge: Int, SIntWrLo: Int, SIntWrHi: Int, SIntMaskWr: Int, SCommit: Int,
      beatIdx: Reg[UInt], lastBeatReg: Reg[UInt], maskBeatIdx: Reg[UInt], intVxsatAcc: Reg[Bool],
      rdSent: Seq[Seq[Reg[Bool]]], rdGot: Seq[Seq[Reg[Bool]]], rdData: Seq[Seq[Reg[UInt]]],
      execSent: Seq[Reg[Bool]], execGot: Seq[Reg[Bool]],
      resLo: Seq[Reg[UInt]], resHi: Seq[Reg[UInt]], resMask: Seq[Reg[UInt]],
      resBmaskLo: Seq[Reg[UInt]], resBmaskHi: Seq[Reg[UInt]], wrSent: Seq[Reg[Bool]],
      vdMaskBytes: Seq[Reg[UInt]], vdMaskDirty: Seq[Reg[Bool]],
      beatV0Mask: Seq[Reg[UInt]], beatActMask: Seq[Reg[UInt]],
      sharedBeatV0: Seq[Referable[UInt]], sharedBeatAct: Seq[Referable[Bool]],
      intOpReg: Reg[UInt], intSignedReg: Reg[Bool], intWidReg: Reg[Bool], intNarReg: Reg[Bool],
      intWideVs2Reg: Reg[Bool], intWideVdReg: Reg[Bool], intMaskDestReg: Reg[Bool],
      intCarryMaskReg: Reg[Bool], intNeedsVs1Reg: Reg[Bool], intNeedsVs2Reg: Reg[Bool],
      intNeedsVdReg: Reg[Bool], intExtShiftReg: Reg[UInt], intSplatScalarReg: Reg[UInt],
      cVd: Referable[UInt], cVs1: Referable[UInt], cVs2: Referable[UInt],
      cVm: Referable[Bool], cSew: Referable[UInt],
      stdCommitPulses: ArrayBuffer[Referable[Bool]], stdCommitVxsatPulses: ArrayBuffer[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
    val wordsPerReg = parameter.vectorWordsPerRegPerLane
    val wordsShift = Integer.numberOfTrailingZeros(wordsPerReg)
    val addrBits = parameter.vectorLaneAddrBits
    val vlenBytes = parameter.vectorVlenBytes
    val groupBeatBits = parameter.vectorGroupBeatBits

    def baseLaneAddr(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt

    def clearBeat()(using Block): Unit =
      for p <- 0 until 4; l <- 0 until lanes do
        rdSent(p)(l) := false.B
        rdGot(p)(l) := false.B
      for l <- 0 until lanes do
        execSent(l) := false.B
        execGot(l) := false.B
        wrSent(l) := false.B

    val beatExtAddr = (0.B(addrBits - groupBeatBits) ## beatIdx.asBits).asUInt
    val wideBeatLoAddr = (0.B(addrBits - groupBeatBits - 1) ## beatIdx.asBits ## 0.B(1)).asUInt
    val wideBeatHiAddr = (0.B(addrBits - groupBeatBits - 1) ## beatIdx.asBits ## 1.B(1)).asUInt
    val extSrcBeat = muxTreeUInt(intExtShiftReg, Seq(
      beatIdx,
      (0.B(1) ## beatIdx.asBits.bits(groupBeatBits - 1, 1)).asUInt,
      (0.B(2) ## beatIdx.asBits.bits(groupBeatBits - 1, 2)).asUInt,
      if groupBeatBits > 3 then (0.B(3) ## beatIdx.asBits.bits(groupBeatBits - 1, 3)).asUInt else 0.U(groupBeatBits)
    ))
    val extSrcAddr = (0.B(addrBits - groupBeatBits) ## extSrcBeat.asBits).asUInt

    val vs1Addr = ((baseLaneAddr(cVs1) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vs2Addr = ((baseLaneAddr(cVs2) + (intWideVs2Reg.?(wideBeatLoAddr, (intExtShiftReg =/= 0.U(2)).?(extSrcAddr, beatExtAddr)))).asBits.bits(addrBits - 1, 0)).asUInt
    val vdAddr = ((baseLaneAddr(cVd) + (intWideVdReg.?(wideBeatLoAddr, beatExtAddr))).asBits.bits(addrBits - 1, 0)).asUInt
    val needAuxHi = intWideVs2Reg | intWideVdReg
    val maskBeatExt = (0.B(addrBits - groupBeatBits) ## maskBeatIdx.asBits).asUInt
    val maskVdAddr = ((baseLaneAddr(cVd) + maskBeatExt).asBits.bits(addrBits - 1, 0)).asUInt

    when(state === SIntMaskRdReq.U(6)) {
      val sentNow = (0 until lanes).map { l =>
        val p = vrf.io.lanes(l).read(0)
        val want = !rdSent(0)(l)
        p.req.valid := want
        p.req.bits.addr := maskVdAddr
        when(want & p.req.ready) { rdSent(0)(l) := true.B }
        p.resp.ready := true.B
        when(p.resp.valid) { rdData(0)(l) := p.resp.bits.data; rdGot(0)(l) := true.B }
        rdSent(0)(l) | (want & p.req.ready)
      }
      when(balancedAnd(sentNow)) { nextStateTable(SIntMaskRdReq) := SIntMaskRdWait.U(6) }
    }

    when(state === SIntMaskRdWait.U(6)) {
      for l <- 0 until lanes do
        val p = vrf.io.lanes(l).read(0)
        p.resp.ready := true.B
        when(p.resp.valid) { rdData(0)(l) := p.resp.bits.data; rdGot(0)(l) := true.B }
      val allGot = balancedAnd((0 until lanes).map(l => rdGot(0)(l)))
      when(allGot) {
        for l <- 0 until lanes do
          for w <- 0 until wordsPerReg do
            when(maskBeatIdx === w.U(groupBeatBits)) {
              for b <- 0 until 8 do
                val archByte = (w * lanes + l) * 8 + b
                vdMaskBytes(archByte) := rdData(0)(l).asBits.bits(8 * b + 7, 8 * b).asUInt
            }
        clearBeat()
        when(maskBeatIdx >= (wordsPerReg - 1).U(groupBeatBits)) {
          nextStateTable(SIntMaskRdWait) := SIntRdReq.U(6)
        }.otherwise {
          maskBeatIdx := (maskBeatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
          nextStateTable(SIntMaskRdWait) := SIntMaskRdReq.U(6)
        }
      }
    }

    val portNeed = Seq(intNeedsVs1Reg, intNeedsVs2Reg, intNeedsVdReg, needAuxHi)
    val portAddr = Seq(vs1Addr, vs2Addr, vdAddr)
    val vrfReads = Seq.tabulate(lanes)(l => Seq(vrf.io.lanes(l).read(0), vrf.io.lanes(l).read(1), vrf.io.lanes(l).read(2), vrf.io.lanes(l).auxRead))

    when(state === SIntRdReq.U(6)) {
      val sentAll = for p <- 0 until 4; l <- 0 until lanes yield
        val port = vrfReads(l)(p)
        val want = portNeed(p) & !rdSent(p)(l)
        if p < 3 then
          port.req.valid := want
          port.req.bits.addr := portAddr(p)
          port.resp.ready := true.B
        when(want & port.req.ready) { rdSent(p)(l) := true.B }
        when(port.resp.valid) { rdData(p)(l) := port.resp.bits.data; rdGot(p)(l) := true.B }
        !portNeed(p) | rdSent(p)(l) | (want & port.req.ready)

      for l <- 0 until lanes do
        beatV0Mask(l) := sharedBeatV0(l)
        val activeBits: Seq[Referable[Bits]] = (0 until 8).map { e =>
          muxTreeBool(cSew, Seq(
            sharedBeatAct(l * 8 + e),
            if e < 4 then sharedBeatAct(l * 4 + e) else false.B,
            if e < 2 then sharedBeatAct(l * 2 + e) else false.B,
            if e < 1 then sharedBeatAct(l) else false.B
          )).asBits
        }
        beatActMask(l) := activeBits.reverse.reduce(_ ## _).asUInt

      when(balancedAnd(sentAll)) { nextStateTable(SIntRdReq) := SIntRdWait.U(6) }
    }

    when(state === SIntRdWait.U(6)) {
      for p <- 0 until 4; l <- 0 until lanes do
        val port = vrfReads(l)(p)
        if p < 3 then port.resp.ready := true.B
        when(port.resp.valid) { rdData(p)(l) := port.resp.bits.data; rdGot(p)(l) := true.B }
      val allGot = balancedAnd(for p <- 0 until 4; l <- 0 until lanes yield !portNeed(p) | rdGot(p)(l))
      when(allGot) { nextStateTable(SIntRdWait) := SIntExecReq.U(6) }
    }

    val wideVs2All = (0 until lanes).map(l => rdData(1)(l)) ++ (0 until lanes).map(l => rdData(3)(l))
    val wideVdAll = (0 until lanes).map(l => rdData(2)(l)) ++ (0 until lanes).map(l => rdData(3)(l))
    val extSrcFlat = rdData(1).reverse.map(_.asBits).reduce(_ ## _)

    when(state === SIntExecReq.U(6)) {
      val sentExec = (0 until lanes).map { l =>
        val laneVs1 = intNeedsVs1Reg.?(rdData(0)(l), intSplatScalarReg)
        val ext32Lo = (0.B(32) ## extSrcFlat.bits(l * 32 + 31, l * 32)).asUInt
        val ext32Hi = (0.B(32) ## extSrcFlat.bits((lanes + l) * 32 + 31, (lanes + l) * 32)).asUInt
        val ext32 = beatIdx.asBits.bit(0).?(ext32Hi, ext32Lo)
        val ext16 = muxTreeUInt(beatIdx.asBits.bits(1, 0).asUInt, (0 until 4).map { p4 =>
          val idx = p4 * lanes + l
          (0.B(48) ## extSrcFlat.bits(idx * 16 + 15, idx * 16)).asUInt
        })
        val ext8 = muxTreeUInt(beatIdx.asBits.bits(2, 0).asUInt, (0 until 8).map { p8 =>
          val idx = p8 * lanes + l
          (0.B(56) ## extSrcFlat.bits(idx * 8 + 7, idx * 8)).asUInt
        })
        val extVs2 = muxTreeUInt(intExtShiftReg, Seq(rdData(1)(l), ext32, ext16, ext8))

        val laneVs2 = intWideVs2Reg.?(wideVs2All(2 * l), extVs2)
        val laneVs2Hi = intWideVdReg.?(wideVdAll(2 * l + 1), wideVs2All(2 * l + 1))
        val laneVd = intWideVdReg.?(wideVdAll(2 * l), rdData(2)(l))

        val req = intUnits(l).io.req
        val want = !execSent(l)
        req.valid := want & !fp
        req.bits.tag := 0.U(4)
        req.bits.op := intOpReg
        req.bits.sew := cSew
        req.bits.vxrm := disp.csr.vxrm
        req.bits.signed := intSignedReg
        req.bits.widening := intWidReg
        req.bits.narrowing := intNarReg
        req.bits.masked := !cVm
        req.bits.carryMask := intCarryMaskReg
        req.bits.vs1 := laneVs1
        req.bits.vs2 := laneVs2
        req.bits.vs2Hi := laneVs2Hi
        req.bits.vd := laneVd
        req.bits.mask := beatV0Mask(l)
        req.bits.activeMask := beatActMask(l)
        val floating = fpUnits(l).io.req
        val active = beatActMask(l).asBits & cVm.?(255.B(8), beatV0Mask(l).asBits)
        def bytes(bits: Seq[Int], width: Int): Referable[UInt] =
          bits.reverse.map(i => active.bit(i).?(((1 << width) - 1).B(width), 0.B(width))).reduce(_ ## _).asUInt
        val half = cSew === 1.U(2)
        val lo = intWidReg.?(half.?(bytes(Seq(0, 1), 4), bytes(Seq(0), 8)),
          half.?(bytes(0 until 4, 2), bytes(Seq(0, 1), 4)))
        val hi = half.?(bytes(Seq(2, 3), 4), bytes(Seq(1), 8))
        floating.valid := want & fp
        floating.bits.op := fpOp
        floating.bits.sew := cSew
        floating.bits.frm := disp.csr.frm
        floating.bits.widening := intWidReg
        floating.bits.narrowing := intNarReg
        floating.bits.masked := !cVm
        floating.bits.vs1 := fpScalarVf.?(fpScalar, rdData(0)(l))
        floating.bits.vs2 := laneVs2
        floating.bits.vs2Hi := laneVs2Hi
        floating.bits.vd := laneVd
        floating.bits.elemActive := active.bits(3, 0).asUInt
        floating.bits.byteMask := intMaskDestReg.?(active.asUInt, lo)
        floating.bits.byteMaskHi := intWidReg.?(hi, 0.U(8))
        val accepted = want & fp.?(floating.ready, req.ready)
        when(accepted) { execSent(l) := true.B }
        execSent(l) | accepted
      }
      when(balancedAnd(sentExec)) { nextStateTable(SIntExecReq) := SIntExecWait.U(6) }
    }

    when(state === SIntExecWait.U(6)) {
      for l <- 0 until lanes do
        val resp = intUnits(l).io.resp
        val floating = fpUnits(l).io.resp
        resp.ready := !fp & !execGot(l)
        floating.ready := fp & !execGot(l)
        when((resp.valid & resp.ready) | (floating.valid & floating.ready)) {
          execGot(l) := true.B
          resLo(l) := fp.?(floating.bits.result, resp.bits.result)
          resHi(l) := fp.?(floating.bits.resultHi, resp.bits.resultHi)
          resMask(l) := fp.?(floating.bits.maskResult, resp.bits.maskResult)
          resBmaskLo(l) := fp.?(floating.bits.byteMask, resp.bits.byteMask)
          resBmaskHi(l) := fp.?(floating.bits.byteMaskHi, resp.bits.byteMaskHi)
        }
      val anyVxsat = balancedOr((0 until lanes).map(l => intUnits(l).io.resp.valid & !execGot(l) & intUnits(l).io.resp.bits.vxsat))
      val flags = fpUnits.map { u =>
        (u.io.resp.valid & u.io.resp.ready).?(u.io.resp.bits.fflags.asBits, 0.B(5))
      }.reduce(_ | _)
      when(fp) { fpFlags := (fpFlags.asBits | flags).asUInt }
      when(!fp & anyVxsat) { intVxsatAcc := true.B }
      val allGot = balancedAnd((0 until lanes).map(l => execGot(l)))
      when(allGot) {
        when(intMaskDestReg) {
          nextStateTable(SIntExecWait) := SIntMaskMerge.U(6)
        }.otherwise {
          for l <- 0 until lanes do wrSent(l) := false.B
          nextStateTable(SIntExecWait) := SIntWrLo.U(6)
        }
      }
    }

    val nextBeat = (beatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
    val isLastBeat = beatIdx === lastBeatReg

    when(state === SIntMaskMerge.U(6)) {
      def packLanes(src: Seq[Reg[UInt]], perLane: Int)(using Block): Referable[Bits] =
        src.reverse.map(x => if perLane == 1 then x.asBits.bit(0).asBits else x.asBits.bits(perLane - 1, 0)).reduce(_ ## _)

      val r0 = packLanes(resMask, 8); val e0 = packLanes(resBmaskLo, 8)
      val r1 = packLanes(resMask, 4); val e1 = packLanes(resBmaskLo, 4)
      val r2 = packLanes(resMask, 2); val e2 = packLanes(resBmaskLo, 2)
      val r3 = packLanes(resMask, 1); val e3 = packLanes(resBmaskLo, 1)

      val maxBeatsCount = 1 << groupBeatBits
      val rVec = Seq(r0, r1, r2, r3)
      val eVec = Seq(e0, e1, e2, e3)

      def expandSubByte(bits: Referable[Bits], width: Int)(using Block): Referable[UInt] =
        val subPerByte = 8 / width
        val subShift = Integer.numberOfTrailingZeros(subPerByte)
        val sel = if subShift <= groupBeatBits then beatIdx.asBits.bits(subShift - 1, 0).asUInt
          else (0.B(subShift - groupBeatBits) ## beatIdx.asBits).asUInt
        val choices = (0 until subPerByte).map { p =>
          val lo = p * width
          val hi = 8 - lo - width
          val withHi = if hi > 0 then 0.B(hi) ## bits else bits
          (if lo > 0 then withHi ## 0.B(lo) else withHi).asUInt
        }
        muxTreeUInt(sel, choices)

      val subResExp = (0 until 4).map { s =>
        val w = (8 * lanes) >> s
        if w < 8 then Some(expandSubByte(rVec(s), w)) else None
      }
      val subEnExp = (0 until 4).map { s =>
        val w = (8 * lanes) >> s
        if w < 8 then Some(expandSubByte(eVec(s), w)) else None
      }

      for bi <- 0 until vlenBytes do
        val hits = (0 until 4).map { s =>
          val w = (8 * lanes) >> s
          if w >= 8 then
            val cBytes = w / 8
            val q = bi / cBytes
            if q < maxBeatsCount then (cSew === s.U(2)) & (beatIdx === q.U(groupBeatBits)) else false.B
          else
            val subShift = Integer.numberOfTrailingZeros(8 / w)
            val maxQ = maxBeatsCount >> subShift
            if bi < maxQ then
              val qHiW = math.max(1, groupBeatBits - subShift)
              val qHi = if groupBeatBits > subShift then beatIdx.asBits.bits(groupBeatBits - 1, subShift).asUInt else 0.U(1)
              (cSew === s.U(2)) & (qHi === bi.U(qHiW))
            else false.B
        }
        val resSlice = (0 until 4).map { s =>
          val w = (8 * lanes) >> s
          if w >= 8 then
            val cBytes = w / 8
            rVec(s).bits((bi % cBytes) * 8 + 7, (bi % cBytes) * 8).asUInt
          else subResExp(s).get
        }
        val enSlice = (0 until 4).map { s =>
          val w = (8 * lanes) >> s
          if w >= 8 then
            val cBytes = w / 8
            eVec(s).bits((bi % cBytes) * 8 + 7, (bi % cBytes) * 8).asUInt
          else subEnExp(s).get
        }
        val hitAny = balancedOr(hits)
        val resB = muxTreeUInt(cSew, resSlice).asBits
        val enB = muxTreeUInt(cSew, enSlice).asBits
        when(hitAny) {
          val oldB = vdMaskBytes(bi).asBits
          vdMaskBytes(bi) := ((oldB & ~enB) | (resB & enB)).asUInt
          when(enB =/= 0.B(8)) { vdMaskDirty(bi) := true.B }
        }

      clearBeat()
      when(isLastBeat) {
        maskBeatIdx := 0.U(groupBeatBits)
        nextStateTable(SIntMaskMerge) := SIntMaskWr.U(6)
      }.otherwise {
        beatIdx := nextBeat
        nextStateTable(SIntMaskMerge) := SIntRdReq.U(6)
      }
    }

    val wideOutData = (0 until lanes).flatMap(l => Seq(resLo(l), resHi(l)))
    val wideOutMask = (0 until lanes).flatMap(l => Seq(resBmaskLo(l), resBmaskHi(l)))
    val wrLoAddr = ((baseLaneAddr(cVd) + intWidReg.?(wideBeatLoAddr, beatExtAddr)).asBits.bits(addrBits - 1, 0)).asUInt
    val wrHiAddr = ((baseLaneAddr(cVd) + wideBeatHiAddr).asBits.bits(addrBits - 1, 0)).asUInt

    val intWrLoDone = Wire(Bool()); intWrLoDone := false.B
    when(state === SIntWrLo.U(6)) {
      val doneLanes = (0 until lanes).map { l =>
        val dWord = intWidReg.?(wideOutData(l), resLo(l))
        val mByte = intWidReg.?(wideOutMask(l), resBmaskLo(l))
        val wPort = vrf.io.lanes(l).write.req
        val want = !wrSent(l) & (mByte =/= 0.U(8))
        wPort.valid := want
        wPort.bits.addr := wrLoAddr
        wPort.bits.data := dWord
        wPort.bits.byteMask := mByte
        when(want & wPort.ready) { wrSent(l) := true.B }
        wrSent(l) | !want | wPort.ready
      }
      val allDone = balancedAnd(doneLanes)
      intWrLoDone := allDone
      when(allDone) {
        when(intWidReg) {
          for l <- 0 until lanes do wrSent(l) := false.B
          nextStateTable(SIntWrLo) := SIntWrHi.U(6)
        }.otherwise {
          when(isLastBeat) {
            nextStateTable(SIntWrLo) := SCommit.U(6)
          }.otherwise {
            beatIdx := nextBeat; clearBeat()
            nextStateTable(SIntWrLo) := SIntRdReq.U(6)
          }
        }
      }
    }
    val intWrLoCommit = intWrLoDone & !intWidReg & isLastBeat
    stdCommitPulses += intWrLoCommit
    stdCommitVxsatPulses += (intWrLoCommit & !fp)
    stdCommitFpPulses += (intWrLoCommit & fp)

    val intWrHiDone = Wire(Bool()); intWrHiDone := false.B
    when(state === SIntWrHi.U(6)) {
      val doneLanes = (0 until lanes).map { l =>
        val dWord = wideOutData(lanes + l)
        val mByte = wideOutMask(lanes + l)
        val wPort = vrf.io.lanes(l).write.req
        val want = !wrSent(l) & (mByte =/= 0.U(8))
        wPort.valid := want
        wPort.bits.addr := wrHiAddr
        wPort.bits.data := dWord
        wPort.bits.byteMask := mByte
        when(want & wPort.ready) { wrSent(l) := true.B }
        wrSent(l) | !want | wPort.ready
      }
      val allDone = balancedAnd(doneLanes)
      intWrHiDone := allDone
      when(allDone) {
        when(isLastBeat) {
          nextStateTable(SIntWrHi) := SCommit.U(6)
        }.otherwise {
          beatIdx := nextBeat; clearBeat()
          nextStateTable(SIntWrHi) := SIntRdReq.U(6)
        }
      }
    }
    val intWrHiCommit = intWrHiDone & isLastBeat
    stdCommitPulses += intWrHiCommit
    stdCommitVxsatPulses += (intWrHiCommit & !fp)
    stdCommitFpPulses += (intWrHiCommit & fp)

    val intMaskWrDone = Wire(Bool()); intMaskWrDone := false.B
    val maskBeatLast = if wordsPerReg == 1 then true.B else maskBeatIdx === (wordsPerReg - 1).U(groupBeatBits)
    when(state === SIntMaskWr.U(6)) {
      val doneLanes = (0 until lanes).map { l =>
        val wordVals = (0 until wordsPerReg).map(w =>
          (0 until 8).reverse.map(b => vdMaskBytes((w * lanes + l) * 8 + b).asBits).reduce(_ ## _).asUInt)
        val wordDirt = (0 until wordsPerReg).map(w =>
          (0 until 8).reverse.map(b => vdMaskDirty((w * lanes + l) * 8 + b).asBits).reduce(_ ## _).asUInt)
        val wordVal = if wordsPerReg == 1 then wordVals.head else muxTreeUInt(maskBeatIdx, wordVals)
        val wordDirty = if wordsPerReg == 1 then wordDirt.head else muxTreeUInt(maskBeatIdx, wordDirt)
        val wPort = vrf.io.lanes(l).write.req
        val want = !wrSent(l) & (wordDirty =/= 0.U(8))
        wPort.valid := want
        wPort.bits.addr := maskVdAddr
        wPort.bits.data := wordVal
        wPort.bits.byteMask := wordDirty
        when(want & wPort.ready) { wrSent(l) := true.B }
        wrSent(l) | !want | wPort.ready
      }
      val allDone = balancedAnd(doneLanes)
      intMaskWrDone := allDone
      when(allDone) {
        for l <- 0 until lanes do wrSent(l) := false.B
        when(maskBeatLast) {
          nextStateTable(SIntMaskWr) := SCommit.U(6)
        }.otherwise {
          maskBeatIdx := (maskBeatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
        }
      }
    }
    stdCommitPulses += (intMaskWrDone & maskBeatLast)
    stdCommitFpPulses += (intMaskWrDone & maskBeatLast & fp)

  private def connectBeatStream(
      parameter: DitDahA1Parameter,
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      fpUnits: Seq[Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe]],
      intUnits: Seq[Instance[DitDahA1VectorIntIO, DitDahA1UnitProbe]],
      intBeat: Referable[Bool], intOp: Reg[UInt], intScalar: Reg[UInt],
      intReads: Seq[Reg[Bool]], intActive: Seq[Reg[UInt]],
      state: Reg[UInt], nextStateTable: Seq[Wire[UInt]], disp: Reg[VectorDispatch],
      SBeatStream: Int, SIdle: Int, flush: Referable[Bool],
      beatIdx: Reg[UInt], lastBeatReg: Reg[UInt], rdSent: Seq[Seq[Reg[Bool]]],
      beatV0Mask: Seq[Reg[UInt]],
      fpParActReg: Seq[Reg[UInt]], fpParBmReg: Seq[Reg[UInt]],
      sharedBeatV0: Seq[Referable[UInt]], sharedBeatAct: Seq[Referable[Bool]],
      fpOpReg: Reg[UInt], fpScalarVfReg: Reg[Bool],
      fpRdVs1Reg: Reg[Bool], fpRdVs2Reg: Reg[Bool], fpRdVdReg: Reg[Bool],
      fpIsMergeReg: Reg[Bool], fpFlagsAcc: Reg[UInt],
      streamVs1Addr: Reg[UInt], streamVs2Addr: Reg[UInt], streamVdAddr: Reg[UInt],
      fpScalarSplat: Referable[UInt],
      cVd: Referable[UInt], cVm: Referable[Bool], cSew: Referable[UInt],
      curStreamClass: Reg[UInt], canStreamChain: Referable[Bool], nextLastBeat: Referable[UInt],
      commitQFull: Referable[Bool],
      streamChainFire: Wire[Bool], streamCommitValid: Wire[Bool],
      streamCommitTag: Wire[UInt], streamWriteTag: Wire[UInt], streamCommitVd: Wire[UInt],
      streamCommitFp: Wire[Bool], streamCommitFlags: Wire[UInt])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val lanes = parameter.vectorLanes
    val groupBits = parameter.vectorGroupBeatBits
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val addrBits = parameter.vectorLaneAddrBits
    val busyBits = math.min(addrBits, 5)
    val numBusy = 1 << busyBits
    val tagBits = parameter.vectorQueueIdBits
    val running = state === SBeatStream.U(6)
    val streamIntMode = curStreamClass === 1.U(2)
    val continuous = curStreamClass =/= 2.U(2)

    val operands = RegInit(false.B)
    val lastRead = RegInit(false.B)
    val credit = RegInit(false.B)
    val intIssue = RegInit(false.B)

    // Latched beat controls between VRF read and ALU/FPU issue (allows 0-bubble instruction switch)
    val opIntOp = Reg(UInt(7))
    val opIntScalar = Reg(UInt(64))
    val opIntNeedVs1 = Reg(Bool())
    val opFpOp = Reg(UInt(6))
    val opFpScalarVf = Reg(Bool())
    val opFpScalarSplat = Reg(UInt(64))
    val opFpIsMerge = Reg(Bool())
    val opSew = Reg(UInt(2))
    val opFrm = Reg(UInt(3))
    val opVm = Reg(Bool())
    val opTag = Reg(UInt(tagBits))
    val opVd = Reg(UInt(5))
    val opWrAddr = Reg(UInt(addrBits))
    val opWrVreg = Reg(UInt(5))
    val opLast = Reg(Bool())

    // 16-entry in-flight beat metadata FIFO + 1-bit per-address busy scoreboard
    val sqTag = Reg(Vec(16, UInt(tagBits)))
    val sqVd = Reg(Vec(16, UInt(5)))
    val sqWrAddr = Seq.fill(16)(Reg(UInt(addrBits)))
    val sqWrVreg = Seq.fill(16)(Reg(UInt(5)))
    val sqLast = Reg(Vec(16, Bool()))
    val sqHead = RegInit(0.U(4))
    val sqTail = RegInit(0.U(4))
    val sqCount = RegInit(0.U(5))
    val sqBusy = RegInit(0.B(numBusy))
    val sqV0Count = RegInit(0.U(5))

    val intStageOp = Reg(UInt(7))
    val intStageSew = Reg(UInt(2))
    val intStageVm = Reg(Bool())

    val sqLastHead = sqLast.ref(sqHead)
    streamWriteTag := sqTag.ref(sqHead)
    val sqWrAddrHead = muxTreeUInt(sqHead, sqWrAddr)
    val sqWrVregHead = muxTreeUInt(sqHead, sqWrVreg)
    val fpLaneReady = balancedAnd(fpUnits.map(_.io.req.ready))
    val intRespReady = running & streamIntMode & !flush & (!sqLastHead | !commitQFull)
    val intHold = intIssue & intUnits(0).io.resp.valid & !intRespReady
    val issue = running & operands & credit & !commitQFull & !flush
    val unitRespValid = streamIntMode.?(intUnits(0).io.resp.valid, balancedAnd(fpUnits.map(_.io.resp.valid)))
    val complete = running & (sqCount =/= 0.U(5)) & unitRespValid & !flush & (!sqLastHead | !commitQFull)

    val needed = intReads.zip(Seq(fpRdVs1Reg, fpRdVs2Reg, fpRdVdReg)).map((i, f) => intBeat.?(i, f))
    val addresses = Seq(streamVs1Addr, streamVs2Addr, streamVdAddr)
    val curWrVreg = if wordsShift == 0 then streamVdAddr else streamVdAddr.asBits.bits(addrBits - 1, wordsShift).asUInt

    // Exact per-beat busy bitmask check (2 LUT6 across all VLEN/DLEN geometries)
    val vs1Key = streamVs1Addr.asBits.bits(busyBits - 1, 0).asUInt
    val vs2Key = streamVs2Addr.asBits.bits(busyBits - 1, 0).asUInt
    val vdKey = streamVdAddr.asBits.bits(busyBits - 1, 0).asUInt
    val headKey = sqWrAddrHead.asBits.bits(busyBits - 1, 0).asUInt
    val busyVs1 = needed(0) & muxTreeBool(vs1Key, (0 until numBusy).map(sqBusy.bit))
    val busyVs2 = needed(1) & muxTreeBool(vs2Key, (0 until numBusy).map(sqBusy.bit))
    val busyVd = muxTreeBool(vdKey, (0 until numBusy).map(sqBusy.bit))
    val hazRaw = busyVs1 | busyVs2 | busyVd | (!cVm & (sqV0Count =/= 0.U(5)))
    val sqHasRoom = sqCount < 15.U(5)
    val reading = !lastRead & (!operands | issue) & !hazRaw & sqHasRoom

    when(!running | flush) {
      credit := false.B
      operands := false.B
      lastRead := false.B
      intIssue := false.B
      sqHead := 0.U(4)
      sqTail := 0.U(4)
      sqCount := 0.U(5)
      sqBusy := 0.B(numBusy)
      sqV0Count := 0.U(5)
    }.otherwise {
      credit := issue.?(continuous, streamIntMode.?(!commitQFull, fpLaneReady))
      when(!intHold) { intIssue := issue & streamIntMode }
      def vrfBank(addr: Referable[UInt])(using Block): Referable[Bits] =
        addr.asBits.bits(1, 0) ^ addr.asBits.bits(addrBits - 1, addrBits - 2)
      val b0 = vrfBank(streamVs1Addr)
      val b1 = vrfBank(streamVs2Addr)
      val b2 = vrfBank(streamVdAddr)
      val reqP = (0 until 3).map(p => needed(p) & !rdSent(p)(0))
      val g1 = !(reqP(0) & (b0 === b1)) | (streamVs1Addr === streamVs2Addr)
      val g2From1 = !(reqP(1) & (b1 === b2)) | (streamVs2Addr === streamVdAddr)
      val g2 = (reqP(0) & (b0 === b2)).?(streamVs1Addr === streamVdAddr, g2From1)
      val grantP = Seq(true.B, g1, g2)
      val allBanksFree = (!reqP(1) | g1) & (!reqP(2) | g2)
      for l <- 0 until lanes; p <- 0 until 3 do
        val port = vrf.io.lanes(l).read(p)
        port.req.bits.addr := addresses(p)
        port.req.valid := reading & reqP(p)
        port.resp.ready := issue | flush
      for p <- 0 until 3 do
        when(reading & reqP(p) & grantP(p)) { rdSent(p)(0) := true.B }

      val readFire = reading & allBanksFree
      val setMask = readFire.?((1.U(numBusy) << vdKey).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
      val clrMask = complete.?((1.U(numBusy) << headKey).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
      sqBusy := (sqBusy & ~clrMask) | setMask
      val incV0 = readFire & (curWrVreg === 0.U(5))
      val decV0 = complete & (sqWrVregHead === 0.U(5))
      val sqV0Plus1 = (sqV0Count + 1.U(5)).asBits.bits(4, 0).asUInt
      val sqV0Minus1 = (sqV0Count - 1.U(5)).asBits.bits(4, 0).asUInt
      sqV0Count := (incV0 === decV0).?(sqV0Count, incV0.?(sqV0Plus1, sqV0Minus1))

      when(issue) {
        operands := false.B
        sqTag.ref(sqTail) := opTag
        sqVd.ref(sqTail) := opVd
        sqLast.ref(sqTail) := opLast
        for i <- 0 until 16 do
          when(sqTail === i.U(4)) {
            sqWrAddr(i) := opWrAddr
            sqWrVreg(i) := opWrVreg
          }
        sqTail := (sqTail + 1.U(4)).asBits.bits(3, 0).asUInt
      }
      when(readFire) {
        operands := true.B
        opIntOp := intOp
        opIntScalar := intScalar
        opIntNeedVs1 := intReads.head
        opFpOp := fpOpReg
        opFpScalarVf := fpScalarVfReg
        opFpScalarSplat := fpScalarSplat
        opFpIsMerge := fpIsMergeReg
        opSew := cSew
        opFrm := disp.csr.frm
        opVm := cVm
        opTag := disp.tag
        opVd := cVd
        opWrAddr := streamVdAddr
        opWrVreg := curWrVreg
        opLast := beatIdx === lastBeatReg
        for l <- 0 until lanes; p <- 0 until 3 do rdSent(p)(l) := false.B
        when(beatIdx === lastBeatReg) {
          when(canStreamChain) {
            streamChainFire := true.B
            beatIdx := 0.U(groupBits)
            lastBeatReg := nextLastBeat
            lastRead := false.B
          }.otherwise {
            lastRead := true.B
          }
        }.otherwise {
          beatIdx := (beatIdx + 1.U(groupBits)).asBits.bits(groupBits - 1, 0).asUInt
          streamVs1Addr := (streamVs1Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          streamVs2Addr := (streamVs2Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          streamVdAddr := (streamVdAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
        }
      }
      when(reading) {
        for l <- 0 until lanes do
          val is32 = cSew === 2.U(2)
          val mask = sharedBeatV0(l).asBits
          val act0 = is32.?(sharedBeatAct(2*l), sharedBeatAct(l)) & (fpIsMergeReg | cVm | mask.bit(0))
          val act1 = is32 & sharedBeatAct(2*l+1) & (fpIsMergeReg | cVm | mask.bit(1))
          val active: Seq[Referable[Bits]] = (0 until 8).reverse.map { e =>
            muxTreeBool(cSew, Seq(sharedBeatAct(l * 8 + e),
              if e < 4 then sharedBeatAct(l * 4 + e) else false.B,
              if e < 2 then sharedBeatAct(l * 2 + e) else false.B,
              if e == 0 then sharedBeatAct(l) else false.B)).asBits
          }
          intActive(l) := active.reduce(_ ## _).asUInt
          beatV0Mask(l) := sharedBeatV0(l)
          fpParActReg(l) := (act1.asBits ## act0.asBits).asUInt
          fpParBmReg(l) := is32.?((act1.?(15.B(4), 0.B(4)) ## act0.?(15.B(4), 0.B(4))).asUInt,
            act0.?(255.U(8), 0.U(8)))
      }

      when(issue & streamIntMode) {
        intStageOp := opIntOp
        intStageSew := opSew
        intStageVm := opVm
      }
      for l <- 0 until lanes do
        val lane = vrf.io.lanes(l)
        val u = fpUnits(l).io
        val integer = intUnits(l).io
        val vs1 = Reg(UInt(64))
        val vs2 = Reg(UInt(64))
        val vd = Reg(UInt(64))
        val maskIn = Reg(UInt(8))
        val activeIn = Reg(UInt(8))
        when(issue & streamIntMode) {
          vs1 := opIntNeedVs1.?(lane.read(0).resp.bits.data, opIntScalar)
          vs2 := lane.read(1).resp.bits.data
          vd := lane.read(2).resp.bits.data
          maskIn := beatV0Mask(l)
          activeIn := intActive(l)
        }
        integer.req.valid := intIssue & !flush
        integer.req.bits.op := intStageOp
        integer.req.bits.sew := intStageSew
        integer.req.bits.vs1 := vs1
        integer.req.bits.vs2 := vs2
        integer.req.bits.vd := vd
        integer.req.bits.masked := !intStageVm
        integer.req.bits.mask := maskIn
        integer.req.bits.activeMask := activeIn
        integer.resp.ready := intRespReady
        u.req.valid := issue & !streamIntMode & !flush
        u.req.bits.op := opFpOp
        u.req.bits.sew := opSew
        u.req.bits.frm := opFrm
        u.req.bits.masked := opFpIsMerge
        u.req.bits.vs1 := opFpScalarVf.?(opFpScalarSplat, lane.read(0).resp.bits.data)
        u.req.bits.vs2 := lane.read(1).resp.bits.data
        u.req.bits.vd := lane.read(2).resp.bits.data
        u.req.bits.mask := beatV0Mask(l).asBits.bits(3, 0).asUInt
        u.req.bits.elemActive := (0.B(2) ## fpParActReg(l).asBits).asUInt
        u.req.bits.byteMask := fpParBmReg(l)
        u.resp.ready := complete & !streamIntMode
        val mask = streamIntMode.?(integer.resp.bits.byteMask, u.resp.bits.byteMask)
        lane.write.req.valid := complete & !flush & (mask =/= 0.U(8))
        lane.write.req.bits.addr := sqWrAddrHead
        lane.write.req.bits.data := streamIntMode.?(integer.resp.bits.result, u.resp.bits.result)
        lane.write.req.bits.byteMask := mask

      when(complete) {
        val flags = fpUnits.map(_.io.resp.bits.fflags.asBits).reduce(_ | _)
        val nextFlags = (fpFlagsAcc.asBits | flags).asUInt
        sqHead := (sqHead + 1.U(4)).asBits.bits(3, 0).asUInt
        when(sqLastHead) {
          streamCommitValid := true.B
          streamCommitTag := sqTag.ref(sqHead)
          streamCommitVd := sqVd.ref(sqHead)
          streamCommitFp := !streamIntMode
          streamCommitFlags := nextFlags
          fpFlagsAcc := 0.U(5)
        }.otherwise {
          when(!streamIntMode) { fpFlagsAcc := nextFlags }
        }
      }
      sqCount := ((sqCount + issue.?(1.U(5), 0.U(5))) - complete.?(1.U(5), 0.U(5))).asBits.bits(4, 0).asUInt

      val wakeChain = lastRead & !operands & canStreamChain
      val sqEmptyAfter = (sqCount === 0.U(5)) | (complete & (sqCount === 1.U(5)))
      when(wakeChain) {
        streamChainFire := true.B
        beatIdx := 0.U(groupBits)
        lastBeatReg := nextLastBeat
        lastRead := false.B
      }.otherwise {
        when(lastRead & !operands & !intIssue & sqEmptyAfter) {
          nextStateTable(SBeatStream) := SIdle.U(6)
        }
      }
    }

  private def connectFpRedAndMisc(
      parameter: DitDahA1Parameter,
      fp0: Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe],
      state: Reg[UInt], nextStateTable: Seq[Wire[UInt]], disp: Reg[VectorDispatch], commitBuf: Reg[VectorCommit],
      SRedInitReq: Int, SRedInitWait: Int, SRedStep: Int, SRedWait: Int,
      SMvSlide: Int, SMvSlideWait: Int, SCommit: Int,
      fpAuxRdReady: Referable[Bool], fpAuxRdValid: Referable[Bool],
      fpAuxRdData: Referable[UInt], fpAuxWrReady: Referable[Bool],
      auxRdSets: ArrayBuffer[Referable[Bool]], auxWrSets: ArrayBuffer[Referable[Bool]],
      auxAddrWrites: ArrayBuffer[(Referable[Bool], Referable[UInt], Referable[UInt])],
      auxWrDataWrites: ArrayBuffer[(Referable[Bool], Referable[UInt], Referable[UInt])],
      fpOpReg: Reg[UInt], fpKindReg: Reg[UInt], fpWidenRedReg: Reg[Bool],
      fpFlagsAcc: Reg[UInt], fpMaskSnap: Reg[UInt], decVstartNonZero: Reg[Bool], vlMinus1Reg: Reg[UInt],
      fpElem: Reg[UInt], fpRedAcc: Reg[UInt], fpRedPhase: Reg[UInt],
      fpSlidePhase: Reg[UInt], fpTmp: Reg[UInt], fpCurMaskBit: Reg[Bool],
      fpSlideEdgeReg: Reg[Bool], fpSlideSrcOdd: Reg[Bool],
      fpScalarSplat: Referable[UInt], cVd: Referable[UInt], cVs2: Referable[UInt],
      cVm: Referable[Bool], cSew: Referable[UInt],
      stdCommitPulses: ArrayBuffer[Referable[Bool]], stdCommitFpPulses: ArrayBuffer[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val laneBits = if lanes == 1 then 1 else lanesShift
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val vlen = parameter.vectorVlen
    val wordBits = vlBits

    def baseAddr0(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt

    // Single shared 2-level mask bit select for fpElem
    val elemMaskBit = selectMaskBit(vlen, fpMaskSnap, fpElem.asBits.bits(vstartBits - 1, 0).asUInt, vstartBits)

    when(state === SRedInitReq.U(6)) {
      when(fpAuxRdReady) { nextStateTable(SRedInitReq) := SRedInitWait.U(6) }
    }
    when(state === SRedInitWait.U(6)) {
      when(fpAuxRdValid) {
        fpRedAcc := fpAuxRdData; fpRedPhase := 0.U(3)
        nextStateTable(SRedInitWait) := SRedStep.U(6)
      }
    }

    val redWordIdx = (cSew === 2.U(2)).?((0.B(1) ## fpElem.asBits.bits(vlBits - 1, 1)).asUInt, fpElem)
    val (redLane, redAddr) = wordToLaneAndAddr(cVs2, redWordIdx, lanes, lanesShift, wordsShift, addrBits, wordBits)
    val isRedStep = state === SRedStep.U(6)
    val redPh0Done = isRedStep & (fpRedPhase === 0.U(3)) & (fpElem >= disp.csr.vl)
    val redPh0Cont = isRedStep & (fpRedPhase === 0.U(3)) & !(fpElem >= disp.csr.vl)
    val redPh1Rd = isRedStep & (fpRedPhase === 1.U(3)) & fpCurMaskBit
    val redPh5Commit = isRedStep & (fpRedPhase === 5.U(3)) & fpAuxWrReady

    auxWrSets += redPh0Done
    auxAddrWrites += ((redPh0Done, 0.U(laneBits), baseAddr0(cVd)))
    auxWrDataWrites += ((redPh0Done, fpRedAcc, ((cSew === 2.U(2)) & !fpWidenRedReg).?(0x0f.U(8), 0xff.U(8))))
    auxAddrWrites += ((redPh0Cont, redLane, redAddr))
    auxRdSets += redPh1Rd
    stdCommitPulses += redPh5Commit
    stdCommitFpPulses += redPh5Commit

    when(isRedStep) {
      when(fpRedPhase === 0.U(3)) {
        when(fpElem >= disp.csr.vl) {
          fpRedPhase := 5.U(3)
        }.otherwise {
          fpCurMaskBit := cVm | elemMaskBit
          fpRedPhase := 1.U(3)
        }
      }
      when(fpRedPhase === 1.U(3)) {
        when(!fpCurMaskBit) {
          fpElem := (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
          fpRedPhase := 0.U(3)
        }.otherwise {
          fpRedPhase := 2.U(3)
        }
      }
      when(fpRedPhase === 2.U(3)) {
        when(fpAuxRdReady) { fpRedPhase := 3.U(3) }
      }
      when(fpRedPhase === 3.U(3)) {
        when(fpAuxRdValid) {
          val elem32 = fpElem.asBits.bit(0).?(fpAuxRdData.asBits.bits(63, 32), fpAuxRdData.asBits.bits(31, 0))
          fpTmp := (cSew === 2.U(2)).?((0.B(32) ## elem32).asUInt, fpAuxRdData)
          fpRedPhase := 4.U(3)
        }
      }
      when(fpRedPhase === 4.U(3)) {
        val u = fp0.io
        u.req.valid := true.B
        u.req.bits.op := fpOpReg
        u.req.bits.sew := cSew
        u.req.bits.frm := disp.csr.frm
        u.req.bits.widening := fpWidenRedReg
        u.req.bits.narrowing := false.B
        u.req.bits.vs2 := fpRedAcc
        u.req.bits.vs1 := fpTmp
        u.req.bits.elemActive := 1.U(4)
        when(u.req.ready) { nextStateTable(SRedStep) := SRedWait.U(6) }
      }
      when(fpRedPhase === 5.U(3)) {
        when(fpAuxWrReady) { nextStateTable(SRedStep) := SCommit.U(6) }
      }
    }

    when(state === SRedWait.U(6)) {
      fp0.io.resp.ready := true.B
      when(fp0.io.resp.valid) {
        fpRedAcc := fp0.io.resp.bits.result
        fpFlagsAcc := (fpFlagsAcc.asBits | fp0.io.resp.bits.fflags.asBits).asUInt
        fpElem := (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        fpRedPhase := 0.U(3)
        nextStateTable(SRedWait) := SRedStep.U(6)
      }
    }

    val isMvFS   = fpKindReg === VectorFpOp.KindMvFS.U(3)
    val isMvSF   = fpKindReg === VectorFpOp.KindMvSF.U(3)
    val isSlideU = fpKindReg === VectorFpOp.KindSlide1Up.U(3)
    val slideIsEdge = isSlideU.?(fpElem === 0.U(vlBits), fpElem === vlMinus1Reg)
    val slideSrcElem = isSlideU.?(
      (fpElem === 0.U(vlBits)).?(0.U(vlBits), (fpElem - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt),
      (fpElem === vlMinus1Reg).?(fpElem, (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt)
    )
    val slSrcWord = (cSew === 2.U(2)).?((0.B(1) ## slideSrcElem.asBits.bits(vlBits - 1, 1)).asUInt, slideSrcElem)
    val slDstWord = (cSew === 2.U(2)).?((0.B(1) ## fpElem.asBits.bits(vlBits - 1, 1)).asUInt, fpElem)
    val (slRdLane, slRdAddr) = wordToLaneAndAddr(cVs2, slSrcWord, lanes, lanesShift, wordsShift, addrBits, wordBits)
    val (slWrLane, slWrAddr) = wordToLaneAndAddr(cVd, slDstWord, lanes, lanesShift, wordsShift, addrBits, wordBits)

    val isMvSlSt = state === SMvSlide.U(6)
    val mvSfDone = isMvSlSt & !isMvFS & isMvSF & fpAuxWrReady
    val slActive = isMvSlSt & !isMvFS & !isMvSF
    val slPh0Done = slActive & (fpSlidePhase === 0.U(3)) & (fpElem >= disp.csr.vl)
    val slPh0Rd = slActive & (fpSlidePhase === 0.U(3)) & !(fpElem >= disp.csr.vl)
    val slWaitFire = (state === SMvSlideWait.U(6)) & fp0.io.resp.valid
    val slWrMask = fpCurMaskBit.?(
      (cSew === 2.U(2)).?(fpElem.asBits.bit(0).?(0xf0.U(8), 0x0f.U(8)), 0xff.U(8)),
      0.U(8)
    )
    auxRdSets += slPh0Rd
    auxAddrWrites += ((slPh0Rd, slRdLane, slRdAddr))
    auxWrSets += slWaitFire
    auxAddrWrites += ((slWaitFire, slWrLane, slWrAddr))
    auxWrDataWrites += ((slWaitFire, fp0.io.resp.bits.result, slWrMask))
    stdCommitPulses += (mvSfDone | slPh0Done)

    when(isMvSlSt) {
      when(isMvFS) {
        when(fpSlidePhase === 0.U(3)) {
          when(fpAuxRdReady) { fpSlidePhase := 1.U(3) }
        }
        when(fpSlidePhase === 1.U(3)) {
          when(fpAuxRdValid) {
            val boxed = (cSew === 2.U(2)).?((BigInt("ffffffff", 16).B(32) ## fpAuxRdData.asBits.bits(31, 0)).asUInt, fpAuxRdData)
            initCommit(parameter, commitBuf, disp.tag, cVd)
            commitBuf.fpWrite.foreach(_ := true.B)
            commitBuf.scalarResult := boxed
            commitBuf.setFpDirty.foreach(_ := true.B)
            commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
            commitBuf.setVsDirty := decVstartNonZero
            nextStateTable(SMvSlide) := SCommit.U(6)
          }
        }
      }.otherwise {
        when(isMvSF) {
          when(fpAuxWrReady) { nextStateTable(SMvSlide) := SCommit.U(6) }
        }.otherwise {
          when(fpSlidePhase === 0.U(3)) {
            when(fpElem >= disp.csr.vl) {
              nextStateTable(SMvSlide) := SCommit.U(6)
            }.otherwise {
              fpCurMaskBit := cVm | elemMaskBit
              fpSlideEdgeReg := slideIsEdge
              fpSlideSrcOdd := slideSrcElem.asBits.bit(0)
              fpSlidePhase := 1.U(3)
            }
          }
          when(fpSlidePhase === 1.U(3)) {
            when(fpAuxRdReady) { fpSlidePhase := 2.U(3) }
          }
          when(fpSlidePhase === 2.U(3)) {
            when(fpAuxRdValid) {
              val e32 = fpSlideSrcOdd.?(fpAuxRdData.asBits.bits(63, 32), fpAuxRdData.asBits.bits(31, 0))
              val srcVal = (cSew === 2.U(2)).?((e32 ## e32).asUInt, fpAuxRdData)
              fpTmp := fpSlideEdgeReg.?(fpScalarSplat, srcVal)
              fpSlidePhase := 3.U(3)
            }
          }
          when(fpSlidePhase === 3.U(3)) {
            val u = fp0.io
            u.req.valid := true.B
            u.req.bits.op := VectorFpOp.MoveBits.U(6)
            u.req.bits.sew := cSew
            u.req.bits.frm := disp.csr.frm
            u.req.bits.vs1 := fpTmp
            u.req.bits.elemActive := 1.U(4)
            when(u.req.ready) { nextStateTable(SMvSlide) := SMvSlideWait.U(6) }
          }
          when(fpSlidePhase === 4.U(3)) {
            when(fpAuxWrReady) {
              fpElem := (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
              fpSlidePhase := 0.U(3)
            }
          }
        }
      }
    }

    when(state === SMvSlideWait.U(6)) {
      fp0.io.resp.ready := true.B
      when(fp0.io.resp.valid) {
        fpSlidePhase := 4.U(3)
        nextStateTable(SMvSlideWait) := SMvSlide.U(6)
      }
    }
