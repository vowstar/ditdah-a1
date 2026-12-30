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

class VectorDecDisp(parameter: DitDahA1Parameter) extends Bundle:
  val tag = Aligned(UInt(parameter.vectorQueueIdBits))
  val retryStore = Option.when(parameter.enableMisaligned)(Aligned(Bool()))
  val instruction = Aligned(UInt(32))
  val scalar1 = Aligned(UInt(64))
  val scalar2 = Aligned(UInt(64))
  val vl = Aligned(UInt(parameter.vectorVlBits))
  val vstart = Aligned(UInt(parameter.vectorVstartBits))
  val vtypeLo = Aligned(UInt(8))
  val vill = Aligned(Bool())
  val vxrm = Aligned(UInt(2))
  val frm = Aligned(UInt(3))
  val privilege = Aligned(UInt(2))
  val virtualMode = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val pointerMask = Option.when(parameter.enableSsnpm)(Aligned(Bool()))
  val virtualPointers = Option.when(parameter.enableSsnpm && parameter.enableTranslation)(Aligned(Bool()))
  val debugMode = Option.when(parameter.enableDebugMemory)(Aligned(Bool()))

class VectorDecEntry(parameter: DitDahA1Parameter) extends Bundle:
  val disp = Aligned(new VectorDecDisp(parameter))
  val engine = Aligned(UInt(3))
  val isVset = Aligned(Bool())
  val vsetVl = Aligned(UInt(parameter.vectorVlBits))
  val vsetVill = Aligned(Bool())
  val vsetVtypeLo = Aligned(UInt(8))
  val noBody = Aligned(Bool())
  val vstartNonZero = Aligned(Bool())
  val lastBeat = Aligned(UInt(parameter.vectorGroupBeatBits))
  val vlMinus1 = Aligned(UInt(parameter.vectorVlBits))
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
  val isStreamMaskCmp = Aligned(Bool())
  val isStreamVid = Aligned(Bool())
  val isFastUnitLoad = Aligned(Bool())
  val isFastUnitStore = Aligned(Bool())
  val lsuFitsPg = Aligned(Bool())
  val lsuLastBeat = Aligned(UInt(parameter.vectorGroupBeatBits))
  val rdMask32 = Aligned(Bits(32))
  val wrMask32 = Aligned(Bits(32))

@generator
object DitDahA1VectorTop extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorTopIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorTop"

  private val EngIllegal = 0
  private val EngVset    = 1
  private val EngLsu     = 2
  private val EngFp      = 3
  private val EngPerm    = 4
  private val EngInt     = 5

  private[a1] def balancedOr(xs: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if xs.isEmpty then false.B
    else
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
      cur.head

  private[a1] def balancedAnd(xs: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if xs.isEmpty then true.B
    else
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) & g(1) else g(0)).toSeq
      cur.head

  private[a1] def balancedOrUInt(width: Int, entries: Seq[(Referable[Bool], Int)])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val bits: Seq[Referable[Bits]] = (0 until width).map { b =>
      val matching = entries.collect { case (c, v) if ((v >> b) & 1) != 0 => c }
      balancedOr(matching).asBits
    }
    bits.reverse.reduce(_ ## _).asUInt

  private[a1] def oneHotOrUInt(width: Int, entries: Seq[(Referable[Bool], Referable[UInt])])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if entries.isEmpty then 0.U(width)
    else if entries.size == 1 then entries.head._2
    else
      val gated = entries.map { case (c, v) => c.?(v, 0.U(width)).asBits }
      var cur = gated
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
      cur.head.asUInt

  private[a1] def muxTreeUInt(sel: Referable[UInt], items: Seq[Referable[UInt]])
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

  private[a1] def muxTreeBool(sel: Referable[UInt], items: Seq[Referable[Bool]])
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

  private[a1] def lutUInt(sel: Referable[UInt], width: Int, table: Seq[Int])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    muxTreeUInt(sel, table.map(_.U(width)))

  private[a1] def lutBool(sel: Referable[UInt], table: Seq[Boolean])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    muxTreeBool(sel, table.map(_.B))

  private[a1] def selectWord64(vlen: Int, mask: Referable[UInt], wordIdx: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val nWords = vlen / 64
    val words = (0 until nWords).map(w => mask.asBits.bits(w * 64 + 63, w * 64).asUInt)
    if nWords == 1 then words.head else muxTreeUInt(wordIdx, words)

  private[a1] def selectBit64(word: Referable[UInt], bitIdx: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    muxTreeBool(bitIdx, (0 until 64).map(b => word.asBits.bit(b)))

  private[a1] def selectMaskBit(vlen: Int, mask: Referable[UInt], idx: Referable[UInt], vstartBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val nWords = vlen / 64
    val word = if nWords == 1 then mask
      else selectWord64(vlen, mask, idx.asBits.bits(vstartBits - 1, 6).asUInt)
    selectBit64(word, idx.asBits.bits(5, 0).asUInt)

  private[a1] def shiftRightResize(x: Referable[UInt], xBits: Int, sh: Int, outBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if sh >= xBits then 0.U(outBits)
    else
      val rem = xBits - sh
      if rem >= outBits then x.asBits.bits(sh + outBits - 1, sh).asUInt
      else (0.B(outBits - rem) ## x.asBits.bits(xBits - 1, sh)).asUInt

  private[a1] def extractBeatMask(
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

  private[a1] def computeBeatActive(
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

  private[a1] def computeVlmax(vlen: Int, sew: Referable[UInt], lmul: Referable[UInt], vlBits: Int)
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

  private[a1] def initCommit(parameter: DitDahA1Parameter, commitBuf: Reg[VectorCommit],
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

  private[a1] def wordToLaneAndAddr(baseReg: Referable[UInt], wordIdx: Referable[UInt],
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
    val sewFp = (sew === 2.U(3)) | (sew === 3.U(3)) | (parameter.enableZvfh.B & (sew === 1.U(3)))
    val sewWidenFp = (sew === 2.U(3)) | (parameter.enableZvfh.B & (sew === 1.U(3)))
    val sewIntToFp = (sew === 1.U(3)) | (sew === 2.U(3)) | (parameter.enableZvfh.B & (sew === 0.U(3)))
    val sewZvfhmin = (sew === 2.U(3)) | ((parameter.enableZvfhmin || parameter.enableZvfh).B & (sew === 1.U(3)))
    val sewBf16Cvt = parameter.enableZvfbfmin.B & (sew === 1.U(3))
    val sewBf16Wma = parameter.enableZvfbfwma.B & (sew === 1.U(3))
    val sewCats = Seq(sewFp, sewWidenFp, sewIntToFp, sewZvfhmin, sewBf16Cvt, sewBf16Wma, false.B, false.B)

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
    putP(0x3b, WmaccBf16, true, true, wid = true, rVd = true, sc = 5)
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
    putC(0x0c, CvtFF, wid = true, sc = 3); putC(0x0d, CvtBf16W, wid = true, sc = 4)
    putC(0x0e, CvtRtzXuF, wid = true, sc = 1); putC(0x0f, CvtRtzXF, wid = true, sc = 1)
    putC(0x10, CvtXuF, nar = true, sc = 2); putC(0x11, CvtXF, nar = true, sc = 2)
    putC(0x12, CvtFXu, nar = true, sc = 1); putC(0x13, CvtFX, nar = true, sc = 1)
    putC(0x14, CvtFF, nar = true, sc = 3); putC(0x15, CvtRodFF, nar = true, sc = 1)
    putC(0x16, CvtRtzXuF, nar = true, sc = 2); putC(0x17, CvtRtzXF, nar = true, sc = 2)
    putC(0x1d, CvtBf16N, nar = true, sc = 4)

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
    val pSewOk = muxTreeBool(lutUInt(f6, 3, pSewCat.toSeq), sewCats)
    val cvtHit = isCvt & lutBool(vs1, cHit.toSeq)
    val cvtSewOk = muxTreeBool(lutUInt(vs1, 3, cSC.toSeq), sewCats)
    val unHit = isUnary & lutBool(vs1, uHit.toSeq)

    val hitWithSew = (pHit & pSewOk) | (cvtHit & cvtSewOk) | ((unHit | cMvFS | cMvSF) & sewFp)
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
      emulEncGe1: Referable[Bool], totalDataRegs: Referable[UInt], idxEmulRegs: Referable[UInt],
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
    val emulEncGe1 = sEmulEnc >= 0.S(5)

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
      emulEncGe1, totalDataRegs, idxEmulRegs, isUnitNormal, isIndexed)

  private def evalLegality(
      parameter: DitDahA1Parameter,
      d1Valid: Referable[Bool],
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
      intWidReg: Reg[Bool], intNarReg: Reg[Bool], intWideVs2Reg: Reg[Bool], intWideVdReg: Reg[Bool], intMaskDestReg: Reg[Bool],
      intNeedsVs1Reg: Reg[Bool], intNeedsVs2Reg: Reg[Bool], intExtShiftReg: Reg[UInt],
      d0FpIsOpcode: Reg[Bool], d0FpHitSew: Reg[Bool], fpOpReg: Reg[UInt], fpKindReg: Reg[UInt],
      fpWidReg: Reg[Bool], fpNarReg: Reg[Bool], fpWideVs2Reg: Reg[Bool],
      fpRdVs1Reg: Reg[Bool], fpRdVs2Reg: Reg[Bool], fpRdVdReg: Reg[Bool], fpWrMaskReg: Reg[Bool], fpWidenRedReg: Reg[Bool],
      d0PermMatched: Reg[Bool], permOpReg: Reg[UInt], d0PermCat: Reg[UInt],
      d0LsuIsOp: Reg[Bool], lsuIsStoreReg: Reg[Bool], lsuFofReg: Reg[Bool],
      lsuWholeReg: Reg[Bool], lsuMaskMemReg: Reg[Bool], lsuNfReg: Reg[UInt],
      d0LsuEncEew: Reg[UInt], lsuStrideS2Reg: Reg[Bool], lsuEmulLog2Reg: Reg[UInt],
      d0LsuEmulEncLog2: Reg[UInt], d0LsuEmulEncOk: Reg[Bool], d0LsuEmulEncGe1: Reg[Bool],
      d0LsuTotDataRegs: Reg[UInt], d0LsuIdxEmulRegs: Reg[UInt],
      d0LsuIsUnitNorm: Reg[Bool], d0LsuIsIndexed: Reg[Bool])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree])
      : (Referable[UInt], Referable[UInt], Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt], Referable[Bool], Referable[Bool], Referable[Bool]) =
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

    // Aligned wide groups cover two narrow groups, or one register for fractional LMUL.
    val mixedVs = (cVs1 === cVs2) | (lmulGe1 & (vs1_6 === vs2End6))
    val vs1InVs2 = (vs1_6 >= vs2_6) & (vs1_6 < vs2End6)
    val vs1HighVd = lmulGe1 & (vs1_6 === vdEnd6)
    val vs2HighVd = lmulGe1 & (vs2_6 === vdEnd6)
    val maskVs1 = !cVm & (cVs1 === 0.U(5))
    val maskVs2 = !cVm & (cVs2 === 0.U(5))
    val intLegal = balancedAnd(Seq(
      d0IntValid, !cOldVill, d0VstartZero,
      !(intWidReg | intNarReg) | d0WideEmulOk,
      muxTreeBool(intExtShiftReg, Seq(true.B, d0ExtOk0, d0ExtOk1, d0ExtOk2)),
      intMaskDestReg | intWidReg.?(vdAlW, vdAlL),
      !intNeedsVs2Reg | (intWideVs2Reg | intNarReg).?(vs2AlW, (intExtShiftReg =/= 0.U(2)).?(true.B, vs2AlL)),
      !intNeedsVs1Reg | vs1AlL,
      !(intNeedsVs1Reg & maskVs1), !(intNeedsVs2Reg & maskVs2),
      !((intWideVs2Reg | intNarReg) & intNeedsVs1Reg & mixedVs),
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
      !(fpRdVs1Reg & maskVs1), !(fpRdVs2Reg & maskVs2),
      !(fpWideVs2Reg & fpRdVs1Reg & mixedVs), !(fpWidenRedReg & vs1InVs2),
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
    val indexDataOverlap = (vs2_6 < vs1E16End6) & (vs1_6 < vs2End6)
    val dataMaskOk = maskDestOk & !maskVs2
    val gatherMaskOk = dataMaskOk & !maskVs1
    val redSourcesOk = vs2AlL & !maskVs1 & !maskVs2
    val permCatOk = muxTreeBool(d0PermCat, Seq(
      cVm,
      true.B,
      (cVd =/= cVs2) & maskDestOk,
      vdAlL & !vs2InVd & maskDestOk,
      vdAlL & maskDestOk,
      cVm & !cVd.asBits.bit(0) & !cVs2.asBits.bit(0),
      cVm & (cVd.asBits.bits(1, 0) === 0.B(2)) & (cVs2.asBits.bits(1, 0) === 0.B(2)),
      cVm & (cVd.asBits.bits(2, 0) === 0.B(3)) & (cVs2.asBits.bits(2, 0) === 0.B(3)),
      vdAlL & vs2AlL & (cVd =/= cVs2) & dataMaskOk,
      vdAlL & vs2AlL & dataMaskOk,
      vdAlL & vs2AlL & vs1AlL & (cVd =/= cVs2) & (cVd =/= cVs1) & gatherMaskOk,
      d0Emul16Ok & vdAlL & vs2AlL & regGroupAligned(cVs1, d0Emul16U3) & (cVd =/= cVs2) & !vdVs1E16Ov &
        ((cSew === 1.U(2)) | !indexDataOverlap) & gatherMaskOk,
      cVm & vdAlL & vs2AlL & (cVd =/= cVs2) & !vs1InVd & !vs1InVs2,
      redSourcesOk,
      (cSew < 3.U(2)) & redSourcesOk & !vs1InVs2,
      false.B
    ))
    val permLegal = d0PermMatched & !cOldVill & d0VstartZero & permCatOk

    val lsuMew = cInsn.bit(28)
    val vd7 = (0.B(2) ## cVd.asBits).asUInt
    val vs2_7 = (0.B(2) ## cVs2.asBits).asUInt
    val lsuVdEnd = (vd7 + d0LsuTotDataRegs).asBits.bits(6, 0).asUInt
    val lsuVs2End = (vs2_7 + (0.B(3) ## d0LsuIdxEmulRegs.asBits).asUInt).asBits.bits(6, 0).asUInt
    val lsuCommonOk = balancedAnd(Seq(
      !cOldVill, !lsuMew, d0LsuEmulEncOk, d0LsuTotDataRegs <= 8.U(7),
      regGroupAligned2(cVd, lsuEmulLog2Reg), lsuVdEnd <= 32.U(7), lsuIsStoreReg | cVm | (cVd =/= 0.U(5))))
    val idxOverlaps = (vd7 < lsuVs2End) & (vs2_7 < lsuVdEnd)
    val idxOvLegal = !idxOverlaps | (lsuIsStoreReg & (cSew === d0LsuEncEew)) | (!lsuIsStoreReg &
      (lsuNfReg === 0.U(3)) & (
        (cSew === d0LsuEncEew) |
        ((cSew < d0LsuEncEew) & (cVd === cVs2)) |
        ((cSew > d0LsuEncEew) & d0LsuEmulEncGe1 & (lsuEmulLog2Reg > d0LsuEmulEncLog2) & (lsuVs2End === lsuVdEnd))
      )
    )
    val wholeNfOk = (lsuNfReg === 0.U(3)) | (lsuNfReg === 1.U(3)) | (lsuNfReg === 3.U(3)) | (lsuNfReg === 7.U(3))
    val wholeLegal = balancedAnd(Seq(lsuWholeReg, !lsuMew, wholeNfOk, cVm, !lsuIsStoreReg | (d0LsuEncEew === 0.U(2)),
      (cVd.asBits & (0.B(2) ## lsuNfReg.asBits)).asUInt === 0.U(5)))
    val maskMemLegal = balancedAnd(Seq(lsuMaskMemReg, !cOldVill, !lsuMew, lsuNfReg === 0.U(3), cVm, d0LsuEncEew === 0.U(2)))
    val normalLegal = (d0LsuIsUnitNorm | lsuFofReg | lsuStrideS2Reg) & lsuCommonOk
    val indexedLegal = balancedAnd(Seq(d0LsuIsIndexed, lsuCommonOk, !maskVs2, regGroupAligned2(cVs2, d0LsuEmulEncLog2), idxOvLegal))
    val lsuLegal = d0LsuIsOp & balancedOr(Seq(wholeLegal, maskMemLegal, normalLegal, indexedLegal))

    val idxEmulLt1Ov = d0LsuIsOp & d0LsuIsIndexed & !lsuIsStoreReg & (cSew > d0LsuEncEew) & idxOverlaps & !d0LsuEmulEncGe1
    val vlrOnVill = d0LsuIsOp & lsuWholeReg & !lsuIsStoreReg & !lsuMew & (lsuNfReg === 0.U(3)) & cVm & cOldVill
    val vmv1rOnVill = d0PermMatched & (permOpReg === VectorPermOp.Vmv1r.U(6)) & cOldVill
    val fpOnReservedFrm = d0FpIsOpcode & (disp.csr.frm >= 5.U(3))
    DitDahA1VectorFormal.vectorTopDecodeLegality(
      parameter, d1Valid, idxEmulLt1Ov, indexedLegal, lsuLegal,
      vlrOnVill, vmv1rOnVill, permLegal, fpOnReservedFrm, fpLegal,
      intLegal, d0IntValid, cOldVill, d0VstartZero, d0WideEmulOk,
      intWideVdReg, intNeedsVs1Reg, intNeedsVs2Reg,
      vdAlW, vs2AlL, vs1AlL, maskVs1, maskVs2, cVm, cVd, cVs1, cVs2,
      d0FpHitSew, disp.csr.fpEnabled, disp.csr.frm, cOldLmul,
      fpWidReg, fpRdVdReg, fpRdVs1Reg, vdAlWFp,
      lmulGe1, vd6, vdEnd6, vs1_6, vs2_6, vs1HighVd, vs2HighVd,
      d0LsuIsOp, d0LsuIsUnitNorm, lsuFofReg, lsuStrideS2Reg,
      lsuWholeReg, lsuMaskMemReg, lsuIsStoreReg, lsuMew,
      d0LsuEmulEncOk, d0LsuTotDataRegs, lsuEmulLog2Reg, lsuVdEnd
    )
    val isBf16Cvt = d0FpIsOpcode & ((fpOpReg === VectorFpOp.CvtBf16W.U(6)) | (fpOpReg === VectorFpOp.CvtBf16N.U(6)))
    val isBf16Wma = d0FpIsOpcode & (fpOpReg === VectorFpOp.WmaccBf16.U(6))
    DitDahA1VectorFormal.vectorTopFpExtLegality(
      parameter, d1Valid, isBf16Cvt, isBf16Wma, cOldSew === 1.U(3), cOldLmul === 3.U(3), fpLegal
    )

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
    (nextEngine, finalVl, !vsetLegal, vsetLegal.?(d0VsetRawLo, 0.U(8)), noBody, splat64(intScalarVal, cSew), selFp, selPerm, selInt)

  private def connectDecodePipeline(
      parameter: DitDahA1Parameter,
      dispatch: Referable[Decoupled[VectorDispatch]],
      commit: Referable[Decoupled[VectorCommit]],
      flush: Referable[Bool],
      decPopIdle: Referable[Bool],
      decPopQ: Referable[Bool])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree])
      : (Referable[Bool], Referable[VectorDecEntry], Referable[Bool], Referable[VectorDecEntry], Referable[Bool], Referable[VectorDecEntry], Referable[Bool]) =
    val lanes = parameter.vectorLanes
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
    val d1LsuEmulEncGe1  = RegInit(false.B)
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

    val decQDepth = parameter.vectorQueueEntries.max(4)
    val decQIdxBits = Integer.numberOfTrailingZeros(decQDepth)
    val decQCntBits = decQIdxBits + 1
    val decQ = Reg(Vec(decQDepth, new VectorDecEntry(parameter)))
    val decQHead = RegInit(0.U(decQIdxBits))
    val decQTail = RegInit(0.U(decQIdxBits))
    val decQCount = RegInit(0.U(decQCntBits))
    val decQEmpty = decQCount === 0.U(decQCntBits)
    val decQFull = decQCount === decQDepth.U(decQCntBits)

    val d1CanAdvance = !decQFull
    val fofPending = RegInit(false.B)
    val fofTag = Reg(UInt(parameter.vectorQueueIdBits))
    dispatch.ready := (!d1Valid | d1CanAdvance) & !flush & !fofPending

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
    when(dispatch.valid & dispatch.ready & lsuD0.isLsuOp & lsuD0.fof) {
      fofPending := true.B
      fofTag := d0In.tag
    }
    when(flush | (fofPending & commit.valid & commit.ready & (commit.bits.tag === fofTag))) { fofPending := false.B }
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

    val (nextEngine, finalVl, vsetVill, vsetVtypeLo, noBody, intSplatVal, d1SelFp, d1SelPerm, d1SelInt) = evalLegality(
      parameter, d1Valid,
      vlBits, d1Disp, c1Insn, c1Vd, c1Vs1, c1Vs2, c1Vm, c1OldVill, c1OldSew, c1OldLmul, c1Sew, c1VstartExt,
      d1NarrowRegs, d1WideEmul, d1WideEmulOk, d1WideLmulFp, d1Emul16Ok, d1Emul16U3, d1Emul16Regs,
      d1ExtOk0, d1ExtOk1, d1ExtOk2,
      d1IsVset, d1IsVsetivli, d1VsetRawLo, d1VsetNewTypeOk, d1VsetNewVlmax, d1VsetOldVlmax,
      d1VsetAvlHiZero, d1VsetAvlLo, d1VstartZero,
      d1IntValid, d1IntUseScalar, d1IntImmZext, d1IntIsVrorVi,
      d1IntWid, d1IntNar, d1IntWideVs2, d1IntWideVd, d1IntMaskDest, d1IntNeedsVs1, d1IntNeedsVs2, d1IntExtShift,
      d1FpIsOpcode, d1FpHitSew, d1FpOp, d1FpKind, d1FpWid, d1FpNar, d1FpWideVs2, d1FpRdVs1, d1FpRdVs2, d1FpRdVd, d1FpWrMask, d1FpWidenRed,
      d1PermMatched, d1PermOp, d1PermCat,
      d1LsuIsOp, d1LsuIsStore, d1LsuFof, d1LsuWhole, d1LsuMaskMem, d1LsuNf,
      d1LsuEncEew, d1LsuStrideS2, d1LsuEmulLog2, d1LsuEmulEncLog2, d1LsuEmulEncOk, d1LsuEmulEncGe1,
      d1LsuTotDataRegs, d1LsuIdxEmulRegs, d1LsuIsUnitNorm, d1LsuIsIndexed)

    val d1InsnB = d1Disp.instruction.asBits
    val d1Vd = d1InsnB.bits(11, 7).asUInt
    val d1Vs1 = d1InsnB.bits(19, 15).asUInt
    val d1Vs2 = d1InsnB.bits(24, 20).asUInt
    val d1Vm = d1InsnB.bit(25)
    val d1FpPar = d1SelFp & !noBody &
      (d1FpKind === VectorFpOp.KindLane.U(3)) & !d1FpWid & !d1FpNar & !d1FpWrMask
    val d1IntPar = d1SelInt & !noBody &
      VectorIntOp.streams(d1IntOp) & !d1IntWid & !d1IntNar & !d1IntMaskDest
    val d1VlB = d1Disp.csr.vl.asBits
    val d1E0Z = d1VlB.bits(5, 0) === 0.B(6)
    val d1E1Z = d1VlB.bits(4, 0) === 0.B(5)
    val d1E2Z = d1VlB.bits(3, 0) === 0.B(4)
    val d1E3Z = d1VlB.bits(2, 0) === 0.B(3)
    val d1MaskAlZ = (c1Sew === 0.U(2)).?(d1E0Z, (c1Sew === 1.U(2)).?(d1E1Z, (c1Sew === 2.U(2)).?(d1E2Z, d1E3Z)))
    val d1StreamMaskCmp = if lanes == 8 && wordsShift == 0 then
      d1SelInt & !noBody & d1VstartZero &
        VectorIntOp.isMaskDestOp(d1IntOp) & (d1Vm | d1IntCarryMask) & d1MaskAlZ
    else false.B
    val d1StreamVid = d1SelPerm & !noBody & d1VstartZero &
      (d1PermOp === VectorPermOp.Vid.U(6)) & d1Vm
    val d1FpCont = (d1FpOp <= VectorFpOp.Mul.U(6)) |
      ((d1FpOp >= VectorFpOp.Macc.U(6)) & (d1FpOp <= VectorFpOp.Nmsub.U(6)))

    // Native, non-burst rows use the same per-beat dependency tracking
    // as bursts. The row width sets both alignment and the beat count.
    val nativeRows = parameter.hasNativeVectorMemory && !parameter.vectorReadBursts &&
      parameter.vectorDlen == parameter.vectorMemBits && parameter.vectorDlen == parameter.vectorVlen
    val rowShift = if nativeRows then Integer.numberOfTrailingZeros(parameter.vectorMemBytes) else 6
    def rowAligned(eew: Int): Referable[Bool] =
      val shift = rowShift - eew
      d1VlB.bits(shift - 1, 0) === 0.B(shift)
    val d1LsuAlZ = (d1LsuDataEew === 0.U(2)).?(rowAligned(0), (d1LsuDataEew === 1.U(2)).?(rowAligned(1), (d1LsuDataEew === 2.U(2)).?(rowAligned(2), rowAligned(3))))
    def d1VlSlice(sh: Int): Referable[UInt] =
      val rem = vlBits - sh
      if rem >= 4 then d1VlB.bits(sh + 3, sh).asUInt else (0.B(4 - rem) ## d1VlB.bits(vlBits - 1, sh)).asUInt
    def d1VlHiZ(sh: Int): Referable[Bool] =
      if vlBits > sh + 4 then d1VlB.bits(vlBits - 1, sh + 4) === 0.B(vlBits - sh - 4) else true.B
    val d1LsuB4 = (d1LsuDataEew === 0.U(2)).?(d1VlSlice(rowShift - 0),
      (d1LsuDataEew === 1.U(2)).?(d1VlSlice(rowShift - 1), (d1LsuDataEew === 2.U(2)).?(d1VlSlice(rowShift - 2), d1VlSlice(rowShift - 3))))
    val d1LsuHiOk = (d1LsuDataEew === 0.U(2)).?(d1VlHiZ(rowShift - 0),
      (d1LsuDataEew === 1.U(2)).?(d1VlHiZ(rowShift - 1), (d1LsuDataEew === 2.U(2)).?(d1VlHiZ(rowShift - 2), d1VlHiZ(rowShift - 3))))
    val d1LsuB4Lo = d1LsuB4.asBits.bits(2, 0).asUInt
    val d1LsuB4Hi = d1LsuB4.asBits.bit(3)
    val d1LsuBeatsOk = d1LsuAlZ & d1LsuHiOk & d1LsuB4Hi.?(d1LsuB4Lo === 0.U(3), d1LsuB4Lo =/= 0.U(3))
    val d1LsuLen3 = d1LsuB4Hi.?(7.U(3), (d1LsuB4Lo - 1.U(3)).asBits.bits(2, 0).asUInt)
    val d1LsuFitsPg = (d1Disp.scalar1.asBits.bits(11, 9) =/= 7.B(3)) |
      (((0.B(1) ## d1Disp.scalar1.asBits.bits(8, 6)).asUInt + (0.B(1) ## d1LsuLen3.asBits).asUInt) < 8.U(4))
    val fast512Burst = parameter.vectorReadBursts && parameter.vectorMemBits == 512 && parameter.vectorDlen == 512
    val d1FastUnitOk = (fast512Burst || nativeRows).B & (nextEngine === EngLsu.U(3)) & !noBody &
      d1LsuIsUnitNorm & (d1LsuNf === 0.U(3)) & !d1LsuMasked & d1VstartZero & !d1Disp.pointerMask.getOrElse(false.B) &
      (d1Disp.scalar1.asBits.bits(rowShift - 1, 0) === 0.B(rowShift)) & d1LsuBeatsOk
    val d1IsFastUnitLoad = d1FastUnitOk & !d1LsuIsStore & !d1LsuFof
    val d1IsFastUnitStore = fast512Burst.B & d1FastUnitOk & d1LsuIsStore
    val d1LsuLastBeat = if groupBeatBits > 3 then (0.B(groupBeatBits - 3) ## d1LsuLen3.asBits).asUInt
      else d1LsuLen3.asBits.bits(groupBeatBits - 1, 0).asUInt

    // Precomputed conservative 32-bit VRF register read/write hazard masks
    def regGrpMask(base: Referable[UInt], cnt: Referable[UInt]): Referable[Bits] =
      val pat = (cnt === 8.U(4)).?(0xff.U(32), (cnt === 4.U(4)).?(0x0f.U(32), (cnt === 2.U(4)).?(0x03.U(32), 0x01.U(32))))
      (pat << base).asBits.bits(31, 0)
    val allRegs32 = BigInt("ffffffff", 16).B(32)
    val v0Bit32 = 1.B(32)
    val d1LsuDataRegs4 = (d1LsuTotDataRegs > 8.U(7)).?(8.U(4), d1LsuTotDataRegs.asBits.bits(3, 0).asUInt)
    val d1LsuSimpleRegs = (d1LsuNf === 0.U(3)) & !d1LsuWhole & !d1LsuMaskMem
    val d1LsuDataMask = d1LsuSimpleRegs.?(regGrpMask(d1Vd, d1LsuDataRegs4), allRegs32)
    val d1LsuIdxMask = d1LsuIsIndexed.?(regGrpMask(d1Vs2, d1LsuIdxEmulRegs), 0.B(32))
    val d1LsuRdM = (d1LsuIsStore.?(d1LsuDataMask, 0.B(32)) | d1LsuIdxMask | d1LsuMasked.?(v0Bit32, 0.B(32)))
    val d1LsuWrM = d1LsuIsStore.?(0.B(32), d1LsuDataMask)

    val d1WideRegs4 = (d1NarrowRegs >= 4.U(4)).?(8.U(4), (d1NarrowRegs.asBits.bits(2, 0) ## 0.B(1)).asUInt)
    val d1IntWrM = d1IntMaskDest.?((1.U(32) << d1Vd).asBits.bits(31, 0),
      regGrpMask(d1Vd, d1IntWid.?(d1WideRegs4, d1NarrowRegs)))
    val d1IntRdM = (d1IntNeedsVs1.?(regGrpMask(d1Vs1, d1NarrowRegs), 0.B(32)) |
      d1IntNeedsVs2.?(regGrpMask(d1Vs2, d1IntWideVs2.?(d1WideRegs4, d1NarrowRegs)), 0.B(32)) |
      ((d1IntNeedsVd | !d1Vm | d1IntMaskDest).?(d1IntWrM, 0.B(32))) | (!d1Vm).?(v0Bit32, 0.B(32)))

    val d1FpWrM = d1FpWrMask.?((1.U(32) << d1Vd).asBits.bits(31, 0),
      regGrpMask(d1Vd, d1FpWid.?(d1WideRegs4, d1NarrowRegs)))
    val d1FpRdM = (d1FpRdVs1.?(regGrpMask(d1Vs1, d1NarrowRegs), 0.B(32)) |
      d1FpRdVs2.?(regGrpMask(d1Vs2, d1FpWideVs2.?(d1WideRegs4, d1NarrowRegs)), 0.B(32)) |
      ((d1FpRdVd | !d1Vm | d1FpWrMask).?(d1FpWrM, 0.B(32))) | (!d1Vm).?(v0Bit32, 0.B(32)))

    val d1PermIsScalar = (d1PermOp === VectorPermOp.Vcpop.U(6)) | (d1PermOp === VectorPermOp.Vfirst.U(6)) | (d1PermOp === VectorPermOp.VmvXS.U(6))
    val d1PermIsWhole = (d1PermOp >= VectorPermOp.Vmv1r.U(6)) & (d1PermOp <= VectorPermOp.Vmv8r.U(6))
    val d1PermIsMaskLog = d1PermOp <= VectorPermOp.Vmxnor.U(6)
    val d1PermIsComp = d1PermOp === VectorPermOp.VcompressVm.U(6)
    val d1PermIsRed = d1PermOp >= VectorPermOp.Vredsum.U(6)
    val d1PermIsGathVv = (d1PermOp === VectorPermOp.VrgatherVv.U(6)) | (d1PermOp === VectorPermOp.Vrgatherei16Vv.U(6))
    val d1PermWrM = d1PermIsScalar.?(0.B(32),
      d1PermIsWhole.?(allRegs32,
        (d1PermIsMaskLog | d1PermIsRed).?((1.U(32) << d1Vd).asBits.bits(31, 0),
          regGrpMask(d1Vd, d1NarrowRegs))))
    val d1PermRdM = d1PermIsWhole.?(allRegs32,
      d1StreamVid.?(0.B(32),
        (d1PermIsMaskLog.?(((1.U(32) << d1Vs1).asBits.bits(31, 0) | (1.U(32) << d1Vs2).asBits.bits(31, 0)),
          d1PermIsComp.?(regGrpMask(d1Vs2, d1NarrowRegs) | (1.U(32) << d1Vs1).asBits.bits(31, 0),
            d1PermIsRed.?(regGrpMask(d1Vs2, d1NarrowRegs) | (1.U(32) << d1Vs1).asBits.bits(31, 0),
              d1PermIsGathVv.?(regGrpMask(d1Vs2, d1NarrowRegs) | regGrpMask(d1Vs1, (d1PermOp === VectorPermOp.Vrgatherei16Vv.U(6)).?(d1Emul16Regs, d1NarrowRegs)),
                (d1PermOp === VectorPermOp.Vcpop.U(6) | d1PermOp === VectorPermOp.Vfirst.U(6)).?((1.U(32) << d1Vs2).asBits.bits(31, 0),
                  regGrpMask(d1Vs2, d1NarrowRegs) | d1PermWrM))))) |
          (!d1Vm).?(v0Bit32, 0.B(32)))))

    val d1RdMask32 = (nextEngine === EngLsu.U(3)).?(d1LsuRdM,
      (nextEngine === EngInt.U(3)).?(d1IntRdM,
        (nextEngine === EngFp.U(3)).?(d1FpRdM,
          (nextEngine === EngPerm.U(3)).?(d1PermRdM, 0.B(32)))))
    val d1WrMask32 = (nextEngine === EngLsu.U(3)).?(d1LsuWrM,
      (nextEngine === EngInt.U(3)).?(d1IntWrM,
        (nextEngine === EngFp.U(3)).?(d1FpWrM,
          (nextEngine === EngPerm.U(3)).?(d1PermWrM, 0.B(32)))))

    val d1Entry = Wire(new VectorDecEntry(parameter))
    d1Entry.disp.tag := d1Disp.tag
    d1Entry.disp.retryStore.foreach(_ := d1Disp.retryStore.get)
    d1Entry.disp.instruction := d1Disp.instruction
    d1Entry.disp.scalar1 := (nextEngine === EngInt.U(3)).?(intSplatVal,
      (nextEngine === EngFp.U(3)).?(d1Disp.fpScalar.getOrElse(0.U(64)), d1Disp.scalar1))
    d1Entry.disp.scalar2 := d1Disp.scalar2
    d1Entry.disp.vl := d1Disp.csr.vl
    d1Entry.disp.vstart := d1Disp.csr.vstart
    d1Entry.disp.vtypeLo := d1Disp.csr.vtype.asBits.bits(7, 0).asUInt
    d1Entry.disp.vill := d1Disp.csr.vtype.asBits.bit(63)
    d1Entry.disp.vxrm := d1Disp.csr.vxrm
    d1Entry.disp.frm := d1Disp.csr.frm
    d1Entry.disp.privilege := d1Disp.privilege
    d1Entry.disp.virtualMode.foreach(_ := d1Disp.virtualMode.get)
    d1Entry.disp.pointerMask.foreach(_ := d1Disp.pointerMask.get)
    d1Entry.disp.virtualPointers.foreach(_ := d1Disp.virtualPointers.get)
    d1Entry.disp.debugMode.foreach(_ := d1Disp.debugMode.get)
    d1Entry.engine := nextEngine
    d1Entry.isVset := d1Disp.csr.vectorEnabled & d1IsVset
    d1Entry.vsetVl := finalVl
    d1Entry.vsetVill := vsetVill
    d1Entry.vsetVtypeLo := vsetVtypeLo
    d1Entry.noBody := noBody
    d1Entry.vstartNonZero := !d1VstartZero
    val beatShift = Integer.numberOfTrailingZeros(lanes) + 3
    val activeLast = muxTreeUInt(c1Sew, (0 until 4).map(sew =>
      shiftRightResize(d1VlMinus1, vlBits, beatShift - sew, vlBits)))
    val laneOp = d1SelInt | (d1SelFp & (d1FpKind === VectorFpOp.KindLane.U(3))) | d1StreamVid
    d1Entry.lastBeat := (laneOp & !noBody & (activeLast < d1LastBeat)).?(
      activeLast.asBits.bits(groupBeatBits - 1, 0).asUInt, d1LastBeat)
    d1Entry.vlMinus1 := d1VlMinus1
    d1Entry.intOp := d1StreamVid.?(VectorIntOp.Mv.U(7), d1IntOp)
    d1Entry.intSigned := d1IntSigned
    d1Entry.intWid := d1IntWid
    d1Entry.intNar := d1IntNar
    d1Entry.intWideVs2 := d1IntWideVs2
    d1Entry.intWideVd := d1IntWideVd
    d1Entry.intMaskDest := d1IntMaskDest
    d1Entry.intCarryMask := d1IntCarryMask
    d1Entry.intNeedsVs1 := d1StreamVid.?(false.B, d1IntNeedsVs1)
    d1Entry.intNeedsVs2 := d1StreamVid.?(false.B, d1IntNeedsVs2)
    d1Entry.intNeedsVd := d1StreamVid.?(false.B, d1IntNeedsVd)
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
    d1Entry.canStream := d1FpPar | d1IntPar | d1StreamMaskCmp | d1StreamVid
    d1Entry.streamClass := (d1IntPar | d1StreamMaskCmp | d1StreamVid).?(1.U(2), d1FpCont.?(0.U(2), 2.U(2)))
    d1Entry.isStreamMaskCmp := d1StreamMaskCmp
    d1Entry.isStreamVid := d1StreamVid
    d1Entry.isFastUnitLoad := d1IsFastUnitLoad
    d1Entry.isFastUnitStore := d1IsFastUnitStore
    d1Entry.lsuFitsPg := d1LsuFitsPg
    d1Entry.lsuLastBeat := d1LsuLastBeat
    d1Entry.rdMask32 := d1RdMask32
    d1Entry.wrMask32 := d1WrMask32
    if fast512Burst then DitDahA1VectorFormal.vectorTopFastUnit(parameter, d1Valid, d1Entry)

    val d1VsetBypass = d1Valid & d1Disp.csr.vectorEnabled & d1IsVset
    val bypassTake = decQEmpty & d1VsetBypass & decPopIdle
    val pushQ = d1Valid & d1CanAdvance & !bypassTake & !flush
    val popQ = !decQEmpty & (decPopIdle | decPopQ) & !flush
    val decQ0Reg = Reg(new VectorDecEntry(parameter))
    val decQ1Reg = Reg(new VectorDecEntry(parameter))
    val decQ1Idx = (decQHead + 1.U(decQIdxBits)).asBits.bits(decQIdxBits - 1, 0).asUInt
    val decQ2Idx = (decQHead + 2.U(decQIdxBits)).asBits.bits(decQIdxBits - 1, 0).asUInt
    when(pushQ & (decQEmpty | (popQ & (decQCount === 1.U(decQCntBits))))) {
      decQ0Reg :<= d1Entry
    }.otherwise {
      when(popQ) { decQ0Reg :<= decQ1Reg }
    }
    when(pushQ & ((!popQ & (decQCount === 1.U(decQCntBits))) | (popQ & (decQCount === 2.U(decQCntBits))))) {
      decQ1Reg :<= d1Entry
    }.otherwise {
      when(popQ) { decQ1Reg :<= decQ.ref(decQ2Idx) }
    }
    when(pushQ) {
      decQ.ref(decQTail) :<= d1Entry
      decQTail := (decQTail + 1.U(decQIdxBits)).asBits.bits(decQIdxBits - 1, 0).asUInt
    }
    when(popQ) {
      decQHead := decQ1Idx
    }
    val decQPlus1 = (decQCount + 1.U(decQCntBits)).asBits.bits(decQCntBits - 1, 0).asUInt
    val decQMinus1 = (decQCount - 1.U(decQCntBits)).asBits.bits(decQCntBits - 1, 0).asUInt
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
      d1LsuEmulEncGe1  := lsuD0.emulEncGe1
      d1LsuTotDataRegs := lsuD0.totalDataRegs
      d1LsuIdxEmulRegs := lsuD0.idxEmulRegs
      d1LsuIsUnitNorm  := lsuD0.isUnitNormal
      d1LsuIsIndexed   := lsuD0.isIndexed
    }
    when(flush) {
      d1Valid := false.B
      decQHead := 0.U(decQIdxBits)
      decQTail := 0.U(decQIdxBits)
      decQCount := 0.U(decQCntBits)
    }

    val decHead = Wire(new VectorDecEntry(parameter))
    decHead :<= decQ0Reg
    when(decQEmpty) {
      decHead.disp.tag := d1Disp.tag
      decHead.disp.instruction := d1Disp.instruction
      decHead.isVset := d1VsetBypass
      decHead.vsetVl := finalVl
      decHead.vsetVill := vsetVill
      decHead.vsetVtypeLo := vsetVtypeLo
    }
    val decValid = !decQEmpty | d1VsetBypass
    val decIdle = !d1Valid & decQEmpty
    val decQ1Valid = decQCount >= 2.U(decQCntBits)
    (decValid, decHead, !decQEmpty, decQ0Reg, decQ1Valid, decQ1Reg, decIdle)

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
    val fpUnits2 = if parameter.vectorFmaPipes == 2 then
      Seq.tabulate(lanes) { l =>
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"fp2_lane_$l")
        DitDahA1VectorFmaOnly.instantiate(parameter)
      }
    else Seq.empty
    val perm = DitDahA1VectorPerm.instantiate(parameter)
    val lsu = DitDahA1VectorLsu.instantiate(parameter)

    tieOffSubUnits(parameter, io, intUnits, fpUnits, fpUnits2, perm, lsu)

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
    val isBeatStreamReg = RegInit(false.B)
    val nextStateTable = Seq.tabulate(NumStates) { s =>
      val w = Wire(UInt(6)); w := s.U(6); w
    }
    val disp = Reg(new VectorDecDisp(parameter))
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
    val isStreamMaskCmpReg = RegInit(false.B)
    val isStreamVidReg     = RegInit(false.B)
    val curStreamRdMask32  = RegInit(0.B(32))
    val busyBits = addrBits
    val numBusy = 1 << busyBits
    val curStreamWrRem     = RegInit(0.B(numBusy))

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
    val fpParActReg = Seq.fill(lanes)(RegInit(0.U(4)))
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
    val fpSlideSrcIdx   = RegInit(0.U(2))

    // Tag-indexed in-order Commit Reorder Buffer (supports concurrent LSU / Perm / Stream completion)
    val qDepth = parameter.vectorQueueEntries
    val qIdxBits = parameter.vectorQueueIdBits
    val commitSlots = Reg(Vec(qDepth, new VectorCommit(parameter)))
    val commitSlotValid = Seq.fill(qDepth)(RegInit(false.B))
    val commitHeadTag = RegInit(0.U(qIdxBits))
    val commitQFull = false.B
    val mainCommitFire = Wire(Bool()); mainCommitFire := false.B
    val lsuCommitFire = Wire(Bool()); lsuCommitFire := false.B
    val permCommitFire = Wire(Bool()); permCommitFire := false.B
    val vmvXsSnoopFire = Wire(Bool()); vmvXsSnoopFire := false.B
    val vcpopSnoopFire = Wire(Bool()); vcpopSnoopFire := false.B
    val vcpopCommitFire = Wire(Bool()); vcpopCommitFire := false.B
    val laCommitFire = Wire(Bool()); laCommitFire := false.B
    val mainCommitBits = Wire(new VectorCommit(parameter))
    val idleCommit = Wire(new VectorCommit(parameter))
    val permCommit = Wire(new VectorCommit(parameter))
    val lsuCommit = Wire(new VectorCommit(parameter))
    val streamCommit = Wire(new VectorCommit(parameter))
    val vmvXsCommit = Wire(new VectorCommit(parameter))
    val vcpopCommit = Wire(new VectorCommit(parameter))
    val laCommit = Wire(new VectorCommit(parameter))
    mainCommitBits :<= commitBuf
    idleCommit :<= commitBuf
    permCommit :<= commitBuf
    lsuCommit :<= commitBuf
    streamCommit :<= commitBuf
    vmvXsCommit :<= commitBuf
    vcpopCommit :<= commitBuf
    laCommit :<= commitBuf

    // Independent concurrent LSU and Perm execution pipe latches + safe non-speculative load-ahead buffer
    val fast512Burst = parameter.vectorReadBursts && parameter.vectorMemBits == 512 && parameter.vectorDlen == 512
    val lsuActive = RegInit(false.B)
    // An accepted burst keeps its VRF read port and source registers through flush.
    val storeBeatsDue = if fast512Burst then
      val remaining = RegInit(0.U(3))
      val req = lsu.io.wideMem.request
      val beat = lsu.io.wideMem.writeBeat.get
      when(req.valid & req.ready & req.bits.write) { remaining := req.bits.writeLen.get }
      when(beat.valid & beat.ready) { remaining := (remaining - 1.U(3)).asBits.bits(2, 0).asUInt }
      remaining =/= 0.U(3)
    else false.B
    val drainingStore = storeBeatsDue & !lsuActive
    val lsuDisp = Reg(new VectorDecEntry(parameter))
    val lsuWrBeatBusy = RegInit(0.B(numBusy))
    val lsuRdBeatBusy = RegInit(0.B(numBusy))
    val lsuStJustLaunched = RegInit(false.B)
    val lsuStBaseMask = RegInit(0.B(numBusy))
    val permActive = RegInit(false.B)
    val permDisp = Reg(new VectorDecEntry(parameter))
    val permWrBeatBusy = RegInit(0.B(numBusy))
    val permOlderLsuReg = RegInit(false.B)
    val permR2Cnt = Option.when(perm.io.vrfRead2.isDefined)(RegInit(0.U(2)))
    val permR2Pending = permR2Cnt.map(_ =/= 0.U(2)).getOrElse(false.B)
    val streamStartFromIdle = Wire(Bool()); streamStartFromIdle := false.B
    val anySlotFault = (0 until qDepth).map(t => commitSlotValid(t) & commitSlots.ref(t.U(qIdxBits)).fault).reduce(_ | _)
    val faultInFlight = faulted | anySlotFault

    val useVcpopFast = lanes == 8 && wordsShift == 0
    val vcpopPipeValid = RegInit(false.B)
    val vcpopPipeTag = RegInit(0.U(qIdxBits))
    val vcpopPipeVd = RegInit(0.U(5))
    val vcpopPipeLanes = Option.when(useVcpopFast)(Seq.fill(lanes)(Reg(UInt(7))))

    val useLaBuf = fast512Burst && wordsShift == 0
    val laArmed = RegInit(false.B)
    val laFetching = RegInit(false.B)
    val laReady = RegInit(false.B)
    val laTried = RegInit(false.B)
    val laTag = RegInit(0.U(qIdxBits))
    val laLen = RegInit(0.U(2))
    val laData = Option.when(useLaBuf)(Seq.fill(4)(Reg(UInt(parameter.vectorMemBits))))
    val laDrainActive = RegInit(false.B)
    val laDrainTag = RegInit(0.U(qIdxBits))
    val laDrainVd = RegInit(0.U(5))
    val laDrainAddr = RegInit(0.U(addrBits))
    val laDrainBeat = RegInit(0.U(2))
    val laDrainLen = RegInit(0.U(2))
    val laDrainBeatBusy = RegInit(0.B(numBusy))

    // 1-entry lane-0 write snoop for 1-cycle vmv.x.s
    val lastWr0Valid = RegInit(false.B)
    val lastWr0Addr = Reg(UInt(addrBits))
    val lastWr0Mask = Reg(UInt(8))
    val lastWr0Data = Reg(UInt(64))

    // Live stream hazard masks & primary-write snoop wires (driven by connectBeatStream)
    val sqBusyOut = Wire(Bits(numBusy)); sqBusyOut := 0.B(numBusy)
    val sqPreLsuBusyOut = Wire(Bits(numBusy)); sqPreLsuBusyOut := 0.B(numBusy)
    val sqEffBusyOut = Wire(Bits(numBusy)); sqEffBusyOut := 0.B(numBusy)
    val sqBusyReg32 = Wire(Bits(32)); sqBusyReg32 := 0.B(32)
    val streamRdReg32 = Wire(Bits(32)); streamRdReg32 := 0.B(32)
    val streamHeadTagWire = Wire(UInt(qIdxBits)); streamHeadTagWire := 0.U(qIdxBits)
    val streamWriteTag = Wire(UInt(qIdxBits)); streamWriteTag := 0.U(qIdxBits)
    val streamCommitValid = Wire(Bool()); streamCommitValid := false.B
    val streamCommitTag = Wire(UInt(qIdxBits)); streamCommitTag := 0.U(qIdxBits)
    val streamCommitVd = Wire(UInt(5)); streamCommitVd := 0.U(5)
    val streamCommitSat = Wire(Bool()); streamCommitSat := false.B
    val streamCommitFp = Wire(Bool()); streamCommitFp := false.B
    val streamCommitFlags = Wire(UInt(5)); streamCommitFlags := 0.U(5)
    val streamPriWrActive = Wire(Bool()); streamPriWrActive := false.B
    val streamPriFullWr = Wire(Bool()); streamPriFullWr := false.B
    val streamPriWrAddr = Wire(UInt(addrBits)); streamPriWrAddr := 0.U(addrBits)
    val streamPriWrData = Seq.fill(lanes) { val w = Wire(UInt(64)); w := 0.U(64); w }

    val decPopIdle = Wire(Bool()); decPopIdle := false.B
    val decPopQ = Wire(Bool()); decPopQ := false.B
    val lsuLaunchPop = Wire(Bool()); lsuLaunchPop := false.B
    val permLaunchPop = Wire(Bool()); permLaunchPop := false.B
    val laConsumePop = Wire(Bool()); laConsumePop := false.B
    val (decValid, decHead, decQOnlyValid, decQOnlyHead, decQ1Valid, decQ1Head, decIdle) =
      connectDecodePipeline(parameter, io.dispatch, io.commit, io.flush | drainingStore, decPopIdle,
        decPopQ | lsuLaunchPop | permLaunchPop | vmvXsSnoopFire | vcpopSnoopFire | laConsumePop)
    val streamVs1Addr = RegInit(0.U(addrBits))
    val streamVs2Addr = RegInit(0.U(addrBits))
    val streamVdAddr  = RegInit(0.U(addrBits))
    val dispOlderLsuReg = RegInit(false.B)
    val dispOlderLaReg = RegInit(false.B)
    val dispLoadPulse = Wire(Bool()); dispLoadPulse := false.B

    def expandReg32(mask32: Referable[Bits])(using Block): Referable[Bits] =
      if wordsShift == 0 then mask32
      else (0 until 32).reverse.flatMap(r => Seq.fill(1 << wordsShift)(mask32.bit(r).asBits)).reduce(_ ## _)
    def reduceReg32(maskN: Referable[Bits])(using Block): Referable[Bits] =
      if wordsShift == 0 then maskN
      else
        val perReg = 1 << wordsShift
        (0 until 32).reverse.map(r => balancedOr((0 until perReg).map(w => maskN.bit(r * perReg + w))).asBits).reduce(_ ## _)

    def loadActiveFrom(e: Referable[VectorDecEntry])(using Block): Unit =
      dispLoadPulse := true.B
      disp :<= e.disp
      decEngine := e.engine
      decVsetVl := e.vsetVl
      decVsetVill := e.vsetVill
      decVsetVtypeLo := e.vsetVtypeLo
      decNoBody := e.noBody
      decVstartNonZero := e.vstartNonZero
      decLastBeat := e.lastBeat
      decCanStreamReg := e.canStream
      isStreamMaskCmpReg := e.isStreamMaskCmp
      isStreamVidReg := e.isStreamVid
      curStreamRdMask32 := e.rdMask32
      val vd = e.disp.instruction.asBits.bits(11, 7).asUInt
      val base = if wordsShift == 0 then vd else (vd.asBits ## 0.B(wordsShift)).asUInt
      val active = (0 until (1 << groupBeatBits)).reverse.map(i =>
        (e.lastBeat >= i.U(groupBeatBits)).asBits).reduce(_ ## _)
      val activeWrites = (active.asUInt << base).asBits.bits(numBusy - 1, 0)
      curStreamWrRem := expandReg32(e.wrMask32) & activeWrites
      vlMinus1Reg := e.vlMinus1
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
        vrf.io.lanes(l).read2.foreach { r2 =>
          r2(p).req.valid := false.B
          r2(p).req.bits.addr := 0.U(addrBits)
          r2(p).resp.ready := state === SIdle.U(6)
        }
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

    // Tag-indexed in-order Commit Reorder Buffer + io.idle (pure-FF io.commit)
    def wireCommitRob(): Unit =
      val anyCommitSlot = commitSlotValid.reduce[Referable[Bool]](_ | _)
      io.idle := decIdle & !activeLoaded & !lsuActive & !permActive & !laFetching & !laDrainActive & !vcpopPipeValid &
        !anyCommitSlot & (state === SIdle.U(6)) & lsu.io.req.ready

      val headSlotValid = if qDepth == 1 then commitSlotValid.head else
        (0 until qDepth).map(t => (commitHeadTag === t.U(qIdxBits)) & commitSlotValid(t)).reduce(_ | _)
      io.commit.valid := headSlotValid & !io.flush & !faulted
      io.commit.bits :<= commitSlots.ref(commitHeadTag)

      val commitOutFire = io.commit.valid & io.commit.ready
      DitDahA1VectorFormal.vectorTopDispatchAssume(
        parameter, io.dispatch.valid, io.dispatch.ready, io.dispatch.bits.tag,
        io.commit.valid, io.commit.ready, io.flush
      )
      when(commitOutFire) {
        when(io.commit.bits.fault) { faulted := true.B }
        if qDepth > 1 then commitHeadTag := (commitHeadTag + 1.U(qIdxBits)).asBits.bits(qIdxBits - 1, 0).asUInt
      }
      val writers: Seq[(Referable[Bool], Referable[VectorCommit])] = Seq(
        (lsuCommitFire, lsuCommit), (permCommitFire, permCommit), (streamCommitValid, streamCommit),
        (mainCommitFire, mainCommitBits), (vmvXsSnoopFire, vmvXsCommit),
        (vcpopCommitFire, vcpopCommit), (laCommitFire, laCommit))
      for t <- 0 until qDepth do
        val tag = t.U(qIdxBits)
        val hits = writers.map((valid, bits) => valid & (bits.tag === tag))
        val write = balancedOr(hits)
        val retire = commitOutFire & (commitHeadTag === tag)
        commitSlotValid(t) := write | (commitSlotValid(t) & !retire)
        DitDahA1Formal.safety(parameter):
          val collisions = for i <- hits.indices; j <- 0 until i yield hits(i) & hits(j)
          DitDahA1Formal.assertActive(io.flush | !balancedOr(collisions), s"vtop_unique_commit_$t")
        def bit(f: Referable[VectorCommit] => Referable[Bool])(using Block): Referable[Bool] =
          balancedOr(writers.indices.map(i => hits(i) & f(writers(i)._2)))
        def word(width: Int, f: Referable[VectorCommit] => Referable[UInt])(using Block): Referable[UInt] =
          oneHotOrUInt(width, writers.indices.map(i => (hits(i), f(writers(i)._2))))
        when(write & !io.flush) {
          val dst = commitSlots.ref(tag)
          dst.tag := tag
          dst.rdWrite := bit(_.rdWrite)
          dst.fpWrite.foreach(_ := bit(_.fpWrite.get))
          dst.rd := word(5, _.rd)
          dst.scalarResult := word(64, _.scalarResult)
          dst.writeVtypeVl := bit(_.writeVtypeVl)
          dst.nextVl := word(vlBits, _.nextVl)
          dst.nextVtype := word(64, _.nextVtype)
          dst.writeVstart := bit(_.writeVstart)
          dst.nextVstart := word(vstartBits, _.nextVstart)
          dst.setVxsat := bit(_.setVxsat)
          dst.setVsDirty := bit(_.setVsDirty)
          dst.fpFlags.foreach(_ := word(5, _.fpFlags.get))
          dst.setFpDirty.foreach(_ := bit(_.setFpDirty.get))
          dst.fault := bit(_.fault)
          dst.cause := word(64, _.cause)
          dst.tval := word(64, _.tval)
          dst.guestValue.foreach(_ := word(62, _.guestValue.get))
          dst.implicitRead.foreach(_ := bit(_.implicitRead.get))
          dst.gva.foreach(_ := bit(_.gva.get))
        }

      when(io.flush) {
        activeLoaded := false.B
        lsuActive := false.B
        permActive := false.B
        lsuWrBeatBusy := 0.B(numBusy)
        lsuRdBeatBusy := 0.B(numBusy)
        lsuStJustLaunched := false.B
        permWrBeatBusy := 0.B(numBusy)
        permOlderLsuReg := false.B
        vcpopPipeValid := false.B
        laArmed := false.B
        laFetching := false.B
        laReady := false.B
        laTried := false.B
        laDrainActive := false.B
        laDrainBeatBusy := 0.B(numBusy)
        lastWr0Valid := false.B
        curStreamWrRem := 0.B(numBusy)
        faulted := false.B
        commitHeadTag := 0.U(qIdxBits)
        for t <- 0 until qDepth do commitSlotValid(t) := false.B
      }
    wireCommitRob()

    // Shared fields from registered active disp
    val cInsn = disp.instruction.asBits
    val cVd = cInsn.bits(11, 7).asUInt
    val cVs1 = cInsn.bits(19, 15).asUInt
    val cVs2 = cInsn.bits(24, 20).asUInt
    val cVm = cInsn.bit(25)
    val cOldLmul = disp.vtypeLo.asBits.bits(2, 0).asUInt
    val cSew = disp.vtypeLo.asBits.bits(4, 3).asUInt
    val cVstartExt = (0.B(vlBits - vstartBits) ## disp.vstart.asBits).asUInt
    val fpScalarSplat = VectorFpOp.unboxAndSplat(disp.scalar1, cSew, fpOpReg === VectorFpOp.WmaccBf16.U(6))

    // Registered decQOnlyHead fields for concurrent LSU & Perm launch (breaks D1->LSU timing path)
    val hDisp = decQOnlyHead.disp
    val hInsn = hDisp.instruction.asBits
    val hVd = hInsn.bits(11, 7).asUInt
    val hVs1 = hInsn.bits(19, 15).asUInt
    val hVs2 = hInsn.bits(24, 20).asUInt
    val hVm = hInsn.bit(25)
    val hOldLmul = hDisp.vtypeLo.asBits.bits(2, 0).asUInt
    val hSew = hDisp.vtypeLo.asBits.bits(4, 3).asUInt

    val laLaunchWire = Wire(Bool()); laLaunchWire := false.B
    def wireLsuPermReqBits(): Unit =
      val lsuSrc = if useLaBuf then laArmed.?(decQ1Head, decQOnlyHead) else decQOnlyHead
      val lsuSrcDisp = lsuSrc.disp
      val lsuSrcInsn = lsuSrcDisp.instruction.asBits
      lsu.io.req.bits.tag := lsuSrcDisp.tag
      lsu.io.req.bits.retryStore.foreach(_ := lsuSrcDisp.retryStore.get)
      lsu.io.req.bits.isStore := lsuSrc.lsuIsStore
      lsu.io.req.bits.mode := lsuSrc.lsuMode
      lsu.io.req.bits.fof := lsuSrc.lsuFof
      lsu.io.req.bits.wholeReg := lsuSrc.lsuWhole
      lsu.io.req.bits.maskMem := lsuSrc.lsuMaskMem
      lsu.io.req.bits.nf := lsuSrc.lsuNf
      lsu.io.req.bits.dataEew := lsuSrc.lsuDataEew
      lsu.io.req.bits.indexEew := lsuSrc.lsuIndexEew
      lsu.io.req.bits.masked := lsuSrc.lsuMasked
      lsu.io.req.bits.ta := lsuSrcDisp.vtypeLo.asBits.bit(6)
      lsu.io.req.bits.ma := lsuSrcDisp.vtypeLo.asBits.bit(7)
      lsu.io.req.bits.vl := lsuSrcDisp.vl
      lsu.io.req.bits.vstart := lsuSrcDisp.vstart
      lsu.io.req.bits.vd := lsuSrcInsn.bits(11, 7).asUInt
      lsu.io.req.bits.vs2 := lsuSrcInsn.bits(24, 20).asUInt
      lsu.io.req.bits.baseAddr := lsuSrcDisp.scalar1
      lsu.io.req.bits.stride := lsuSrc.lsuStrideS2.?(lsuSrcDisp.scalar2, (0.B(62) ## lsuSrc.lsuEmulLog2.asBits).asUInt)
      lsu.io.req.bits.v0Mask := v0Full
      lsu.io.req.bits.privilege := lsuSrcDisp.privilege
      lsu.io.req.bits.virtualMode.foreach(_ := lsuSrcDisp.virtualMode.get)
      lsu.io.req.bits.pointerMask.foreach(_ := lsuSrcDisp.pointerMask.get)
      lsu.io.req.bits.virtualPointers.foreach(_ := lsuSrcDisp.virtualPointers.get)
      lsu.io.req.bits.debugMode.foreach(_ := lsuSrcDisp.debugMode.get)
      val hLsuLen3 = if groupBeatBits >= 3 then decQOnlyHead.lsuLastBeat.asBits.bits(2, 0).asUInt
        else (0.B(3 - groupBeatBits) ## decQOnlyHead.lsuLastBeat.asBits).asUInt
      lsu.io.laMode.foreach(_ := laArmed)
      lsu.io.laDisjointRef.foreach(_ := hDisp.scalar1)
      lsu.io.laDisjointLen.foreach(_ := hLsuLen3)

      perm.io.req.bits.tag := hDisp.tag
      perm.io.req.bits.op := decQOnlyHead.permOp
      perm.io.req.bits.sew := hSew
      perm.io.req.bits.lmul := hOldLmul
      perm.io.req.bits.frm := hDisp.frm
      perm.io.req.bits.widening := decQOnlyHead.permWid
      perm.io.req.bits.ordered := false.B
      perm.io.req.bits.masked := !hVm
      perm.io.req.bits.ta := hDisp.vtypeLo.asBits.bit(6)
      perm.io.req.bits.ma := hDisp.vtypeLo.asBits.bit(7)
      perm.io.req.bits.vl := hDisp.vl
      perm.io.req.bits.vstart := hDisp.vstart
      perm.io.req.bits.vs1 := hVs1
      perm.io.req.bits.vs2 := hVs2
      perm.io.req.bits.vd := hVd
      perm.io.req.bits.scalar := hDisp.scalar1
      perm.io.req.bits.v0Mask := v0Full
    wireLsuPermReqBits()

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
    auxWrDataWrites += ((d2FpMvSFDo, fpScalarSplat, (cSew === 1.U(2)).?(0x03.U(8), (cSew === 2.U(2)).?(0x0f.U(8), 0xff.U(8)))))
    auxRdSets += d2FpRedDo
    auxAddrWrites += ((d2FpRedDo, 0.U(laneBits), baseLaneAddr(cVs1)))

    val d2FpNext = d2FpIsMvFS.?(SFpMvSlide.U(6),
      d2FpIsMvSF.?((decNoBody | decVstartNonZero).?(SIdle.U(6), SFpMvSlide.U(6)),
        decNoBody.?(SIdle.U(6),
          d2FpIsRed.?(SFpRedInitReq.U(6),
            d2FpIsSl.?(SFpMvSlide.U(6),
              d2FpIsSeq.?(fpWrMaskReg.?(SIntMaskRdReq.U(6), SIntRdReq.U(6)), SBeatStream.U(6)))))))
    val streamInt = VectorIntOp.streams(intOpReg) & !intWidReg & !intNarReg & !intMaskDestReg
    val d2IntNext = decNoBody.?(SIdle.U(6), streamInt.?(SBeatStream.U(6),
      intMaskDestReg.?(SIntMaskRdReq.U(6), SIntRdReq.U(6))))

    def loadStreamAddrsFrom(insn: Referable[UInt])(using Block): Unit =
      val b = insn.asBits
      streamVs1Addr := baseLaneAddr(b.bits(19, 15).asUInt)
      streamVs2Addr := baseLaneAddr(b.bits(24, 20).asUInt)
      streamVdAddr  := baseLaneAddr(b.bits(11, 7).asUInt)

    val preValidForHead = Wire(Bool()); preValidForHead := false.B
    val lsuWrReg32 = (lsuActive & !lsuDisp.lsuIsStore).?(lsuDisp.wrMask32, 0.B(32))
    val lsuRdReg32 = lsuActive.?(lsuDisp.rdMask32, 0.B(32))
    val permWrReg32 = permActive.?(permDisp.wrMask32, 0.B(32))
    val permRdReg32 = permActive.?(permDisp.rdMask32, 0.B(32))

    val inIdleOrStream = (state === SIdle.U(6)) | (state === SBeatStream.U(6))
    val headIsLsu = decQOnlyValid & !faulted & !activeLoaded & (decQOnlyHead.engine === EngLsu.U(3))
    val headIsPerm = decQOnlyValid & !faulted & !activeLoaded & (decQOnlyHead.engine === EngPerm.U(3)) & !decQOnlyHead.isStreamVid
    val decHeadIsLsuOrPerm = (decQOnlyHead.engine === EngLsu.U(3)) | ((decQOnlyHead.engine === EngPerm.U(3)) & !decQOnlyHead.isStreamVid)

    val permFreeNow = !permActive | (permCommitFire & !perm.io.resp.bits.fault)
    val lsuFreeNow = !lsuActive | (lsuCommitFire & !lsu.io.resp.bits.fault)

    val lsuFaultNow = lsuCommitFire & lsu.io.resp.bits.fault
    val blockLaunchOnFault = faultInFlight | lsuFaultNow

    // Hazard checks for launching LSU or Perm concurrently with SBeatStream (pure FF decQOnlyHead)
    val lsuLoadRawWaw = ((decQOnlyHead.wrMask32 & sqBusyReg32) =/= 0.B(32)) |
      ((decQOnlyHead.rdMask32 & sqBusyReg32) =/= 0.B(32))
    val lsuLoadWar = (decQOnlyHead.wrMask32 & streamRdReg32) =/= 0.B(32)
    val lsuLoadHaz = if fast512Burst then
      decQOnlyHead.isFastUnitLoad.?(lsuLoadRawWaw, lsuLoadRawWaw | lsuLoadWar)
    else lsuLoadRawWaw | lsuLoadWar
    val headVdBeat0Key = baseLaneAddr(hVd).asBits.bits(busyBits - 1, 0).asUInt
    val storeBeat0Busy = muxTreeBool(headVdBeat0Key, (0 until numBusy).map(sqBusyOut.bit))
    val lsuFastStChainOk = fast512Burst.B &
      decQOnlyHead.isFastUnitStore & !storeBeat0Busy & preValidForHead
    // Store data is read after launch. A completed stream write will
    // already be visible then. A masked store also samples v0 at launch.
    val nativeRows = parameter.hasNativeVectorMemory && !parameter.vectorReadBursts &&
      parameter.vectorDlen == parameter.vectorMemBits && parameter.vectorDlen == parameter.vectorVlen
    val storePending = if nativeRows then
      decQOnlyHead.lsuMasked.?(sqBusyReg32, reduceReg32(sqEffBusyOut))
    else sqBusyReg32
    val lsuStoreHaz = lsuFastStChainOk.?(false.B, (decQOnlyHead.rdMask32 & storePending) =/= 0.B(32))
    val lsuStreamHaz = (state === SBeatStream.U(6)) & decQOnlyHead.lsuIsStore.?(lsuStoreHaz, lsuLoadHaz)
    val needPreWait = fast512Burst.B & decQOnlyHead.isFastUnitStore & !preValidForHead
    val laDrainMask32 = reduceReg32(laDrainBeatBusy)
    val laDrainLsuHaz = laDrainActive & (((decQOnlyHead.rdMask32 | decQOnlyHead.wrMask32) & laDrainMask32) =/= 0.B(32))

    val lsuStoreCommitNow = lsuCommitFire & lsuDisp.lsuIsStore & !lsu.io.resp.bits.fault
    val laHeadHit = if useLaBuf then
      headIsLsu & inIdleOrStream & laReady & (hDisp.tag === laTag) &
        (!lsuActive | lsuStoreCommitNow) & !permActive & !laFetching & !laDrainActive &
        !((state === SBeatStream.U(6)) & ((decQOnlyHead.wrMask32 & (sqBusyReg32 | streamRdReg32)) =/= 0.B(32))) &
        !blockLaunchOnFault & !io.flush
    else false.B
    laConsumePop := laHeadHit

    val permStoreChainOk = fast512Burst.B &
      permActive & (permDisp.permOp === VectorPermOp.VrgatherVv.U(6)) & perm.io.readIdle &
      decQOnlyHead.isFastUnitStore & preValidForHead &
      !muxTreeBool(headVdBeat0Key, (0 until numBusy).map(permWrBeatBusy.bit))
    val permLoadChainOk = fast512Burst.B &
      permActive & !permDisp.vstartNonZero & decQOnlyHead.isFastUnitLoad &
      ((decQOnlyHead.wrMask32 & (permWrReg32 | permRdReg32)) === 0.B(32))
    val lsuCanLaunch = headIsLsu & inIdleOrStream & !lsuActive & !laArmed & (!permActive | permStoreChainOk | permLoadChainOk) & !laFetching &
      !(laReady & (hDisp.tag === laTag)) & !laDrainLsuHaz & !lsuStreamHaz & !needPreWait & !faultInFlight & !io.flush
    val laCond = if useLaBuf then
      val headStoreStalled = headIsLsu & decQOnlyHead.isFastUnitStore & (decQOnlyHead.lsuNf === 0.U(3)) &
        decQOnlyHead.lsuFitsPg & (state === SBeatStream.U(6)) & (storeBeat0Busy | !preValidForHead)
      val nextIsLaCand = decQ1Valid & (decQ1Head.engine === EngLsu.U(3)) & decQ1Head.isFastUnitLoad &
        decQ1Head.lsuFitsPg & (decQ1Head.lsuLastBeat <= 3.U(groupBeatBits))
      headStoreStalled & nextIsLaCand & !lsuActive & !permActive &
        !laFetching & !laReady & !laDrainActive & !(laTried & (laTag === decQ1Head.disp.tag)) & !faultInFlight & !io.flush
    else false.B
    val laLaunch = if useLaBuf then laArmed & laCond else false.B
    laLaunchWire := laLaunch
    lsu.io.req.valid := lsuCanLaunch | laLaunch
    val lsuLaunchFire = lsuCanLaunch & lsu.io.req.ready
    lsuLaunchPop := lsuLaunchFire

    if useLaBuf then
      laArmed := !io.flush & laCond & !(laLaunch & lsu.io.req.ready)
      when(laLaunch & lsu.io.req.ready) {
        laTag := decQ1Head.disp.tag
        laLen := decQ1Head.lsuLastBeat.asBits.bits(1, 0).asUInt
        laTried := true.B
        when(!lsu.io.laDone.get) { laFetching := true.B }
      }
      when(laFetching & lsu.io.laBeatValid.get) {
        for s <- 0 until 4 do
          when(lsu.io.laBeatIdx.get === s.U(2)) { laData.get(s) := lsu.io.laBeatData.get }
      }
      when(laFetching & lsu.io.laDone.get) {
        laArmed := false.B
        laFetching := false.B
        laReady := lsu.io.laOk.get
      }
      when(laHeadHit) {
        laReady := false.B
        laTried := false.B
        laDrainActive := true.B
        laDrainTag := hDisp.tag
        laDrainVd := hVd
        laDrainAddr := baseLaneAddr(hVd)
        laDrainBeat := 0.U(2)
        laDrainLen := laLen
        val hb = baseLaneAddr(hVd).asBits.bits(busyBits - 1, 0).asUInt
        val he = (hb + (0.B(busyBits - 2) ## laLen.asBits).asUInt).asBits.bits(busyBits - 1, 0).asUInt
        laDrainBeatBusy := (0 until numBusy).reverse.map(b => ((b.U(busyBits) >= hb) & (b.U(busyBits) <= he)).asBits).reduce(_ ## _)
      }
      when(lsuLaunchFire & (hDisp.tag === laTag)) {
        laReady := false.B
        laTried := false.B
      }

    // 1-cycle vmv.x.s lane-0 write snoop (from previous VRF write or live Perm sDone write)
    def maskCoversSew(m: Referable[UInt], sew: Referable[UInt]): Referable[Bool] =
      muxTreeBool(sew, Seq(m.asBits.bit(0), m.asBits.bits(1, 0) === 3.B(2),
        m.asBits.bits(3, 0) === 0xf.B(4), m === 0xff.U(8)))
    def sextElem64(v: Referable[UInt], sew: Referable[UInt]): Referable[UInt] =
      val b = v.asBits
      val s8 = (b.bit(7).?(((BigInt(1) << 56) - 1).B(56), 0.B(56)) ## b.bits(7, 0)).asUInt
      val s16 = (b.bit(15).?(((BigInt(1) << 48) - 1).B(48), 0.B(48)) ## b.bits(15, 0)).asUInt
      val s32 = (b.bit(31).?(((BigInt(1) << 32) - 1).B(32), 0.B(32)) ## b.bits(31, 0)).asUInt
      muxTreeUInt(sew, Seq(s8, s16, s32, v))
    val hVs2Addr = baseLaneAddr(hVs2)
    val livePermWr0 = permCommitFire & !perm.io.resp.bits.fault & perm.io.vrfWrite(0).req.valid &
      (perm.io.vrfWrite(0).req.bits.addr === hVs2Addr)
    val livePermWr0Hit = livePermWr0 & maskCoversSew(perm.io.vrfWrite(0).req.bits.byteMask, hSew)
    val lastWr0PureHit = lastWr0Valid & (lastWr0Addr === hVs2Addr) & maskCoversSew(lastWr0Mask, hSew)
    val lastWr0Hit = lastWr0PureHit & !livePermWr0
    val vmvXsRawData = livePermWr0Hit.?(perm.io.vrfWrite(0).req.bits.data, lastWr0Data)

    val hVs1Busy = muxTreeBool(baseLaneAddr(hVs1).asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(sqBusyOut.bit))
    val pipelineAuxCfg = parameter.hasNativeVectorMemory || lanes >= 8 || parameter.vectorVlen / parameter.vectorDlen > 2
    val headPermIntRedChain = pipelineAuxCfg.B &
      (decQOnlyHead.permOp >= VectorPermOp.Vredsum.U(6)) & (decQOnlyHead.permOp <= VectorPermOp.Vwredsum.U(6)) & hVm & !hVs1Busy
    val permStreamHaz = (state === SBeatStream.U(6)) &
      ((!headPermIntRedChain & ((decQOnlyHead.rdMask32 & sqBusyReg32) =/= 0.B(32))) |
        ((decQOnlyHead.wrMask32 & (sqBusyReg32 | streamRdReg32)) =/= 0.B(32)))
    val vmvXsStateOk = inIdleOrStream
    val vmvXsCanSnoop = headIsPerm & (decQOnlyHead.permOp === VectorPermOp.VmvXS.U(6)) &
      !decQOnlyHead.vstartNonZero & vmvXsStateOk & !lsuActive & permFreeNow &
      !laFetching & !laDrainActive & !permStreamHaz & !blockLaunchOnFault & !io.flush & (livePermWr0Hit | lastWr0Hit)
    vmvXsSnoopFire := vmvXsCanSnoop
    initCommitWire(vmvXsCommit, hDisp.tag, hVd)
    vmvXsCommit.rdWrite := hVd =/= 0.U(5)
    vmvXsCommit.scalarResult := sextElem64(vmvXsRawData, hSew)
    vmvXsCommit.writeVstart := true.B
    vmvXsCommit.nextVstart := 0.U(vstartBits)
    vmvXsCommit.setVsDirty := false.B

    val vcpopCanSnoop = if useVcpopFast then
      headIsPerm & (decQOnlyHead.permOp === VectorPermOp.Vcpop.U(6)) & (hVs2 === 0.U(5)) &
        !decQOnlyHead.vstartNonZero & inIdleOrStream & !lsuActive & !permActive &
        !laFetching & !laDrainActive & !vcpopPipeValid & !permStreamHaz & !blockLaunchOnFault & !io.flush
    else false.B
    vcpopSnoopFire := vcpopCanSnoop

    val vmvXsLastSnoop = (decQOnlyHead.permOp === VectorPermOp.VmvXS.U(6)) & !decQOnlyHead.vstartNonZero & lastWr0PureHit
    val headPermLsuChainOk = lsuDisp.isFastUnitLoad & headPermIntRedChain &
      ((decQOnlyHead.rdMask32 & lsuWrReg32) === 0.B(32)) & ((decQOnlyHead.wrMask32 & lsuWrReg32) === 0.B(32))
    val permStateOk = headPermIntRedChain.?(inIdleOrStream, state === SIdle.U(6))
    val permCanLaunch = headIsPerm & !vmvXsLastSnoop & !vcpopCanSnoop & permStateOk &
      (!lsuActive | headPermLsuChainOk) & !permActive & !laFetching & !laDrainActive & !permStreamHaz & !blockLaunchOnFault & !io.flush
    perm.io.req.valid := permCanLaunch
    val permLaunchFire = permCanLaunch & perm.io.req.ready
    permLaunchPop := permLaunchFire

    val permIsIntRedActiveTop = permActive & (permDisp.permOp >= VectorPermOp.Vredsum.U(6)) & (permDisp.permOp <= VectorPermOp.Vwredsum.U(6))
    def streamEntryHaz(e: Referable[VectorDecEntry])(using Block): Referable[Bool] =
      val permH = permActive & (!permIsIntRedActiveTop |
        (((e.rdMask32 & permWrReg32) =/= 0.B(32)) | ((e.wrMask32 & (permWrReg32 | permRdReg32)) =/= 0.B(32))))
      val lsuFullH = lsuActive &
        (((e.rdMask32 & lsuWrReg32) =/= 0.B(32)) | ((e.wrMask32 & (lsuWrReg32 | lsuRdReg32)) =/= 0.B(32)))
      val lsuFastLdIntH = e.isStreamMaskCmp & ((e.wrMask32 & lsuWrReg32) =/= 0.B(32))
      val lsuFastLdFpH = false.B
      val lsuH = if fast512Burst || nativeRows then
        (lsuActive & lsuDisp.isFastUnitLoad).?(
          (e.streamClass === 1.U(2)).?(lsuFastLdIntH, lsuFastLdFpH),
          (lsuActive & lsuDisp.isFastUnitStore & lsu.io.fastWrBurst).?(false.B, lsuFullH))
      else lsuFullH
      val laH = laDrainActive & (e.isStreamMaskCmp & ((e.wrMask32 & laDrainMask32) =/= 0.B(32)))
      permH | lsuH | laH

    def wireIdleDispatch(): Unit =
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

      val fpUnitIdleReg = RegInit(true.B)
      when(io.flush) { fpUnitIdleReg := false.B }
      when(isIdle & !io.flush & fpUnits(0).io.req.ready) { fpUnitIdleReg := true.B }

      when(isIdle) { beatIdx := 0.U(groupBeatBits); clearBeatTrackers() }
      when(isIdle & !io.flush) {
        when(!activeLoaded) {
          when(!blockLaunchOnFault) {
            when(decValid & !faulted & decHead.isVset) {
              decPopIdle := true.B
              mainCommitFire := true.B
            }.otherwise {
              when(decQOnlyValid & !faulted & !decHeadIsLsuOrPerm) {
                when(decQOnlyHead.canStream) {
                  val decHeadHazFree = !streamEntryHaz(decQOnlyHead) & !permR2Pending
                  val fpStreamReady = (decQOnlyHead.streamClass =/= 0.U(2)) | fpUnitIdleReg
                  when(decHeadHazFree & fpStreamReady) {
                    streamStartFromIdle := true.B
                    decPopIdle := true.B
                    loadActiveFrom(decQOnlyHead)
                    curStreamClass := decQOnlyHead.streamClass
                    lastBeatReg := decQOnlyHead.lastBeat
                    loadStreamAddrsFrom(decQOnlyHead.disp.instruction)
                    fpFlagsAcc := 0.U(5)
                    intVxsatAcc := false.B
                    nextStateTable(SIdle) := SBeatStream.U(6)
                  }
                }.otherwise {
                  when(!lsuActive & !permActive & !laFetching & !laDrainActive) {
                    decPopIdle := true.B
                    loadActiveFrom(decQOnlyHead)
                    activeLoaded := true.B
                  }
                }
              }
            }
          }
        }.otherwise {
          when(decEngine === EngIllegal.U(3)) {
            mainCommitFire := true.B
            activeLoaded := false.B
          }
          when(decEngine === EngVset.U(3)) {
            mainCommitFire := true.B
            activeLoaded := false.B
          }
          when(d2NoBodyCommit) {
            mainCommitFire := true.B
            activeLoaded := false.B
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
              lastBeatReg := decLastBeat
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
            lastBeatReg := decLastBeat
            loadStreamAddrsFrom(disp.instruction)
            curStreamClass := 1.U(2)
            maskBeatIdx := 0.U(groupBeatBits)
            for bi <- 0 until vlenBytes do vdMaskDirty(bi) := false.B
            activeLoaded := false.B
            nextStateTable(SIdle) := d2IntNext
          }
        }
      }
    wireIdleDispatch()

    val beatExtAddr = (0.B(addrBits - groupBeatBits) ## beatIdx.asBits).asUInt
    val wideBeatLoAddr = (0.B(addrBits - groupBeatBits - 1) ## beatIdx.asBits ## 0.B(1)).asUInt
    val wideBeatHiAddr = (0.B(addrBits - groupBeatBits - 1) ## beatIdx.asBits ## 1.B(1)).asUInt
    val vs1LaneAddr = ((baseLaneAddr(cVs1) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vs2LaneAddr = ((baseLaneAddr(cVs2) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vdLaneAddr  = ((baseLaneAddr(cVd) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val intAuxHiAddr = (((intWideVdReg.?(baseLaneAddr(cVd), baseLaneAddr(cVs2))) + wideBeatHiAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val intNeedAuxHi = intWideVs2Reg | intWideVdReg

    // =========================================================================
    // Single Flat VRF Aux Read / Write Arbitration + Store Burst Pre-Read
    // =========================================================================
    val isPermSt = permActive
    val isLsuAux = lsuActive
    val lsuPendingOrFaulted = lsuActive | faultInFlight
    val olderLsuForRead = lsuPendingOrFaulted & dispOlderLsuReg
    val olderLsuForPerm = lsuPendingOrFaulted & permOlderLsuReg
    val olderLaDrainForRead = laDrainActive & dispOlderLaReg
    val lsuFastWrVreg = if wordsShift == 0 then lsu.io.fastWrAddr.asBits.bits(4, 0).asUInt
      else lsu.io.fastWrAddr.asBits.bits(addrBits - 1, wordsShift).asUInt
    val lsuWrWar = lsuActive & lsuDisp.isFastUnitLoad & !olderLsuForRead & isBeatStreamReg &
      (!lsu.io.fastWrBurst | muxTreeBool(lsuFastWrVreg, (0 until 32).map(streamRdReg32.bit)))
    val pipelineAux = parameter.hasNativeVectorMemory || lanes >= 8 || parameter.vectorVlen / parameter.vectorDlen > 2
    val isIntRdSt = state === SIntRdReq.U(6)
    val isIntRdWaitSt = state === SIntRdWait.U(6)
    val isFpAuxRdResp = (state === SFpRedInitWait.U(6)) |
      (state === SFpRedStep.U(6) & (fpRedPhase === 3.U(3))) |
      (state === SFpMvSlide.U(6) & ((d2FpIsMvFS & (fpSlidePhase === 1.U(3))) | (!d2FpIsMvFS & !d2FpIsMvSF & (fpSlidePhase === 2.U(3)))))

    val fpAuxRdReadyVec = Wire(Vec(lanes, Bool()))
    val fpAuxRdValidVec = Wire(Vec(lanes, Bool()))
    val fpAuxRdDataVec = Wire(Vec(lanes, UInt(64)))
    val fpAuxWrReadyVec = Wire(Vec(lanes, Bool()))
    val dualAuxWrValid = Option.when(parameter.vectorFmaPipes == 2)(Seq.fill(lanes) { val w = Wire(Bool()); w := false.B; w })
    val dualAuxWrAddr = Option.when(parameter.vectorFmaPipes == 2) { val w = Wire(UInt(addrBits)); w := 0.U(addrBits); w }
    val dualAuxWrData = Option.when(parameter.vectorFmaPipes == 2)(Seq.fill(lanes) { val w = Wire(UInt(64)); w := 0.U(64); w })
    val dualAuxWrMask = Option.when(parameter.vectorFmaPipes == 2)(Seq.fill(lanes) { val w = Wire(UInt(8)); w := 0.U(8); w })
    val streamDualHeadWire = Option.when(parameter.vectorFmaPipes == 2) { val w = Wire(Bool()); w := false.B; w }

    val sbAuxReqValid = Wire(Bool()); sbAuxReqValid := false.B
    val sbAuxReqAddr = Wire(UInt(addrBits)); sbAuxReqAddr := 0.U(addrBits)
    val sbAuxRespReady = Wire(Bool()); sbAuxRespReady := true.B
    val sbAuxOwnsResp = Wire(Bool()); sbAuxOwnsResp := false.B
    val sbReqFiredAddr = Wire(UInt(addrBits)); sbReqFiredAddr := 0.U(addrBits)
    val sbReqFired = Wire(Bool()); sbReqFired := false.B

    val laCanWr = useLaBuf.B & laDrainActive & !io.flush &
      ((state === SIdle.U(6)) | (isBeatStreamReg & !streamPriWrActive))
    def wireAuxPortArb(): Unit =
      val permIsIntRedActive = permActive & (permDisp.permOp >= VectorPermOp.Vredsum.U(6)) & (permDisp.permOp <= VectorPermOp.Vwredsum.U(6))
      val isLsuAuxRd = lsuActive & !lsuDisp.isFastUnitLoad
      val permAuxRdFree = !(lsuActive & lsuDisp.lsuIsStore)
      val lsuAuxWr = isLsuAux & !lsuDisp.lsuIsStore
      val permCanWrVrf = isPermSt & !lsuAuxWr & !olderLsuForPerm & (state =/= SBeatStream.U(6))
      val dualBlockedCommon = if parameter.vectorFmaPipes == 2 then isBeatStreamReg & streamDualHeadWire.get else false.B
      def vrfBank2(a: Referable[UInt])(using Block): Referable[Bits] =
        val b4 = (0.B(1) ## a.asBits.bit(4).asBits).asUInt
        (a.asBits.bits(1, 0).asUInt + a.asBits.bits(3, 2).asUInt + b4).asBits.bits(1, 0)
      val laPriWant = useLaBuf.B & laDrainActive & !io.flush & ((state === SIdle.U(6)) | isBeatStreamReg)
      val streamBankHit = !lsu.io.fastWrBurst | (vrfBank2(streamPriWrAddr) === vrfBank2(lsu.io.fastWrAddr))
      val laBankHit = !lsu.io.fastWrBurst | (vrfBank2(laDrainAddr) === vrfBank2(lsu.io.fastWrAddr))
      val lsuBankConflict = (streamPriWrActive & streamBankHit) | (laPriWant & laBankHit)
      val lsuAuxWrReadyCommon = lsuAuxWr & !dualBlockedCommon & !lsuWrWar & !lsuBankConflict
      for l <- 0 until lanes do
        val fpLaneHit = if lanes == 1 then true.B else fpAuxLane === l.U(laneBits)
        val intAuxWant = isIntRdSt & intNeedAuxHi & !rdSent(3)(l)
        val auxR = vrf.io.lanes(l).auxRead
        val auxW = vrf.io.lanes(l).auxWrite

        val lsuReader = lsu.io.vrfRead(l)
        val (lsuReadValid, lsuReadAddr, lsuReadReady) = if pipelineAux then
          val qCnt = RegInit(0.U(2))
          val qAddr0 = Reg(UInt(addrBits))
          val qAddr1 = Reg(UInt(addrBits))
          val qNotEmpty = qCnt =/= 0.U(2)
          val qNotFull = qCnt =/= 2.U(2)
          val lsuRawBusy = muxTreeBool(qAddr0.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(sqPreLsuBusyOut.bit))
          val lsuBeatBusy = (state === SBeatStream.U(6)) & lsuDisp.lsuIsStore & lsuRawBusy
          val pop = isLsuAuxRd & qNotEmpty & !sbAuxReqValid & !lsuBeatBusy & auxR.req.ready
          val push = isLsuAuxRd & lsuReader.req.valid & qNotFull
          when(!isLsuAuxRd | io.flush) {
            qCnt := 0.U(2)
          }.otherwise {
            qCnt := ((qCnt + push.?(1.U(2), 0.U(2))) - pop.?(1.U(2), 0.U(2))).asBits.bits(1, 0).asUInt
            when(pop) {
              qAddr0 := (qCnt === 2.U(2)).?(qAddr1, lsuReader.req.bits.addr)
              when(push & (qCnt === 2.U(2))) { qAddr1 := lsuReader.req.bits.addr }
            }.otherwise {
              when(push) {
                when(qCnt === 0.U(2)) { qAddr0 := lsuReader.req.bits.addr }
                when(qCnt === 1.U(2)) { qAddr1 := lsuReader.req.bits.addr }
              }
            }
          }
          (qNotEmpty & !lsuBeatBusy, qAddr0, qNotFull)
        else (lsuReader.req.valid, lsuReader.req.bits.addr, !sbAuxReqValid & auxR.req.ready)
        val permReader = perm.io.vrfRead(l)
        val permAuxPending = RegInit(false.B)
        val cancelledRead = Wire(Bool()); cancelledRead := false.B
        val (permReadValid, permReadAddr, permReadReady, permPopOpt, permEffBusyOpt) = if pipelineAux then
          val pQCnt = RegInit(0.U(2))
          val pQAddr0 = Reg(UInt(addrBits))
          val pQAddr1 = Reg(UInt(addrBits))
          val pQNotEmpty = pQCnt =/= 0.U(2)
          val pQNotFull = pQCnt =/= 2.U(2)
          val pEffBusy = muxTreeBool(pQAddr0.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(sqEffBusyOut.bit))
          val pBeatBusy = (state === SBeatStream.U(6)) & permIsIntRedActive & pEffBusy
          val pPop = isPermSt & !isLsuAuxRd & permIsIntRedActive & pQNotEmpty & permAuxRdFree & !sbAuxReqValid & !pBeatBusy & auxR.req.ready
          val pPush = isPermSt & !isLsuAuxRd & permIsIntRedActive & permReader.req.valid & pQNotFull
          // Return one discarded response per queued request after cancellation without colliding with an in-flight VRF read.
          cancelledRead := !isPermSt & pQNotEmpty & !(permAuxPending & auxR.resp.valid)
          when(!isPermSt) {
            when(cancelledRead & permReader.resp.ready) {
              pQCnt := (pQCnt - 1.U(2)).asBits.bits(1, 0).asUInt
            }
          }
          when(isPermSt & !io.flush) {
            pQCnt := ((pQCnt + pPush.?(1.U(2), 0.U(2))) - pPop.?(1.U(2), 0.U(2))).asBits.bits(1, 0).asUInt
            when(pPop) {
              pQAddr0 := (pQCnt === 2.U(2)).?(pQAddr1, permReader.req.bits.addr)
              when(pPush & (pQCnt === 2.U(2))) { pQAddr1 := permReader.req.bits.addr }
            }.otherwise {
              when(pPush) {
                when(pQCnt === 0.U(2)) { pQAddr0 := permReader.req.bits.addr }
                when(pQCnt === 1.U(2)) { pQAddr1 := permReader.req.bits.addr }
              }
            }
          }
          val permDirectReady = permAuxRdFree & !sbAuxReqValid & auxR.req.ready
          val pValid = permIsIntRedActive.?(pQNotEmpty & !pBeatBusy, permReader.req.valid)
          val pAddr = permIsIntRedActive.?(pQAddr0, permReader.req.bits.addr)
          val pReady = permIsIntRedActive.?(pQNotFull, permDirectReady)
          (pValid, pAddr, pReady, Some(pPop), Some(pEffBusy))
        else
          (permReader.req.valid, permReader.req.bits.addr,
            permAuxRdFree & !sbAuxReqValid & auxR.req.ready, None, None)
        auxR.req.valid := !io.flush & sbAuxReqValid.?(true.B,
          isLsuAuxRd.?(lsuReadValid,
            isPermSt.?(permReadValid,
              intAuxWant | (fpAuxRdEn & fpLaneHit))))
        val sbAddrSel = drainingStore | (lsuActive & lsuDisp.isFastUnitStore & lsu.io.fastWrBurst) |
          (inIdleOrStream & !lsuActive & headIsLsu & decQOnlyHead.isFastUnitStore & (!isPermSt | perm.io.readIdle))
        auxR.req.bits.addr := sbAddrSel.?(sbAuxReqAddr,
          isLsuAuxRd.?(lsuReadAddr,
            isPermSt.?(permReadAddr,
              isIntRdSt.?(intAuxHiAddr, fpAuxAddr))))
        auxR.resp.ready := (io.flush & !storeBeatsDue) | (!isPermSt & permAuxPending) | sbAuxOwnsResp.?(sbAuxRespReady,
          isLsuAuxRd.?(lsu.io.vrfRead(l).resp.ready,
            isPermSt.?(perm.io.vrfRead(l).resp.ready,
              (state === SIdle.U(6)) | isIntRdSt | isIntRdWaitSt | (isFpAuxRdResp & fpLaneHit))))

        val permAuxSent = !io.flush & !sbAuxReqValid & !isLsuAuxRd & isPermSt & permReadValid & auxR.req.ready
        val permAuxDrained = permAuxPending & auxR.resp.valid & auxR.resp.ready
        when(permAuxSent) { permAuxPending := true.B }
        when(permAuxDrained & !permAuxSent) { permAuxPending := false.B }

        lsuReader.req.ready := isLsuAuxRd & lsuReadReady
        lsu.io.vrfRead(l).resp.valid := isLsuAuxRd & !sbAuxOwnsResp & auxR.resp.valid
        lsu.io.vrfRead(l).resp.bits.data := auxR.resp.bits.data
        permReader.req.ready := isPermSt & !isLsuAuxRd & permReadReady
        permReader.resp.valid := cancelledRead | (permAuxPending & auxR.resp.valid)
        perm.io.vrfRead(l).resp.bits.data := auxR.resp.bits.data
        if l == 0 then
          val permDirectFire = (if pipelineAux then !permIsIntRedActive else true.B) &
            permReader.req.valid & permReader.req.ready
          DitDahA1VectorFormal.vectorTopAuxArb(
            parameter, permDirectFire, auxR.req.ready, sbAuxReqValid, permPopOpt, permEffBusyOpt
          )

        val baseAuxWrValid = !io.flush & lsuAuxWr.?(lsu.io.vrfWrite(l).req.valid & !lsuWrWar & !lsuBankConflict,
          permCanWrVrf.?(perm.io.vrfWrite(l).req.valid, fpAuxWrEn & fpLaneHit))
        val baseAuxWrAddr = lsuAuxWr.?(lsu.io.vrfWrite(l).req.bits.addr,
          permCanWrVrf.?(perm.io.vrfWrite(l).req.bits.addr, fpAuxAddr))
        val baseAuxWrData = lsuAuxWr.?(lsu.io.vrfWrite(l).req.bits.data,
          permCanWrVrf.?(perm.io.vrfWrite(l).req.bits.data, fpAuxWrData))
        val baseAuxWrMask = lsuAuxWr.?(lsu.io.vrfWrite(l).req.bits.byteMask,
          permCanWrVrf.?(perm.io.vrfWrite(l).req.bits.byteMask, fpAuxWrMask))
        if parameter.vectorFmaPipes == 2 then
          auxW.req.valid := !io.flush & dualBlockedCommon.?(dualAuxWrValid.get(l), baseAuxWrValid)
          auxW.req.bits.addr := dualBlockedCommon.?(dualAuxWrAddr.get, baseAuxWrAddr)
          auxW.req.bits.data := dualBlockedCommon.?(dualAuxWrData.get(l), baseAuxWrData)
          auxW.req.bits.byteMask := dualBlockedCommon.?(dualAuxWrMask.get(l), baseAuxWrMask)
          lsu.io.vrfWrite(l).req.ready := lsuAuxWrReadyCommon
          perm.io.vrfWrite(l).req.ready := permCanWrVrf
        else
          auxW.req.valid := baseAuxWrValid
          auxW.req.bits.addr := baseAuxWrAddr
          auxW.req.bits.data := baseAuxWrData
          auxW.req.bits.byteMask := baseAuxWrMask
          lsu.io.vrfWrite(l).req.ready := lsuAuxWrReadyCommon
          perm.io.vrfWrite(l).req.ready := permCanWrVrf

        fpAuxRdReadyVec(l) := vrf.io.lanes(l).auxReadAvail | (isFpAuxRdResp & fpLaneHit)
        fpAuxRdValidVec(l) := auxR.resp.valid
        fpAuxRdDataVec(l) := auxR.resp.bits.data
        fpAuxWrReadyVec(l) := auxW.req.ready
    wireAuxPortArb()

    val fpAuxRdReady = if lanes == 1 then fpAuxRdReadyVec(0) else muxTreeBool(fpAuxLane, (0 until lanes).map(fpAuxRdReadyVec(_)))
    val fpAuxRdValid = if lanes == 1 then fpAuxRdValidVec(0) else muxTreeBool(fpAuxLane, (0 until lanes).map(fpAuxRdValidVec(_)))
    val fpAuxRdData = if lanes == 1 then fpAuxRdDataVec(0) else muxTreeUInt(fpAuxLane, (0 until lanes).map(fpAuxRdDataVec(_)))
    val fpAuxWrReady = true.B

    // =========================================================================
    // Store Beat-0 Pre-Read (with Write Snoop) & Burst Beat Stream on auxRead
    // =========================================================================
    def wireStorePreRead(): Unit =
      if fast512Burst then
        val preValid = RegInit(false.B)
        val preAddr = Reg(UInt(addrBits))
        val preData = Reg(UInt(parameter.vectorMemBits))
        val prePending = RegInit(false.B)
        val prePendAddr = Reg(UInt(addrBits))
        val prePendBad = RegInit(false.B)
        val storeBeatPend = RegInit(false.B)
        val specBeat1Retry = RegInit(false.B)
        val specBeat1Addr = Reg(UInt(addrBits))
        val specDrain = RegInit(false.B)
        val sbSnoopValid = RegInit(false.B)
        val sbSnoopData = Reg(UInt(parameter.vectorMemBits))

        val sbReq = lsu.io.storeBeatReq.get
        val sbResp = lsu.io.storeBeatResp.get
        val auxRAllReady = vrf.io.lanes(0).auxRead.req.ready
        val auxRRespValid = vrf.io.lanes(0).auxRead.resp.valid
        val auxRRespData = (0 until lanes).reverse.map(l => vrf.io.lanes(l).auxRead.resp.bits.data.asBits).reduce(_ ## _).asUInt

        val priFullWr = balancedAnd((0 until lanes).map { l =>
          val pW = vrf.io.lanes(l).write.req
          pW.valid & pW.ready & (pW.bits.byteMask === 0xff.U(8))
        })
        val priWrAddr = vrf.io.lanes(0).write.req.bits.addr
        val priWrData = (0 until lanes).reverse.map(l => vrf.io.lanes(l).write.req.bits.data.asBits).reduce(_ ## _).asUInt
        val auxFullWr = balancedAnd((0 until lanes).map { l =>
          val aW = vrf.io.lanes(l).auxWrite.req
          aW.valid & aW.ready & (aW.bits.byteMask === 0xff.U(8))
        })
        val auxWrAddr = vrf.io.lanes(0).auxWrite.req.bits.addr
        val auxWrData = (0 until lanes).reverse.map(l => vrf.io.lanes(l).auxWrite.req.bits.data.asBits).reduce(_ ## _).asUInt

        val headTarget = baseLaneAddr(hVd)
        val headTargetBeat1 = (headTarget + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
        val headStoreWantPre = headIsLsu & decQOnlyHead.isFastUnitStore & inIdleOrStream & !lsuActive & !permActive &
          !storeBeat0Busy & (!preValid | (preAddr =/= headTarget))
        val respSlotAvail = (!storeBeatPend | (auxRRespValid & sbResp.ready)) & (!sbSnoopValid | sbResp.ready)
        val r0IdleAvail = (!prePending | auxRRespValid) & (!specDrain | auxRRespValid)
        val r0ActiveAvail = respSlotAvail & r0IdleAvail
        val allWrBeatBusy = lsuActive.?(sqPreLsuBusyOut, sqBusyOut) |
          (permActive & !(lsuActive & permOlderLsuReg)).?(permWrBeatBusy, 0.B(numBusy))
        DitDahA1VectorFormal.vectorTopPermOlderLsu(
          parameter, numBusy, lsuActive, permOlderLsuReg, allWrBeatBusy, sqPreLsuBusyOut
        )
        val permAuxSnoop = permActive & !(lsuActive & !lsuDisp.lsuIsStore) & (state =/= SBeatStream.U(6)) &
          balancedAnd((0 until lanes).map { l =>
            val pw = perm.io.vrfWrite(l).req
            pw.valid & (pw.bits.byteMask === 0xff.U(8))
          })
        val permWrAddr0 = perm.io.vrfWrite(0).req.bits.addr
        val permWrDataAll = (0 until lanes).reverse.map(l => perm.io.vrfWrite(l).req.bits.data.asBits).reduce(_ ## _).asUInt
        val sbBeatBusy = muxTreeBool(sbReq.bits.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(allWrBeatBusy.bit))
        val specBeat1RetryBusy = muxTreeBool(specBeat1Addr.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(allWrBeatBusy.bit))
        val specBeat1Busy = muxTreeBool(headTargetBeat1.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(allWrBeatBusy.bit))
        val sbReqInRem = (state === SBeatStream.U(6)) & !olderLsuForRead &
          muxTreeBool(sbReq.bits.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(curStreamWrRem.bit))
        val specRetryInRem = (state === SBeatStream.U(6)) & !olderLsuForRead &
          muxTreeBool(specBeat1Addr.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(curStreamWrRem.bit))
        val spec1InRem = (state === SBeatStream.U(6)) & !olderLsuForRead &
          muxTreeBool(headTargetBeat1.asBits.bits(busyBits - 1, 0).asUInt, (0 until numBusy).map(curStreamWrRem.bit))
        val sbSnoopHitReqPri = lsuActive & sbReq.valid & sbBeatBusy & respSlotAvail & !specBeat1Retry & priFullWr & (priWrAddr === sbReq.bits) & !sbReqInRem
        val sbSnoopHitReqAux = lsuActive & sbReq.valid & sbBeatBusy & respSlotAvail & !specBeat1Retry & permAuxSnoop & (permWrAddr0 === sbReq.bits)
        val sbSnoopHitReq = sbSnoopHitReqPri | sbSnoopHitReqAux
        val sbSnoopHitRetryPri = specBeat1Retry & specBeat1RetryBusy & respSlotAvail & priFullWr & (priWrAddr === specBeat1Addr) & !specRetryInRem
        val sbSnoopHitRetryAux = specBeat1Retry & specBeat1RetryBusy & respSlotAvail & permAuxSnoop & (permWrAddr0 === specBeat1Addr)
        val sbSnoopHitRetry = sbSnoopHitRetryPri | sbSnoopHitRetryAux
        val sbSnoopHitSpec1Pri = lsu.io.enterWriteStream.get & priFullWr & (priWrAddr === headTargetBeat1) & !spec1InRem
        val sbSnoopHitSpec1Aux = lsu.io.enterWriteStream.get & permAuxSnoop & (permWrAddr0 === headTargetBeat1)
        val sbSnoopHitSpec1 = sbSnoopHitSpec1Pri | sbSnoopHitSpec1Aux
        DitDahA1VectorFormal.vectorTopStoreSnoop(
          parameter, sbSnoopHitReqPri, sbReqInRem, sbSnoopHitRetryPri, specRetryInRem, sbSnoopHitSpec1Pri, spec1InRem
        )
        val sbCanSend = (lsuActive | drainingStore) & sbReq.valid & !sbBeatBusy & r0ActiveAvail & !specBeat1Retry & !io.flush
        val specBeat1RetryGo = specBeat1Retry & !specBeat1RetryBusy & r0ActiveAvail & !io.flush
        val specBeat1Now = headIsLsu & decQOnlyHead.isFastUnitStore & (decQOnlyHead.lsuLastBeat =/= 0.U(groupBeatBits)) &
          inIdleOrStream & !lsuActive & !laArmed & !laFetching & !laDrainLsuHaz &
          !((state === SBeatStream.U(6)) & storeBeat0Busy) & preValidForHead &
          (!permActive | permStoreChainOk) & !specBeat1Busy & !specBeat1Retry & r0IdleAvail & !io.flush
        val preNeedReq = headStoreWantPre & !prePending & !sbCanSend & !specBeat1Retry & r0IdleAvail

        sbAuxReqValid := specBeat1RetryGo | sbCanSend | preNeedReq | specBeat1Now
        sbAuxReqAddr := (lsuActive | drainingStore).?(
          specBeat1Retry.?(specBeat1Addr, sbReq.bits), preValidForHead.?(headTargetBeat1, headTarget))
        sbAuxOwnsResp := storeBeatPend | prePending | specDrain
        sbAuxRespReady := !storeBeatPend | sbResp.ready

        sbReq.ready := sbSnoopHitReq | (sbCanSend & auxRAllReady)
        sbResp.valid := sbSnoopValid | (storeBeatPend & auxRRespValid)
        sbResp.bits := sbSnoopValid.?(sbSnoopData, auxRRespData)
        val sbReqFire = sbCanSend & auxRAllReady
        val preReqFire = preNeedReq & auxRAllReady
        val specBeat1Fire = specBeat1Now & auxRAllReady
        val specBeat1RetryFire = specBeat1RetryGo & auxRAllReady
        sbReqFired := sbReqFire | specBeat1RetryFire | sbSnoopHitReq | sbSnoopHitRetry
        sbReqFiredAddr := (specBeat1RetryFire | sbSnoopHitRetry).?(specBeat1Addr, sbReq.bits)

        val headInRem = (state === SBeatStream.U(6)) & muxTreeBool(headVdBeat0Key, (0 until numBusy).map(curStreamWrRem.bit))
        val snoopWant = headIsLsu & decQOnlyHead.isFastUnitStore & !headInRem
        val snoopPriHit = snoopWant & priFullWr & (priWrAddr === headTarget)
        val snoopAuxHit = snoopWant & !storeBeat0Busy & auxFullWr & (auxWrAddr === headTarget)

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

        when(anyWritePreAddr | (headIsLsu & decQOnlyHead.isFastUnitStore & storeBeat0Busy)) { preValid := false.B }
        when(prePending & anyWritePendAddr) { prePendBad := true.B }
        when(prePending & auxRRespValid) {
          prePending := false.B
          when(!prePendBad & !anyWritePendAddr) {
            preValid := true.B
            preAddr := prePendAddr
            preData := auxRRespData
          }
          prePendBad := false.B
        }
        when(snoopAuxHit) {
          preValid := true.B
          preAddr := headTarget
          preData := auxWrData
        }
        when(snoopPriHit) {
          preValid := true.B
          preAddr := headTarget
          preData := priWrData
        }
        when(preReqFire) {
          prePending := true.B
          prePendAddr := headTarget
          prePendBad := false.B
        }
        when(specDrain & auxRRespValid) { specDrain := false.B }
        when(sbSnoopValid & sbResp.ready) { sbSnoopValid := false.B }
        when(sbSnoopHitReq) {
          sbSnoopValid := true.B
          sbSnoopData := sbSnoopHitReqAux.?(permWrDataAll, priWrData)
        }
        when(sbSnoopHitRetry) {
          specBeat1Retry := false.B
          sbSnoopValid := true.B
          sbSnoopData := sbSnoopHitRetryAux.?(permWrDataAll, priWrData)
        }
        when(specBeat1RetryFire) {
          specBeat1Retry := false.B
          storeBeatPend := true.B
        }
        when(storeBeatPend & auxRRespValid & sbResp.ready) { storeBeatPend := false.B }
        when(sbReqFire) { storeBeatPend := true.B }
        when(lsu.io.enterWriteStream.get) {
          when(specBeat1Fire) {
            storeBeatPend := true.B
          }.otherwise {
            when(sbSnoopHitSpec1) {
              sbSnoopValid := true.B
              sbSnoopData := sbSnoopHitSpec1Aux.?(permWrDataAll, priWrData)
            }.otherwise {
              specBeat1Retry := true.B
              specBeat1Addr := headTargetBeat1
            }
          }
        }.otherwise {
          when(specBeat1Fire) { specDrain := true.B }
        }
        when(io.flush) {
          preValid := false.B
          prePending := false.B
          prePendBad := false.B
          when(!storeBeatsDue) {
            storeBeatPend := false.B
            specBeat1Retry := false.B
            sbSnoopValid := false.B
            specDrain := (storeBeatPend | prePending | specDrain) & !auxRRespValid
          }
        }
        preValidForHead := preValid & (preAddr === headTarget)
        lsu.io.preReadValid.get := preValidForHead
        lsu.io.preReadData.get := preData
      else
        lsu.io.preReadValid.foreach(_ := false.B)
        lsu.io.preReadData.foreach(_ := 0.U(parameter.vectorMemBits))
        lsu.io.storeBeatReq.foreach(_.ready := false.B)
        lsu.io.storeBeatResp.foreach { p => p.valid := false.B; p.bits := 0.U(parameter.vectorMemBits) }
    wireStorePreRead()

    // =========================================================================
    // Concurrent LSU & Perm Pipe State Updates and Completion
    // =========================================================================
    def wireLsuPermPipes(): Unit =
      val permDispVd = permDisp.disp.instruction.asBits.bits(11, 7).asUInt
      val pr = perm.io.resp.bits
      initCommitWire(permCommit, pr.tag, permDispVd)
      permCommit.rdWrite := pr.hasScalar & (permDispVd =/= 0.U(5))
      permCommit.scalarResult := pr.scalarResult
      permCommit.writeVstart := true.B
      permCommit.nextVstart := 0.U(vstartBits)
      permCommit.setVsDirty := pr.setVsDirty | permDisp.vstartNonZero
      permCommit.fault := pr.fault
      permCommit.cause := pr.cause
      permCommit.tval := pr.tval

      perm.io.resp.ready := permActive & !io.flush
      permCommitFire := permActive & perm.io.resp.valid & !io.flush
      val permBeatWrFire = permActive &
        balancedAnd((0 until lanes).map { l =>
          val w = perm.io.vrfWrite(l).req
          w.valid & w.ready & (w.bits.byteMask === 0xff.U(8))
        })
      val permWrClrMask = permBeatWrFire.?((1.U(numBusy) << perm.io.vrfWrite(0).req.bits.addr.asBits.bits(busyBits - 1, 0).asUInt).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
      when(permActive) { permWrBeatBusy := permWrBeatBusy & ~permWrClrMask }
      when(permCommitFire) {
        permActive := false.B
        permWrBeatBusy := 0.B(numBusy)
        permOlderLsuReg := false.B
      }
      when(lsuCommitFire & !lsu.io.resp.bits.fault) {
        permOlderLsuReg := false.B
      }
      when(permLaunchFire) {
        permActive := true.B
        permDisp :<= decQOnlyHead
        permWrBeatBusy := (decQOnlyHead.permOp === VectorPermOp.VrgatherVv.U(6)).?(
          expandReg32(decQOnlyHead.wrMask32), 0.B(numBusy))
        permOlderLsuReg := (lsuActive & !(lsuCommitFire & !lsu.io.resp.bits.fault)) | faultInFlight
      }

      val lsuDispVd = lsuDisp.disp.instruction.asBits.bits(11, 7).asUInt
      val lr = lsu.io.resp.bits
      initCommitWire(lsuCommit, lr.tag, lsuDispVd)
      lsuCommit.writeVtypeVl := lr.fofTruncated
      lsuCommit.nextVl := lr.newVl
      lsuCommit.nextVtype := (lsuDisp.disp.vill.asBits ## 0.B(55) ## lsuDisp.disp.vtypeLo.asBits).asUInt
      lsuCommit.writeVstart := true.B
      lsuCommit.nextVstart := lr.nextVstart
      lsuCommit.setVsDirty := lr.setVsDirty
      lsuCommit.fault := lr.fault
      lsuCommit.cause := lr.cause
      lsuCommit.tval := lr.tval
      lsuCommit.guestValue.foreach(_ := lr.guestValue.get)
      lsuCommit.implicitRead.foreach(_ := lr.implicitRead.get)
      lsuCommit.gva.foreach(_ := lr.gva.get)

      lsu.io.resp.ready := lsuActive & !io.flush
      lsuCommitFire := lsuActive & lsu.io.resp.valid & !io.flush

      // Track per-beat LSU load write & store read progress for beat-level chaining
      val lsuFullBeatWrFire = lsuActive & lsuDisp.isFastUnitLoad &
        balancedAnd((0 until lanes).map { l =>
          val w = lsu.io.vrfWrite(l).req
          w.valid & w.ready & (w.bits.byteMask === 0xff.U(8))
        })
      val lsuWrClrMask = lsuFullBeatWrFire.?((1.U(numBusy) << lsu.io.vrfWrite(0).req.bits.addr.asBits.bits(busyBits - 1, 0).asUInt).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
      val sbClrValidReg = RegInit(false.B)
      val sbClrAddrReg = RegInit(0.U(busyBits))
      sbClrValidReg := lsuActive & lsuDisp.isFastUnitStore & sbReqFired & !lsuCommitFire & !io.flush
      sbClrAddrReg := sbReqFiredAddr.asBits.bits(busyBits - 1, 0).asUInt
      val lsuRdClrMask = sbClrValidReg.?((1.U(numBusy) << sbClrAddrReg).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
      val lsuStBeat0Clr = (lsuStJustLaunched & lsu.io.fastWrBurst).?(lsuStBaseMask, 0.B(numBusy))
      when(lsuActive) {
        lsuWrBeatBusy := lsuWrBeatBusy & ~lsuWrClrMask
        lsuRdBeatBusy := lsuRdBeatBusy & ~(lsuRdClrMask | lsuStBeat0Clr)
        lsuStJustLaunched := false.B
      }
      when(lsuCommitFire) {
        lsuActive := false.B
        lsuWrBeatBusy := 0.B(numBusy)
        lsuRdBeatBusy := 0.B(numBusy)
        lsuStJustLaunched := false.B
      }
      when(lsuLaunchFire) {
        lsuActive := true.B
        lsuDisp :<= decQOnlyHead
        val hBase = baseLaneAddr(hVd).asBits.bits(busyBits - 1, 0).asUInt
        val lsuLastExt =
          if groupBeatBits >= busyBits then decQOnlyHead.lsuLastBeat.asBits.bits(busyBits - 1, 0).asUInt
          else (0.B(busyBits - groupBeatBits) ## decQOnlyHead.lsuLastBeat.asBits).asUInt
        val hEnd = (hBase + lsuLastExt).asBits.bits(busyBits - 1, 0).asUInt
        val ldSpan = (0 until numBusy).reverse.map(b => ((b.U(busyBits) >= hBase) & (b.U(busyBits) <= hEnd)).asBits).reduce(_ ## _)
        lsuWrBeatBusy := decQOnlyHead.isFastUnitLoad.?(ldSpan, 0.B(numBusy))
        lsuRdBeatBusy := decQOnlyHead.isFastUnitStore.?(ldSpan, 0.B(numBusy))
        lsuStJustLaunched := decQOnlyHead.isFastUnitStore
        lsuStBaseMask := (1.U(numBusy) << hBase).asBits.bits(numBusy - 1, 0)
      }
    wireLsuPermPipes()

    // Shared single beat-active + beat-mask computation for Int & FP parallel
    val sharedBeatAct = computeBeatActive(lanes, vlBits, groupBeatBits, beatIdx, cSew, disp.vl)
    val intBeat = (decEngine === EngInt.U(3)) | isStreamVidReg
    val sharedBeatV0 = extractBeatMask(vlen, lanes, v0Full, beatIdx, cSew, groupBeatBits)

    // =========================================================================
    // Engine 3: Lane-Parallel VectorInt Sequencer
    // =========================================================================
    DitDahA1VectorTopEngines.connectLaneSequencer(parameter, io.flush, vrf, intUnits, fpUnits, !intBeat, fpOpReg, fpScalarVfReg,
      fpScalarSplat, fpFlagsAcc, stdCommitFpPulses, state, nextStateTable, disp,
      SIntMaskRdReq, SIntMaskRdWait, SIntRdReq, SIntRdWait, SIntExecReq, SIntExecWait,
      SIntMaskMerge, SIntWrLo, SIntWrHi, SIntMaskWr, SCommit,
      beatIdx, lastBeatReg, maskBeatIdx, intVxsatAcc,
      rdSent, rdGot, rdData, execSent, execGot, resLo, resHi, resMask, resBmaskLo, resBmaskHi, wrSent,
      vdMaskBytes, vdMaskDirty, beatV0Mask, beatActMask, sharedBeatV0, sharedBeatAct,
      intOpReg, intSignedReg, intWidReg, intNarReg, intWideVs2Reg, intWideVdReg, intMaskDestReg,
      intCarryMaskReg, intNeedsVs1Reg, intNeedsVs2Reg, intNeedsVdReg, intExtShiftReg, disp.scalar1,
      cVd, cVs1, cVs2, cVm, cSew, stdCommitPulses, stdCommitVxsatPulses)

    // =========================================================================
    // Engine 4: Pipelined Vector Streamer (FP & INT back-to-back chaining)
    // =========================================================================
    val streamChainFire = Wire(Bool()); streamChainFire := false.B
    val streamR1Free = Wire(Bool()); streamR1Free := false.B
    val effLsuWrBusyForStream = (olderLsuForRead.?(lsuWrBeatBusy, 0.B(numBusy))) |
      (olderLaDrainForRead.?(laDrainBeatBusy, 0.B(numBusy)))
    val effLsuRdBusyForStream = olderLsuForRead.?(lsuRdBeatBusy, 0.B(numBusy))
    val canStreamChain = decQOnlyValid & !faulted & !blockLaunchOnFault & !permR2Pending & decQOnlyHead.canStream &
      (decQOnlyHead.streamClass === curStreamClass) & (curStreamClass =/= 2.U(2)) &
      ((curStreamClass =/= 0.U(2)) | (decQOnlyHead.disp.vtypeLo.asBits.bits(4, 3).asUInt === cSew)) &
      !streamEntryHaz(decQOnlyHead)
    DitDahA1VectorTopEngines.connectBeatStream(parameter, vrf, fpUnits, fpUnits2, intUnits, intBeat, intOpReg, intSignedReg, intCarryMaskReg, intExtShiftReg, disp.scalar1,
      Seq(intNeedsVs1Reg, intNeedsVs2Reg, intNeedsVdReg), beatActMask, isBeatStreamReg, nextStateTable, disp,
      SBeatStream, SIdle, io.flush, beatIdx, lastBeatReg, rdSent,
      beatV0Mask, fpParActReg, fpParBmReg, sharedBeatV0, sharedBeatAct, v0Full,
      fpOpReg, fpScalarVfReg, fpRdVs1Reg, fpRdVs2Reg, fpRdVdReg, fpIsMergeReg, fpFlagsAcc,
      streamVs1Addr, streamVs2Addr, streamVdAddr, fpScalarSplat,
      cVd, cVm, cSew,
      curStreamClass, canStreamChain, decQOnlyHead.lastBeat, commitQFull,
      isStreamMaskCmpReg, isStreamVidReg, curStreamRdMask32, curStreamWrRem,
      effLsuWrBusyForStream, effLsuRdBusyForStream,
      lsuPendingOrFaulted, laDrainActive, olderLsuForRead, olderLaDrainForRead,
      !lsuActive & !permActive & !laFetching & !laDrainActive,
      sqBusyOut, sqPreLsuBusyOut, sqEffBusyOut, sqBusyReg32, streamRdReg32,
      streamPriWrActive, streamPriFullWr, streamPriWrAddr, streamPriWrData,
      dualAuxWrValid, dualAuxWrAddr, dualAuxWrData, dualAuxWrMask, streamDualHeadWire,
      streamR1Free, streamChainFire, streamCommitValid, streamCommitTag, streamWriteTag, streamCommitVd, streamCommitSat, streamCommitFp, streamCommitFlags)
    when(streamChainFire) {
      decPopQ := true.B
      loadActiveFrom(decQOnlyHead)
      loadStreamAddrsFrom(decQOnlyHead.disp.instruction)
    }
    perm.io.vrfRead2.foreach { pr2 =>
      val r1Open = ((state === SIdle.U(6)) | ((state === SBeatStream.U(6)) & streamR1Free)) & permActive
      val canUseR1Resp = permR2Pending | r1Open
      val canUseR1Req = r1Open & !io.flush & !streamStartFromIdle & !streamChainFire
      DitDahA1VectorFormal.vectorTopR1DecPop(parameter, canUseR1Req, decPopQ)
      for l <- 0 until lanes do
        val vrfR1 = vrf.io.lanes(l).read(1)
        pr2(l).req.ready := canUseR1Req & (vrf.io.lanes(l).read1Avail | pr2(l).resp.ready)
        when(canUseR1Resp) {
          vrfR1.req.valid := canUseR1Req & pr2(l).req.valid
          vrfR1.req.bits.addr := pr2(l).req.bits.addr
          vrfR1.resp.ready := pr2(l).resp.ready
        }
        pr2(l).resp.valid := canUseR1Resp & vrfR1.resp.valid
        pr2(l).resp.bits.data := vrfR1.resp.bits.data
      val pr2ReqFire = pr2(0).req.valid & pr2(0).req.ready
      val pr2RespFire = pr2(0).resp.valid & pr2(0).resp.ready
      val r2Cnt = permR2Cnt.get
      r2Cnt := ((r2Cnt + pr2ReqFire.?(1.U(2), 0.U(2))) - pr2RespFire.?(1.U(2), 0.U(2))).asBits.bits(1, 0).asUInt
    }
    initCommitWire(streamCommit, streamCommitTag, streamCommitVd)
    DitDahA1VectorFormal.vectorTopCtrl(
      parameter, faultInFlight, lsuCommitFire, lsu.io.resp.bits.fault,
      lsuCanLaunch, permCanLaunch, canStreamChain, lsuActive, permR2Cnt
    )
    streamCommit.writeVstart := true.B
    streamCommit.nextVstart := 0.U(vstartBits)
    streamCommit.setVsDirty := true.B
    streamCommit.setVxsat := streamCommitSat
    streamCommit.fpFlags.foreach(_ := streamCommitFp.?(streamCommitFlags, 0.U(5)))
    streamCommit.setFpDirty.foreach(_ := streamCommitFp & (streamCommitFlags =/= 0.U(5)))

    DitDahA1VectorTopEngines.connectFpRedAndMisc(parameter, fpUnits(0), state, nextStateTable, disp, commitBuf,
      SFpRedInitReq, SFpRedInitWait, SFpRedStep, SFpRedWait, SFpMvSlide, SFpMvSlideWait, SCommit,
      fpAuxRdReady, fpAuxRdValid, fpAuxRdData, fpAuxWrReady,
      auxRdSets, auxWrSets, auxAddrWrites, auxWrDataWrites,
      fpOpReg, fpKindReg, fpWidenRedReg, fpFlagsAcc, fpMaskSnap, decVstartNonZero, vlMinus1Reg,
      fpElem, fpRedAcc, fpRedPhase, fpSlidePhase, fpTmp, fpCurMaskBit, fpSlideEdgeReg, fpSlideSrcIdx,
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

    when(state === SCommit.U(6)) {
      mainCommitFire := true.B
      nextStateTable(SCommit) := SIdle.U(6)
    }

    mainCommitBits :<= idleCommit
    when(state === SCommit.U(6)) { mainCommitBits :<= commitBuf }

    // Flat balanced 64-entry next-state mux
    val paddedNext = nextStateTable ++ Seq.fill(64 - NumStates)(SIdle.U(6))
    val nextStateVal = io.flush.?(SIdle.U(6), muxTreeUInt(state, paddedNext))
    state := nextStateVal
    isBeatStreamReg := nextStateVal === SBeatStream.U(6)

    def wireLaDrainAndSnoop(): Unit =
      initCommitWire(laCommit, laDrainTag, laDrainVd)
      laCommit.writeVstart := true.B
      laCommit.nextVstart := 0.U(vstartBits)
      laCommit.setVsDirty := true.B
      if useLaBuf then
        when(laCanWr) {
          val beatWord = muxTreeUInt(laDrainBeat, laData.get)
          for l <- 0 until lanes do
            vrf.io.lanes(l).write.req.valid := true.B
            vrf.io.lanes(l).write.req.bits.addr := laDrainAddr
            vrf.io.lanes(l).write.req.bits.data := beatWord.asBits.bits(64 * l + 63, 64 * l).asUInt
            vrf.io.lanes(l).write.req.bits.byteMask := 0xff.U(8)
          val clrBit = (1.U(numBusy) << laDrainAddr.asBits.bits(busyBits - 1, 0).asUInt).asBits.bits(numBusy - 1, 0)
          laDrainBeatBusy := laDrainBeatBusy & ~clrBit
          when(laDrainBeat === laDrainLen) {
            laDrainActive := false.B
            laDrainBeatBusy := 0.B(numBusy)
            laCommitFire := true.B
          }.otherwise {
            laDrainBeat := (laDrainBeat + 1.U(2)).asBits.bits(1, 0).asUInt
            laDrainAddr := (laDrainAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          }
        }

      when(io.flush) {
        dispOlderLsuReg := false.B
        dispOlderLaReg := false.B
      }.otherwise {
        when(dispLoadPulse) {
          dispOlderLsuReg := (lsuActive & !(lsuCommitFire & !lsu.io.resp.bits.fault)) | faultInFlight
          dispOlderLaReg := laDrainActive & !laCommitFire
        }.otherwise {
          when((lsuCommitFire & !lsu.io.resp.bits.fault) | lsuLaunchFire) { dispOlderLsuReg := false.B }
          when(laCommitFire | laConsumePop) { dispOlderLaReg := false.B }
        }
      }

      // 1-entry lane-0 write snoop update (observes all primary & aux writes)
      val pri0Wr = vrf.io.lanes(0).write.req
      val aux0Wr = vrf.io.lanes(0).auxWrite.req
      val pri0Fire = pri0Wr.valid & pri0Wr.ready & (pri0Wr.bits.byteMask =/= 0.U(8))
      val aux0Fire = aux0Wr.valid & aux0Wr.ready & (aux0Wr.bits.byteMask =/= 0.U(8))
      when(!io.flush) {
        when(pri0Fire & aux0Fire & (pri0Wr.bits.addr === aux0Wr.bits.addr)) {
          lastWr0Valid := false.B
        }.otherwise {
          when(aux0Fire) {
            lastWr0Valid := true.B
            lastWr0Addr := aux0Wr.bits.addr
            lastWr0Mask := aux0Wr.bits.byteMask
            lastWr0Data := aux0Wr.bits.data
          }.otherwise {
            when(pri0Fire) {
              lastWr0Valid := true.B
              lastWr0Addr := pri0Wr.bits.addr
              lastWr0Mask := pri0Wr.bits.byteMask
              lastWr0Data := pri0Wr.bits.data
            }
          }
        }
      }
      // 2-cycle dedicated vcpop.m rd, v0 pipeline (zero Perm occupancy, <= 30g / 8 LUT6)
      initCommitWire(vcpopCommit, vcpopPipeTag, vcpopPipeVd)
      vcpopCommit.rdWrite := vcpopPipeVd =/= 0.U(5)
      vcpopCommit.writeVstart := true.B
      vcpopCommit.nextVstart := 0.U(vstartBits)
      vcpopCommit.setVsDirty := false.B
      if useVcpopFast then
        def pop16(x: Referable[Bits])(using Block): Referable[UInt] =
          val c4 = (0 until 4).map { g =>
            val b = (0 until 4).map(i => (0.B(2) ## x.bit(g * 4 + i).asBits).asUInt)
            ((b(0) + b(1)) + (b(2) + b(3))).asBits.bits(2, 0).asUInt
          }
          val s01 = ((0.B(2) ## c4(0).asBits).asUInt + (0.B(2) ## c4(1).asBits).asUInt).asBits.bits(4, 0).asUInt
          val s23 = ((0.B(2) ## c4(2).asBits).asUInt + (0.B(2) ## c4(3).asBits).asUInt).asBits.bits(4, 0).asUInt
          (s01 + s23).asBits.bits(4, 0).asUInt
        when(vcpopSnoopFire) {
          val vlHi = hDisp.vl.asBits.bits(vlBits - 1, 6).asUInt
          val vlLo = hDisp.vl.asBits.bits(5, 0).asUInt
          vcpopPipeValid := true.B
          vcpopPipeTag := hDisp.tag
          vcpopPipeVd := hVd
          for l <- 0 until lanes do
            val wLt = vlHi > l.U(vlBits - 6)
            val wEq = vlHi === l.U(vlBits - 6)
            val v0W = v0Full.asBits.bits(l * 64 + 63, l * 64)
            val eff = (0 until 64).reverse.map(b => (v0W.bit(b) & (wLt | (wEq & (b.U(6) < vlLo)))).asBits).reduce(_ ## _)
            val p0 = (0.B(2) ## pop16(eff.bits(15, 0)).asBits).asUInt
            val p1 = (0.B(2) ## pop16(eff.bits(31, 16)).asBits).asUInt
            val p2 = (0.B(2) ## pop16(eff.bits(47, 32)).asBits).asUInt
            val p3 = (0.B(2) ## pop16(eff.bits(63, 48)).asBits).asUInt
            vcpopPipeLanes.get(l) := ((p0 + p1) + (p2 + p3)).asBits.bits(6, 0).asUInt
        }
        when(vcpopPipeValid & !io.flush) {
          val tot = VectorPermPar.sum8x7(vcpopPipeLanes.get, vlBits)
          vcpopCommit.scalarResult := (0.B(64 - vlBits) ## tot.asBits).asUInt
          vcpopCommitFire := true.B
          when(!vcpopSnoopFire) { vcpopPipeValid := false.B }
        }
    wireLaDrainAndSnoop()

    wireVrfWriteTrace(parameter, io, vrf, state, SBeatStream, disp, streamWriteTag,
      laCanWr, laDrainTag, dualAuxWrValid, isLsuAux & !lsuDisp.lsuIsStore, isPermSt, lsuDisp, permDisp)

  private def tieOffSubUnits(
      parameter: DitDahA1Parameter,
      io: Interface[DitDahA1VectorTopIO],
      intUnits: Seq[Instance[DitDahA1VectorIntIO, DitDahA1UnitProbe]],
      fpUnits: Seq[Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe]],
      fpUnits2: Seq[Instance[DitDahA1VectorFpIO, DitDahA1NoProbe]],
      perm: Instance[DitDahA1VectorPermIO, DitDahA1UnitProbe],
      lsu: Instance[DitDahA1VectorLsuIO, DitDahA1UnitProbe])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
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

      if parameter.vectorFmaPipes == 2 then
        val u2 = fpUnits2(l).io
        u2.clock := io.clock
        u2.reset := io.reset
        u2.flush := io.flush
        u2.req.valid := false.B
        u2.req.bits.tag := 0.U(4)
        u2.req.bits.op := 0.U(6)
        u2.req.bits.sew := 0.U(2)
        u2.req.bits.frm := 0.U(3)
        u2.req.bits.widening := false.B
        u2.req.bits.narrowing := false.B
        u2.req.bits.masked := false.B
        u2.req.bits.vs1 := 0.U(64)
        u2.req.bits.vs2 := 0.U(64)
        u2.req.bits.vs2Hi := 0.U(64)
        u2.req.bits.vd := 0.U(64)
        u2.req.bits.mask := 0.U(4)
        u2.req.bits.elemActive := 0.U(4)
        u2.req.bits.byteMask := 0.U(8)
        u2.req.bits.byteMaskHi := 0.U(8)
        u2.resp.ready := false.B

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
    lsu.io.tlbInvalidate.foreach(_ := io.tlbInvalidate.get)
    io.wideMem :<>= lsu.io.wideMem
    io.slowMem :<>= lsu.io.slowMem
    lsu.io.req.valid := false.B
    lsu.io.resp.ready := false.B

  private def wireVrfWriteTrace(
      parameter: DitDahA1Parameter,
      io: Interface[DitDahA1VectorTopIO],
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      state: Reg[UInt], SBeatStream: Int,
      disp: Reg[VectorDecDisp], streamWriteTag: Wire[UInt],
      laCanWr: Referable[Bool], laDrainTag: Reg[UInt],
      dualAuxWrValid: Option[Seq[Wire[Bool]]],
      isLsuAux: Referable[Bool], isPermSt: Referable[Bool],
      lsuDisp: Reg[VectorDecEntry], permDisp: Reg[VectorDecEntry])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
    val addrBits = parameter.vectorLaneAddrBits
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
        wv(l) := vrf.io.lanes(l).write.req.valid & vrf.io.lanes(l).write.req.ready & (vrf.io.lanes(l).write.req.bits.byteMask =/= 0.U(8))
        wa(l) := vrf.io.lanes(l).write.req.bits.addr
        wm(l) := vrf.io.lanes(l).write.req.bits.byteMask
        wd(l) := vrf.io.lanes(l).write.req.bits.data
        av(l) := vrf.io.lanes(l).auxWrite.req.valid & vrf.io.lanes(l).auxWrite.req.ready & (vrf.io.lanes(l).auxWrite.req.bits.byteMask =/= 0.U(8))
        aa(l) := vrf.io.lanes(l).auxWrite.req.bits.addr
        am(l) := vrf.io.lanes(l).auxWrite.req.bits.byteMask
        ad(l) := vrf.io.lanes(l).auxWrite.req.bits.data
      tr.writeTag := laCanWr.?(laDrainTag, (state === SBeatStream.U(6)).?(streamWriteTag, disp.tag))
      tr.writeValid := wv.asBits.asUInt
      tr.writeAddr := wa.asBits.asUInt
      tr.writeMask := wm.asBits.asUInt
      tr.writeData := wd.asBits.asUInt
      val anyDualAuxWr = dualAuxWrValid.map(v => (state === SBeatStream.U(6)) & balancedOr(v)).getOrElse(false.B)
      tr.auxWriteTag := anyDualAuxWr.?(streamWriteTag,
        isLsuAux.?(lsuDisp.disp.tag, isPermSt.?(permDisp.disp.tag,
          (state === SBeatStream.U(6)).?(streamWriteTag, disp.tag))))
      tr.auxWriteValid := av.asBits.asUInt
      tr.auxWriteAddr := aa.asBits.asUInt
      tr.auxWriteMask := am.asBits.asUInt
      tr.auxWriteData := ad.asBits.asUInt
    }

private[a1] object DitDahA1VectorTopEngines:
  import DitDahA1VectorTop.*

  private def extensionSource(flat: Referable[Bits], lanes: Int, lane: Int,
      beat: Referable[UInt], shift: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val choices = (0 to 3).map { sh =>
      val width = 64 >> sh
      if sh == 0 then flat.bits(lane * 64 + 63, lane * 64).asUInt
      else muxTreeUInt(beat.asBits.bits(sh - 1, 0).asUInt, (0 until (1 << sh)).map { part =>
        val lo = (part * lanes + lane) * width
        (0.B(64 - width) ## flat.bits(lo + width - 1, lo)).asUInt
      })
    }
    muxTreeUInt(shift, choices)

  def connectLaneSequencer(
      parameter: DitDahA1Parameter,
      flush: Referable[Bool],
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      intUnits: Seq[Instance[DitDahA1VectorIntIO, DitDahA1UnitProbe]],
      fpUnits: Seq[Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe]], fp: Referable[Bool],
      fpOp: Reg[UInt], fpScalarVf: Reg[Bool], fpScalar: Referable[UInt], fpFlags: Reg[UInt],
      stdCommitFpPulses: ArrayBuffer[Referable[Bool]],
      state: Reg[UInt], nextStateTable: Seq[Wire[UInt]], disp: Reg[VectorDecDisp],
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
      intNeedsVdReg: Reg[Bool], intExtShiftReg: Reg[UInt], intSplatScalarReg: Referable[UInt],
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
      for p <- 0 until 4; l <- 0 until lanes do
        val port = vrfReads(l)(p)
        val want = portNeed(p) & !rdSent(p)(l)
        if p < 3 then
          port.req.valid := want
          port.req.bits.addr := portAddr(p)
          port.resp.ready := true.B
        when(want & port.req.ready) { rdSent(p)(l) := true.B }
        when(port.resp.valid) { rdData(p)(l) := port.resp.bits.data; rdGot(p)(l) := true.B }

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

      val sentDone = for p <- 0 until 4; l <- 0 until lanes yield !portNeed(p) | rdSent(p)(l)
      when(balancedAnd(sentDone)) { nextStateTable(SIntRdReq) := SIntRdWait.U(6) }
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
        val extVs2 = extensionSource(extSrcFlat, lanes, l, beatIdx, intExtShiftReg)
        val laneVs2 = intWideVs2Reg.?(wideVs2All(2 * l), extVs2)
        val laneVs2Hi = intWideVdReg.?(wideVdAll(2 * l + 1), wideVs2All(2 * l + 1))
        val laneVd = intWideVdReg.?(wideVdAll(2 * l), rdData(2)(l))

        val req = intUnits(l).io.req
        val want = !execSent(l)
        req.valid := want & !fp
        req.bits.tag := 0.U(4)
        req.bits.op := intOpReg
        req.bits.sew := cSew
        req.bits.vxrm := disp.vxrm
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
        val lo = intWidReg.?(
          muxTreeUInt(cSew, Seq(bytes(0 until 4, 2), bytes(Seq(0, 1), 4), bytes(Seq(0), 8), bytes(Seq(0), 8))),
          muxTreeUInt(cSew, Seq(bytes(0 until 8, 1), bytes(0 until 4, 2), bytes(Seq(0, 1), 4), bytes(Seq(0), 8))))
        val hi = muxTreeUInt(cSew, Seq(bytes(4 until 8, 2), bytes(Seq(2, 3), 4), bytes(Seq(1), 8), 0.U(8)))
        floating.valid := want & fp
        floating.bits.op := fpOp
        floating.bits.sew := cSew
        floating.bits.frm := disp.frm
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
        wPort.valid := want & !flush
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
        wPort.valid := want & !flush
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
        wPort.valid := want & !flush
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

  def connectBeatStream(
      parameter: DitDahA1Parameter,
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      fpUnits: Seq[Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe]],
      fpUnits2: Seq[Instance[DitDahA1VectorFpIO, DitDahA1NoProbe]],
      intUnits: Seq[Instance[DitDahA1VectorIntIO, DitDahA1UnitProbe]],
      intBeat: Referable[Bool], intOp: Reg[UInt], intSigned: Reg[Bool],
      intCarry: Reg[Bool], intExtShift: Reg[UInt], intScalar: Referable[UInt],
      intReads: Seq[Reg[Bool]], intActive: Seq[Reg[UInt]],
      running: Referable[Bool], nextStateTable: Seq[Wire[UInt]], disp: Reg[VectorDecDisp],
      SBeatStream: Int, SIdle: Int, flush: Referable[Bool],
      beatIdx: Reg[UInt], lastBeatReg: Reg[UInt], rdSent: Seq[Seq[Reg[Bool]]],
      beatV0Mask: Seq[Reg[UInt]],
      fpParActReg: Seq[Reg[UInt]], fpParBmReg: Seq[Reg[UInt]],
      sharedBeatV0: Seq[Referable[UInt]], sharedBeatAct: Seq[Referable[Bool]], v0Full: Referable[UInt],
      fpOpReg: Reg[UInt], fpScalarVfReg: Reg[Bool],
      fpRdVs1Reg: Reg[Bool], fpRdVs2Reg: Reg[Bool], fpRdVdReg: Reg[Bool],
      fpIsMergeReg: Reg[Bool], fpFlagsAcc: Reg[UInt],
      streamVs1Addr: Reg[UInt], streamVs2Addr: Reg[UInt], streamVdAddr: Reg[UInt],
      fpScalarSplat: Referable[UInt],
      cVd: Referable[UInt], cVm: Referable[Bool], cSew: Referable[UInt],
      curStreamClass: Reg[UInt], canStreamChain: Referable[Bool], nextLastBeat: Referable[UInt],
      commitQFull: Referable[Bool],
      isStreamMaskCmpReg: Reg[Bool], isStreamVidReg: Reg[Bool], curStreamRdMask32: Reg[Bits], curStreamWrRem: Reg[Bits],
      lsuWrBeatBusy: Referable[Bits], lsuRdBeatBusy: Referable[Bits],
      lsuActiveIn: Referable[Bool], laDrainActiveIn: Referable[Bool],
      olderLsuDispIn: Referable[Bool], olderLaDispIn: Referable[Bool],
      canDualFma: Referable[Bool],
      sqBusyOut: Wire[Bits], sqPreLsuBusyOut: Wire[Bits], sqEffBusyOut: Wire[Bits], sqBusyReg32: Wire[Bits], streamRdReg32: Wire[Bits],
      streamPriWrActive: Wire[Bool], streamPriFullWr: Wire[Bool], streamPriWrAddr: Wire[UInt], streamPriWrData: Seq[Wire[UInt]],
      dualAuxWrValid: Option[Seq[Wire[Bool]]], dualAuxWrAddr: Option[Wire[UInt]],
      dualAuxWrData: Option[Seq[Wire[UInt]]], dualAuxWrMask: Option[Seq[Wire[UInt]]],
      streamDualHeadOut: Option[Wire[Bool]],
      streamR1Free: Wire[Bool], streamChainFire: Wire[Bool], streamCommitValid: Wire[Bool],
      streamCommitTag: Wire[UInt], streamWriteTag: Wire[UInt], streamCommitVd: Wire[UInt],
      streamCommitSat: Wire[Bool], streamCommitFp: Wire[Bool], streamCommitFlags: Wire[UInt])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree]): Unit =
    val lanes = parameter.vectorLanes
    val dualFma = parameter.vectorFmaPipes == 2
    val vlen = parameter.vectorVlen
    val vlBits = parameter.vectorVlBits
    val groupBits = parameter.vectorGroupBeatBits
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val addrBits = parameter.vectorLaneAddrBits
    val busyBits = addrBits
    val numBusy = 1 << busyBits
    val tagBits = parameter.vectorQueueIdBits
    val streamIntMode = curStreamClass === 1.U(2)

    val operands = RegInit(false.B)
    val lastRead = RegInit(false.B)
    val satAcc = RegInit(false.B)

    // Latched beat controls between VRF read and ALU/FPU issue (allows 0-bubble instruction switch)
    val opIntOp = Reg(UInt(7))
    val opIntSigned = Reg(Bool())
    val opIntCarry = Reg(Bool())
    val opExtShift = Reg(UInt(2))
    val opIntScalar = Reg(UInt(64))
    val opIntNeedVs1 = Reg(Bool())
    val opIsMaskCmp = Reg(Bool())
    val opIsVid = Reg(Bool())
    val opBeatIdx = Reg(UInt(groupBits))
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
    val opOlderLsu = RegInit(false.B)
    val opOlderLa = RegInit(false.B)
    val opDual = Option.when(dualFma)(RegInit(false.B))
    val opWrAddr1 = Option.when(dualFma)(Reg(UInt(addrBits)))
    val opWrVreg1 = Option.when(dualFma)(Reg(UInt(5)))
    val beatV0Mask2 = Option.when(dualFma)(Seq.fill(lanes)(Reg(UInt(8))))
    val fpParActReg2 = Option.when(dualFma)(Seq.fill(lanes)(Reg(UInt(4))))
    val fpParBmReg2 = Option.when(dualFma)(Seq.fill(lanes)(Reg(UInt(8))))

    // 16-entry in-flight beat metadata FIFO + 1-bit per-address busy scoreboard
    val sqTag = Reg(Vec(16, UInt(tagBits)))
    val sqVd = Reg(Vec(16, UInt(5)))
    val sqWrAddr = Seq.fill(16)(Reg(UInt(addrBits)))
    val sqWrVreg = Seq.fill(16)(Reg(UInt(5)))
    val sqLast = Reg(Vec(16, Bool()))
    val sqMaskCmp = Reg(Vec(16, Bool()))
    val sqBeatIdx = Reg(Vec(16, UInt(groupBits)))
    val sqSew = Reg(Vec(16, UInt(2)))
    val sqOlderLsu = Seq.fill(16)(RegInit(false.B))
    val sqOlderLa = Seq.fill(16)(RegInit(false.B))
    val sqDual = Option.when(dualFma)(Reg(Vec(16, Bool())))
    val sqVid = Option.when(dualFma)(Reg(Vec(16, Bool())))
    val sqWrAddr1 = Option.when(dualFma)(Seq.fill(16)(Reg(UInt(addrBits))))
    val sqWrVreg1 = Option.when(dualFma)(Seq.fill(16)(Reg(UInt(5))))
    val sqHead = RegInit(0.U(4))
    val sqHeadTagReg = RegInit(0.U(tagBits))
    val sqWrAddrHeadReg = RegInit(0.U(addrBits))
    val sqOlderLsuHeadReg = RegInit(false.B)
    val sqOlderLaHeadReg = RegInit(false.B)
    val sqLastHeadReg = RegInit(false.B)
    val sqNotEmptyReg = RegInit(false.B)
    val sqDualHeadReg = Option.when(dualFma)(RegInit(false.B))
    val sqWrAddr1HeadReg = Option.when(dualFma)(RegInit(0.U(addrBits)))
    val sqTail = RegInit(0.U(4))
    val sqCount = RegInit(0.U(5))
    val sqHasRoomReg = RegInit(true.B)
    val sqBusy = RegInit(0.B(numBusy))
    val sqPreLsuBusy = RegInit(0.B(numBusy))
    val sqV0Count = RegInit(0.U(5))
    val sqV0BusyReg = RegInit(false.B)

    val sqLastHead = sqLastHeadReg
    val sqMaskCmpHead = sqMaskCmp.ref(sqHead)
    val sqBeatIdxHead = sqBeatIdx.ref(sqHead)
    val sqSewHead = sqSew.ref(sqHead)
    val sqDualHead = sqDualHeadReg.getOrElse(false.B)
    val sqVidHead = sqVid.map(_.ref(sqHead)).getOrElse(false.B)
    streamWriteTag := (!sqNotEmptyReg).?(disp.tag, sqHeadTagReg)
    val sqWrAddrHead = sqWrAddrHeadReg
    val sqWrVregHead = muxTreeUInt(sqHead, sqWrVreg)
    val sqWrAddr1Head = sqWrAddr1HeadReg.getOrElse(0.U(addrBits))
    val sqWrVreg1Head = sqWrVreg1.map(v => muxTreeUInt(sqHead, v)).getOrElse(0.U(5))
    val olderLsuSq = (lsuActiveIn & sqOlderLsuHeadReg) | (laDrainActiveIn & sqOlderLaHeadReg)
    val olderLsuCur = olderLsuDispIn | olderLaDispIn
    val intReady = balancedAnd(intUnits.map(_.io.req.ready))
    val fpReady = balancedAnd(fpUnits.map(_.io.req.ready))
    val secondReady = if dualFma then !opDual.get | balancedAnd(fpUnits2.map(_.io.req.ready)) else true.B
    val intValid = balancedAnd(intUnits.map(_.io.resp.valid))
    val fpValid = balancedAnd(fpUnits.map(_.io.resp.valid))
    val secondValid = if dualFma then !sqDualHead | balancedAnd(fpUnits2.map(_.io.resp.valid)) else true.B
    val complete = running & sqNotEmptyReg & !flush & !olderLsuSq & (!sqLastHead | !commitQFull) &
      streamIntMode.?(intValid, fpValid & secondValid)
    val issue = running & operands & !commitQFull & !flush & streamIntMode.?(intReady, fpReady & secondReady)

    val needed = intReads.zip(Seq(fpRdVs1Reg, fpRdVs2Reg, fpRdVdReg)).map((i, f) => intBeat.?(i, f))
    val addresses = Seq(streamVs1Addr, streamVs2Addr, streamVdAddr)
    val curWrVreg = if wordsShift == 0 then streamVdAddr else streamVdAddr.asBits.bits(addrBits - 1, wordsShift).asUInt

    val beatIdxPlus1 = (beatIdx + 1.U(groupBits)).asBits.bits(groupBits - 1, 0).asUInt
    val beatIdxPlus2 = (beatIdx + 2.U(groupBits)).asBits.bits(groupBits - 1, 0).asUInt
    val streamVs1Addr1 = (streamVs1Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
    val streamVs2Addr1 = (streamVs2Addr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
    val streamVdAddr1 = (streamVdAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
    val curWrVreg1 = if wordsShift == 0 then streamVdAddr1 else streamVdAddr1.asBits.bits(addrBits - 1, wordsShift).asUInt

    // Exact per-beat busy bitmask (pure-FF INT + fast FP clrMask bypass + LSU beat-level RAW/WAR masks)
    val vs1Key = streamVs1Addr.asBits.bits(busyBits - 1, 0).asUInt
    val vs2Key = streamVs2Addr.asBits.bits(busyBits - 1, 0).asUInt
    val vdKey = streamVdAddr.asBits.bits(busyBits - 1, 0).asUInt
    val headKey = sqWrAddrHead.asBits.bits(busyBits - 1, 0).asUInt
    val headKey1 = sqWrAddr1Head.asBits.bits(busyBits - 1, 0).asUInt
    val clrMask0 = (complete & (!sqMaskCmpHead | sqLastHead)).?((1.U(numBusy) << headKey).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
    val clrMask1 = if dualFma then (complete & sqDualHead).?((1.U(numBusy) << headKey1).asBits.bits(numBusy - 1, 0), 0.B(numBusy)) else 0.B(numBusy)
    val clrMask = clrMask0 | clrMask1
    val effBusy = sqBusy & ~clrMask
    val allBusyOut = sqBusy | curStreamWrRem
    val allPreLsuBusyOut = sqPreLsuBusy | (!olderLsuDispIn).?(curStreamWrRem, 0.B(numBusy))
    val allEffBusyOut = effBusy | curStreamWrRem
    sqBusyOut := running.?(allBusyOut, 0.B(numBusy))
    sqPreLsuBusyOut := running.?(allPreLsuBusyOut, 0.B(numBusy))
    sqEffBusyOut := running.?(allEffBusyOut, 0.B(numBusy))
    def reduceBusy32(maskN: Referable[Bits])(using Block): Referable[Bits] =
      if wordsShift == 0 then maskN
      else
        val perReg = 1 << wordsShift
        (0 until 32).reverse.map(r => balancedOr((0 until perReg).map(w => maskN.bit(r * perReg + w))).asBits).reduce(_ ## _)
    sqBusyReg32 := running.?(reduceBusy32(allBusyOut), 0.B(32))
    val exactStreamRd32 = if wordsShift == 0 then
      val remCnt = (lastBeatReg - beatIdx).asBits.bits(2.min(groupBits - 1), 0).asUInt
      val remPat = muxTreeUInt(remCnt, Seq(0x01.U(32), 0x03.U(32), 0x07.U(32), 0x0f.U(32),
        0x1f.U(32), 0x3f.U(32), 0x7f.U(32), 0xff.U(32)))
      val rVs1 = needed(0).?((remPat << streamVs1Addr).asBits.bits(31, 0), 0.B(32))
      val rVs2 = needed(1).?((remPat << streamVs2Addr).asBits.bits(31, 0), 0.B(32))
      val rVd = needed(2).?((remPat << streamVdAddr).asBits.bits(31, 0), 0.B(32))
      val rV0 = (!cVm).?(1.B(32), 0.B(32))
      rVs1 | rVs2 | rVd | rV0
    else curStreamRdMask32
    streamRdReg32 := (running & !lastRead).?(curStreamRdMask32, 0.B(32))
    val fpBypEn = !streamIntMode & complete
    def fpBypHit(k: Referable[UInt])(using Block): Referable[Bool] =
      fpBypEn & ((k === headKey) | (if dualFma then sqDualHead & (k === headKey1) else false.B))
    val lsuAllBusy = lsuWrBeatBusy | lsuRdBeatBusy
    def isRdBusy(k: Referable[UInt])(using Block): Referable[Bool] =
      (muxTreeBool(k, (0 until numBusy).map(sqBusy.bit)) & !fpBypHit(k)) |
        muxTreeBool(k, (0 until numBusy).map(lsuWrBeatBusy.bit))
    def isWrBusy(k: Referable[UInt])(using Block): Referable[Bool] =
      (muxTreeBool(k, (0 until numBusy).map(sqBusy.bit)) & !fpBypHit(k)) |
        muxTreeBool(k, (0 until numBusy).map(lsuAllBusy.bit))
    val busyVs1 = needed(0) & isRdBusy(vs1Key)
    val busyVs2 = needed(1) & isRdBusy(vs2Key)
    val busyVdRaw = isWrBusy(vdKey)
    val busyVd = (!isStreamMaskCmpReg | (beatIdx === 0.U(groupBits))) & busyVdRaw
    val lsuV0WrBusy = balancedOr((0 until (1 << wordsShift)).map(w => lsuWrBeatBusy.bit(w)))
    val hazRaw = busyVs1 | busyVs2 | busyVd | (!cVm & (sqV0BusyReg | lsuV0WrBusy))
    val sqHasRoom = sqHasRoomReg
    val fastGenElig = (wordsShift == 0).B & (curStreamClass === 1.U(2)) & (intOp === VectorIntOp.Mv.U(7)) &
      !isStreamMaskCmpReg & !needed(0) & !needed(1) & !needed(2) & cVm
    val useFg = fastGenElig & !sqNotEmptyReg
    val fgHaz = muxTreeBool(vdKey, (0 until numBusy).map((lsuWrBeatBusy | lsuRdBeatBusy).bit))
    val fastGenActive = running & !flush & fastGenElig & !lastRead & !operands &
      !sqNotEmptyReg & !fgHaz & !olderLsuCur & !commitQFull
    streamDualHeadOut.foreach(_ := (sqNotEmptyReg & sqDualHead & !olderLsuSq) | fastGenActive)
    val reading = !lastRead & (!operands | issue) & !hazRaw & sqHasRoom & !fastGenElig
    streamR1Free := running & lastRead & !operands
    DitDahA1VectorFormal.vectorTopStreamPreLsu(parameter, numBusy, olderLsuDispIn, sqPreLsuBusyOut, sqPreLsuBusy)

    when(!running | flush) {
      satAcc := false.B
      operands := false.B
      lastRead := false.B
      opOlderLsu := false.B
      opOlderLa := false.B
      opDual.foreach(_ := false.B)
      sqHead := 0.U(4)
      sqHeadTagReg := 0.U(tagBits)
      sqWrAddrHeadReg := 0.U(addrBits)
      sqOlderLsuHeadReg := false.B
      sqOlderLaHeadReg := false.B
      sqLastHeadReg := false.B
      sqNotEmptyReg := false.B
      for i <- 0 until 16 do
        sqOlderLsu(i) := false.B
        sqOlderLa(i) := false.B
      sqDualHeadReg.foreach(_ := false.B)
      sqWrAddr1HeadReg.foreach(_ := 0.U(addrBits))
      sqTail := 0.U(4)
      sqCount := 0.U(5)
      sqHasRoomReg := true.B
      sqBusy := 0.B(numBusy)
      sqPreLsuBusy := 0.B(numBusy)
      sqV0Count := 0.U(5)
      sqV0BusyReg := false.B
    }.otherwise {
      if wordsShift == 0 then
        when(!lastRead & !isStreamMaskCmpReg) { curStreamRdMask32 := exactStreamRd32 }
      def vrfBank(addr: Referable[UInt])(using Block): Referable[Bits] =
        val b4 = (0.B(1) ## addr.asBits.bit(4).asBits).asUInt
        (addr.asBits.bits(1, 0).asUInt + addr.asBits.bits(3, 2).asUInt + b4).asBits.bits(1, 0)
      val b0 = vrfBank(streamVs1Addr)
      val b1 = vrfBank(streamVs2Addr)
      val b2 = vrfBank(streamVdAddr)
      val reqP = (0 until 3).map(p => needed(p) & !rdSent(p)(0))
      val g1 = !(reqP(0) & (b0 === b1)) | (streamVs1Addr === streamVs2Addr)
      val g2 = if dualFma then true.B else
        val g2From1 = !(reqP(1) & (b1 === b2)) | (streamVs2Addr === streamVdAddr)
        (reqP(0) & (b0 === b2)).?(streamVs1Addr === streamVdAddr, g2From1)
      val grantP = Seq(true.B, g1, g2)
      val allBanksFree = (!reqP(1) | g1) & (!reqP(2) | g2)

      val sharedBeatAct1 = Option.when(dualFma)(computeBeatActive(lanes, vlBits, groupBits, beatIdxPlus1, cSew, disp.vl))
      val sharedBeatV0_1 = Option.when(dualFma)(extractBeatMask(vlen, lanes, v0Full, beatIdxPlus1, cSew, groupBits))
      val beat1LastActOpt = Option.when(dualFma)(muxTreeBool(cSew, Seq(
        sharedBeatAct1.get(lanes * 8 - 1), sharedBeatAct1.get(lanes * 4 - 1),
        sharedBeatAct1.get(lanes * 2 - 1), sharedBeatAct1.get(lanes - 1))))
      val (doDual, fastGenDual) = if dualFma then
        val vs1Key1 = streamVs1Addr1.asBits.bits(busyBits - 1, 0).asUInt
        val vs2Key1 = streamVs2Addr1.asBits.bits(busyBits - 1, 0).asUInt
        val vdKey1 = streamVdAddr1.asBits.bits(busyBits - 1, 0).asUInt
        val busy1 = (needed(0) & isRdBusy(vs1Key1)) |
          (needed(1) & isRdBusy(vs2Key1)) |
          isWrBusy(vdKey1)
        val intraHaz = (needed(0) & (streamVs1Addr1 === streamVdAddr)) |
          (needed(1) & (streamVs2Addr1 === streamVdAddr)) | (streamVdAddr1 === streamVdAddr)
        val b0_1 = vrfBank(streamVs1Addr1)
        val b1_1 = vrfBank(streamVs2Addr1)
        val copyAFree = !needed(0) | !needed(1) | (
          ((b0 =/= b1) | (streamVs1Addr === streamVs2Addr)) &
          ((b0 =/= b1_1) | (streamVs1Addr === streamVs2Addr1)) &
          ((b1 =/= b0_1) | (streamVs2Addr === streamVs1Addr1)) &
          ((b0_1 =/= b1_1) | (streamVs1Addr1 === streamVs2Addr1)))
        val rdSentAny = rdSent(0)(0) | rdSent(1)(0) | rdSent(2)(0)
        val fpDualOk = canDualFma & (curStreamClass === 0.U(2)) & (beatIdx < lastBeatReg) & !busy1 & !intraHaz & !rdSentAny & copyAFree
        val fgDual = fastGenActive & canDualFma & (beatIdx < lastBeatReg) & !busy1 & !intraHaz & beat1LastActOpt.get
        (fpDualOk, fgDual)
      else (false.B, false.B)

      val addresses1 = Seq(streamVs1Addr1, streamVs2Addr1, streamVdAddr1)
      for l <- 0 until lanes; p <- 0 until 3 do
        val port = vrf.io.lanes(l).read(p)
        port.req.bits.addr := addresses(p)
        port.req.valid := reading & reqP(p)
        port.resp.ready := issue | flush
        if dualFma then
          val port2 = vrf.io.lanes(l).read2.get(p)
          port2.req.bits.addr := addresses1(p)
          port2.req.valid := reading & doDual & needed(p)
          port2.resp.ready := issue | flush
      for p <- 0 until 3 do
        when(reading & reqP(p) & grantP(p)) { rdSent(p)(0) := true.B }

      val readFire = reading & allBanksFree
      val setMask0 = readFire.?((1.U(numBusy) << vdKey).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
      val setMask1 = if dualFma then
        val vdKey1 = streamVdAddr1.asBits.bits(busyBits - 1, 0).asUInt
        (readFire & doDual).?((1.U(numBusy) << vdKey1).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
      else 0.B(numBusy)
      val nextSqBusy = effBusy | setMask0 | setMask1
      sqBusy := nextSqBusy
      val preClrMask = (!sqOlderLsuHeadReg).?(clrMask, 0.B(numBusy))
      val preSetMask = (!olderLsuDispIn).?(setMask0 | setMask1, 0.B(numBusy))
      sqPreLsuBusy := (!lsuActiveIn).?(nextSqBusy, (sqPreLsuBusy & ~preClrMask) | preSetMask)
      val incV0_0 = readFire & (curWrVreg === 0.U(5))
      val incV0_1 = if dualFma then readFire & doDual & (curWrVreg1 === 0.U(5)) else false.B
      val decV0_0 = complete & (sqWrVregHead === 0.U(5))
      val decV0_1 = if dualFma then complete & sqDualHead & (sqWrVreg1Head === 0.U(5)) else false.B
      val incV0Amt = (incV0_0 & incV0_1).?(2.U(5), (incV0_0 | incV0_1).?(1.U(5), 0.U(5)))
      val decV0Amt = (decV0_0 & decV0_1).?(2.U(5), (decV0_0 | decV0_1).?(1.U(5), 0.U(5)))
      val nextSqV0Count = ((sqV0Count + incV0Amt) - decV0Amt).asBits.bits(4, 0).asUInt
      sqV0Count := nextSqV0Count
      sqV0BusyReg := nextSqV0Count =/= 0.U(5)

      when(issue) {
        operands := false.B
        sqTag.ref(sqTail) := opTag
        sqVd.ref(sqTail) := opVd
        sqLast.ref(sqTail) := opLast
        sqMaskCmp.ref(sqTail) := opIsMaskCmp
        sqBeatIdx.ref(sqTail) := opBeatIdx
        sqSew.ref(sqTail) := opSew
        sqDual.foreach(_.ref(sqTail) := opDual.get)
        sqVid.foreach(_.ref(sqTail) := opIsVid)
        for i <- 0 until 16 do
          when(sqTail === i.U(4)) {
            sqWrAddr(i) := opWrAddr
            sqWrVreg(i) := opWrVreg
            sqOlderLsu(i) := opOlderLsu & lsuActiveIn
            sqOlderLa(i) := opOlderLa & laDrainActiveIn
            sqWrAddr1.foreach(_(i) := opWrAddr1.get)
            sqWrVreg1.foreach(_(i) := opWrVreg1.get)
          }
        sqTail := (sqTail + 1.U(4)).asBits.bits(3, 0).asUInt
      }
      when(!lsuActiveIn) {
        opOlderLsu := false.B
        for i <- 0 until 16 do sqOlderLsu(i) := false.B
      }
      when(!laDrainActiveIn) {
        opOlderLa := false.B
        for i <- 0 until 16 do sqOlderLa(i) := false.B
      }
      val beatDone = if dualFma then doDual.?(beatIdxPlus1 === lastBeatReg, beatIdx === lastBeatReg) else (beatIdx === lastBeatReg)
      when(readFire) {
        operands := true.B
        opOlderLsu := olderLsuDispIn
        opOlderLa := olderLaDispIn
        opIntOp := intOp
        opIntSigned := intSigned
        opIntCarry := intCarry
        opExtShift := intExtShift
        opIntScalar := intScalar
        opIntNeedVs1 := intReads.head
        opIsMaskCmp := isStreamMaskCmpReg
        opIsVid := isStreamVidReg
        opBeatIdx := beatIdx
        opFpOp := fpOpReg
        opFpScalarVf := fpScalarVfReg
        opFpScalarSplat := fpScalarSplat
        opFpIsMerge := fpIsMergeReg
        opSew := cSew
        opFrm := disp.frm
        opVm := cVm
        opTag := disp.tag
        opVd := cVd
        opWrAddr := streamVdAddr
        opWrVreg := curWrVreg
        opLast := beatDone
        opDual.foreach(_ := doDual)
        opWrAddr1.foreach(_ := streamVdAddr1)
        opWrVreg1.foreach(_ := curWrVreg1)
        for l <- 0 until lanes; p <- 0 until 3 do rdSent(p)(l) := false.B
        when(beatDone) {
          when(canStreamChain) {
            streamChainFire := true.B
            beatIdx := 0.U(groupBits)
            lastBeatReg := nextLastBeat
            lastRead := false.B
          }.otherwise {
            lastRead := true.B
            curStreamWrRem := 0.B(numBusy)
          }
        }.otherwise {
          val stepAddr = if dualFma then doDual.?(2.U(addrBits), 1.U(addrBits)) else 1.U(addrBits)
          beatIdx := (if dualFma then doDual.?(beatIdxPlus2, beatIdxPlus1) else beatIdxPlus1)
          streamVs1Addr := (streamVs1Addr + stepAddr).asBits.bits(addrBits - 1, 0).asUInt
          val extAdvance = muxTreeBool(intExtShift, Seq(true.B, beatIdx.asBits.bit(0),
            beatIdx.asBits.bits(1, 0) === 3.B(2), beatIdx.asBits.bits(2, 0) === 7.B(3)))
          when(!streamIntMode | extAdvance) {
            streamVs2Addr := (streamVs2Addr + stepAddr).asBits.bits(addrBits - 1, 0).asUInt
          }
          when(!isStreamMaskCmpReg) {
            streamVdAddr := (streamVdAddr + stepAddr).asBits.bits(addrBits - 1, 0).asUInt
            curStreamWrRem := curStreamWrRem & ~(setMask0 | setMask1)
          }
        }
      }
      when(reading) {
        for l <- 0 until lanes do
          val is16 = cSew === 1.U(2)
          val is32 = cSew === 2.U(2)
          val mask = sharedBeatV0(l).asBits
          val act0 = (is16.?(sharedBeatAct(4*l), is32.?(sharedBeatAct(2*l), sharedBeatAct(l)))) & (fpIsMergeReg | cVm | mask.bit(0))
          val act1 = (is16.?(sharedBeatAct(4*l+1), is32 & sharedBeatAct(2*l+1))) & (fpIsMergeReg | cVm | mask.bit(1))
          val act2 = is16 & sharedBeatAct(4*l+2) & (fpIsMergeReg | cVm | mask.bit(2))
          val act3 = is16 & sharedBeatAct(4*l+3) & (fpIsMergeReg | cVm | mask.bit(3))
          val active: Seq[Referable[Bits]] = (0 until 8).reverse.map { e =>
            muxTreeBool(cSew, Seq(sharedBeatAct(l * 8 + e),
              if e < 4 then sharedBeatAct(l * 4 + e) else false.B,
              if e < 2 then sharedBeatAct(l * 2 + e) else false.B,
              if e == 0 then sharedBeatAct(l) else false.B)).asBits
          }
          intActive(l) := active.reduce(_ ## _).asUInt
          beatV0Mask(l) := sharedBeatV0(l)
          fpParActReg(l) := (act3.asBits ## act2.asBits ## act1.asBits ## act0.asBits).asUInt
          val bm16 = (act3.?(3.B(2), 0.B(2)) ## act2.?(3.B(2), 0.B(2)) ## act1.?(3.B(2), 0.B(2)) ## act0.?(3.B(2), 0.B(2))).asUInt
          val bm32 = (act1.?(15.B(4), 0.B(4)) ## act0.?(15.B(4), 0.B(4))).asUInt
          fpParBmReg(l) := is16.?(bm16, is32.?(bm32, act0.?(255.U(8), 0.U(8))))
          if dualFma then
            val m1 = sharedBeatV0_1.get(l).asBits
            val sa1 = sharedBeatAct1.get
            val a10 = (is16.?(sa1(4*l), is32.?(sa1(2*l), sa1(l)))) & (fpIsMergeReg | cVm | m1.bit(0))
            val a11 = (is16.?(sa1(4*l+1), is32 & sa1(2*l+1))) & (fpIsMergeReg | cVm | m1.bit(1))
            val a12 = is16 & sa1(4*l+2) & (fpIsMergeReg | cVm | m1.bit(2))
            val a13 = is16 & sa1(4*l+3) & (fpIsMergeReg | cVm | m1.bit(3))
            beatV0Mask2.get(l) := sharedBeatV0_1.get(l)
            fpParActReg2.get(l) := (a13.asBits ## a12.asBits ## a11.asBits ## a10.asBits).asUInt
            val bm1_16 = (a13.?(3.B(2), 0.B(2)) ## a12.?(3.B(2), 0.B(2)) ## a11.?(3.B(2), 0.B(2)) ## a10.?(3.B(2), 0.B(2))).asUInt
            val bm1_32 = (a11.?(15.B(4), 0.B(4)) ## a10.?(15.B(4), 0.B(4))).asUInt
            fpParBmReg2.get(l) := is16.?(bm1_16, is32.?(bm1_32, a10.?(255.U(8), 0.U(8))))
      }

      // Streaming mask-compare bit packing across all 8 lanes (for lanes == 8, VLEN == DLEN)
      val maskCmpPack = if lanes == 8 && wordsShift == 0 then
        val mRes = (0 until lanes).map(l => intUnits(l).io.resp.bits.maskResult.asBits)
        val r0 = mRes.reverse.map(_.bits(7, 0)).reduce(_ ## _)
        val r1 = mRes.reverse.map(_.bits(3, 0)).reduce(_ ## _)
        val r2 = mRes.reverse.map(_.bits(1, 0)).reduce(_ ## _)
        val r3 = mRes.reverse.map(_.bit(0).asBits).reduce(_ ## _)
        val d0 = r0.asUInt
        val d1 = (r1 ## r1).asUInt
        val d2 = (r2 ## r2 ## r2 ## r2).asUInt
        val d3 = (r3 ## r3 ## r3 ## r3 ## r3 ## r3 ## r3 ## r3).asUInt
        val mData = muxTreeUInt(sqSewHead, Seq(d0, d1, d2, d3))
        val bExt = (0.B(6 - groupBits.min(6)) ## sqBeatIdxHead.asBits.bits(groupBits.min(6) - 1, 0)).asUInt
        val lane0 = bExt.asBits.bits(2, 0).asUInt
        val lane1 = bExt.asBits.bits(3, 1).asUInt
        val lane2 = bExt.asBits.bits(4, 2).asUInt
        val lane3 = bExt.asBits.bits(5, 3).asUInt
        val mLane = muxTreeUInt(sqSewHead, Seq(lane0, lane1, lane2, lane3))
        val bm0 = 0xff.U(8)
        val bm1 = bExt.asBits.bit(0).?(0xf0.U(8), 0x0f.U(8))
        val bm2 = muxTreeUInt(bExt.asBits.bits(1, 0).asUInt, Seq(0x03.U(8), 0x0c.U(8), 0x30.U(8), 0xc0.U(8)))
        val bm3 = (1.U(8) << bExt.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
        val mMask = muxTreeUInt(sqSewHead, Seq(bm0, bm1, bm2, bm3))
        val wOff = if wordsShift == 0 then 0.U(addrBits)
          else
            val shOff = muxTreeUInt(sqSewHead, Seq(
              (0.B(addrBits - (groupBits - 3).max(1)) ## (if groupBits > 3 then sqBeatIdxHead.asBits.bits(groupBits - 1, 3) else 0.B(1))).asUInt,
              (0.B(addrBits - (groupBits - 4).max(1)) ## (if groupBits > 4 then sqBeatIdxHead.asBits.bits(groupBits - 1, 4) else 0.B(1))).asUInt,
              (0.B(addrBits - (groupBits - 5).max(1)) ## (if groupBits > 5 then sqBeatIdxHead.asBits.bits(groupBits - 1, 5) else 0.B(1))).asUInt,
              0.U(addrBits)))
            shOff
        val mAddr = (sqWrAddrHead + wOff).asBits.bits(addrBits - 1, 0).asUInt
        Some((mLane, mAddr, mData, mMask))
      else None

      val lanesShiftLocal = Integer.numberOfTrailingZeros(lanes)
      def makeVidWord(bIdx: Referable[UInt], l: Int, sewVal: Referable[UInt]): Referable[UInt] =
        val bExt64 = (0.B(64 - groupBits) ## bIdx.asBits).asUInt
        val lIdx64 = if lanes == 1 then bExt64 else ((bExt64.asBits.bits(63 - lanesShiftLocal, 0) ## l.U(lanesShiftLocal).asBits)).asUInt
        val vid8 = (0 until 8).reverse.map(e => ((lIdx64.asBits.bits(4, 0) ## e.U(3).asBits)).asUInt.asBits).reduce(_ ## _).asUInt
        val vid16 = (0 until 4).reverse.map(e => ((lIdx64.asBits.bits(13, 0) ## e.U(2).asBits)).asUInt.asBits).reduce(_ ## _).asUInt
        val vid32 = (0 until 2).reverse.map(e => ((lIdx64.asBits.bits(30, 0) ## e.U(1).asBits)).asUInt.asBits).reduce(_ ## _).asUInt
        muxTreeUInt(sewVal, Seq(vid8, vid16, vid32, lIdx64))
      val sqBeatIdx1Head = (sqBeatIdxHead + 1.U(groupBits)).asBits.bits(groupBits - 1, 0).asUInt
      def fgLaneMask(l: Int)(using Block): Referable[UInt] =
        val m0s: Seq[Referable[Bits]] = (0 until 8).reverse.map(e => sharedBeatAct(l * 8 + e).asBits)
        val m1s: Seq[Referable[Bits]] = (0 until 4).reverse.map { e => val b = sharedBeatAct(l * 4 + e).asBits; b ## b }
        val m2s: Seq[Referable[Bits]] = (0 until 2).reverse.map { e => val b = sharedBeatAct(l * 2 + e).asBits; b ## b ## b ## b }
        val m0 = m0s.reduce(_ ## _).asUInt
        val m1 = m1s.reduce(_ ## _).asUInt
        val m2 = m2s.reduce(_ ## _).asUInt
        val m3 = sharedBeatAct(l).?(0xff.U(8), 0.U(8))
        muxTreeUInt(cSew, Seq(m0, m1, m2, m3))
      val fgMasks = (0 until lanes).map(fgLaneMask)
      val extSrcFlat = (0 until lanes).reverse.map(l => vrf.io.lanes(l).read(1).resp.bits.data.asBits).reduce(_ ## _)
      streamPriWrActive := (complete | fastGenActive) & !flush
      streamPriFullWr := complete & streamIntMode & !sqMaskCmpHead &
        balancedAnd((0 until lanes).map(l => intUnits(l).io.resp.bits.byteMask === 0xff.U(8))) & !flush
      streamPriWrAddr := sqNotEmptyReg.?(sqWrAddrHead, streamVdAddr)
      dualAuxWrAddr.foreach(_ := useFg.?(streamVdAddr1, sqWrAddr1Head))
      for l <- 0 until lanes do
        val lane = vrf.io.lanes(l)
        val u = fpUnits(l).io
        val integer = intUnits(l).io
        val vidWord = makeVidWord(opBeatIdx, l, opSew)
        val fgData0 = isStreamVidReg.?(makeVidWord(beatIdx, l, cSew), intScalar)
        integer.req.valid := issue & streamIntMode & !flush
        integer.req.bits.op := opIntOp
        integer.req.bits.signed := opIntSigned
        integer.req.bits.sew := opSew
        integer.req.bits.vs1 := opIsVid.?(vidWord, opIntNeedVs1.?(lane.read(0).resp.bits.data, opIntScalar))
        integer.req.bits.vs2 := extensionSource(extSrcFlat, lanes, l, opBeatIdx, opExtShift)
        integer.req.bits.vd := lane.read(2).resp.bits.data
        integer.req.bits.masked := !opVm
        integer.req.bits.carryMask := opIntCarry
        integer.req.bits.mask := beatV0Mask(l)
        integer.req.bits.activeMask := intActive(l)
        integer.resp.ready := complete & streamIntMode
        streamPriWrData(l) := integer.resp.bits.result
        u.req.valid := issue & !streamIntMode & !flush
        u.req.bits.op := opFpOp
        u.req.bits.sew := opSew
        u.req.bits.frm := opFrm
        u.req.bits.masked := opFpIsMerge
        u.req.bits.vs1 := opFpScalarVf.?(opFpScalarSplat, lane.read(0).resp.bits.data)
        u.req.bits.vs2 := lane.read(1).resp.bits.data
        u.req.bits.vd := lane.read(2).resp.bits.data
        u.req.bits.mask := beatV0Mask(l).asBits.bits(3, 0).asUInt
        u.req.bits.elemActive := fpParActReg(l)
        u.req.bits.byteMask := fpParBmReg(l)
        u.resp.ready := complete & !streamIntMode
        val baseMask = streamIntMode.?(integer.resp.bits.byteMask, u.resp.bits.byteMask)
        val baseData = streamIntMode.?(integer.resp.bits.result, u.resp.bits.result)
        maskCmpPack match
          case Some((mLane, mAddr, mData, mMask)) =>
            val laneHit = (mLane === l.U(3)) & intUnits(0).io.resp.bits.byteMask.asBits.bit(0)
            val normMask = (streamIntMode & sqMaskCmpHead).?(laneHit.?(mMask, 0.U(8)), baseMask)
            val normAddr = (streamIntMode & sqMaskCmpHead).?(mAddr, sqWrAddrHead)
            val normData = (streamIntMode & sqMaskCmpHead).?(mData, baseData)
            val wrMask = useFg.?(fgMasks(l), normMask)
            lane.write.req.valid := (complete | fastGenActive) & !flush
            lane.write.req.bits.addr := useFg.?(streamVdAddr, normAddr)
            lane.write.req.bits.data := useFg.?(fgData0, normData)
            lane.write.req.bits.byteMask := wrMask
          case None =>
            val wrMask = useFg.?(fgMasks(l), baseMask)
            lane.write.req.valid := (complete | fastGenActive) & !flush
            lane.write.req.bits.addr := useFg.?(streamVdAddr, sqWrAddrHead)
            lane.write.req.bits.data := useFg.?(fgData0, baseData)
            lane.write.req.bits.byteMask := wrMask

        if dualFma then
          val u2 = fpUnits2(l).io
          val r2 = lane.read2.get
          u2.req.valid := issue & !streamIntMode & opDual.get & !flush
          u2.req.bits.op := opFpOp
          u2.req.bits.sew := opSew
          u2.req.bits.frm := opFrm
          u2.req.bits.masked := opFpIsMerge
          u2.req.bits.vs1 := opFpScalarVf.?(opFpScalarSplat, r2(0).resp.bits.data)
          u2.req.bits.vs2 := r2(1).resp.bits.data
          u2.req.bits.vd := r2(2).resp.bits.data
          u2.req.bits.mask := beatV0Mask2.get(l).asBits.bits(3, 0).asUInt
          u2.req.bits.elemActive := fpParActReg2.get(l)
          u2.req.bits.byteMask := fpParBmReg2.get(l)
          u2.resp.ready := complete & !streamIntMode & sqDualHead
          val mask2 = streamIntMode.?(integer.resp.bits.byteMask, u2.resp.bits.byteMask)
          val vidWord1 = makeVidWord(sqBeatIdx1Head, l, sqSewHead)
          val data2 = streamIntMode.?(sqVidHead.?(vidWord1, integer.resp.bits.result), u2.resp.bits.result)
          val fgData1 = isStreamVidReg.?(makeVidWord(beatIdxPlus1, l, cSew), intScalar)
          dualAuxWrValid.get(l) := ((complete & sqDualHead) | fastGenDual) & !flush
          dualAuxWrData.get(l) := useFg.?(fgData1, data2)
          dualAuxWrMask.get(l) := useFg.?(0xff.U(8), mask2)

      val fastGenLast = if dualFma then fastGenDual.?(beatIdxPlus1 === lastBeatReg, beatIdx === lastBeatReg) else (beatIdx === lastBeatReg)
      when(fastGenActive) {
        when(fastGenLast) {
          streamCommitValid := true.B
          streamCommitTag := disp.tag
          streamCommitVd := cVd
          streamCommitFp := false.B
          streamCommitFlags := 0.U(5)
          when(canStreamChain) {
            streamChainFire := true.B
            beatIdx := 0.U(groupBits)
            lastBeatReg := nextLastBeat
            lastRead := false.B
          }.otherwise {
            lastRead := true.B
            curStreamWrRem := 0.B(numBusy)
          }
        }.otherwise {
          val fgStep = if dualFma then fastGenDual.?(2.U(addrBits), 1.U(addrBits)) else 1.U(addrBits)
          beatIdx := (if dualFma then fastGenDual.?(beatIdxPlus2, beatIdxPlus1) else beatIdxPlus1)
          streamVdAddr := (streamVdAddr + fgStep).asBits.bits(addrBits - 1, 0).asUInt
          val fgClr0 = (1.U(numBusy) << vdKey).asBits.bits(numBusy - 1, 0)
          val fgClr1 = if dualFma then
            val vdKey1 = streamVdAddr1.asBits.bits(busyBits - 1, 0).asUInt
            fastGenDual.?((1.U(numBusy) << vdKey1).asBits.bits(numBusy - 1, 0), 0.B(numBusy))
          else 0.B(numBusy)
          curStreamWrRem := curStreamWrRem & ~(fgClr0 | fgClr1)
        }
      }

      val sqHeadPlus1 = (sqHead + 1.U(4)).asBits.bits(3, 0).asUInt
      when(complete) {
        val flags0 = fpUnits.map(_.io.resp.bits.fflags.asBits).reduce(_ | _)
        val flags1 = if dualFma then sqDualHead.?(fpUnits2.map(_.io.resp.bits.fflags.asBits).reduce(_ | _), 0.B(5)) else 0.B(5)
        val flags = flags0 | flags1
        val nextFlags = (fpFlagsAcc.asBits | flags).asUInt
        val nextSat = satAcc | balancedOr(intUnits.map(_.io.resp.bits.vxsat))
        satAcc := streamIntMode & !sqLastHead & nextSat
        sqHead := sqHeadPlus1
        when(sqLastHead) {
          streamCommitValid := true.B
          streamCommitTag := sqHeadTagReg
          streamCommitVd := sqVd.ref(sqHead)
          streamCommitFp := !streamIntMode
          streamCommitFlags := nextFlags
          streamCommitSat := streamIntMode & nextSat
          fpFlagsAcc := 0.U(5)
        }.otherwise {
          when(!streamIntMode) { fpFlagsAcc := nextFlags }
        }
      }
      when(issue & ((sqCount === 0.U(5)) | (complete & (sqCount === 1.U(5))))) {
        sqHeadTagReg := opTag
        sqWrAddrHeadReg := opWrAddr
        sqOlderLsuHeadReg := opOlderLsu & lsuActiveIn
        sqOlderLaHeadReg := opOlderLa & laDrainActiveIn
        sqLastHeadReg := opLast
        sqDualHeadReg.foreach(_ := opDual.get)
        sqWrAddr1HeadReg.foreach(_ := opWrAddr1.get)
      }.otherwise {
        when(complete) {
          sqHeadTagReg := sqTag.ref(sqHeadPlus1)
          sqWrAddrHeadReg := muxTreeUInt(sqHeadPlus1, sqWrAddr)
          sqOlderLsuHeadReg := muxTreeBool(sqHeadPlus1, sqOlderLsu) & lsuActiveIn
          sqOlderLaHeadReg := muxTreeBool(sqHeadPlus1, sqOlderLa) & laDrainActiveIn
          sqLastHeadReg := sqLast.ref(sqHeadPlus1)
          sqDualHeadReg.foreach(_ := sqDual.get.ref(sqHeadPlus1))
          sqWrAddr1HeadReg.foreach(_ := muxTreeUInt(sqHeadPlus1, sqWrAddr1.get))
        }.otherwise {
          when(!lsuActiveIn) {
            sqOlderLsuHeadReg := false.B
            for i <- 0 until 16 do sqOlderLsu(i) := false.B
          }
          when(!laDrainActiveIn) {
            sqOlderLaHeadReg := false.B
            for i <- 0 until 16 do sqOlderLa(i) := false.B
          }
        }
      }
      val nextSqCount = ((sqCount + issue.?(1.U(5), 0.U(5))) - complete.?(1.U(5), 0.U(5))).asBits.bits(4, 0).asUInt
      sqCount := nextSqCount
      sqNotEmptyReg := nextSqCount =/= 0.U(5)
      sqHasRoomReg := nextSqCount < 15.U(5)

      val wakeChain = lastRead & !operands & canStreamChain
      val sqEmptyAfter = (sqCount === 0.U(5)) | (complete & (sqCount === 1.U(5)))
      when(wakeChain) {
        streamChainFire := true.B
        beatIdx := 0.U(groupBits)
        lastBeatReg := nextLastBeat
        lastRead := false.B
      }.otherwise {
        when((lastRead | (fastGenActive & fastGenLast & !canStreamChain)) & !operands & sqEmptyAfter) {
          nextStateTable(SBeatStream) := SIdle.U(6)
        }
      }
    }

  def connectFpRedAndMisc(
      parameter: DitDahA1Parameter,
      fp0: Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe],
      state: Reg[UInt], nextStateTable: Seq[Wire[UInt]], disp: Reg[VectorDecDisp], commitBuf: Reg[VectorCommit],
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
      fpSlideEdgeReg: Reg[Bool], fpSlideSrcIdx: Reg[UInt],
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

    val redWordIdx = (cSew === 1.U(2)).?((0.B(2) ## fpElem.asBits.bits(vlBits - 1, 2)).asUInt,
      (cSew === 2.U(2)).?((0.B(1) ## fpElem.asBits.bits(vlBits - 1, 1)).asUInt, fpElem))
    val (redLane, redAddr) = wordToLaneAndAddr(cVs2, redWordIdx, lanes, lanesShift, wordsShift, addrBits, wordBits)
    val isRedStep = state === SRedStep.U(6)
    val redPh0Done = isRedStep & (fpRedPhase === 0.U(3)) & (fpElem >= disp.vl)
    val redPh0Cont = isRedStep & (fpRedPhase === 0.U(3)) & !(fpElem >= disp.vl)
    val redPh1Rd = isRedStep & (fpRedPhase === 1.U(3)) & fpCurMaskBit
    val redPh5Commit = isRedStep & (fpRedPhase === 5.U(3)) & fpAuxWrReady

    val redWrMask = ((cSew === 1.U(2)) & !fpWidenRedReg).?(0x03.U(8),
      (((cSew === 1.U(2)) & fpWidenRedReg) | ((cSew === 2.U(2)) & !fpWidenRedReg)).?(0x0f.U(8), 0xff.U(8)))
    auxWrSets += redPh0Done
    auxAddrWrites += ((redPh0Done, 0.U(laneBits), baseAddr0(cVd)))
    auxWrDataWrites += ((redPh0Done, fpRedAcc, redWrMask))
    auxAddrWrites += ((redPh0Cont, redLane, redAddr))
    auxRdSets += redPh1Rd
    stdCommitPulses += redPh5Commit
    stdCommitFpPulses += redPh5Commit

    when(isRedStep) {
      when(fpRedPhase === 0.U(3)) {
        when(fpElem >= disp.vl) {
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
          val elem16 = muxTreeUInt(fpElem.asBits.bits(1, 0).asUInt, Seq(
            fpAuxRdData.asBits.bits(15, 0).asUInt, fpAuxRdData.asBits.bits(31, 16).asUInt,
            fpAuxRdData.asBits.bits(47, 32).asUInt, fpAuxRdData.asBits.bits(63, 48).asUInt))
          val elem32 = fpElem.asBits.bit(0).?(fpAuxRdData.asBits.bits(63, 32), fpAuxRdData.asBits.bits(31, 0))
          fpTmp := (cSew === 1.U(2)).?((0.B(48) ## elem16.asBits).asUInt,
            (cSew === 2.U(2)).?((0.B(32) ## elem32).asUInt, fpAuxRdData))
          fpRedPhase := 4.U(3)
        }
      }
      when(fpRedPhase === 4.U(3)) {
        val u = fp0.io
        u.req.valid := true.B
        u.req.bits.op := fpOpReg
        u.req.bits.sew := cSew
        u.req.bits.frm := disp.frm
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
    val slSrcWord = (cSew === 1.U(2)).?((0.B(2) ## slideSrcElem.asBits.bits(vlBits - 1, 2)).asUInt,
      (cSew === 2.U(2)).?((0.B(1) ## slideSrcElem.asBits.bits(vlBits - 1, 1)).asUInt, slideSrcElem))
    val slDstWord = (cSew === 1.U(2)).?((0.B(2) ## fpElem.asBits.bits(vlBits - 1, 2)).asUInt,
      (cSew === 2.U(2)).?((0.B(1) ## fpElem.asBits.bits(vlBits - 1, 1)).asUInt, fpElem))
    val (slRdLane, slRdAddr) = wordToLaneAndAddr(cVs2, slSrcWord, lanes, lanesShift, wordsShift, addrBits, wordBits)
    val (slWrLane, slWrAddr) = wordToLaneAndAddr(cVd, slDstWord, lanes, lanesShift, wordsShift, addrBits, wordBits)

    val isMvSlSt = state === SMvSlide.U(6)
    val mvSfDone = isMvSlSt & !isMvFS & isMvSF & fpAuxWrReady
    val slActive = isMvSlSt & !isMvFS & !isMvSF
    val slPh0Done = slActive & (fpSlidePhase === 0.U(3)) & (fpElem >= disp.vl)
    val slPh0Rd = slActive & (fpSlidePhase === 0.U(3)) & !(fpElem >= disp.vl)
    val slWaitFire = (state === SMvSlideWait.U(6)) & fp0.io.resp.valid
    val slWrMask16 = muxTreeUInt(fpElem.asBits.bits(1, 0).asUInt, Seq(0x03.U(8), 0x0c.U(8), 0x30.U(8), 0xc0.U(8)))
    val slWrMask = fpCurMaskBit.?(
      (cSew === 1.U(2)).?(slWrMask16, (cSew === 2.U(2)).?(fpElem.asBits.bit(0).?(0xf0.U(8), 0x0f.U(8)), 0xff.U(8))),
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
            val boxed = (cSew === 1.U(2)).?((BigInt("ffffffffffff", 16).B(48) ## fpAuxRdData.asBits.bits(15, 0)).asUInt,
              (cSew === 2.U(2)).?((BigInt("ffffffff", 16).B(32) ## fpAuxRdData.asBits.bits(31, 0)).asUInt, fpAuxRdData))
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
            when(fpElem >= disp.vl) {
              nextStateTable(SMvSlide) := SCommit.U(6)
            }.otherwise {
              fpCurMaskBit := cVm | elemMaskBit
              fpSlideEdgeReg := slideIsEdge
              fpSlideSrcIdx := slideSrcElem.asBits.bits(1, 0).asUInt
              fpSlidePhase := 1.U(3)
            }
          }
          when(fpSlidePhase === 1.U(3)) {
            when(fpAuxRdReady) { fpSlidePhase := 2.U(3) }
          }
          when(fpSlidePhase === 2.U(3)) {
            when(fpAuxRdValid) {
              val e16 = muxTreeUInt(fpSlideSrcIdx, Seq(
                fpAuxRdData.asBits.bits(15, 0).asUInt, fpAuxRdData.asBits.bits(31, 16).asUInt,
                fpAuxRdData.asBits.bits(47, 32).asUInt, fpAuxRdData.asBits.bits(63, 48).asUInt)).asBits
              val e32 = fpSlideSrcIdx.asBits.bit(0).?(fpAuxRdData.asBits.bits(63, 32), fpAuxRdData.asBits.bits(31, 0))
              val srcVal = (cSew === 1.U(2)).?((e16 ## e16 ## e16 ## e16).asUInt,
                (cSew === 2.U(2)).?((e32 ## e32).asUInt, fpAuxRdData))
              fpTmp := fpSlideEdgeReg.?(fpScalarSplat, srcVal)
              fpSlidePhase := 3.U(3)
            }
          }
          when(fpSlidePhase === 3.U(3)) {
            val u = fp0.io
            u.req.valid := true.B
            u.req.bits.op := VectorFpOp.MoveBits.U(6)
            u.req.bits.sew := cSew
            u.req.bits.frm := disp.frm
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
