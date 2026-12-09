// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Parallel datapath primitives for DitDahA1VectorPerm (reductions, slides, compress, gather, mask/iota). */
object VectorPermPar:
  val AllOnes64: BigInt = (BigInt(1) << 64) - 1

  def packBits(elems: Seq[Referable[Bits]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    elems.reverse.reduce(_ ## _).asUInt

  def muxTreeUInt(sel: Referable[UInt], items: Seq[Referable[UInt]])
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

  def muxTreeBool(sel: Referable[UInt], items: Seq[Referable[Bool]])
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

  def splat64(value: Referable[UInt], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val b0 = value.asBits.bits(7, 0)
    val h0 = value.asBits.bits(15, 0)
    val w0 = value.asBits.bits(31, 0)
    val rep8 = (b0 ## b0 ## b0 ## b0 ## b0 ## b0 ## b0 ## b0).asUInt
    val rep16 = (h0 ## h0 ## h0 ## h0).asUInt
    val rep32 = (w0 ## w0).asUInt
    muxTreeUInt(sew, Seq(rep8, rep16, rep32, value))

  private def shiftRightResize(x: Referable[UInt], xBits: Int, sh: Int, outBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if sh >= xBits then 0.U(outBits)
    else
      val rem = xBits - sh
      if rem >= outBits then x.asBits.bits(sh + outBits - 1, sh).asUInt
      else (0.B(outBits - rem) ## x.asBits.bits(xBits - 1, sh)).asUInt

  def computeLastBeat(
    vl: Referable[UInt],
    sew: Referable[UInt],
    dlenByteShift: Int,
    vlBits: Int,
    groupBeatBits: Int
  )(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val vlM1 = (vl - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
    val b8 = shiftRightResize(vlM1, vlBits, dlenByteShift, groupBeatBits)
    val b16 = shiftRightResize(vlM1, vlBits, dlenByteShift - 1, groupBeatBits)
    val b32 = shiftRightResize(vlM1, vlBits, dlenByteShift - 2, groupBeatBits)
    val b64 = shiftRightResize(vlM1, vlBits, dlenByteShift - 3, groupBeatBits)
    muxTreeUInt(sew, Seq(b8, b16, b32, b64))

  def extractBeatMask(
    vlen: Int,
    lanes: Int,
    maskSrc: Referable[UInt],
    beatIdx: Referable[UInt],
    sew: Referable[UInt],
    groupBeatBits: Int
  )(using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
    val nWords = vlen / 64
    val wIdxBits = Integer.numberOfTrailingZeros(nWords)
    val dlenBytes = 8 * lanes

    def selectWord(wIdx: Referable[UInt]): Referable[UInt] =
      if nWords == 1 then maskSrc
      else muxTreeUInt(wIdx, (0 until nWords).map(w => maskSrc.asBits.bits(w * 64 + 63, w * 64).asUInt))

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
        val word64 = selectWord(shiftRightResize(beatIdx, groupBeatBits, sh, wIdxBits))
        val nSlices = 64 / chunkBits
        val slices = (0 until nSlices).map(i => word64.asBits.bits((i + 1) * chunkBits - 1, i * chunkBits).asUInt)
        val sel = if sh <= groupBeatBits then beatIdx.asBits.bits(sh - 1, 0).asUInt
          else (0.B(sh - groupBeatBits) ## beatIdx.asBits).asUInt
        muxTreeUInt(sel, slices)

    val s0 = selectChunk(dlenBytes)
    val s1 = selectChunk(dlenBytes / 2)
    val s2 = selectChunk(dlenBytes / 4)
    val s3 = selectChunk(dlenBytes / 8)
    (0 until dlenBytes).map { i =>
      val b0 = s0.asBits.bit(i)
      val b1 = if i < dlenBytes / 2 then s1.asBits.bit(i) else false.B
      val b2 = if i < dlenBytes / 4 then s2.asBits.bit(i) else false.B
      val b3 = if i < dlenBytes / 8 then s3.asBits.bit(i) else false.B
      muxTreeBool(sew, Seq(b0, b1, b2, b3))
    }

  def computeBeatActive(
    lanes: Int,
    vlBits: Int,
    groupBeatBits: Int,
    beatIdx: Referable[UInt],
    sew: Referable[UInt],
    vl: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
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
    val beatLt = muxTreeBool(sew, perSew.map(_._1))
    val beatEq = muxTreeBool(sew, perSew.map(_._2))
    val vlLoMux = muxTreeUInt(sew, perSew.map(_._3))
    (0 until 8 * lanes).map(k => beatLt | (beatEq & (k.U(dlenShift) < vlLoMux)))

  def elemToByteFlags(
    elemFlags: Seq[Referable[Bool]],
    sew: Referable[UInt],
    lanes: Int
  )(using Arena, Context, Block, InstanceContext): Seq[Referable[Bool]] =
    (0 until 8 * lanes).map { b =>
      muxTreeBool(sew, Seq(elemFlags(b), elemFlags(b / 2), elemFlags(b / 4), elemFlags(b / 8)))
    }

  def byteFlagsToLaneMasks(byteFlags: Seq[Referable[Bool]], lanes: Int)
      (using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    (0 until lanes).map { l =>
      packBits((0 until 8).map(j => byteFlags(l * 8 + j).asBits))
    }

  def laneWordsToBytes(words: Seq[Referable[UInt]])
      (using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    words.flatMap(w => (0 until 8).map(j => w.asBits.bits(j * 8 + 7, j * 8).asUInt))

  def bytesToLaneWords(bytes: Seq[Referable[UInt]], lanes: Int)
      (using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    (0 until lanes).map(l => packBits((0 until 8).map(j => bytes(l * 8 + j).asBits)))

  // Segmented 64-bit Kogge-Stone adder (8-byte carry-lookahead + 3-level byte prefix).
  def segAdd64(a: Referable[UInt], b: Referable[UInt], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val ge16 = sew =/= 0.U(2)
    val ge32 = sew.asBits.bit(1)
    val is64 = sew === 3.U(2)
    val links = Seq(ge16, ge32, ge16, is64, ge16, ge32, ge16)
    val aB = a.asBits
    val bB = b.asBits
    val p0 = aB ^ bB
    val g0 = aB & bB
    val byteSum0 = (0 until 8).map { bi =>
      val x = aB.bits(bi * 8 + 7, bi * 8).asUInt
      val y = bB.bits(bi * 8 + 7, bi * 8).asUInt
      val s0 = (0.B(1) ## x.asBits).asUInt + (0.B(1) ## y.asBits).asUInt
      (s0.asBits.bits(7, 0).asUInt, s0.asBits.bit(8))
    }
    val byteSum1 = (0 until 8).map { bi =>
      val x = aB.bits(bi * 8 + 7, bi * 8).asUInt
      val y = bB.bits(bi * 8 + 7, bi * 8).asUInt
      ((0.B(1) ## x.asBits).asUInt + (0.B(1) ## y.asBits).asUInt + 1.U(9)).asBits.bits(7, 0).asUInt
    }
    var g: Seq[Referable[Bool]] = (0 until 8).map(bi => byteSum0(bi)._2)
    var p: Seq[Referable[Bool]] = (0 until 8).map(bi => byteSum0(bi)._1 === 0xff.U(8))
    // Gate carry propagation at element boundaries.
    val linkP = (0 until 8).map(bi => if bi == 0 then false.B else links(bi - 1) & p(bi))
    p = linkP
    val linkG = (0 until 8).map(bi => if bi == 7 then false.B else links(bi) & g(bi))
    g = linkG
    for d <- Seq(1, 2, 4) do
      val gPrev = g
      val pPrev = p
      g = (0 until 8).map { bi =>
        if bi >= d then gPrev(bi) | (pPrev(bi) & gPrev(bi - d)) else gPrev(bi)
      }
      p = (0 until 8).map { bi =>
        if bi >= d then pPrev(bi) & pPrev(bi - d) else pPrev(bi)
      }
    packBits((0 until 8).map { bi =>
      val cin = if bi == 0 then false.B else links(bi - 1) & g(bi - 1)
      cin.?(byteSum1(bi).asBits, byteSum0(bi)._1.asBits)
    })

  // 32-bit Kogge-Stone adder (5 prefix levels, <= 14g / 4 LUT6).
  def ksAdd32(a: Referable[UInt], b: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val aB = a.asBits
    val bB = b.asBits
    val p0 = aB ^ bB
    var p: Seq[Referable[Bool]] = (0 until 32).map(p0.bit)
    var g: Seq[Referable[Bool]] = (0 until 32).map(i => aB.bit(i) & bB.bit(i))
    for d <- Seq(1, 2, 4, 8, 16) do
      val pPrev = p
      val gPrev = g
      g = (0 until 32).map(i => if i >= d then gPrev(i) | (pPrev(i) & gPrev(i - d)) else gPrev(i))
      p = (0 until 32).map(i => if i >= d then pPrev(i) & pPrev(i - d) else pPrev(i))
    packBits((0 until 32).map(i => if i == 0 then p0.bit(0).asBits else (p0.bit(i) ^ g(i - 1)).asBits))

  private def csa3_32(x: Referable[Bits], y: Referable[Bits], z: Referable[Bits])
      (using Arena, Context, Block, InstanceContext): (Referable[Bits], Referable[Bits]) =
    val s = x ^ y ^ z
    val cy = ((x & y) | (x & z) | (y & z)).bits(30, 0) ## 0.B(1)
    (s, cy)

  // 4-input 32-bit carry-save + Kogge-Stone adder (<= 22g / 6 LUT6).
  def add4_32_ks(a: Referable[UInt], b: Referable[UInt], c: Referable[UInt], d: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val (s1, c1) = csa3_32(a.asBits, b.asBits, c.asBits)
    val (s2, c2) = csa3_32(s1, c1, d.asBits)
    ksAdd32(s2.asUInt, c2.asUInt)

  // 5-input 32-bit carry-save + Kogge-Stone adder (<= 26g / 7 LUT6).
  def add5_32_ks(a: Referable[UInt], b: Referable[UInt], c: Referable[UInt], d: Referable[UInt], e: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val (s1, c1) = csa3_32(a.asBits, b.asBits, c.asBits)
    val (s2, c2) = csa3_32(d.asBits, e.asBits, s1)
    val (s3, c3) = csa3_32(s2, c2, c1)
    ksAdd32(s3.asUInt, c3.asUInt)

  def add5_32_ks(vs: Seq[Referable[UInt]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val (s0, c0) = csa3_32(vs(0).asBits, vs(1).asBits, vs(2).asBits)
    val (s1, c1) = csa3_32(s0, vs(3).asBits, vs(4).asBits)
    val (x0, y0) = csa3_32(s1, c0, c1)
    ksAdd32(x0.asUInt, y0.asUInt)

  def add3_32_ks(a: Referable[UInt], b: Referable[UInt], c: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val (s, cy) = csa3_32(a.asBits, b.asBits, c.asBits)
    ksAdd32(s.asUInt, cy.asUInt)

  def add12_32_ks(vs: Seq[Referable[UInt]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val (s0, c0) = csa3_32(vs(0).asBits, vs(1).asBits, vs(2).asBits)
    val (s1, c1) = csa3_32(vs(3).asBits, vs(4).asBits, vs(5).asBits)
    val (s2, c2) = csa3_32(vs(6).asBits, vs(7).asBits, vs(8).asBits)
    val (s3, c3) = csa3_32(vs(9).asBits, vs(10).asBits, vs(11).asBits)
    val (a0, b0) = csa3_32(s0, c0, s1)
    val (a1, b1) = csa3_32(c1, s2, c2)
    val (a2, b2) = csa3_32(a0, b0, s3)
    val (a3, b3) = csa3_32(a1, b1, c3)
    val (x0, y0) = csa3_32(a2, b2, a3)
    val (x1, y1) = csa3_32(x0, y0, b3)
    ksAdd32(x1.asUInt, y1.asUInt)

  // Balanced 8-way 7-bit carry-save + add for single-cycle 512-bit popcount sum (<= 14g / 4 LUT6).
  def sum8x7(vals: Seq[Referable[UInt]], outBits: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val ext = vals.map(v => (0.B(outBits - 7) ## v.asBits))
    def csa(x: Referable[Bits], y: Referable[Bits], z: Referable[Bits]): (Referable[Bits], Referable[Bits]) =
      (x ^ y ^ z, ((x & y) | (x & z) | (y & z)).bits(outBits - 2, 0) ## 0.B(1))
    val (s0, c0) = csa(ext(0), ext(1), ext(2))
    val (s1, c1) = csa(ext(3), ext(4), ext(5))
    val (s2, c2) = csa(s0, c0, s1)
    val (s3, c3) = csa(c1, ext(6), ext(7))
    val (s4, c4) = csa(s2, c2, s3)
    val (s5, c5) = csa(s4, c4, c3)
    (s5.asUInt + c5.asUInt).asBits.bits(outBits - 1, 0).asUInt

  // Segmented 64-bit integer reduction operator across SEW=8/16/32/64.
  def segReduce64(op: Referable[UInt], sew: Referable[UInt], a: Referable[UInt], b: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val sum = segAdd64(a, b, sew)
    val aBytes = (0 until 8).map(i => a.asBits.bits(i * 8 + 7, i * 8).asUInt)
    val bBytes = (0 until 8).map(i => b.asBits.bits(i * 8 + 7, i * 8).asUInt)
    val eq8 = (0 until 8).map(i => aBytes(i) === bBytes(i))
    val lt8 = (0 until 8).map(i => aBytes(i) < bBytes(i))
    val eq16 = (0 until 4).map(i => eq8(2 * i + 1) & eq8(2 * i))
    val lt16 = (0 until 4).map(i => lt8(2 * i + 1) | (eq8(2 * i + 1) & lt8(2 * i)))
    val eq32 = (0 until 2).map(i => eq16(2 * i + 1) & eq16(2 * i))
    val lt32 = (0 until 2).map(i => lt16(2 * i + 1) | (eq16(2 * i + 1) & lt16(2 * i)))
    val lt64 = lt32(1) | (eq32(1) & lt32(0))
    val signed = (op === VectorPermOp.Vredmin.U(6)) | (op === VectorPermOp.Vredmax.U(6))
    val isMax = (op === VectorPermOp.Vredmaxu.U(6)) | (op === VectorPermOp.Vredmax.U(6))
    val pickA = (0 until 8).map { bi =>
      val u8 = lt8(bi)
      val u16 = lt16(bi / 2)
      val u32 = lt32(bi / 4)
      val uLt = muxTreeBool(sew, Seq(u8, u16, u32, lt64))
      val sA = muxTreeBool(sew, Seq(
        a.asBits.bit(bi * 8 + 7),
        a.asBits.bit((bi | 1) * 8 + 7),
        a.asBits.bit((bi | 3) * 8 + 7),
        a.asBits.bit(63)
      ))
      val sB = muxTreeBool(sew, Seq(
        b.asBits.bit(bi * 8 + 7),
        b.asBits.bit((bi | 1) * 8 + 7),
        b.asBits.bit((bi | 3) * 8 + 7),
        b.asBits.bit(63)
      ))
      val lt = (signed & (sA ^ sB)).?(sA, uLt)
      lt ^ isMax
    }
    val minMax = packBits((0 until 8).map(bi => pickA(bi).?(aBytes(bi).asBits, bBytes(bi).asBits)))
    val isSum = (op === VectorPermOp.Vredsum.U(6)) |
      (op === VectorPermOp.Vwredsumu.U(6)) | (op === VectorPermOp.Vwredsum.U(6))
    val isMinMax = (op >= VectorPermOp.Vredminu.U(6)) & (op <= VectorPermOp.Vredmax.U(6))
    val logic = (op === VectorPermOp.Vredand.U(6)).?(a.asBits & b.asBits,
      (op === VectorPermOp.Vredor.U(6)).?(a.asBits | b.asBits, a.asBits ^ b.asBits)).asUInt
    isSum.?(sum, isMinMax.?(minMax, logic))

  // Widen adjacent elements inside a 64-bit lane word and sum each pair at 2*SEW.
  def widenPairSum64(word: Referable[UInt], sew: Referable[UInt], signed: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    def ext(bits: Referable[Bits], toW: Int): Referable[Bits] =
      val pad = toW - bits.width
      val hi = (signed & bits.bit(bits.width - 1)).?(((BigInt(1) << pad) - 1).B(pad), 0.B(pad))
      hi ## bits
    val a8 = packBits((0 until 4).map(i => ext(word.asBits.bits(16 * i + 7, 16 * i), 16)))
    val b8 = packBits((0 until 4).map(i => ext(word.asBits.bits(16 * i + 15, 16 * i + 8), 16)))
    val a16 = packBits((0 until 2).map(i => ext(word.asBits.bits(32 * i + 15, 32 * i), 32)))
    val b16 = packBits((0 until 2).map(i => ext(word.asBits.bits(32 * i + 31, 32 * i + 16), 32)))
    val a32 = ext(word.asBits.bits(31, 0), 64).asUInt
    val b32 = ext(word.asBits.bits(63, 32), 64).asUInt
    val lhs = muxTreeUInt(sew, Seq(a8, a16, a32, word))
    val rhs = muxTreeUInt(sew, Seq(b8, b16, b32, 0.U(64)))
    val destSew = (sew + 1.U(2)).asBits.bits(1, 0).asUInt
    segAdd64(lhs, rhs, destSew)

  def identityWord64(op: Referable[UInt], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val intMax = muxTreeUInt(sew, Seq(
      BigInt("7f7f7f7f7f7f7f7f", 16).U(64),
      BigInt("7fff7fff7fff7fff", 16).U(64),
      BigInt("7fffffff7fffffff", 16).U(64),
      BigInt("7fffffffffffffff", 16).U(64)
    ))
    val intMin = muxTreeUInt(sew, Seq(
      BigInt("8080808080808080", 16).U(64),
      BigInt("8000800080008000", 16).U(64),
      BigInt("8000000080000000", 16).U(64),
      BigInt("8000000000000000", 16).U(64)
    ))
    val isAllOnes = (op === VectorPermOp.Vredand.U(6)) | (op === VectorPermOp.Vredminu.U(6))
    val isIntMax = op === VectorPermOp.Vredmin.U(6)
    val isIntMin = op === VectorPermOp.Vredmax.U(6)
    isAllOnes.?(AllOnes64.U(64), isIntMax.?(intMax, isIntMin.?(intMin, 0.U(64))))

  def maskWordWithIdentity(word: Referable[UInt], idWord: Referable[UInt], byteAct: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    packBits((0 until 8).map { j =>
      byteAct(j).?(word.asBits.bits(j * 8 + 7, j * 8), idWord.asBits.bits(j * 8 + 7, j * 8))
    })

  // Generate vid.v 64-bit lane word for (beatIdx, laneIdx) across SEW=8/16/32/64.
  def vidLaneWord(
    beatIdx: Referable[UInt],
    laneIdx: Int,
    sew: Referable[UInt],
    lanes: Int,
    groupBeatBits: Int
  )(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val beatExt = (0.B(64 - groupBeatBits) ## beatIdx.asBits).asUInt
    val w8 = packBits((0 until 8).map { j =>
      val elemLo = laneIdx * 8 + j
      val loBits = lanesShift + 3
      if loBits >= 8 then (elemLo & 0xff).U(8).asBits
      else (beatExt.asBits.bits(7 - loBits, 0) ## elemLo.U(loBits).asBits)
    })
    val w16 = packBits((0 until 4).map { j =>
      val elemLo = laneIdx * 4 + j
      val loBits = lanesShift + 2
      if loBits >= 16 then (elemLo & 0xffff).U(16).asBits
      else (beatExt.asBits.bits(15 - loBits, 0) ## elemLo.U(loBits).asBits)
    })
    val w32 = packBits((0 until 2).map { j =>
      val elemLo = laneIdx * 2 + j
      val loBits = lanesShift + 1
      if loBits >= 32 then elemLo.U(32).asBits
      else (beatExt.asBits.bits(31 - loBits, 0) ## elemLo.U(loBits).asBits)
    })
    val w64 =
      if lanesShift == 0 then beatExt
      else (beatExt.asBits.bits(63 - lanesShift, 0) ## laneIdx.U(lanesShift).asBits).asUInt
    muxTreeUInt(sew, Seq(w8, w16, w32, w64))

  // Balanced popcount of 1..8 bits returning 4-bit unsigned count (<= 2 LUT6).
  private def popSmall(bits: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if bits.isEmpty then 0.U(4)
    else
      var cur: Seq[Referable[UInt]] = bits.map(b => (0.B(3) ## b.asBits).asUInt)
      while cur.size > 1 do
        cur = cur.grouped(2).map(p =>
          if p.size == 2 then (p(0) + p(1)).asBits.bits(3, 0).asUInt else p(0)
        ).toSeq
      cur.head

  // Exclusive prefix sum of N bits (N = 8 or 64) returning per-position rank and total count.
  def prefixSumBits(bits: Seq[Referable[Bool]])
      (using Arena, Context, Block, InstanceContext): (Seq[Referable[UInt]], Referable[UInt]) =
    val n = bits.size
    val cntW = Integer.numberOfTrailingZeros(n) + 1
    if n <= 8 then
      val ranks = (0 until n).map(i => popSmall(bits.take(i)).asBits.bits(cntW - 1, 0).asUInt)
      val total = popSmall(bits).asBits.bits(cntW - 1, 0).asUInt
      (ranks, total)
    else
      // Hierarchical 8-bit group prefix sums -> 8-way group offsets (<= 5 LUT6 for 64 bits).
      val nGrp = n / 8
      val grpLocal = (0 until nGrp).map { g =>
        val slice = bits.slice(g * 8, g * 8 + 8)
        val lRanks = (0 until 8).map(i => popSmall(slice.take(i)))
        val gSum = popSmall(slice)
        (lRanks, gSum)
      }
      val grpSums = grpLocal.map(_._2)
      val grpOffs = (0 until nGrp).map { g =>
        if g == 0 then 0.U(cntW)
        else
          var acc: Seq[Referable[UInt]] = (0 until g).map(k => (0.B(cntW - 4) ## grpSums(k).asBits).asUInt)
          while acc.size > 1 do
            acc = acc.grouped(2).map(p =>
              if p.size == 2 then (p(0) + p(1)).asBits.bits(cntW - 1, 0).asUInt else p(0)
            ).toSeq
          acc.head
      }
      val total = (grpOffs.last + (0.B(cntW - 4) ## grpSums.last.asBits).asUInt).asBits.bits(cntW - 1, 0).asUInt
      val ranks = (0 until n).map { i =>
        val g = i / 8
        val j = i % 8
        (grpOffs(g) + (0.B(cntW - 4) ## grpLocal(g)._1(j).asBits).asUInt).asBits.bits(cntW - 1, 0).asUInt
      }
      (ranks, total)

  // Pack viota per-element values into lanes x 64-bit words for SEW=8/16/32/64.
  def packIotaWords(elemVals: Seq[Referable[UInt]], sew: Referable[UInt], lanes: Int, valBits: Int)
      (using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    def ext64(v: Referable[UInt]): Referable[Bits] =
      if valBits >= 64 then v.asBits.bits(63, 0) else (0.B(64 - valBits) ## v.asBits)
    def sliceW(v: Referable[UInt], w: Int): Referable[Bits] =
      if valBits >= w then v.asBits.bits(w - 1, 0) else (0.B(w - valBits) ## v.asBits)
    (0 until lanes).map { l =>
      val w8 = packBits((0 until 8).map(j => sliceW(elemVals(l * 8 + j), 8)))
      val w16 = packBits((0 until 4).map(j => sliceW(elemVals(l * 4 + j), 16)))
      val w32 = packBits((0 until 2).map(j => sliceW(elemVals(l * 2 + j), 32)))
      val w64 = ext64(elemVals(l)).asUInt
      muxTreeUInt(sew, Seq(w8, w16, w32, w64))
    }

  // Collision-free byte-level left-pack butterfly network (stages startStage until endStage).
  def leftPackStages(
    bytes: Seq[Referable[UInt]],
    valids: Seq[Referable[Bool]],
    shifts: Seq[Referable[UInt]],
    startStage: Int,
    endStage: Int
  )(using Arena, Context, Block, InstanceContext): (Seq[Referable[UInt]], Seq[Referable[Bool]], Seq[Referable[UInt]]) =
    val n = bytes.size
    var curB = bytes
    var curV = valids
    var curS = shifts
    for s <- startStage until endStage do
      val step = 1 << s
      val prevB = curB
      val prevV = curV
      val prevS = curS
      val next = (0 until n).map { p =>
        val hasRight = p + step < n
        val takeRight = if hasRight then prevV(p + step) & prevS(p + step).asBits.bit(s) else false.B
        val keepSelf = prevV(p) & !prevS(p).asBits.bit(s)
        val nb = if hasRight then takeRight.?(prevB(p + step), prevB(p)) else prevB(p)
        val nv = takeRight | keepSelf
        val ns = if hasRight then takeRight.?(prevS(p + step), prevS(p)) else prevS(p)
        (nb, nv, ns)
      }
      curB = next.map(_._1)
      curV = next.map(_._2)
      curS = next.map(_._3)
    (curB, curV, curS)

  // Shift {0, bytes} left by shift (0..B-1) bytes, returning (lo[0..B-1], hi[0..B-1]).
  def byteBarrelShiftLeft2B(bytes: Seq[Referable[UInt]], shift: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): (Seq[Referable[UInt]], Seq[Referable[UInt]]) =
    val b = bytes.size
    val nStages = Integer.numberOfTrailingZeros(b)
    var cur: Seq[Referable[UInt]] = bytes ++ Seq.fill(b)(0.U(8))
    for s <- 0 until nStages do
      val step = 1 << s
      val en = shift.asBits.bit(s)
      val prev = cur
      cur = (0 until 2 * b).map { p =>
        val src = if p >= step then prev(p - step) else 0.U(8)
        en.?(src, prev(p))
      }
    (cur.take(b), cur.drop(b))

  // Funnel right-shift of {hiBytes, loBytes} by rot (0..B-1) bytes, returning B bytes.
  def byteFunnelShift(loBytes: Seq[Referable[UInt]], hiBytes: Seq[Referable[UInt]], rot: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    val b = loBytes.size
    val nStages = Integer.numberOfTrailingZeros(b)
    var cur: Seq[Referable[UInt]] = loBytes ++ hiBytes
    for s <- 0 until nStages do
      val step = 1 << s
      val en = rot.asBits.bit(s)
      val prev = cur
      val outLen = prev.size - step
      cur = (0 until outLen).map(p => en.?(prev(p + step), prev(p)))
    cur.take(b)

  // Unified <=64-way byte crossbar across up to 4 buffered source beats.
  // Share the 4:1 SEW source-byte selection across byte-lane mod 8 (8x smaller than per-byte).
  def gatherCrossbar(
    srcBuf: Seq[Seq[Referable[UInt]]],
    sew: Referable[UInt],
    byteRelIdx: Seq[Referable[UInt]],
    byteInWin: Seq[Referable[Bool]],
    lanes: Int
  )(using Arena, Context, Block, InstanceContext): Seq[Referable[UInt]] =
    val dlenBytes = 8 * lanes
    val maxWinElems = math.max(dlenBytes, math.min(64, 4 * dlenBytes))
    val allSrcBytes: Seq[Referable[UInt]] = srcBuf.flatMap(laneWordsToBytes)
    val sharedCands: Seq[Seq[Referable[UInt]]] = (0 until 8).map { mod8 =>
      (0 until maxWinElems).map { k =>
        val c8 = if k < allSrcBytes.size then allSrcBytes(k) else 0.U(8)
        val idx16 = k * 2 + (mod8 & 1)
        val c16 = if idx16 < allSrcBytes.size then allSrcBytes(idx16) else 0.U(8)
        val idx32 = k * 4 + (mod8 & 3)
        val c32 = if idx32 < allSrcBytes.size then allSrcBytes(idx32) else 0.U(8)
        val idx64 = k * 8 + mod8
        val c64 = if idx64 < allSrcBytes.size then allSrcBytes(idx64) else 0.U(8)
        muxTreeUInt(sew, Seq(c8, c16, c32, c64))
      }
    }
    val outBytes = (0 until dlenBytes).map { b =>
      val chosen = muxTreeUInt(byteRelIdx(b), sharedCands(b & 7))
      byteInWin(b).?(chosen, 0.U(8))
    }
    bytesToLaneWords(outBytes, lanes)
