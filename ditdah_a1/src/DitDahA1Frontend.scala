// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.Block

@generator
object DitDahA1Frontend extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1FrontendIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Frontend"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateFrontend()
    val io = summon[Interface[DitDahA1FrontendIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    def balOr(xs: Seq[Referable[Bool]])(using Block): Referable[Bool] =
      if xs.isEmpty then false.B
      else
        var cur = xs
        while cur.size > 1 do
          cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
        cur.head

    def balOrBits(xs: Seq[Referable[Bits]])(using Block): Referable[Bits] =
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
      cur.head

    def bitAt(bits: Referable[Bits], n: Int, idx: Referable[UInt])(using Block): Referable[Bool] =
      val arr = Wire(Vec(n, Bool()))
      for i <- 0 until n do arr(i) := bits.bit(i)
      arr.ref(idx)

    def slice8At(bits: Referable[Bits], n: Int, blkIdx: Referable[UInt])(using Block): Referable[Bits] =
      val blocks = n / 8
      val arr = Wire(Vec(blocks, Bits(8)))
      for i <- 0 until blocks do arr(i) := bits.bits(i * 8 + 7, i * 8)
      arr.ref(blkIdx)

    def fastInc(x: Referable[UInt], bits: Int)(using Block): Referable[UInt] =
      if bits <= 8 then (x + 1.U(bits)).asBits.bits(bits - 1, 0).asUInt
      else
        val half = bits / 2
        val loBits = x.asBits.bits(half - 1, 0)
        val loInc = fastInc(loBits.asUInt, half)
        val loCarry = loBits === ((BigInt(1) << half) - 1).B(half)
        val hiBits = x.asBits.bits(bits - 1, half)
        val hiInc = fastInc(hiBits.asUInt, bits - half)
        (loCarry.?(hiInc.asBits, hiBits) ## loInc.asBits).asUInt

    def fastDec(x: Referable[UInt], bits: Int)(using Block): Referable[UInt] =
      if bits <= 8 then (x - 1.U(bits)).asBits.bits(bits - 1, 0).asUInt
      else
        val half = bits / 2
        val loBits = x.asBits.bits(half - 1, 0)
        val loDec = fastDec(loBits.asUInt, half)
        val loBorrow = loBits === 0.B(half)
        val hiBits = x.asBits.bits(bits - 1, half)
        val hiDec = fastDec(hiBits.asUInt, bits - half)
        (loBorrow.?(hiDec.asBits, hiBits) ## loDec.asBits).asUInt

    def fastAddLen(pcVal: Referable[UInt], lenVal: Referable[UInt], hi52Same: Referable[UInt], hi52Inc: Referable[UInt])(using Block) =
      val lo7 = ((0.B(1) ## pcVal.asBits.bits(5, 0)).asUInt + lenVal).asBits
      val mid6 = pcVal.asBits.bits(11, 6)
      val mid6Inc = (mid6.asUInt + 1.U(6)).asBits.bits(5, 0)
      val midCarry = lo7.bit(6) & (mid6 === 63.B(6))
      val hi = midCarry.?(hi52Inc, hi52Same)
      (hi.asBits ## lo7.bit(6).?(mid6Inc, mid6) ## lo7.bits(5, 0)).asUInt

    def fastAddOff21(pcVal: Referable[UInt], off21: Referable[Bits], hiSame: Referable[UInt], hiInc: Referable[UInt], hiDec: Referable[UInt])(using Block) =
      def add4(hi: Int, lo: Int) =
        val a = (0.B(1) ## pcVal.asBits.bits(hi, lo)).asUInt
        val b = (0.B(1) ## off21.bits(hi, lo)).asUInt
        val s0 = (a + b).asBits
        val s1 = (a + b + 1.U(5)).asBits
        (s0.bits(3, 0), s0.bit(4), s1.bits(3, 0), s1.bit(4))
      val (n0s, c1, _, _) = add4(4, 1)
      val (n1s0, n1c0, n1s1, n1c1) = add4(8, 5)
      val (n2s0, n2c0, n2s1, n2c1) = add4(12, 9)
      val (n3s0, n3c0, n3s1, n3c1) = add4(16, 13)
      val (n4s0, n4c0, n4s1, n4c1) = add4(20, 17)
      val c2 = n1c0 | (n1c1 & c1)
      val g21 = n2c0 | (n2c1 & n1c0)
      val p21 = n2c1 & n1c1
      val c3 = g21 | (p21 & c1)
      val g43 = n4c0 | (n4c1 & n3c0)
      val p43 = n4c1 & n3c1
      val c4 = n3c0 | (n3c1 & c3)
      val c5 = g43 | (p43 & c3)
      val n1s = c1.?(n1s1, n1s0)
      val n2s = c2.?(n2s1, n2s0)
      val n3s = c3.?(n3s1, n3s0)
      val n4s = c4.?(n4s1, n4s0)
      val hi = off21.bit(20).?(c5.?(hiSame, hiDec), c5.?(hiInc, hiSame))
      (hi.asBits ## n4s ## n3s ## n2s ## n1s ## n0s ## pcVal.asBits.bits(0, 0)).asUInt

    def foldBits(h: Referable[Bits], len: Int, w: Int)(using Block): Referable[Bits] =
      val chunks = (0 until len by w).map { lo =>
        val hi = math.min(lo + w - 1, len - 1)
        val slice = h.bits(hi, lo)
        val got = hi - lo + 1
        if got == w then slice else (0.B(w - got) ## slice)
      }
      var cur: Seq[Referable[Bits]] = chunks
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) ^ g(1) else g(0)).toSeq
      cur.head

    val pc = RegInit(parameter.resetVector.U(64))
    val booted = if parameter.enableExternalResetVector then RegInit(false.B) else true.B
    val requestPc = Wire(UInt(64))
    requestPc := pc
    val predictedPc = Wire(UInt(64))
    predictedPc := pc
    val tag = RegInit(0.U(8))
    val fetch = DitDahA1Fetch.instantiate(parameter)
    if parameter.pmpEntries != 0 then fetch.io.pmp.get :<= io.pmp.get
    fetch.io.clock := io.clock
    fetch.io.reset := io.reset
    fetch.io.privilege := io.privilege
    fetch.io.virtualMode.foreach(_ := io.virtualMode.get)
    fetch.io.debugMode.foreach(_ := io.debugMode.get)
    if parameter.enableTranslation then
      io.translation.get :<>= fetch.io.translation.get
      fetch.io.translationLocalReady.foreach(_ := io.translationLocalReady.get)
      fetch.io.translationLocalResponseValid.foreach(_ := io.translationLocalResponseValid.get)
    fetch.io.request.valid := booted & !io.redirect & !io.halt
    fetch.io.request.bits.pc := requestPc
    fetch.io.idlePc.foreach(_ := pc)
    fetch.io.parcelMode.foreach(_ := true.B)
    fetch.io.request.bits.tag := tag
    if parameter.iCacheBytes != 0 || parameter.wideUncachedFetch then fetch.io.invalidate.get := io.invalidate.get
    io.memory :<>= fetch.io.memory
    io.iCacheMiss.foreach(_ := fetch.io.iCacheMiss.get)
    fetch.io.fetchLine.foreach(_ := io.fetchLine.get)
    val width = parameter.issueWidth
    val words = parameter.frontendMaxPackets
    val fetchCountBits = parameter.frontendFetchCountBits
    val packetCountBits = parameter.frontendPacketCountBits
    val twoOwners = parameter.fetchWords > 1
    val wideC = twoOwners && parameter.enableC
    val fastC = parameter.enableC && parameter.iCacheBytes != 0 && !twoOwners
    val capacity = parameter.frontendCapacity
    val countBits = 32 - Integer.numberOfLeadingZeros(capacity + words)
    val queued = RegInit(0.U(countBits))
    val buffer = Reg(Vec(capacity, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    val held = RegInit(0.U(32 - Integer.numberOfLeadingZeros(width)))
    val pending = RegInit(false.B)
    val pendingPc = Reg(UInt(64))
    val pendingCount = Option.when(twoOwners)(RegInit(0.U(2)))
    val cancelTail = Option.when(twoOwners)(RegInit(false.B))
    fetch.io.cancel := (if wideC then io.redirect | cancelTail.get else io.redirect)
    fetch.io.cancelYounger.foreach(_ := (if wideC then false.B else cancelTail.get))
    val reserved = Reg(UInt(packetCountBits))
    val faultPending = RegInit(false.B)
    val carryValid = Option.when(wideC)(RegInit(false.B))
    val carryHalf = Option.when(wideC)(Reg(UInt(16)))
    val carryPc = Option.when(wideC)(Reg(UInt(64)))
    val carryTag = Option.when(wideC)(Reg(UInt(8)))
    val pipeValid = Option.when(wideC)(RegInit(false.B))
    val pipePacket = Option.when(wideC)(Reg(new FetchPacket(parameter.frontendFetchWords, hypervisor = parameter.enableHypervisorMode)))
    val pipeParcel = Option.when(wideC)(Reg(UInt(32 * parameter.fetchWords)))
    val pipePredTaken = Option.when(wideC)(RegInit(false.B))
    val pipePredPc = Option.when(wideC)(Reg(UInt(64)))
    fetch.io.allowNonIdempotent.foreach(_ := io.backendIdle.get & (queued === 0.U) & (held === 0.U) & !pipeValid.getOrElse(false.B) & !fetch.io.localOutputValid.getOrElse(fetch.io.output.valid))
    val flush = io.redirect | io.invalidate.getOrElse(false.B)

    // BPU sizing: scale cleanly with branchPredictorEntries (compact at 64 for formal, full at >=128).
    val entries = parameter.branchPredictorEntries
    val useTage = entries >= 64
    val fullBpu = entries >= 128
    val alignBits = if parameter.enableC then 1 else 2
    val bhtEntries = if useTage then (if fullBpu then 1024 else entries) else entries
    val bhtIndexBits = if bhtEntries == 0 then 0 else Integer.numberOfTrailingZeros(bhtEntries)
    val btbEntries = if useTage then (if fullBpu then 32 else 8) else entries
    val btbIndexBits = if btbEntries == 0 then 0 else Integer.numberOfTrailingZeros(btbEntries)
    val rasDepth = 16
    val ras = Option.when(useTage) {
      val stack = Reg(Vec(rasDepth, UInt(64)))
      val sp = RegInit(0.U(4))
      val cnt = RegInit(0.U(5))
      (stack, sp, cnt)
    }
    val useFbtb = twoOwners && parameter.enableBranchPrediction && useTage
    val fbtbAlignBits = alignBits
    val fbtbBlockBits = Integer.numberOfTrailingZeros(parameter.fetchWords) + 2
    val fbtbOffBits = math.max(1, fbtbBlockBits - fbtbAlignBits)
    if !parameter.enableC && parameter.issueWidth == 1 then
      require(fbtbOffBits == 1 && !useFbtb)
    val fbtbSets = if fullBpu then 128 else 32
    val fbtbIndexBits = Integer.numberOfTrailingZeros(fbtbSets)
    val fbtbTagBits = 12
    val fbtbTargetBits = 28
    val fbtb = Option.when(useFbtb) {
      val valid0 = RegInit(0.B(fbtbSets))
      val valid1 = RegInit(0.B(fbtbSets))
      val tags0 = Reg(Vec(fbtbSets, UInt(fbtbTagBits)))
      val tags1 = Reg(Vec(fbtbSets, UInt(fbtbTagBits)))
      val offs0 = Reg(Vec(fbtbSets, UInt(fbtbOffBits)))
      val offs1 = Reg(Vec(fbtbSets, UInt(fbtbOffBits)))
      val kinds0 = Reg(Vec(fbtbSets, UInt(2)))
      val kinds1 = Reg(Vec(fbtbSets, UInt(2)))
      val targets0 = Reg(Vec(fbtbSets, UInt(fbtbTargetBits)))
      val targets1 = Reg(Vec(fbtbSets, UInt(fbtbTargetBits)))
      val lru = RegInit(0.B(fbtbSets))
      val headTaken = RegInit(false.B)
      val headPc = Reg(UInt(64))
      val tailTaken = RegInit(false.B)
      val tailPc = Reg(UInt(64))
      (valid0, valid1, tags0, tags1, offs0, offs1, kinds0, kinds1, targets0, targets1, lru, headTaken, headPc, tailTaken, tailPc)
    }
    val tageEntries = if fullBpu then 256 else 64
    val tageIdxBits = Integer.numberOfTrailingZeros(tageEntries)
    val tageTagBits = 9
    val tageHistLens = Seq(8, 16, 32, 64)
    val loopEntries = if fullBpu then 32 else 8
    val loopIdxBits = Integer.numberOfTrailingZeros(loopEntries)
    val loopTagBits = 10

    case class TageTable(
      v: Reg[Bits],
      tag: Reg[Vec[UInt]],
      c2: Reg[Bits],
      c1: Reg[Bits],
      c0: Reg[Bits],
      u1: Reg[Bits],
      u0: Reg[Bits]
    )
    case class LoopPred(
      valid: Reg[Bits],
      tag: Reg[Vec[UInt]],
      past: Reg[Vec[UInt]],
      retIter: Reg[Vec[UInt]],
      specIter: Reg[Vec[UInt]],
      conf: Reg[Vec[UInt]],
      dir: Reg[Bits]
    )
    case class IttageWay1(
      valid: Reg[Bits],
      u: Reg[Bits],
      tag: Reg[Vec[UInt]],
      target: Reg[Vec[UInt]]
    )
    case class RegPredUpdate(
      valid: Reg[Bool],
      pc: Reg[UInt],
      nextPc: Reg[UInt],
      cond: Reg[Bool],
      taken: Reg[Bool],
      mispred: Reg[Bool],
      isRet: Reg[Bool],
      isCall: Reg[Bool],
      compressed: Reg[Bool],
      hist: Reg[UInt]
    )

    def tageIdx(a: Referable[UInt], h: Referable[UInt], k: Int)(using Block) =
      val hb = h.asBits
      val blk = a.asBits.bits(4 + tageIdxBits - 1, 4) ^ a.asBits.bits(4 + 2 * tageIdxBits - 1, 4 + tageIdxBits)
      (blk ^ foldBits(hb, tageHistLens(k), tageIdxBits)).asUInt

    def tageTagBase(a: Referable[UInt], h: Referable[UInt], k: Int)(using Block) =
      val hb = h.asBits
      val f1 = foldBits(hb, tageHistLens(k), tageTagBits)
      val f2 = foldBits(hb, tageHistLens(k), tageTagBits - 1) ## 0.B(1)
      a.asBits.bits(4 + tageTagBits - 1, 4) ^ f1 ^ f2

    def tageTagWithOff(base: Referable[Bits], off3: Referable[Bits])(using Block) =
      (base ^ (0.B(tageTagBits - 3) ## off3)).asUInt

    def tageTag(a: Referable[UInt], h: Referable[UInt], k: Int)(using Block) =
      tageTagWithOff(tageTagBase(a, h, k), a.asBits.bits(3, 1))

    val blkBits = if wideC then 4 else alignBits
    def btbIdxFn(a: Referable[UInt])(using Block) =
      a.asBits.bits(btbIndexBits + blkBits - 1, blkBits).asUInt

    def btbTagBase(a: Referable[UInt])(using Block) =
      a.asBits.bits(63, btbIndexBits + blkBits)

    def btbTagWithOff(base: Referable[Bits], off3: Referable[Bits])(using Block) =
      (if wideC then (base ## off3) else base).asUInt

    def btbTagFn(a: Referable[UInt])(using Block) =
      btbTagWithOff(btbTagBase(a), a.asBits.bits(3, 1))

    def ittageIdx1(a: Referable[UInt], h: Referable[UInt])(using Block) =
      (a.asBits.bits(btbIndexBits + blkBits - 1, blkBits) ^ foldBits(h.asBits, 16, btbIndexBits)).asUInt

    def ittageTag1Base(a: Referable[UInt], h: Referable[UInt])(using Block) =
      a.asBits.bits(15 + blkBits, blkBits) ^ h.asBits.bits(15, 0) ^ h.asBits.bits(31, 16)

    def ittageTag1WithOff(base: Referable[Bits], off3: Referable[Bits])(using Block) =
      (if wideC then (base ^ (0.B(13) ## off3)) else base).asUInt

    def ittageTag1(a: Referable[UInt], h: Referable[UInt])(using Block) =
      ittageTag1WithOff(ittageTag1Base(a, h), a.asBits.bits(3, 1))

    def loopIdx(a: Referable[UInt])(using Block) =
      a.asBits.bits(loopIdxBits + blkBits - 1, blkBits).asUInt

    def loopTagBase(a: Referable[UInt])(using Block) =
      a.asBits.bits(loopTagBits + loopIdxBits + blkBits - 1, loopIdxBits + blkBits)

    def loopTagWithOff(base: Referable[Bits], off3: Referable[Bits])(using Block) =
      (if wideC then (base ^ (0.B(loopTagBits - 3) ## off3)) else base).asUInt

    def loopTag(a: Referable[UInt])(using Block) =
      loopTagWithOff(loopTagBase(a), a.asBits.bits(3, 1))

    val regPredUpd = Option.when(useTage && io.prediction.isDefined)(RegPredUpdate(
      RegInit(false.B), Reg(UInt(64)), Reg(UInt(64)), Reg(Bool()), Reg(Bool()),
      Reg(Bool()), Reg(Bool()), Reg(Bool()), Reg(Bool()), Reg(UInt(64))
    ))
    val predictor = io.prediction.map { update =>
      val bhtValid = RegInit(0.B(bhtEntries))
      val bhtHigh = RegInit(0.B(bhtEntries))
      val bhtLow = RegInit(0.B(bhtEntries))
      val specGhr = RegInit(0.U(64))
      val retGhr = RegInit(0.U(64))
      val btbValid = RegInit(0.B(btbEntries))
      val tags = Reg(Vec(btbEntries, UInt(64 - alignBits - btbIndexBits)))
      val targets = Reg(Vec(btbEntries, UInt(64)))
      val btbCond = Option.when(!useTage)(Reg(Vec(btbEntries, Bool())))
      val ittage1 = Option.when(useTage)(IttageWay1(
        RegInit(0.B(btbEntries)),
        RegInit(0.B(btbEntries)),
        Reg(Vec(btbEntries, UInt(16))),
        Reg(Vec(btbEntries, UInt(64)))
      ))
      val tageTables = Option.when(useTage) {
        (0 until 4).map { _ =>
          TageTable(
            RegInit(0.B(tageEntries)),
            Reg(Vec(tageEntries, UInt(tageTagBits))),
            RegInit(0.B(tageEntries)),
            RegInit(0.B(tageEntries)),
            RegInit(0.B(tageEntries)),
            RegInit(0.B(tageEntries)),
            RegInit(0.B(tageEntries))
          )
        }
      }
      val loopPred = Option.when(useTage)(LoopPred(
        RegInit(0.B(loopEntries)),
        Reg(Vec(loopEntries, UInt(loopTagBits))),
        Reg(Vec(loopEntries, UInt(10))),
        Reg(Vec(loopEntries, UInt(10))),
        Reg(Vec(loopEntries, UInt(10))),
        Reg(Vec(loopEntries, UInt(2))),
        RegInit(0.B(loopEntries))
      ))
      val nextRetGhr = (update.history.asBits.bits(62, 0) ## update.taken.asBits).asUInt

      if useTage then
        // Register table training inputs by 1 cycle to keep Execute/LSU off all BPU write paths.
        val u = regPredUpd.get
        val updValid = u.valid
        val updPc = u.pc
        val updNextPc = u.nextPc
        val updCond = u.cond
        val updTaken = u.taken
        val updMispred = u.mispred
        val updIsRet = u.isRet
        val updHist = u.hist
        val allocFlip = RegInit(false.B)
        val ageTick = RegInit(0.U(14))
        updValid := update.valid & !update.clear & !io.invalidate.getOrElse(false.B)
        when(update.valid & !update.clear & !io.invalidate.getOrElse(false.B)) {
          updPc := update.pc
          updNextPc := update.nextPc
          updCond := update.conditional
          updTaken := update.taken
          updMispred := update.mispredicted
          updIsRet := update.isRet
          u.isCall := update.isCall
          u.compressed := update.compressed
          updHist := update.history
        }
        when(update.valid & !update.clear & update.conditional) {
          retGhr := nextRetGhr
        }
        // Loop predictor retired-state update (registered 1 cycle; synced on redirect/mispred).
        loopPred.foreach { lp =>
          val lIdx = loopIdx(updPc)
          val lTag = loopTag(updPc)
          val lMask = (1.U(loopEntries) << lIdx).asBits.bits(loopEntries - 1, 0)
          val lHit = bitAt(lp.valid, loopEntries, lIdx) & (lp.tag.ref(lIdx) === lTag)
          val lDirCur = bitAt(lp.dir, loopEntries, lIdx)
          val lRetCur = lp.retIter.ref(lIdx)
          val lPastCur = lp.past.ref(lIdx)
          val lConfCur = lp.conf.ref(lIdx)
          val lRetInc = (lRetCur === 1023.U(10)).?(lRetCur, (lRetCur + 1.U(10)).asBits.bits(9, 0).asUInt)
          val lConfInc = (lConfCur === 3.U(2)).?(lConfCur, (lConfCur + 1.U(2)).asBits.bits(1, 0).asUInt)
          val stayBody = updTaken === lDirCur
          val nextRet = stayBody.?(lRetInc, 0.U(10))
          when(updValid & !update.clear & updCond) {
            when(lHit) {
              lp.retIter.ref(lIdx) := nextRet
              when(updMispred) { lp.specIter.ref(lIdx) := nextRet }
              when(stayBody) {
                when((lPastCur =/= 0.U(10)) & (lRetInc > lPastCur)) { lp.conf.ref(lIdx) := 0.U(2) }
              }.otherwise {
                when(lPastCur === 0.U(10)) {
                  lp.past.ref(lIdx) := lRetCur
                  lp.conf.ref(lIdx) := 1.U(2)
                }.otherwise {
                  when(lRetCur === lPastCur) {
                    lp.conf.ref(lIdx) := lConfInc
                  }.otherwise {
                    lp.past.ref(lIdx) := lRetCur
                    lp.conf.ref(lIdx) := 0.U(2)
                  }
                }
              }
            }.otherwise {
              when(updMispred) {
                lp.valid := lp.valid | lMask
                lp.tag.ref(lIdx) := lTag
                lp.dir := (lp.dir & ~lMask) | (!updTaken).?(lMask, 0.B(loopEntries))
                lp.past.ref(lIdx) := 0.U(10)
                lp.retIter.ref(lIdx) := 0.U(10)
                lp.specIter.ref(lIdx) := 0.U(10)
                lp.conf.ref(lIdx) := 0.U(2)
              }
            }
          }
          when(io.redirect & !update.clear) {
            for r <- 0 until loopEntries do
              val isUpdRow = updValid & updCond & lHit & (lIdx === r.U(loopIdxBits))
              lp.specIter(r) := isUpdRow.?(nextRet, lp.retIter(r))
          }
        }

        // Base BHT + 4-table TAGE training.
        val bhtIdx = updPc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
        val bhtHit = bitAt(bhtValid, bhtEntries, bhtIdx)
        val bhtHiCur = bitAt(bhtHigh, bhtEntries, bhtIdx)
        val bhtLoCur = bitAt(bhtLow, bhtEntries, bhtIdx)
        val bhtPred = bhtHit.?(bhtHiCur, false.B)
        val bhtCnt = (bhtHiCur.asBits ## bhtLoCur.asBits).asUInt
        val bhtInc = (bhtCnt === 3.U(2)).?(bhtCnt, (bhtCnt + 1.U(2)).asBits.bits(1, 0).asUInt)
        val bhtDec = (bhtCnt === 0.U(2)).?(bhtCnt, (bhtCnt - 1.U(2)).asBits.bits(1, 0).asUInt)
        val nextBhtCnt = bhtHit.?(updTaken.?(bhtInc, bhtDec), updTaken.?(2.U(2), 1.U(2)))
        val bhtMask = (1.U(bhtEntries) << bhtIdx).asBits.bits(bhtEntries - 1, 0)

        val tabs = tageTables.get
        val tInfo = (0 until 4).map { k =>
          val t = tabs(k)
          val idx = tageIdx(updPc, updHist, k)
          val tag = tageTag(updPc, updHist, k)
          val mask = (1.U(tageEntries) << idx).asBits.bits(tageEntries - 1, 0)
          val v = bitAt(t.v, tageEntries, idx)
          val hit = v & (t.tag.ref(idx) === tag)
          val c = (bitAt(t.c2, tageEntries, idx).asBits ##
            bitAt(t.c1, tageEntries, idx).asBits ##
            bitAt(t.c0, tageEntries, idx).asBits).asUInt
          val cNext = updTaken.?((c === 7.U(3)).?(c, (c + 1.U(3)).asBits.bits(2, 0).asUInt),
            (c === 0.U(3)).?(c, (c - 1.U(3)).asBits.bits(2, 0).asUInt))
          val u = (bitAt(t.u1, tageEntries, idx).asBits ##
            bitAt(t.u0, tageEntries, idx).asBits).asUInt
          val uInc = (u === 3.U(2)).?(u, (u + 1.U(2)).asBits.bits(1, 0).asUInt)
          val uDec = (u === 0.U(2)).?(u, (u - 1.U(2)).asBits.bits(1, 0).asUInt)
          val free = !v | (u === 0.U(2))
          (idx, tag, mask, hit, c.asBits.bit(2), cNext, u, uInc, uDec, free)
        }
        val provHit = (0 until 4).map { k =>
          val noLonger = ((k + 1) until 4).foldLeft[Referable[Bool]](true.B)((acc, j) => acc & !tInfo(j)._4)
          tInfo(k)._4 & noLonger
        }
        val anyProv = provHit.reduce(_ | _)
        val provPred = (0 until 4).foldLeft[Referable[Bool]](bhtPred)((acc, k) => provHit(k).?(tInfo(k)._5, acc))
        val altPred = (0 until 4).foldLeft[Referable[Bool]](bhtPred) { (acc, k) =>
          val strictlyShorter = ((k + 1) until 4).foldLeft[Referable[Bool]](false.B)((a, j) => a | provHit(j))
          (strictlyShorter & tInfo(k)._4).?(tInfo(k)._5, acc)
        }
        val elig = (0 until 4).map { k =>
          val longerThanProv = (0 until k).foldLeft[Referable[Bool]](!anyProv)((acc, j) => acc | provHit(j))
          longerThanProv & tInfo(k)._10
        }
        val anyElig = elig.reduce(_ | _)
        val allocLo = (0 until 4).map { k =>
          val noEarlier = (0 until k).foldLeft[Referable[Bool]](true.B)((acc, j) => acc & !elig(j))
          noEarlier & elig(k)
        }
        val allocHi = (0 until 4).map { k =>
          val noLater = ((k + 1) until 4).foldLeft[Referable[Bool]](true.B)((acc, j) => acc & !elig(j))
          noLater & elig(k)
        }
        val allocSel = (0 until 4).map(k => allocFlip.?(allocHi(k), allocLo(k)))
        val doCondUpd = updValid & !update.clear & updCond
        val doAge = doCondUpd & (ageTick === 0x3fff.U(14))
        when(doCondUpd) {
          ageTick := (ageTick + 1.U(14)).asBits.bits(13, 0).asUInt
          when(updMispred) { allocFlip := !allocFlip }
          when(!anyProv) {
            bhtValid := bhtValid | bhtMask
            bhtHigh := (bhtHigh & ~bhtMask) | nextBhtCnt.asBits.bit(1).?(bhtMask, 0.B(bhtEntries))
            bhtLow := (bhtLow & ~bhtMask) | nextBhtCnt.asBits.bit(0).?(bhtMask, 0.B(bhtEntries))
          }
          for k <- 0 until 4 do
            val t = tabs(k)
            val (idx, tag, mask, _, pBit, cNext, uCur, uInc, uDec, _) = tInfo(k)
            val longerThanProv = (0 until k).foldLeft[Referable[Bool]](!anyProv)((acc, j) => acc | provHit(j))
            val doAlloc = updMispred & allocSel(k)
            val doDecay = updMispred & !anyElig & longerThanProv
            val uUpd = provHit(k) & (provPred =/= altPred)
            val uVal = (provPred === updTaken).?(uInc, uDec)
            when(doAlloc) {
              t.v := t.v | mask
              t.tag.ref(idx) := tag
              t.c2 := (t.c2 & ~mask) | updTaken.?(mask, 0.B(tageEntries))
              t.c1 := (t.c1 & ~mask) | (!updTaken).?(mask, 0.B(tageEntries))
              t.c0 := (t.c0 & ~mask) | (!updTaken).?(mask, 0.B(tageEntries))
              t.u1 := t.u1 & ~mask
              t.u0 := t.u0 & ~mask
            }.otherwise {
              when(provHit(k)) {
                t.c2 := (t.c2 & ~mask) | cNext.asBits.bit(2).?(mask, 0.B(tageEntries))
                t.c1 := (t.c1 & ~mask) | cNext.asBits.bit(1).?(mask, 0.B(tageEntries))
                t.c0 := (t.c0 & ~mask) | cNext.asBits.bit(0).?(mask, 0.B(tageEntries))
                when(uUpd) {
                  t.u1 := (t.u1 & ~mask) | uVal.asBits.bit(1).?(mask, 0.B(tageEntries))
                  t.u0 := (t.u0 & ~mask) | uVal.asBits.bit(0).?(mask, 0.B(tageEntries))
                }
              }.otherwise {
                when(doDecay) {
                  t.u1 := (t.u1 & ~mask) | uDec.asBits.bit(1).?(mask, 0.B(tageEntries))
                  t.u0 := (t.u0 & ~mask) | uDec.asBits.bit(0).?(mask, 0.B(tageEntries))
                }
              }
            }
          when(doAge) {
            for k <- 0 until 4 do tabs(k).u1 := 0.B(tageEntries)
          }
        }

        // 2-way ITTAGE indirect target training (Way 0 base + Way 1 history-tagged).
        val btbIdx = btbIdxFn(updPc)
        val btbTag = btbTagFn(updPc)
        val m0 = (1.U(btbEntries) << btbIdx).asBits.bits(btbEntries - 1, 0)
        val w0Hit = bitAt(btbValid, btbEntries, btbIdx) & (tags.ref(btbIdx) === btbTag)
        val w0Match = targets.ref(btbIdx) === updNextPc
        val it1 = ittage1.get
        val i1Idx = ittageIdx1(updPc, updHist)
        val i1Tag = ittageTag1(updPc, updHist)
        val m1 = (1.U(btbEntries) << i1Idx).asBits.bits(btbEntries - 1, 0)
        val w1V = bitAt(it1.valid, btbEntries, i1Idx)
        val w1Hit = w1V & (it1.tag.ref(i1Idx) === i1Tag)
        val w1U = bitAt(it1.u, btbEntries, i1Idx)
        val w1Match = it1.target.ref(i1Idx) === updNextPc
        when(updValid & !update.clear & !updCond) {
          when(w1Hit) {
            when(w1Match) {
              it1.u := it1.u | m1
            }.otherwise {
              it1.target.ref(i1Idx) := updNextPc
              it1.u := it1.u & ~m1
            }
          }.otherwise {
            when(w0Hit) {
              when(!w0Match) {
                when(!updIsRet) {
                  when(!w1V | !w1U) {
                    it1.valid := it1.valid | m1
                    it1.tag.ref(i1Idx) := i1Tag
                    it1.target.ref(i1Idx) := updNextPc
                    it1.u := it1.u & ~m1
                  }.otherwise {
                    it1.u := it1.u & ~m1
                    targets.ref(btbIdx) := updNextPc
                  }
                }.otherwise {
                  targets.ref(btbIdx) := updNextPc
                }
              }
            }.otherwise {
              btbValid := btbValid | m0
              tags.ref(btbIdx) := btbTag
              targets.ref(btbIdx) := updNextPc
            }
          }
        }
      else
        val bhtIdx = update.pc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
        val btbIdx = update.pc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
        val btbTag = update.pc.asBits.bits(63, btbIndexBits + alignBits).asUInt
        val bhtHit = bitAt(bhtValid, bhtEntries, bhtIdx)
        val counter = (bitAt(bhtHigh, bhtEntries, bhtIdx).asBits ## bitAt(bhtLow, bhtEntries, bhtIdx).asBits).asUInt
        val increment = (counter === 3.U(2)).?(counter, (counter + 1.U(2)).asBits.bits(1, 0).asUInt)
        val decrement = (counter === 0.U(2)).?(counter, (counter - 1.U(2)).asBits.bits(1, 0).asUInt)
        val entryMask = (1.U(bhtEntries) << bhtIdx).asBits.bits(bhtEntries - 1, 0)
        val fullHit = bhtHit &
          (tags.ref(btbIdx) === btbTag) & (btbCond.get.ref(btbIdx) === update.conditional)
        val fullNextCnt = fullHit.?(update.taken.?(increment, decrement), update.taken.?(2.U(2), 1.U(2)))
        when(update.valid & !update.clear) {
          bhtValid := bhtValid | entryMask
          bhtHigh := (bhtHigh & ~entryMask) | fullNextCnt.asBits.bit(1).?(entryMask, 0.B(bhtEntries))
          bhtLow := (bhtLow & ~entryMask) | fullNextCnt.asBits.bit(0).?(entryMask, 0.B(bhtEntries))
          tags.ref(btbIdx) := btbTag
          targets.ref(btbIdx) := update.nextPc
          btbCond.get.ref(btbIdx) := update.conditional
          when(update.conditional) { retGhr := nextRetGhr }
        }
      when(update.clear) {
        bhtValid := 0.B(bhtEntries); btbValid := 0.B(btbEntries); specGhr := 0.U(64); retGhr := 0.U(64)
        ittage1.foreach { it1 => it1.valid := 0.B(btbEntries); it1.u := 0.B(btbEntries) }
        tageTables.foreach { tabs => tabs.foreach { t => t.v := 0.B(tageEntries); t.u1 := 0.B(tageEntries); t.u0 := 0.B(tageEntries) } }
        loopPred.foreach { lp => lp.valid := 0.B(loopEntries) }
      }
      (bhtValid, bhtHigh, specGhr, retGhr, nextRetGhr, btbValid, tags, targets, ittage1, tageTables, loopPred, btbCond)
    }

    def queryTageDir(
      tabs: Seq[TageTable],
      brPc: Referable[UInt],
      h: Referable[UInt]
    )(using Block): (Referable[Bool], Referable[Bool]) =
      val hs = (0 until 4).map { k =>
        val idx = tageIdx(brPc, h, k)
        val tag = tageTag(brPc, h, k)
        val hit = bitAt(tabs(k).v, tageEntries, idx) & (tabs(k).tag.ref(idx) === tag)
        val pred = bitAt(tabs(k).c2, tageEntries, idx)
        (hit, pred)
      }
      val anyH = hs.map(_._1).reduce(_ | _)
      val pred = hs(3)._1.?(hs(3)._2, hs(2)._1.?(hs(2)._2, hs(1)._1.?(hs(1)._2, hs(0)._2)))
      (anyH, pred)

    def queryLoopDir(lp: LoopPred, brPc: Referable[UInt])(using Block): (Referable[Bool], Referable[Bool], Referable[UInt], Referable[Bool]) =
      val idx = loopIdx(brPc)
      val tag = loopTag(brPc)
      val rawHit = bitAt(lp.valid, loopEntries, idx) & (lp.tag.ref(idx) === tag) & (lp.past.ref(idx) =/= 0.U(10))
      val active = rawHit & (lp.conf.ref(idx) === 3.U(2))
      val dir = bitAt(lp.dir, loopEntries, idx)
      val exitNow = lp.specIter.ref(idx) === lp.past.ref(idx)
      (active, exitNow.?(!dir, dir), idx, rawHit)

    val queueCanReceive = if words > width then queued <= (capacity - words).U(countBits)
    else queued === 0.U
    val pipeCanRetire = pipeValid.map(_ & queueCanReceive).getOrElse(false.B)
    val fetchReady = if wideC then !flush & (!pipeValid.get | queueCanReceive)
      else !flush & (if twoOwners then queueCanReceive else true.B)
    val fetchPop = fetch.io.output.valid & fetchReady
    val returned = if wideC then !flush & pipeCanRetire else fetch.io.output.valid & fetchReady
    val localReturned = if wideC then pipeCanRetire
      else if twoOwners then fetch.io.localOutputValid.get & queueCanReceive
      else if parameter.fastFetchLocal then fetch.io.localOutputValid.get
      else returned
    val fetched = fetch.io.output.bits
    val activePc = if wideC then pipePacket.get.pc else fetched.pc
    val activeFault = if wideC then pipePacket.get.fault else fetched.fault
    val activeCount = if wideC then pipePacket.get.count.get else fetched.count.getOrElse(1.U(1))
    val nextSeqPc = if fastC then
      val nextOff13 = ((0.B(1) ## fetched.pc.asBits.bits(11, 0)).asUInt + fetched.length).asBits
      val nextHi52 = nextOff13.bit(12).?((fetched.pc.asBits.bits(63, 12).asUInt + 1.U(52)).asBits.bits(51, 0), fetched.pc.asBits.bits(63, 12))
      val nxt = (nextHi52 ## nextOff13.bits(11, 0)).asUInt
      when(localReturned) { requestPc := nxt }
      nxt
    else pc
    val incoming = Wire(Vec(words, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    val rawUnpackedCount = Wire(UInt(packetCountBits))
    val carryOut = Wire(Bool()); carryOut := false.B
    val carryOutHalf = Wire(UInt(16)); carryOutHalf := 0.U(16)
    val carryOutPc = Wire(UInt(64)); carryOutPc := 0.U(64)
    val fetchedEndPc = Wire(UInt(64)); fetchedEndPc := 0.U(64)
    val wideCUnpackedCount = Wire(UInt(packetCountBits)); wideCUnpackedCount := 0.U(packetCountBits)
    val s2Trailing16b = Wire(Bool()); s2Trailing16b := false.B

    // Raw-position wideC predecode wires (9 positions: 0=carry, 1..8=halfwords 0..7) so BPU avoids compaction.
    val wcRawValid = Option.when(wideC)(Wire(Vec(9, Bool())))
    val wcRawJump = Option.when(wideC)(Wire(Vec(9, Bool())))
    val wcRawBranch = Option.when(wideC)(Wire(Vec(9, Bool())))
    val wcRawIndirect = Option.when(wideC)(Wire(Vec(9, Bool())))
    val wcRawCall = Option.when(wideC)(Wire(Vec(9, Bool())))
    val wcRawRet = Option.when(wideC)(Wire(Vec(9, Bool())))
    val wcRawStaticDir = Option.when(wideC)(Wire(Vec(9, Bool())))
    val wcRawOff21 = Option.when(wideC)(Wire(Vec(9, Bits(21))))
    val wcRawOff3 = Option.when(wideC)(Wire(Vec(9, UInt(3))))
    val wcRawPc = Option.when(wideC)(Wire(Vec(9, UInt(64))))
    val wcRawLen = Option.when(wideC)(Wire(Vec(9, UInt(3))))
    val wcRawSlot = Option.when(wideC)(Wire(Vec(9, UInt(4))))
    val wcSlotSels = Option.when(wideC)(Wire(Vec(words, Bits(9))))
    val wcHi43 = Option.when(wideC)(Wire(UInt(43)))
    val wcHi43Inc = Option.when(wideC)(Wire(UInt(43)))
    val wcHi43Dec = Option.when(wideC)(Wire(UInt(43)))
    val wcCHi43 = Option.when(wideC)(Wire(UInt(43)))
    val wcCHi43Inc = Option.when(wideC)(Wire(UInt(43)))
    val wcCHi43Dec = Option.when(wideC)(Wire(UInt(43)))
    val wcHi52 = Option.when(wideC)(Wire(UInt(52)))
    val wcHi52Inc = Option.when(wideC)(Wire(UInt(52)))
    val wcCHi52 = Option.when(wideC)(Wire(UInt(52)))
    val wcCHi52Inc = Option.when(wideC)(Wire(UInt(52)))

    if wideC then
      val pPkt = pipePacket.get
      val parcel = pipeParcel.get
      val h = (0 until 8).map(k => parcel.asBits.bits(16 * k + 15, 16 * k).asUInt)
      val is32 = h.map(hw => hw.asBits.bits(1, 0) === 3.B(2))
      val validHalfs = ((pPkt.count.get.asBits ## 0.B(1)).asUInt - pPkt.pc.asBits.bit(1).asBits.asUInt).asBits.bits(3, 0).asUInt
      val cv = carryValid.get
      // Parallel-prefix instruction boundary scan (depth 3 MUX2 over 8 halfwords).
      val s0 = !cv
      def compose(f: (Referable[Bool], Referable[Bool]), g: (Referable[Bool], Referable[Bool])) =
        (f._1.?(g._2, g._1), f._2.?(g._2, g._1))
      val transitions = (0 until 7).map(k =>
        (true.B: Referable[Bool], !is32(k): Referable[Bool]))
      val p01 = compose(transitions(0), transitions(1))
      val p23 = compose(transitions(2), transitions(3))
      val p45 = compose(transitions(4), transitions(5))
      val q02 = compose(p01, transitions(2))
      val q03 = compose(p01, p23)
      val q04 = compose(q03, transitions(4))
      val q05 = compose(q03, p45)
      val q06 = compose(q05, transitions(6))
      val fns = Vector(transitions(0), p01, q02, q03, q04, q05, q06)
      val starts = Vector(s0) ++ fns.map(f => s0.?(f._2, f._1))
      val comp = (0 until 8).map { k =>
        if k < 7 then starts(k) & (validHalfs >= (k + 1).U(4)) & (!is32(k) | (validHalfs >= (k + 2).U(4)))
        else starts(7) & (validHalfs >= 8.U(4)) & !is32(7)
      }
      val lastIs = (0 until 8).map(k => validHalfs === (k + 1).U(4))
      carryOut := !pPkt.fault & balOr((0 until 8).map(k => lastIs(k) & starts(k) & is32(k)))
      s2Trailing16b := balOr((0 until 8).map(k => lastIs(k) & starts(k) & !is32(k)))
      carryOutHalf := balOrBits((0 until 8).map(k => lastIs(k).?(h(k).asBits, 0.B(16)))).asUInt
      val carryOutOff = (validHalfs - 1.U(4)).asBits.bits(2, 0).asUInt
      val pcBlk = pPkt.pc.asBits.bits(63, 4)
      val pcOff = pPkt.pc.asBits.bits(3, 1).asUInt
      def blkPc(off: Referable[UInt]) = (pcBlk ## off.asBits.bits(2, 0) ## 0.B(1)).asUInt
      val pktHi52 = pPkt.pc.asBits.bits(63, 12).asUInt
      val pktHi52Inc = fastInc(pktHi52, 52)
      wcHi52.get := pktHi52; wcHi52Inc.get := pktHi52Inc
      wcCHi52.get := carryPc.get.asBits.bits(63, 12).asUInt
      wcCHi52Inc.get := fastInc(carryPc.get.asBits.bits(63, 12).asUInt, 52)
      wcHi43.get := pPkt.pc.asBits.bits(63, 21).asUInt
      wcHi43Inc.get := fastInc(pPkt.pc.asBits.bits(63, 21).asUInt, 43)
      wcHi43Dec.get := fastDec(pPkt.pc.asBits.bits(63, 21).asUInt, 43)
      wcCHi43.get := carryPc.get.asBits.bits(63, 21).asUInt
      wcCHi43Inc.get := fastInc(carryPc.get.asBits.bits(63, 21).asUInt, 43)
      wcCHi43Dec.get := fastDec(carryPc.get.asBits.bits(63, 21).asUInt, 43)
      carryOutPc := blkPc((pcOff + carryOutOff).asBits.bits(2, 0).asUInt)
      fetchedEndPc := fastAddLen(pPkt.pc, (validHalfs.asBits ## 0.B(1)).asUInt, pktHi52, pktHi52Inc)
      val has0 = cv | comp(0)
      def popSum(bits: Seq[Referable[Bool]]): Referable[UInt] =
        if bits.isEmpty then 0.U(4)
        else bits.map(b => (0.B(3) ## b.asBits).asUInt).reduce((a, b) => (a + b).asBits.bits(3, 0).asUInt)
      val slotIdx = (0 until 8).map(k => if k == 0 then 0.U(4) else popSum(has0 +: (1 until k).map(comp)))
      wideCUnpackedCount := popSum(has0 +: (1 until 8).map(comp))
      rawUnpackedCount := pPkt.fault.?(1.U(packetCountBits), wideCUnpackedCount)

      // Per-halfword instruction and compact predecode.
      val slotCInsn = (h(0).asBits ## carryHalf.get.asBits).asUInt
      val rawInsn = (0 until 8).map(k =>
        if k < 7 then is32(k).?((h(k + 1).asBits ## h(k).asBits).asUInt, (0.B(16) ## h(k).asBits).asUInt)
        else (0.B(16) ## h(7).asBits).asUInt)
      val rawLen = (0 until 8).map(k => if k < 7 then is32(k).?(4.U(3), 2.U(3)) else 2.U(3))
      val rawOff = (0 until 8).map(k => (pcOff + k.U(3)).asBits.bits(2, 0).asUInt)
      val rawPc = (0 until 8).map(k => blkPc(rawOff(k)))

      def predecRaw(raw: Referable[Bits], is16: Referable[Bool]) =
        val wJump = raw.bits(6, 0) === 0x6f.B(7)
        val wBranch = (raw.bits(6, 0) === 0x63.B(7)) &
          ((raw.bits(14, 12) === 0.B(3)) | (raw.bits(14, 12) === 1.B(3)) | raw.bit(14))
        val wIndirect = (raw.bits(6, 0) === 0x67.B(7)) & (raw.bits(14, 12) === 0.B(3))
        val rd = raw.bits(11, 7).asUInt
        val rs1 = raw.bits(19, 15).asUInt
        val isLinkRd = (rd === 1.U(5)) | (rd === 5.U(5))
        val isLinkRs1 = (rs1 === 1.U(5)) | (rs1 === 5.U(5))
        val wCall = (wJump | wIndirect) & isLinkRd
        val wRet = wIndirect & !isLinkRd & isLinkRs1
        val wBranchOff21 = raw.bit(31).?(255.B(8), 0.B(8)) ## raw.bits(31, 31) ## raw.bits(7, 7) ## raw.bits(30, 25) ## raw.bits(11, 8) ## 0.B(1)
        val wJumpOff21 = raw.bits(31, 31) ## raw.bits(19, 12) ## raw.bits(20, 20) ## raw.bits(30, 21) ## 0.B(1)
        val jump = is16.?((raw.bits(1, 0) === 1.B(2)) & (raw.bits(15, 13) === 5.B(3)), wJump)
        val branch = is16.?((raw.bits(1, 0) === 1.B(2)) & ((raw.bits(15, 13) === 6.B(3)) | (raw.bits(15, 13) === 7.B(3))), wBranch)
        val cIndirect = (raw.bits(1, 0) === 2.B(2)) & (raw.bits(15, 13) === 4.B(3)) & (raw.bits(6, 2) === 0.B(5)) & (raw.bits(11, 7) =/= 0.B(5))
        val indirect = is16.?(cIndirect, wIndirect)
        val call = is16.?(cIndirect & raw.bit(12), wCall)
        val ret = is16.?(cIndirect & !raw.bit(12) & isLinkRd, wRet)
        val staticDir = is16.?(raw.bit(12), raw.bit(31))
        val cJumpOff21 = raw.bit(12).?(511.B(9), 0.B(9)) ## raw.bits(12, 12) ## raw.bits(8, 8) ## raw.bits(10, 9) ## raw.bits(6, 6) ## raw.bits(7, 7) ## raw.bits(2, 2) ## raw.bits(11, 11) ## raw.bits(5, 3) ## 0.B(1)
        val cBranchOff21 = raw.bit(12).?(4095.B(12), 0.B(12)) ## raw.bits(12, 12) ## raw.bits(6, 5) ## raw.bits(2, 2) ## raw.bits(11, 10) ## raw.bits(4, 3) ## 0.B(1)
        val off21 = is16.?((!raw.bit(14)).?(cJumpOff21, cBranchOff21), raw.bit(3).?(wJumpOff21, wBranchOff21))
        (jump, branch, indirect, call, ret, staticDir, off21)

      val dC = predecRaw(slotCInsn.asBits, false.B)
      val dRaw = (0 until 8).map(k => predecRaw(if k < 7 then (h(k + 1).asBits ## h(k).asBits) else (0.B(16) ## h(7).asBits), if k < 7 then !is32(k) else true.B))

      wcRawValid.get(0) := !pPkt.fault & cv
      wcRawJump.get(0) := dC._1; wcRawBranch.get(0) := dC._2; wcRawIndirect.get(0) := dC._3
      wcRawCall.get(0) := dC._4; wcRawRet.get(0) := dC._5; wcRawStaticDir.get(0) := dC._6; wcRawOff21.get(0) := dC._7
      wcRawOff3.get(0) := carryPc.get.asBits.bits(3, 1).asUInt; wcRawPc.get(0) := carryPc.get; wcRawLen.get(0) := 4.U(3); wcRawSlot.get(0) := 0.U(4)
      for k <- 0 until 8 do
        val r = k + 1
        wcRawValid.get(r) := !pPkt.fault & comp(k)
        wcRawJump.get(r) := dRaw(k)._1; wcRawBranch.get(r) := dRaw(k)._2; wcRawIndirect.get(r) := dRaw(k)._3
        wcRawCall.get(r) := dRaw(k)._4; wcRawRet.get(r) := dRaw(k)._5; wcRawStaticDir.get(r) := dRaw(k)._6; wcRawOff21.get(r) := dRaw(k)._7
        wcRawOff3.get(r) := rawOff(k); wcRawPc.get(r) := rawPc(k); wcRawLen.get(r) := rawLen(k); wcRawSlot.get(r) := slotIdx(k)

      for i <- 0 until words do
        incoming(i).predictedTaken := false.B
        incoming(i).predictedPc.get := 0.U(64)
        incoming(i).predictedHistory.get := 0.U(64)
        incoming(i).rasSp.get := 0.U(4)
        incoming(i).rasCnt.get := 0.U(5)
        incoming(i).fault := (if i == 0 then pPkt.fault else false.B)
        incoming(i).cause := (if i == 0 then pPkt.cause else 0.U(64))
        incoming(i).tval := (if i == 0 then pPkt.tval else 0.U(64))
        incoming(i).guestValue.foreach(_ := (if i == 0 then pPkt.guestValue.get else 0.U(62)))
        incoming(i).implicitRead.foreach(_ := (if i == 0 then pPkt.implicitRead.get else false.B))
        incoming(i).gva.foreach(_ := (if i == 0 then pPkt.gva.get else false.B))
        incoming(i).tag := (if i == 0 then cv.?(carryTag.get, pPkt.tag) else (pPkt.tag + i.U(8)).asBits.bits(7, 0).asUInt)
        if i == 0 then
          incoming(0).pc := cv.?(carryPc.get, pPkt.pc)
          incoming(0).instruction := pPkt.fault.?(0.U(32), cv.?(slotCInsn, rawInsn(0)))
          incoming(0).length := pPkt.fault.?(cv.?(4.U(3), 2.U(3)), cv.?(4.U(3), rawLen(0)))
          wcSlotSels.get(0) := (0.B(7) ## (!cv).asBits ## cv.asBits)
        else
          val kLo = i
          val kHi = math.min(7, 2 * i)
          val ks = kLo to kHi
          val sels = ks.map(k => comp(k) & (slotIdx(k) === i.U(4)))
          incoming(i).pc := balOrBits(ks.zip(sels).map { (k, s) => s.?(rawPc(k).asBits, 0.B(64)) }).asUInt
          incoming(i).instruction := balOrBits(ks.zip(sels).map { (k, s) => s.?(rawInsn(k).asBits, 0.B(32)) }).asUInt
          incoming(i).length := balOrBits(ks.zip(sels).map { (k, s) => s.?(rawLen(k).asBits, 0.B(3)) }).asUInt
          val selBits = (0 until 9).map { r =>
            if r >= kLo + 1 && r <= kHi + 1 then sels(r - 1 - kLo).asBits else 0.B(1)
          }
          wcSlotSels.get(i) := selBits.reverse.reduce(_ ## _)
    else
      rawUnpackedCount := fetched.count.getOrElse(1.U(1))
      for i <- 0 until words do
        incoming(i).pc := (fetched.pc + (4 * i).U(64)).asBits.bits(63, 0).asUInt
        incoming(i).tag := (fetched.tag + i.U(8)).asBits.bits(7, 0).asUInt
        incoming(i).predictedTaken := false.B
        incoming(i).predictedPc.get := 0.U(64)
        incoming(i).predictedHistory.get := 0.U(64)
        incoming(i).rasSp.get := 0.U(4)
        incoming(i).rasCnt.get := 0.U(5)
        incoming(i).instruction := (if i == 0 then fetched.instruction else fetched.following.get(i - 1))
        incoming(i).length := (if parameter.enableC then fetched.length else 4.U(3))
        incoming(i).fault := (if i == 0 then fetched.fault else false.B)
        incoming(i).cause := (if i == 0 then fetched.cause else 0.U(64))
        incoming(i).tval := (if i == 0 then fetched.tval else 0.U(64))
        incoming(i).guestValue.foreach(_ := (if i == 0 then fetched.guestValue.get else 0.U(62)))
        incoming(i).implicitRead.foreach(_ := (if i == 0 then fetched.implicitRead.get else false.B))
        incoming(i).gva.foreach(_ := (if i == 0 then fetched.gva.get else false.B))

    // Only branches within the issue group can shorten the bypass.
    // Compare their positions with queue occupancy before direction
    // prediction resolves, independently of the full return count.
    val stopBefore = Option.when(wideC)(Wire(Vec(width, Bool())))
    stopBefore.foreach { stops =>
      for lane <- 0 until width do stops(lane) := false.B
    }
    val wcRawFirstHot = Option.when(wideC)(Wire(Vec(9, Bool())))
    wcRawFirstHot.foreach { v =>
      for r <- 0 until 9 do v(r) := false.B
    }
    val returnedCount = Wire(UInt(packetCountBits))
    returnedCount := returned.?(rawUnpackedCount, 0.U(packetCountBits))
    val localReturnedCount = Wire(UInt(packetCountBits))
    localReturnedCount := localReturned.?(rawUnpackedCount, 0.U(packetCountBits))
    val predicted = Wire(Bool()); predicted := false.B
    val localPredicted = Wire(Bool()); localPredicted := false.B
    val predMatchedTarget = Wire(Bool()); predMatchedTarget := false.B
    val localPredMatchedTarget = Wire(Bool()); localPredMatchedTarget := false.B
    val predSlotOff = Wire(UInt(fbtbOffBits)); predSlotOff := 0.U(fbtbOffBits)
    val predKind = Wire(UInt(2)); predKind := 0.U(2)
    val rasPush = Wire(Bool()); rasPush := false.B
    val rasPop = Wire(Bool()); rasPop := false.B
    val rasPushAddr = Wire(UInt(64)); rasPushAddr := 0.U(64)
    val headPredTaken = if wideC then pipePredTaken.get else fbtb.map(_._12).getOrElse(false.B)
    val headPredPc = if wideC then pipePredPc.get else fbtb.map(_._13).getOrElse(0.U(64))

    // BPU Evaluation (F2 for wideC, F1-resp for !wideC)
    val curRasSp = ras.map(_._2).getOrElse(0.U(4))
    val curRasCnt = ras.map(_._3).getOrElse(0.U(5))
    val curRasTop = ras.map { (stack, sp, _) => stack.ref((sp - 1.U(4)).asBits.bits(3, 0).asUInt) }.getOrElse(0.U(64))
    val curRasHas = curRasCnt =/= 0.U(5)
    val pushRasSp = (curRasSp + 1.U(4)).asBits.bits(3, 0).asUInt
    val pushRasCnt = (curRasCnt < rasDepth.U(5)).?((curRasCnt + 1.U(5)).asBits.bits(4, 0).asUInt, rasDepth.U(5))
    val popRasSp = curRasHas.?((curRasSp - 1.U(4)).asBits.bits(3, 0).asUInt, curRasSp)
    val popRasCnt = curRasHas.?((curRasCnt - 1.U(5)).asBits.bits(4, 0).asUInt, 0.U(5))

    if parameter.enableBranchPrediction then
      val curGhr = predictor.map(_._3).getOrElse(0.U(64))
      if wideC then
        // Block-indexed register-driven BPU reads in parallel with RVC unpack (zero compaction on critical path).
        val pPktPc = pipePacket.get.pc
        val cPc = carryPc.get
        val ghrSh1 = (curGhr.asBits.bits(62, 0) ## 0.B(1)).asUInt
        val rValid = wcRawValid.get
        val rJump = wcRawJump.get
        val rBranch = wcRawBranch.get
        val rIndirect = wcRawIndirect.get
        val rCall = wcRawCall.get
        val rRet = wcRawRet.get
        val rStaticDir = wcRawStaticDir.get
        val rOff21 = wcRawOff21.get
        val rOff3 = wcRawOff3.get
        val rPc = wcRawPc.get
        val rLen = wcRawLen.get
        val rSlot = wcRawSlot.get

        // Parallel register-indexed BHT, 4-table TAGE, Loop, and 2-way ITTAGE reads for (pPktPc, carryPc).
        val rT1Hit = Wire(Vec(9, Bool())); val rT1Pred = Wire(Vec(9, Bool()))
        val rT2Hit = Wire(Vec(9, Bool())); val rT2Pred = Wire(Vec(9, Bool()))
        val rLpHit = Wire(Vec(9, Bool())); val rLpPred = Wire(Vec(9, Bool())); val rLpRawHit = Wire(Vec(9, Bool()))
        val rBasePred = Wire(Vec(9, Bool()))
        val rIndHit0 = Wire(Vec(9, Bool())); val rIndHit1G0 = Wire(Vec(9, Bool())); val rIndHit1G1 = Wire(Vec(9, Bool()))
        val rIndTgt0 = Wire(Vec(9, UInt(64))); val rIndTgt1G0 = Wire(Vec(9, UInt(64))); val rIndTgt1G1 = Wire(Vec(9, UInt(64)))
        val rIndEq0 = Wire(Vec(9, Bool())); val rIndEq1G0 = Wire(Vec(9, Bool())); val rIndEq1G1 = Wire(Vec(9, Bool()))
        val rLoopIdxMain = Wire(UInt(loopIdxBits)); rLoopIdxMain := 0.U(loopIdxBits)
        val rLoopIdxCarry = Wire(UInt(loopIdxBits)); rLoopIdxCarry := 0.U(loopIdxBits)
        for r <- 0 until 9 do
          rT1Hit(r) := false.B; rT1Pred(r) := false.B
          rT2Hit(r) := false.B; rT2Pred(r) := false.B
          rLpHit(r) := false.B; rLpPred(r) := false.B; rLpRawHit(r) := false.B
          rBasePred(r) := rStaticDir(r)
          rIndHit0(r) := false.B; rIndHit1G0(r) := false.B; rIndHit1G1(r) := false.B
          rIndTgt0(r) := 0.U(64); rIndTgt1G0(r) := 0.U(64); rIndTgt1G1(r) := 0.U(64)
          rIndEq0(r) := false.B; rIndEq1G0(r) := false.B; rIndEq1G1(r) := false.B

        predictor.foreach { (bhtValid, bhtHigh, _, _, _, btbValid, tags, targets, ittage1, tageTables, loopPred, btbCond) =>
          if useTage then
            val bhtBlkIdx = pPktPc.asBits.bits(bhtIndexBits + alignBits - 1, 4).asUInt
            val bhtV8 = slice8At(bhtValid, bhtEntries, bhtBlkIdx)
            val bhtH8 = slice8At(bhtHigh, bhtEntries, bhtBlkIdx)
            val bhtIdxC = cPc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
            val bhtVC = bitAt(bhtValid, bhtEntries, bhtIdxC)
            val bhtHC = bitAt(bhtHigh, bhtEntries, bhtIdxC)
            rBasePred(0) := bhtVC.?(bhtHC, rStaticDir(0))
            for k <- 0 until 8 do
              val o = rOff3(k + 1)
              val v = bitAt(bhtV8, 8, o)
              val hi = bitAt(bhtH8, 8, o)
              rBasePred(k + 1) := v.?(hi, rStaticDir(k + 1))

            // 4-table TAGE block reads (purely register-driven!).
            val tabs = tageTables.get
            val mainG0 = (0 until 4).map { t =>
              val i = tageIdx(pPktPc, curGhr, t)
              (bitAt(tabs(t).v, tageEntries, i), tabs(t).tag.ref(i), bitAt(tabs(t).c2, tageEntries, i), tageTagBase(pPktPc, curGhr, t))
            }
            val mainG1 = (0 until 4).map { t =>
              val i = tageIdx(pPktPc, ghrSh1, t)
              (bitAt(tabs(t).v, tageEntries, i), tabs(t).tag.ref(i), bitAt(tabs(t).c2, tageEntries, i), tageTagBase(pPktPc, ghrSh1, t))
            }
            val (cH, cP) = queryTageDir(tabs, cPc, curGhr)
            rT1Hit(0) := cH; rT1Pred(0) := cP
            for k <- 0 until 8 do
              val o = rOff3(k + 1).asBits
              val h1s = (0 until 4).map(t => (mainG0(t)._1 & (mainG0(t)._2 === tageTagWithOff(mainG0(t)._4, o)), mainG0(t)._3))
              val h2s = (0 until 4).map(t => (mainG1(t)._1 & (mainG1(t)._2 === tageTagWithOff(mainG1(t)._4, o)), mainG1(t)._3))
              rT1Hit(k + 1) := h1s.map(_._1).reduce(_ | _)
              rT1Pred(k + 1) := h1s(3)._1.?(h1s(3)._2, h1s(2)._1.?(h1s(2)._2, h1s(1)._1.?(h1s(1)._2, h1s(0)._2)))
              rT2Hit(k + 1) := h2s.map(_._1).reduce(_ | _)
              rT2Pred(k + 1) := h2s(3)._1.?(h2s(3)._2, h2s(2)._1.?(h2s(2)._2, h2s(1)._1.?(h2s(1)._2, h2s(0)._2)))

            // Block-indexed Loop Predictor reads (purely register-driven!).
            loopPred.foreach { lp =>
              val liM = loopIdx(pPktPc); val ltBaseM = loopTagBase(pPktPc)
              rLoopIdxMain := liM
              val lvM = bitAt(lp.valid, loopEntries, liM) & (lp.past.ref(liM) =/= 0.U(10))
              val ltagM = lp.tag.ref(liM)
              val lconfM = lp.conf.ref(liM) === 3.U(2)
              val ldirM = bitAt(lp.dir, loopEntries, liM)
              val lexitM = lp.specIter.ref(liM) === lp.past.ref(liM)
              val lpredM = lexitM.?(!ldirM, ldirM)
              val (lcH, lcP, liC, lcRaw) = queryLoopDir(lp, cPc)
              rLoopIdxCarry := liC
              rLpHit(0) := lcH; rLpPred(0) := lcP; rLpRawHit(0) := lcRaw
              for k <- 0 until 8 do
                val rawH = lvM & (ltagM === loopTagWithOff(ltBaseM, rOff3(k + 1).asBits))
                rLpRawHit(k + 1) := rawH
                rLpHit(k + 1) := rawH & lconfM
                rLpPred(k + 1) := lpredM
            }

            // Block-indexed 2-way ITTAGE reads (purely register-driven!).
            val it1 = ittage1.get
            val b0M = btbIdxFn(pPktPc); val b0V = bitAt(btbValid, btbEntries, b0M)
            val b0Tag = tags.ref(b0M); val b0Tgt = targets.ref(b0M); val b0Base = btbTagBase(pPktPc)
            val i1M0 = ittageIdx1(pPktPc, curGhr); val i1V0 = bitAt(it1.valid, btbEntries, i1M0)
            val i1Tag0 = it1.tag.ref(i1M0); val i1Tgt0 = it1.target.ref(i1M0); val i1Base0 = ittageTag1Base(pPktPc, curGhr)
            val i1M1 = ittageIdx1(pPktPc, ghrSh1); val i1V1 = bitAt(it1.valid, btbEntries, i1M1)
            val i1Tag1 = it1.tag.ref(i1M1); val i1Tgt1 = it1.target.ref(i1M1); val i1Base1 = ittageTag1Base(pPktPc, ghrSh1)
            val b0C = btbIdxFn(cPc); val b0CHit = bitAt(btbValid, btbEntries, b0C) & (tags.ref(b0C) === btbTagFn(cPc))
            val i1C = ittageIdx1(cPc, curGhr); val i1CHit = bitAt(it1.valid, btbEntries, i1C) & (it1.tag.ref(i1C) === ittageTag1(cPc, curGhr))
            val b0CTgt = targets.ref(b0C)
            val i1CTgt = it1.target.ref(i1C)
            val b0Eq = headPredPc === b0Tgt
            val i1Eq0 = headPredPc === i1Tgt0
            val i1Eq1 = headPredPc === i1Tgt1
            rIndHit0(0) := b0CHit; rIndTgt0(0) := b0CTgt; rIndEq0(0) := headPredPc === b0CTgt
            rIndHit1G0(0) := i1CHit; rIndTgt1G0(0) := i1CTgt; rIndEq1G0(0) := headPredPc === i1CTgt
            for k <- 0 until 8 do
              val o = rOff3(k + 1).asBits
              rIndHit0(k + 1) := b0V & (b0Tag === btbTagWithOff(b0Base, o))
              rIndTgt0(k + 1) := b0Tgt; rIndEq0(k + 1) := b0Eq
              rIndHit1G0(k + 1) := i1V0 & (i1Tag0 === ittageTag1WithOff(i1Base0, o))
              rIndTgt1G0(k + 1) := i1Tgt0; rIndEq1G0(k + 1) := i1Eq0
              rIndHit1G1(k + 1) := i1V1 & (i1Tag1 === ittageTag1WithOff(i1Base1, o))
              rIndTgt1G1(k + 1) := i1Tgt1; rIndEq1G1(k + 1) := i1Eq1
          else
            for r <- 0 until 9 do
              val bhtIdx = rPc(r).asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
              val btbIdx = rPc(r).asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
              val bhtHit = bitAt(bhtValid, bhtEntries, bhtIdx)
              val learnedDir = bitAt(bhtHigh, bhtEntries, bhtIdx)
              val fullHit = bhtHit & (tags.ref(btbIdx) === rPc(r).asBits.bits(63, btbIndexBits + alignBits).asUInt)
              val btbTgt = targets.ref(btbIdx)
              rBasePred(r) := (fullHit & btbCond.get.ref(btbIdx)).?(learnedDir, rStaticDir(r))
              rIndHit0(r) := fullHit & !btbCond.get.ref(btbIdx)
              rIndTgt0(r) := btbTgt
              rIndEq0(r) := headPredPc === btbTgt
        }

        // Raw-position branch ordering (no slotIdx / compaction dependency!).
        val rValidBr = (0 until 9).map(r => rValid(r) & rBranch(r))
        val rEarlierBr = (0 until 9).map { r =>
          if r == 0 then false.B else balOr((0 until r).map(rValidBr))
        }
        val rBr1Hot = (0 until 9).map(r => !rEarlierBr(r) & rValidBr(r))
        val rValidBrAfter1 = (0 until 9).map(r => rValidBr(r) & !rBr1Hot(r))
        val rBr2Hot = (0 until 9).map { r =>
          val noneEarlier2 = if r == 0 then true.B else !balOr((0 until r).map(rValidBrAfter1))
          noneEarlier2 & rValidBrAfter1(r)
        }
        val rDir = Wire(Vec(9, Bool()))
        val rIndHit = Wire(Vec(9, Bool()))
        val rIndTgt = Wire(Vec(9, UInt(64)))
        val rIndEq = Wire(Vec(9, Bool()))
        val rTaken = Wire(Vec(9, Bool()))
        val rasEq = headPredPc === curRasTop
        for r <- 0 until 9 do
          if useTage then
            val tPred1 = rLpHit(r).?(rLpPred(r), rT1Hit(r).?(rT1Pred(r), rBasePred(r)))
            val tPred2 = rLpHit(r).?(rLpPred(r), rT2Hit(r).?(rT2Pred(r), rBasePred(r)))
            rDir(r) := rBr1Hot(r).?(tPred1, rBr2Hot(r).?(tPred2, rBasePred(r)))
            val rasHit = rRet(r) & curRasHas
            val w1Hit = rEarlierBr(r).?(rIndHit1G1(r), rIndHit1G0(r))
            val w1Tgt = rEarlierBr(r).?(rIndTgt1G1(r), rIndTgt1G0(r))
            val w1Eq = rEarlierBr(r).?(rIndEq1G1(r), rIndEq1G0(r))
            rIndHit(r) := rIndirect(r) & (rasHit | w1Hit | rIndHit0(r))
            rIndTgt(r) := rasHit.?(curRasTop, w1Hit.?(w1Tgt, rIndTgt0(r)))
            rIndEq(r) := rasHit.?(rasEq, w1Hit.?(w1Eq, rIndEq0(r)))
          else
            rDir(r) := rBasePred(r)
            rIndHit(r) := rIndirect(r) & rIndHit0(r)
            rIndTgt(r) := rIndTgt0(r)
            rIndEq(r) := rIndEq0(r)
          rTaken(r) := rValid(r) & (rJump(r) | (rBranch(r) & rDir(r)) | rIndHit(r))

        for lane <- 1 until width do
          stopBefore.get(lane) := balOr((0 until 9).map { r =>
            val pos = queued + rSlot(r)
            (pos < lane.U(countBits)) & rTaken(r)
          })

        val rEarlierTaken = (0 until 9).map(r => if r == 0 then false.B else balOr((0 until r).map(j => rTaken(j))))
        val rawFirstHot = (0 until 9).map(r => !rEarlierTaken(r) & rTaken(r))
        for r <- 0 until 9 do wcRawFirstHot.get(r) := rawFirstHot(r)
        val anyTaken = balOr((0 until 9).map(r => rTaken(r)))
        val retTaken = returned & !activeFault & anyTaken
        val locTaken = localReturned & !activeFault & anyTaken

        // Compute candidates and head-target equality in parallel with direction
        // prediction so 64-bit compares stay off the predictor-to-PC path.
        val slots = 0 until 9
        val directTargets = slots.map { r =>
          fastAddOff21(rPc(r), rOff21(r),
            if r == 0 then wcCHi43.get else wcHi43.get,
            if r == 0 then wcCHi43Inc.get else wcHi43Inc.get,
            if r == 0 then wcCHi43Dec.get else wcHi43Dec.get)
        }
        val targets = slots.map(r => rIndirect(r).?(rIndTgt(r), directTargets(r)))
        val slotTargetEq = slots.map(r => rIndirect(r).?(rIndEq(r), headPredPc === directTargets(r)))
        val links = slots.map { r =>
          fastAddLen(rPc(r), rLen(r),
            if r == 0 then wcCHi52.get else wcHi52.get,
            if r == 0 then wcCHi52Inc.get else wcHi52Inc.get)
        }
        val finalTarget = balOrBits(slots.map(r => rawFirstHot(r).?(targets(r).asBits, 0.B(64)))).asUInt
        val firstLinkAddr = balOrBits(slots.map(r => rawFirstHot(r).?(links(r).asBits, 0.B(64)))).asUInt
        val targetMatchesHead = balOr(slots.map(r => rawFirstHot(r) & slotTargetEq(r)))
        DitDahA1Formal.safety(parameter):
          DitDahA1Formal.assertActive(!anyTaken | (targetMatchesHead === (finalTarget === headPredPc)),
            "frontend_parallel_target_match")
        val firstRet = balOr((0 until 9).map(r => rawFirstHot(r) & rRet(r)))
        val firstCall = balOr((0 until 9).map(r => rawFirstHot(r) & rCall(r)))
        // A straddling branch consumes the first halfword of this packet.
        // Cache a taken hint at offset zero. Its direction table belongs
        // to the preceding block, so the unpacker checks the actual PC.
        val firstBranch = balOr((1 until 9).map(r => rawFirstHot(r) & rBranch(r)))
        val takenCount = balOrBits((0 until 9).map(r => rawFirstHot(r).?((rSlot(r) + 1.U(4)).asBits.bits(packetCountBits - 1, 0), 0.B(packetCountBits)))).asUInt
        predicted := retTaken
        localPredicted := locTaken
        predMatchedTarget := targetMatchesHead & retTaken
        localPredMatchedTarget := targetMatchesHead & locTaken
        predSlotOff := balOrBits((1 until 9).map(r => rawFirstHot(r).?(rOff3(r).asBits, 0.B(fbtbOffBits)))).asUInt
        predKind := firstRet.?(2.U(2), firstCall.?(3.U(2), firstBranch.?(1.U(2), 0.U(2))))
        when(retTaken) {
          returnedCount := takenCount
          predictedPc := finalTarget
          rasPush := firstCall
          rasPop := firstRet & !firstCall
          rasPushAddr := firstLinkAddr
        }
        when(locTaken) { localReturnedCount := takenCount }

        // Every branch before a reachable slot fell through. Shift in zeros
        // independently of the predictor and append a one for a taken branch.
        var rGhrStep: Referable[UInt] = curGhr
        val rGhrPre = new Array[Referable[UInt]](9)
        val takenHistory = new Array[Referable[UInt]](9)
        for r <- 0 until 9 do
          rGhrPre(r) = rGhrStep
          val prefix = rGhrStep.asBits.bits(62, 0)
          takenHistory(r) = rValidBr(r).?((prefix ## 1.B(1)).asUInt, rGhrStep)
          rGhrStep = rValidBr(r).?((prefix ## 0.B(1)).asUInt, rGhrStep)

        for i <- 0 until words do
          val sm = wcSlotSels.get(i)
          val isWin = !activeFault & balOr((0 until 9).map(r => sm.bit(r) & rawFirstHot(r)))
          // Live calls and returns precede any earlier taken branch, so their RAS
          // updates depend only on their own jump or indirect hit, not TAGE.
          val callTakenI = !activeFault & balOr((0 until 9).map(r => sm.bit(r) & rCall(r) & (rJump(r) | rIndHit(r))))
          val retTakenI = !activeFault & balOr((0 until 9).map(r => sm.bit(r) & rRet(r) & !rCall(r) & rIndHit(r)))
          val slotTargetI = balOrBits((0 until 9).map(r => sm.bit(r).?(targets(r).asBits, 0.B(64)))).asUInt
          incoming(i).predictedTaken := isWin
          if entries != 0 then incoming(i).predictedPc.get := slotTargetI
          val postSp = callTakenI.?(pushRasSp, retTakenI.?(popRasSp, curRasSp))
          val postCnt = callTakenI.?(pushRasCnt, retTakenI.?(popRasCnt, curRasCnt))
          incoming(i).rasSp.get := postSp
          incoming(i).rasCnt.get := postCnt
          incoming(i).predictedHistory.get := balOrBits((0 until 9).map(r => sm.bit(r).?(rGhrPre(r).asBits, 0.B(64)))).asUInt

        predictor.foreach { (_, _, specGhr, retGhr, nextRetGhr, _, _, _, _, _, loopPred, _) =>
          val update = io.prediction.get
          val gNextTaken = balOrBits((0 until 9).map(r => rawFirstHot(r).?(takenHistory(r).asBits, 0.B(64)))).asUInt
          val gNext = anyTaken.?(gNextTaken, rGhrStep)
          when(returned & !flush & !activeFault) { specGhr := gNext }
          when(io.redirect & !update.clear) {
            specGhr := (update.valid & update.conditional).?(nextRetGhr, retGhr)
          }
          loopPred.foreach { lp =>
            val br1Reached = returned & !flush & !activeFault & balOr((0 until 9).map(r => rBr1Hot(r) & !rEarlierTaken(r)))
            val br1RawH = balOr((0 until 9).map(r => rBr1Hot(r) & rLpRawHit(r)))
            val br1Dir = balOr((0 until 9).map(r => rBr1Hot(r) & rDir(r)))
            val lIdx1 = rBr1Hot(0).?(rLoopIdxCarry, rLoopIdxMain)
            val lDir1 = bitAt(lp.dir, loopEntries, lIdx1)
            val curSpec1 = lp.specIter.ref(lIdx1)
            val nextSpec1 = (br1Dir === lDir1).?(
              (curSpec1 === 1023.U(10)).?(curSpec1, (curSpec1 + 1.U(10)).asBits.bits(9, 0).asUInt),
              0.U(10))
            when(br1Reached & br1RawH & !io.redirect) {
              lp.specIter.ref(lIdx1) := nextSpec1
            }
          }
        }
      else
        val jumpVec = Wire(Vec(words, Bool()))
        val branchVec = Wire(Vec(words, Bool()))
        val indirectVec = Wire(Vec(words, Bool()))
        val isCallVec = Wire(Vec(words, Bool()))
        val isRetVec = Wire(Vec(words, Bool()))
        val staticDirVec = Wire(Vec(words, Bool()))
        val directTargetVec = Wire(Vec(words, UInt(64)))

        for i <- 0 until words do
          val raw = incoming(i).instruction.asBits
          val is16 = if parameter.enableC then incoming(i).length === 2.U(3) else false.B
          val wJump = raw.bits(6, 0) === 0x6f.B(7)
          val wBranch = (raw.bits(6, 0) === 0x63.B(7)) &
            ((raw.bits(14, 12) === 0.B(3)) | (raw.bits(14, 12) === 1.B(3)) | raw.bit(14))
          val wIndirect = (raw.bits(6, 0) === 0x67.B(7)) & (raw.bits(14, 12) === 0.B(3))
          val rd = raw.bits(11, 7).asUInt
          val rs1 = raw.bits(19, 15).asUInt
          val isLinkRd = (rd === 1.U(5)) | (rd === 5.U(5))
          val isLinkRs1 = (rs1 === 1.U(5)) | (rs1 === 5.U(5))
          val wCall = (wJump | wIndirect) & isLinkRd
          val wRet = wIndirect & !isLinkRd & isLinkRs1
          val wBranchOffset = (raw.bit(31).?(((BigInt(1) << 51) - 1).B(51), 0.B(51)) ## raw.bits(31, 31) ## raw.bits(7, 7) ## raw.bits(30, 25) ## raw.bits(11, 8) ## 0.B(1)).asUInt
          val wJumpOffset = (raw.bit(31).?(((BigInt(1) << 43) - 1).B(43), 0.B(43)) ## raw.bits(31, 31) ## raw.bits(19, 12) ## raw.bits(20, 20) ## raw.bits(30, 21) ## 0.B(1)).asUInt
          val jump = if parameter.enableC then is16.?((raw.bits(1, 0) === 1.B(2)) & (raw.bits(15, 13) === 5.B(3)), wJump) else wJump
          val branch = if parameter.enableC then is16.?((raw.bits(1, 0) === 1.B(2)) & ((raw.bits(15, 13) === 6.B(3)) | (raw.bits(15, 13) === 7.B(3))), wBranch) else wBranch
          val cIndirect = (raw.bits(1, 0) === 2.B(2)) & (raw.bits(15, 13) === 4.B(3)) & (raw.bits(6, 2) === 0.B(5)) & (raw.bits(11, 7) =/= 0.B(5))
          val indirect = if parameter.enableC then is16.?(cIndirect, wIndirect) else wIndirect
          jumpVec(i) := jump
          branchVec(i) := branch
          indirectVec(i) := indirect
          isCallVec(i) := (if parameter.enableC then is16.?(cIndirect & raw.bit(12), wCall) else wCall)
          isRetVec(i) := (if parameter.enableC then is16.?(cIndirect & !raw.bit(12) & isLinkRd, wRet) else wRet)
          staticDirVec(i) := (if parameter.enableC then is16.?(raw.bit(12), raw.bit(31)) else raw.bit(31))
          val cJumpOffset = (raw.bit(12).?(((BigInt(1) << 52) - 1).B(52), 0.B(52)) ## raw.bits(12, 12) ## raw.bits(8, 8) ## raw.bits(10, 9) ## raw.bits(6, 6) ## raw.bits(7, 7) ## raw.bits(2, 2) ## raw.bits(11, 11) ## raw.bits(5, 3) ## 0.B(1)).asUInt
          val cBranchOffset = (raw.bit(12).?(((BigInt(1) << 55) - 1).B(55), 0.B(55)) ## raw.bits(12, 12) ## raw.bits(6, 5) ## raw.bits(2, 2) ## raw.bits(11, 10) ## raw.bits(4, 3) ## 0.B(1)).asUInt
          val offset = if parameter.enableC then is16.?(jump.?(cJumpOffset, cBranchOffset), wJump.?(wJumpOffset, wBranchOffset)) else wJump.?(wJumpOffset, wBranchOffset)
          directTargetVec(i) := (incoming(i).pc + offset).asBits.bits(63, 0).asUInt

        val validBr = (0 until words).map(i => (i.U < rawUnpackedCount) & branchVec(i))
        val br1Hot = (0 until words).map { i =>
          val noneEarlier = (0 until i).foldLeft[Referable[Bool]](true.B)((a, j) => a & !validBr(j))
          noneEarlier & validBr(i)
        }
        val hasBr1 = balOr(validBr)
        val br1Pc = balOrBits((0 until words).map(i => br1Hot(i).?(incoming(i).pc.asBits, 0.B(64)))).asUInt
        val validBrAfter1 = (0 until words).map(i => validBr(i) & !br1Hot(i))
        val br2Hot = (0 until words).map { i =>
          val noneEarlier = (0 until i).foldLeft[Referable[Bool]](true.B)((a, j) => a & !validBrAfter1(j))
          noneEarlier & validBrAfter1(i)
        }
        val br2Pc = balOrBits((0 until words).map(i => br2Hot(i).?(incoming(i).pc.asBits, 0.B(64)))).asUInt

        val validInd = (0 until words).map(i => (i.U < rawUnpackedCount) & indirectVec(i))
        val ind1Hot = (0 until words).map { i =>
          val noneEarlier = (0 until i).foldLeft[Referable[Bool]](true.B)((a, j) => a & !validInd(j))
          noneEarlier & validInd(i)
        }
        val ind1Pc = balOrBits((0 until words).map(i => ind1Hot(i).?(incoming(i).pc.asBits, 0.B(64)))).asUInt
        val ind1AfterBr1 = balOr((0 until words).map { i =>
          val earlierBr = (0 until i).foldLeft[Referable[Bool]](false.B)((a, j) => a | br1Hot(j))
          ind1Hot(i) & earlierBr
        })
        val ind1AfterBr2 = balOr((0 until words).map { i =>
          val earlierBr2 = (0 until i).foldLeft[Referable[Bool]](false.B)((a, j) => a | br2Hot(j))
          ind1Hot(i) & earlierBr2
        })
        val ghrSh1 = (curGhr.asBits.bits(62, 0) ## 0.B(1)).asUInt
        val ghrSh2 = (curGhr.asBits.bits(61, 0) ## 0.B(2)).asUInt
        val ind1Ghr = ind1AfterBr2.?(ghrSh2, ind1AfterBr1.?(ghrSh1, curGhr))

        val tage1Hit = Wire(Bool()); tage1Hit := false.B
        val tage1Pred = Wire(Bool()); tage1Pred := false.B
        val tage2Hit = Wire(Bool()); tage2Hit := false.B
        val tage2Pred = Wire(Bool()); tage2Pred := false.B
        val loop1Hit = Wire(Bool()); loop1Hit := false.B
        val loop1Pred = Wire(Bool()); loop1Pred := false.B
        val loop1Idx = Wire(UInt(loopIdxBits)); loop1Idx := 0.U(loopIdxBits)
        val loop1RawHit = Wire(Bool()); loop1RawHit := false.B
        val loop2Hit = Wire(Bool()); loop2Hit := false.B
        val loop2Pred = Wire(Bool()); loop2Pred := false.B
        val ittageHit = Wire(Bool()); ittageHit := false.B
        val ittageTarget = Wire(UInt(64)); ittageTarget := 0.U(64)

        predictor.foreach { (_, _, _, _, _, btbValid, tags, targets, ittage1, tageTables, loopPred, _) =>
          if useTage then
            val tabs = tageTables.get
            val (h1, p1) = queryTageDir(tabs, br1Pc, curGhr)
            tage1Hit := h1; tage1Pred := p1
            if words > 1 then
              val (h2, p2) = queryTageDir(tabs, br2Pc, ghrSh1)
              tage2Hit := h2; tage2Pred := p2
            loopPred.foreach { lp =>
              val (lh1, lp1, li1, lrh1) = queryLoopDir(lp, br1Pc)
              loop1Hit := lh1; loop1Pred := lp1; loop1Idx := li1; loop1RawHit := lrh1
              if words > 1 then
                val (lh2, lp2, _, _) = queryLoopDir(lp, br2Pc)
                loop2Hit := lh2; loop2Pred := lp2
            }
            val i0Idx = btbIdxFn(ind1Pc)
            val w0Hit = bitAt(btbValid, btbEntries, i0Idx) & (tags.ref(i0Idx) === btbTagFn(ind1Pc))
            val it1 = ittage1.get
            val i1Idx = ittageIdx1(ind1Pc, ind1Ghr)
            val w1Hit = bitAt(it1.valid, btbEntries, i1Idx) & (it1.tag.ref(i1Idx) === ittageTag1(ind1Pc, ind1Ghr))
            ittageHit := w1Hit | w0Hit
            ittageTarget := w1Hit.?(it1.target.ref(i1Idx), targets.ref(i0Idx))
        }

        val dirVec = Wire(Vec(words, Bool()))
        val takenVec = Wire(Vec(words, Bool()))
        val indirectHitVec = Wire(Vec(words, Bool()))
        val nonTageIndTgt = Option.when(!useTage)(Wire(Vec(words, UInt(64))))
        for i <- 0 until words do
          val direction = Wire(Bool()); direction := staticDirVec(i)
          val indHit = Wire(Bool()); indHit := false.B
          nonTageIndTgt.foreach(_(i) := 0.U(64))
          predictor.foreach { (bhtValid, bhtHigh, _, _, _, btbValid, tags, targets, _, _, _, btbCond) =>
            val bhtIdx = incoming(i).pc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
            val bhtHit = bitAt(bhtValid, bhtEntries, bhtIdx)
            val learnedDir = bitAt(bhtHigh, bhtEntries, bhtIdx)
            if useTage then
              val basePred = bhtHit.?(learnedDir, staticDirVec(i))
              val tDir = br1Hot(i).?(loop1Hit.?(loop1Pred, tage1Hit.?(tage1Pred, basePred)),
                br2Hot(i).?(loop2Hit.?(loop2Pred, tage2Hit.?(tage2Pred, basePred)), basePred))
              direction := tDir
              val rasHit = isRetVec(i) & curRasHas
              indHit := indirectVec(i) & (rasHit | (ind1Hot(i) & ittageHit))
            else
              val btbIdx = incoming(i).pc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
              val fullHit = bhtHit & (tags.ref(btbIdx) === incoming(i).pc.asBits.bits(63, btbIndexBits + alignBits).asUInt)
              direction := (fullHit & btbCond.get.ref(btbIdx)).?(learnedDir, staticDirVec(i))
              indHit := indirectVec(i) & fullHit & !btbCond.get.ref(btbIdx)
              nonTageIndTgt.get(i) := targets.ref(btbIdx)
          }
          dirVec(i) := direction
          indirectHitVec(i) := indHit
          takenVec(i) := jumpVec(i) | (branchVec(i) & direction) | indHit

        val tMask = (0 until words).map(i => (i.U < rawUnpackedCount) & takenVec(i))
        val firstHot = (0 until words).map { i =>
          val noEarlier = (0 until i).foldLeft[Referable[Bool]](true.B)((acc, j) => acc & !tMask(j))
          noEarlier & tMask(i)
        }
        val anyTaken = balOr(tMask)
        val retTaken = returned & !activeFault & anyTaken
        val locTaken = localReturned & !activeFault & anyTaken

        val firstIndirect = balOr((0 until words).map(i => firstHot(i) & indirectVec(i)))
        val firstRet = balOr((0 until words).map(i => firstHot(i) & isRetVec(i)))
        val firstCall = balOr((0 until words).map(i => firstHot(i) & isCallVec(i)))
        val firstBranch = balOr((0 until words).map(i => firstHot(i) & branchVec(i)))
        val firstPc = balOrBits((0 until words).map(i => firstHot(i).?(incoming(i).pc.asBits, 0.B(64)))).asUInt
        val firstLen = balOrBits((0 until words).map(i => firstHot(i).?(incoming(i).length.asBits, 0.B(3)))).asUInt
        val firstDirectTarget = balOrBits((0 until words).map(i => firstHot(i).?(directTargetVec(i).asBits, 0.B(64)))).asUInt
        val firstIndTarget = if useTage then
          (firstRet & curRasHas).?(curRasTop, ittageTarget)
        else
          balOrBits((0 until words).map(i => firstHot(i).?(nonTageIndTgt.get(i).asBits, 0.B(64)))).asUInt
        val finalTarget = firstIndirect.?(firstIndTarget, firstDirectTarget)
        val firstLinkAddr = (firstPc + firstLen).asBits.bits(63, 0).asUInt

        val takenCount = balOrBits((0 until words).map(i => firstHot(i).?((i + 1).B(packetCountBits), 0.B(packetCountBits)))).asUInt
        val targetMatchesHead = headPredPc === finalTarget
        predicted := retTaken
        localPredicted := locTaken
        predMatchedTarget := targetMatchesHead & retTaken
        localPredMatchedTarget := targetMatchesHead & locTaken
        if fbtbBlockBits > fbtbAlignBits then
          predSlotOff := balOrBits((0 until words).map(i => firstHot(i).?((fetched.pc.asBits.bits(fbtbBlockBits - 1, fbtbAlignBits).asUInt + i.U(fbtbOffBits)).asBits.bits(fbtbOffBits - 1, 0), 0.B(fbtbOffBits)))).asUInt
        predKind := firstRet.?(2.U(2), firstCall.?(3.U(2), firstBranch.?(1.U(2), 0.U(2))))
        when(retTaken) {
          returnedCount := takenCount
          predictedPc := finalTarget
          if !twoOwners then requestPc := finalTarget
          rasPush := firstCall
          rasPop := firstRet & !firstCall
          rasPushAddr := firstLinkAddr
        }
        when(locTaken) { localReturnedCount := takenCount }

        for i <- 0 until words do
          val isWin = firstHot(i) & !activeFault
          incoming(i).predictedTaken := isWin
          if entries != 0 then incoming(i).predictedPc.get := isWin.?(finalTarget, 0.U(64))
          val postSp = (isWin & isCallVec(i)).?(pushRasSp, (isWin & isRetVec(i) & !isCallVec(i)).?(popRasSp, curRasSp))
          val postCnt = (isWin & isCallVec(i)).?(pushRasCnt, (isWin & isRetVec(i) & !isCallVec(i)).?(popRasCnt, curRasCnt))
          incoming(i).rasSp.get := postSp
          incoming(i).rasCnt.get := postCnt

        predictor.foreach { (_, _, specGhr, retGhr, nextRetGhr, _, _, _, _, _, loopPred, _) =>
          val update = io.prediction.get
          var gStep: Referable[UInt] = curGhr
          val gAfter = (0 until words).map { i =>
            incoming(i).predictedHistory.get := gStep
            val shifted = (gStep.asBits.bits(62, 0) ## dirVec(i).asBits).asUInt
            gStep = branchVec(i).?(shifted, gStep)
            gStep
          }
          val effCnt = anyTaken.?(takenCount, rawUnpackedCount)
          val gNext = Wire(UInt(64)); gNext := curGhr
          for i <- 0 until words do
            when(effCnt === (i + 1).U(packetCountBits)) { gNext := gAfter(i) }
          when(returned & !flush & !activeFault) {
            specGhr := gNext
          }
          when(io.redirect & !update.clear) {
            specGhr := (update.valid & update.conditional).?(nextRetGhr, retGhr)
          }
          loopPred.foreach { lp =>
            val br1Active = returned & !flush & !activeFault & hasBr1 &
              balOr((0 until words).map(i => br1Hot(i) & (i.U < effCnt)))
            val br1Dir = balOr((0 until words).map(i => br1Hot(i) & dirVec(i)))
            val lDir1 = bitAt(lp.dir, loopEntries, loop1Idx)
            val curSpec1 = lp.specIter.ref(loop1Idx)
            val nextSpec1 = (br1Dir === lDir1).?(
              (curSpec1 === 1023.U(10)).?(curSpec1, (curSpec1 + 1.U(10)).asBits.bits(9, 0).asUInt),
              0.U(10))
            when(br1Active & loop1RawHit & !io.redirect) {
              lp.specIter.ref(loop1Idx) := nextSpec1
            }
          }
        }

    // 16-entry checkpointed RAS (restores checkpoint on branch/JALR mispredict; clears only on trap/invalidate/clear).
    ras.foreach { (stack, sp, cnt) =>
      val clearAll = io.prediction.map(_.clear).getOrElse(false.B) | io.invalidate.getOrElse(false.B)
      val update = io.prediction.get
      when(clearAll) {
        sp := 0.U(4); cnt := 0.U(5)
      }.otherwise {
        when(io.redirect) {
          when(update.valid) {
            when(update.isCall & !update.wasTaken) {
              stack.ref(update.rasSp) := update.linkAddr
              sp := (update.rasSp + 1.U(4)).asBits.bits(3, 0).asUInt
              cnt := (update.rasCnt < rasDepth.U(5)).?((update.rasCnt + 1.U(5)).asBits.bits(4, 0).asUInt, rasDepth.U(5))
            }.otherwise {
              sp := update.rasSp
              cnt := update.rasCnt
            }
          }.otherwise {
            sp := 0.U(4); cnt := 0.U(5)
          }
        }.otherwise {
          when(rasPush) {
            stack.ref(sp) := rasPushAddr
            sp := pushRasSp
            cnt := pushRasCnt
          }.otherwise {
            when(rasPop & curRasHas) {
              sp := popRasSp
              cnt := popRasCnt
            }
          }
        }
      }
    }

    // 0-Cycle 2-Way FBTB synchronized with 4-table TAGE + BHT + Loop Predictor (zero wideC override bubbles!).
    val fbtbPredTaken = Wire(Bool()); fbtbPredTaken := false.B
    val fbtbNextPc = Wire(UInt(64)); fbtbNextPc := 0.U(64)
    fbtb.foreach { (v0, v1, t0, t1, o0, o1, k0, k1, tg0, tg1, _, _, _, _, _) =>
      val idx = pc.asBits.bits(fbtbIndexBits + fbtbBlockBits - 1, fbtbBlockBits).asUInt
      val tag = pc.asBits.bits(fbtbTagBits + fbtbIndexBits + fbtbBlockBits - 1, fbtbIndexBits + fbtbBlockBits).asUInt
      val pcOff = pc.asBits.bits(fbtbBlockBits - 1, fbtbAlignBits).asUInt
      val off0 = o0.ref(idx)
      val off1 = o1.ref(idx)
      val hit0 = bitAt(v0, fbtbSets, idx) & (t0.ref(idx) === tag) & (off0 >= pcOff)
      val hit1 = bitAt(v1, fbtbSets, idx) & (t1.ref(idx) === tag) & (off1 >= pcOff)
      def direction(off: Referable[UInt]) =
        val brOff3 = if fbtbOffBits == 3 then off.asBits else (off.asBits ## 0.B(1))
        val brPc = (pc.asBits.bits(63, fbtbBlockBits) ## off.asBits ## 0.B(fbtbAlignBits)).asUInt

        // Parallel block-indexed TAGE + BHT + Loop direction lookup (indices independent of FBTB off!).
        predictor.map { (bhtValid, bhtHigh, specGhr, _, _, _, _, _, _, tageTables, loopPred, _) =>
          val (bHit, bHigh) = if wideC then
            val bhtBlkIdx = pc.asBits.bits(bhtIndexBits + alignBits - 1, 4).asUInt
            val v8 = slice8At(bhtValid, bhtEntries, bhtBlkIdx)
            val h8 = slice8At(bhtHigh, bhtEntries, bhtBlkIdx)
            (bitAt(v8, 8, off), bitAt(h8, 8, off))
          else
            val bhtIdx = brPc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
            (bitAt(bhtValid, bhtEntries, bhtIdx), bitAt(bhtHigh, bhtEntries, bhtIdx))
          val baseP = bHit.?(bHigh, true.B)
          val tabs = tageTables.get
          val tRes = (0 until 4).map { k =>
            val ti = tageIdx(pc, specGhr, k)
            val tb = tageTagBase(pc, specGhr, k)
            val tg = tageTagWithOff(tb, brOff3)
            val th = bitAt(tabs(k).v, tageEntries, ti) & (tabs(k).tag.ref(ti) === tg)
            val tp = bitAt(tabs(k).c2, tageEntries, ti)
            (th, tp)
          }
          val tageP = tRes(3)._1.?(tRes(3)._2, tRes(2)._1.?(tRes(2)._2, tRes(1)._1.?(tRes(1)._2, tRes(0)._1.?(tRes(0)._2, baseP))))
          loopPred.map { lp =>
            val li = loopIdx(pc)
            val lHit = bitAt(lp.valid, loopEntries, li) & (lp.past.ref(li) =/= 0.U(10)) &
              (lp.conf.ref(li) === 3.U(2)) & (lp.tag.ref(li) === loopTagWithOff(loopTagBase(pc), brOff3))
            val lDir = bitAt(lp.dir, loopEntries, li)
            val lExit = lp.specIter.ref(li) === lp.past.ref(li)
            lHit.?(lExit.?(!lDir, lDir), tageP)
          }.getOrElse(tageP)
        }.getOrElse(true.B)

      // In a packet with two targets, an earlier not-taken branch should
      // not hide a later taken one. Compare both offsets in parallel using
      // the same block-indexed tables.
      val take0 = if wideC then hit0 & ((k0.ref(idx) =/= 1.U(2)) | direction(off0)) else hit0
      val take1 = if wideC then hit1 & ((k1.ref(idx) =/= 1.U(2)) | direction(off1)) else hit1
      val pick0 = take0 & (!take1 | (off0 <= off1))
      if wideC then
        fbtbPredTaken := take0 | take1
        // Select target fragments with independent way enables.
        val pick1 = take1 & (!take0 | (off1 < off0))
        val useRas = curRasHas & ((pick0 & (k0.ref(idx) === 2.U(2))) | (pick1 & (k1.ref(idx) === 2.U(2))))
        val tgt = pick0.?(tg0.ref(idx).asBits, 0.B(fbtbTargetBits)) |
          pick1.?(tg1.ref(idx).asBits, 0.B(fbtbTargetBits))
        val high = pc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits)
        fbtbNextPc := useRas.?(curRasTop, (high ## tgt ## 0.B(fbtbAlignBits)).asUInt)
      else
        val kind = pick0.?(k0.ref(idx), k1.ref(idx))
        fbtbPredTaken := (hit0 | hit1) & ((kind =/= 1.U(2)) | direction(pick0.?(off0, off1)))
        val tgtField = pick0.?(tg0.ref(idx), tg1.ref(idx))
        val tgtFull = (pc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits) ## tgtField.asBits ## 0.B(fbtbAlignBits)).asUInt
        fbtbNextPc := ((kind === 2.U(2)) & curRasHas).?(curRasTop, tgtFull)
    }

    // Decoupled I-Queue with 0-cycle empty/near-empty bypass for BOTH wideC and !wideC!
    val available = (queued + (if wideC then localReturnedCount else returnedCount)).asBits.bits(countBits - 1, 0).asUInt
    val offered = Wire(UInt(32 - Integer.numberOfLeadingZeros(width)))
    val take = Wire(UInt(countBits))
    val wcShift = Option.when(wideC)(Wire(UInt(countBits)))
    val remaining = Wire(UInt(countBits))
    val outPackets = Wire(Vec(width, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    val view = Option.when(!wideC)(Wire(Vec(capacity + words, new FetchPacket(hypervisor = parameter.enableHypervisorMode))))
    if wideC then
      for i <- 0 until width do
        val fromBuf = i.U(countBits) < queued
        outPackets(i) :<= incoming(i)
        for q <- 1 to i do
          when(queued === q.U(countBits)) { outPackets(i) :<= incoming(i - q) }
        when(fromBuf) { outPackets(i) :<= buffer(i) }
      val raw = queued +
        pipeCanRetire.?(rawUnpackedCount, 0.U(packetCountBits))
      val live = (0 until width).map { lane =>
        (raw > lane.U(countBits)) & !(pipeCanRetire & stopBefore.get(lane))
      }
      val bypass = balOrBits((0 until width).map { lane =>
        val last = if lane + 1 == width then live(lane)
          else live(lane) & !live(lane + 1)
        last.?((lane + 1).B(held.asBits.width), 0.B(held.asBits.width))
      })
      offered := (held =/= 0.U).?(held, bypass.asUInt)
      DitDahA1Formal.safety(parameter):
        val capped = (available >= width.U).?(width.U, available)
        DitDahA1Formal.assertActive((held =/= 0.U) | (offered === capped),
          "frontend_bypass_prefix")
      // A taken branch always keeps at least one instruction.
      io.output.valid := !flush & ((queued =/= 0.U) | (pipeCanRetire & (rawUnpackedCount =/= 0.U)))
      io.output.bits.count := offered
      for i <- 0 until width do
        io.output.bits.packets(i) :<= outPackets(i)
        if entries != 0 then
          io.output.bits.packets(i).predictedPc.get := outPackets(i).predictedTaken.?(outPackets(i).predictedPc.get, 0.U(64))
      // A short, unheld transfer empties the queue. Its shift amount
      // cannot affect a live entry, so select the sources before prediction.
      val shift = (held =/= 0.U).?(held, width.U(countBits))
      wcShift.get := shift
      take := io.output.ready.?(shift, 0.U(countBits))
      // Precompute shifted and unshifted occupancies in parallel with direction
      // prediction so output.ready only drives the final 2:1 select.
      def remFor(cnt: Referable[UInt], tk: Referable[UInt]) =
        val av = (queued + cnt).asBits.bits(countBits - 1, 0).asUInt
        (av > tk).?((av - tk).asBits.bits(countBits - 1, 0).asUInt, 0.U(countBits))
      val baseCnt = pipeCanRetire.?(rawUnpackedCount, 0.U(packetCountBits))
      val remNoShiftBase = (queued + baseCnt).asBits.bits(countBits - 1, 0).asUInt
      val remShiftBase = remFor(baseCnt, shift)
      if parameter.enableBranchPrediction then
        val remNoShiftSlots = (0 until 9).map(r => (queued + (wcRawSlot.get(r) + 1.U(4)).asBits.bits(packetCountBits - 1, 0).asUInt).asBits.bits(countBits - 1, 0).asUInt)
        val remShiftSlots = (0 until 9).map(r => remFor((wcRawSlot.get(r) + 1.U(4)).asBits.bits(packetCountBits - 1, 0).asUInt, shift))
        val remNoShiftTaken = balOrBits((0 until 9).map(r => wcRawFirstHot.get(r).?(remNoShiftSlots(r).asBits, 0.B(countBits)))).asUInt
        val remShiftTaken = balOrBits((0 until 9).map(r => wcRawFirstHot.get(r).?(remShiftSlots(r).asBits, 0.B(countBits)))).asUInt
        remaining := io.output.ready.?(localPredicted.?(remShiftTaken, remShiftBase), localPredicted.?(remNoShiftTaken, remNoShiftBase))
      else
        remaining := io.output.ready.?(remShiftBase, remNoShiftBase)
      DitDahA1Formal.safety(parameter):
        val consumed = (io.output.valid & io.output.ready).?(offered, 0.U(countBits))
        DitDahA1Formal.assertActive(flush | (remaining === (available - consumed).asBits.bits(countBits - 1, 0).asUInt),
          "frontend_queue_balance")
        DitDahA1Formal.assertActive(flush | (remaining === 0.U) | (take === consumed),
          "frontend_live_shift")
    else
      for i <- 0 until capacity + words do
        view.get(i) :<= incoming.ref((i.U(countBits) - queued).asBits.bits(countBits - 1, 0).asUInt)
        if i < capacity then when(i.U(countBits) < queued) { view.get(i) :<= buffer(i) }
      offered := (held =/= 0.U).?(held, (available >= width.U).?(width.U, available))
        .asBits.bits(31 - Integer.numberOfLeadingZeros(width), 0).asUInt
      take := (io.output.valid & io.output.ready).?(offered, 0.U(countBits))
      remaining := (available - take).asBits.bits(countBits - 1, 0).asUInt
      io.output.valid := (available =/= 0.U) & !flush
      io.output.bits.count := offered
      for i <- 0 until width do
        outPackets(i) :<= view.get(i)
        io.output.bits.packets(i) :<= view.get(i)

    fetch.io.output.ready := fetchReady
    val expected = if parameter.frontendFetchWords == 1 then 1.U(fetchCountBits) else
      (parameter.frontendFetchWords.U(fetchCountBits) - requestPc.asBits.bits(Integer.numberOfTrailingZeros(parameter.frontendFetchWords) + 1, 2).asUInt)
        .asBits.bits(fetchCountBits - 1, 0).asUInt
    val expectedHalfs = if wideC then
      (8.U(4) - requestPc.asBits.bits(3, 1).asUInt).asBits.bits(3, 0).asUInt
    else 1.U(4)
    val localAvailable = (queued + localReturnedCount).asBits.bits(countBits - 1, 0).asUInt
    val owned = (if parameter.iCacheBytes != 0 && capacity > words then localAvailable else remaining) +
      (pending & !(if parameter.fastFetchLocal then localReturned else returned)).?(reserved, 0.U(packetCountBits))
    val expectedReturn = if twoOwners then
      (parameter.fetchWords.U(fetchCountBits) - activePc.asBits.bits(Integer.numberOfTrailingZeros(parameter.fetchWords) + 1, 2).asUInt)
        .asBits.bits(fetchCountBits - 1, 0).asUInt
    else reserved
    val predMatch = if useFbtb then headPredTaken & predicted & predMatchedTarget & !activeFault else false.B
    val localPredMatch = if useFbtb then headPredTaken & localPredicted & localPredMatchedTarget & !activeFault else false.B
    val fetchShort = returned & (activeCount < expectedReturn)
    val localFetchShort = localReturned & (activeCount < expectedReturn)
    val short = if wideC then fetchShort & !predicted & !activeFault
      else if useFbtb then fetchShort & !predicted
      else returned & (returnedCount < expectedReturn)
    val localShort = if wideC then localFetchShort & !localPredicted & !activeFault
      else if useFbtb then localFetchShort & !localPredicted
      else localReturned & (localReturnedCount < expectedReturn)
    val predMismatch = if useFbtb then returned & !activeFault & ((predicted & !predMatch) | (headPredTaken & !predicted)) else predicted
    val localPredMismatch = if useFbtb then localReturned & !activeFault & ((localPredicted & !localPredMatch) | (headPredTaken & !localPredicted)) else localPredicted
    val stop = short | predMismatch | (returned & activeFault)
    val localStop = localShort | localPredMismatch | (localReturned & activeFault)
    val queuedFault = balOr((0 until capacity).map(i => (i.U(countBits) < queued) & buffer(i).fault))
    val admit = if wideC then !cancelTail.get & !queuedFault & (pendingCount.get =/= 2.U(2))
      else if twoOwners then !cancelTail.get & !localStop &
      (if words > width then !queuedFault else queued === 0.U) &
      ((pendingCount.get =/= 2.U(2)) | localReturned)
    else if parameter.fastFetchLocal && capacity >= 2 then !queuedFault & (queued <= (capacity - 2).U(countBits))
    else !queuedFault & !(returned & activeFault) & !short & (owned + expected <= capacity.U)
    fetch.io.localOutputReady.foreach(_ := (if wideC then !pipeValid.get | queueCanReceive else if twoOwners then queueCanReceive else true.B))
    fetch.io.localRequestValid.foreach(_ := booted & !io.halt & !faultPending & admit)
    fetch.io.request.valid := booted & !flush & !io.halt & !faultPending & admit
    val accepted = fetch.io.request.valid & fetch.io.request.ready

    if wideC then
      when(fetchPop) {
        pipePacket.get :<= fetch.io.output.bits
        pipeParcel.get := fetch.io.parcelData.get
        pipePredTaken.get := fbtb.map(_._12).getOrElse(false.B)
        pipePredPc.get := fbtb.map(_._13).getOrElse(0.U(64))
      }
      when(flush | (returned & stop)) {
        pipeValid.get := false.B
      }.otherwise {
        when(fetchPop) {
          pipeValid.get := true.B
        }.otherwise {
          when(returned) { pipeValid.get := false.B }
        }
      }
    if twoOwners then
      val count = pendingCount.get
      val popEvt = if wideC then fetchPop else returned
      when(flush | stop) { count := 0.U(2) }.otherwise {
        count := (count + accepted.asBits.asUInt - popEvt.asBits.asUInt).asBits.bits(1, 0).asUInt
      }
      val remAfterPop = (count - popEvt.asBits.asUInt).asBits.bits(1, 0).asUInt
      cancelTail.get := (if wideC then !flush & stop & ((remAfterPop =/= 0.U(2)) | accepted)
        else !flush & stop & (count === 2.U(2)))

    // 2-Way FBTB training (supports all 16b branches at off 0..7 and all 32b branches at off 0..6, ±128 MiB targets).
    fbtb.foreach { (v0, v1, t0, t1, o0, o1, k0, k1, tg0, tg1, lru, headTaken, headPc, tailTaken, tailPc) =>
      val popEvt = if wideC then fetchPop else returned
      when(popEvt) { headTaken := tailTaken; headPc := tailPc }
      when(accepted) {
        when((pendingCount.get === 0.U(2)) | (popEvt & (pendingCount.get === 1.U(2)))) {
          headTaken := fbtbPredTaken; headPc := fbtbNextPc
        }.otherwise {
          tailTaken := fbtbPredTaken; tailPc := fbtbNextPc
        }
      }
      when(flush | stop) { headTaken := false.B; tailTaken := false.B }

      val canTrainIf1 = returned & !flush & !activeFault & predicted & !predMatch &
        (predictedPc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits) === activePc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits)) &
        (if parameter.enableC then !predictedPc.asBits.bit(0) else predictedPc.asBits.bits(1, 0) === 0.B(2))
      val tidx = activePc.asBits.bits(fbtbIndexBits + fbtbBlockBits - 1, fbtbBlockBits).asUInt
      val ttag = activePc.asBits.bits(fbtbTagBits + fbtbIndexBits + fbtbBlockBits - 1, fbtbIndexBits + fbtbBlockBits).asUInt
      val ttgt = predictedPc.asBits.bits(fbtbTargetBits + fbtbAlignBits - 1, fbtbAlignBits).asUInt
      val invalidate = io.prediction.get.clear | io.invalidate.getOrElse(false.B)
      def setMask(idx: Referable[UInt]) = (1.U(fbtbSets) << idx).asBits.bits(fbtbSets - 1, 0)

      // Register F2 training by 1 cycle in wideC to keep FBTB write off the F2 path.
      val trValid = if wideC then
        val r = RegInit(false.B); r := canTrainIf1 & !invalidate; r
      else canTrainIf1
      val trIdx = if wideC then { val r = Reg(UInt(fbtbIndexBits)); when(canTrainIf1) { r := tidx }; r } else tidx
      val trTag = if wideC then { val r = Reg(UInt(fbtbTagBits)); when(canTrainIf1) { r := ttag }; r } else ttag
      val trOff = if wideC then { val r = Reg(UInt(fbtbOffBits)); when(canTrainIf1) { r := predSlotOff }; r } else predSlotOff
      val trKind = if wideC then { val r = Reg(UInt(2)); when(canTrainIf1) { r := predKind }; r } else predKind
      val trTgt = if wideC then { val r = Reg(UInt(fbtbTargetBits)); when(canTrainIf1) { r := ttgt }; r } else ttgt
      val clrValid = if wideC then
        val r = RegInit(false.B); r := returned & !flush & !activeFault & headPredTaken & !predicted & carryOut & !invalidate; r
      else false.B
      val clrIdx = if wideC then { val r = Reg(UInt(fbtbIndexBits)); when(returned & headPredTaken & !predicted & carryOut) { r := tidx }; r } else tidx

      val u = regPredUpd.get
      val canTrainEx = u.valid & !invalidate & ((u.cond & u.taken) | !u.cond) &
        (u.nextPc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits) === u.pc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits)) &
        (if parameter.enableC then !u.nextPc.asBits.bit(0) else u.nextPc.asBits.bits(1, 0) === 0.B(2))
      val eidx = u.pc.asBits.bits(fbtbIndexBits + fbtbBlockBits - 1, fbtbBlockBits).asUInt
      val etag = u.pc.asBits.bits(fbtbTagBits + fbtbIndexBits + fbtbBlockBits - 1, fbtbIndexBits + fbtbBlockBits).asUInt
      val eoff = u.pc.asBits.bits(fbtbBlockBits - 1, fbtbAlignBits).asUInt
      val etgt = u.nextPc.asBits.bits(fbtbTargetBits + fbtbAlignBits - 1, fbtbAlignBits).asUInt
      val ekind = u.isRet.?(2.U(2), u.isCall.?(3.U(2), u.cond.?(1.U(2), 0.U(2))))
      val notTrailing = if wideC then (eoff =/= 7.U(3)) | u.compressed else true.B
      val trainEx = canTrainEx & notTrailing

      // Unified single-port FBTB write (trValid has priority over trainEx on same-cycle collision).
      val wrValid = !invalidate & (trValid | trainEx)
      val useTr = trValid
      val wIdx = useTr.?(trIdx, eidx)
      val wTag = useTr.?(trTag, etag)
      val wOff = useTr.?(trOff, eoff)
      val wKind = useTr.?(trKind, ekind)
      val wTgt = useTr.?(trTgt, etgt)
      val wMask = setMask(wIdx)
      val w0V = bitAt(v0, fbtbSets, wIdx)
      val w1V = bitAt(v1, fbtbSets, wIdx)
      val w0Same = w0V & (t0.ref(wIdx) === wTag) & (o0.ref(wIdx) === wOff)
      val w1Same = w1V & (t1.ref(wIdx) === wTag) & (o1.ref(wIdx) === wOff)
      val w0KeepRet = !useTr & !u.cond & w0Same & (k0.ref(wIdx) === 2.U(2))
      val w1KeepRet = !useTr & !u.cond & w1Same & (k1.ref(wIdx) === 2.U(2))
      val lruBit = bitAt(lru, fbtbSets, wIdx)
      val pickWay1 = w1Same | (!w0Same & (w0V & (!w1V | lruBit)))
      val wrWay0 = wrValid & !pickWay1 & !w0KeepRet
      val wrWay1 = wrValid & pickWay1 & !w1KeepRet
      val clrMask = clrValid.?(setMask(clrIdx), 0.B(fbtbSets))
      v0 := invalidate.?(0.B(fbtbSets), (v0 & ~clrMask) | wrWay0.?(wMask, 0.B(fbtbSets)))
      v1 := invalidate.?(0.B(fbtbSets), (v1 & ~clrMask) | wrWay1.?(wMask, 0.B(fbtbSets)))
      when(wrWay0) {
        t0.ref(wIdx) := wTag; o0.ref(wIdx) := wOff; k0.ref(wIdx) := wKind; tg0.ref(wIdx) := wTgt
        lru := lru | wMask
      }
      when(wrWay1) {
        t1.ref(wIdx) := wTag; o1.ref(wIdx) := wOff; k1.ref(wIdx) := wKind; tg1.ref(wIdx) := wTgt
        lru := lru & ~wMask
      }
      when(invalidate) { lru := 0.B(fbtbSets) }
    }

    when(!flush) {
      queued := remaining
      held := (io.output.valid & !io.output.ready).?(offered, 0.U)
      if wideC then
        val shift = wcShift.get
        for i <- 0 until capacity do
          // Precompute indices and shift source from registers so output.ready
          // only drives a 2:1 index select and final write enables.
          val fromBuf0 = i.U(countBits) < queued
          val incIdx0 = (i.U(countBits) - queued).asBits.bits(2, 0).asUInt
          val append0 = !fromBuf0 & pipeCanRetire
          val pos1 = (shift + i.U(countBits)).asBits.bits(countBits - 1, 0).asUInt
          val fromBuf1 = pos1 < queued
          val bufSrc1 = buffer.ref(pos1.asBits.bits(3, 0).asUInt)
          val incIdx1 = (pos1 - queued).asBits.bits(2, 0).asUInt
          val shiftQueued1 = fromBuf1 & (shift =/= 0.U)
          val append1 = !fromBuf1 & pipeCanRetire
          val incSrc = incoming.ref(io.output.ready.?(incIdx1, incIdx0))
          when(io.output.ready & shiftQueued1) { buffer(i) :<= bufSrc1 }
          when(io.output.ready.?(append1, append0)) { buffer(i) :<= incSrc }
      else
        for i <- 0 until capacity do
          when(i.U(countBits) < remaining) { buffer(i) :<= view.get.ref((take + i.U(countBits)).asBits.bits(countBits - 1, 0).asUInt) }
    }
    when(io.output.valid & io.output.ready) {
      for i <- 0 until width do
        when((i.U < offered) & outPackets(i).fault) { faultPending := true.B }
    }
    if wideC then
      val nextBlockPc = (fastInc(requestPc.asBits.bits(63, 4).asUInt, 60).asBits ## 0.B(4)).asUInt
      when(accepted) {
        pending := true.B
        pendingPc := requestPc
        reserved := expected
        pc := fbtbPredTaken.?(fbtbNextPc, nextBlockPc)
        tag := (tag + expectedHalfs).asBits.bits(7, 0).asUInt
      }
      when(returned) {
        pending := false.B
        when(short | (headPredTaken & !predicted & !activeFault)) {
          pc := fetchedEndPc
        }
        when(predicted & !predMatch) { pc := predictedPc }
        when(activeFault | predicted) {
          carryValid.get := false.B
        }.otherwise {
          carryValid.get := carryOut
          carryHalf.get := carryOutHalf
          carryPc.get := carryOutPc
          carryTag.get := (pipePacket.get.tag + wideCUnpackedCount).asBits.bits(7, 0).asUInt
        }
      }
    else
      when(returned) {
        pending := false.B
        if parameter.enableC && !twoOwners then pc := (fetched.pc + fetched.length).asBits.bits(63, 0).asUInt
        when(short | (headPredTaken & !predicted & !fetched.fault)) {
          pc := (fetched.pc + (returnedCount << 2)).asBits.bits(63, 0).asUInt
        }
        when(predicted & !predMatch) { pc := predictedPc }
      }
      when(accepted) {
        pending := true.B
        val acceptedPc = if fastC then returned.?(nextSeqPc, pc) else requestPc
        pendingPc := acceptedPc
        reserved := expected
        pc := (if parameter.enableC && !twoOwners then acceptedPc
          else fbtbPredTaken.?(fbtbNextPc, (requestPc + (expected << 2)).asBits.bits(63, 0).asUInt))
        tag := (tag + expected).asBits.bits(7, 0).asUInt
      }
    when(flush) {
      val fetchRestart = pendingCount.map(count => (count =/= 0.U(2)).?(fetch.io.output.bits.pc, pc)).getOrElse(pending.?(pendingPc, pc))
      val pipeRestart = pipeValid.map(v => v.?(carryValid.get.?(carryPc.get, pipePacket.get.pc), fetchRestart)).getOrElse(fetchRestart)
      val carryRestart = carryValid.map(v => v.?(carryPc.get, pipeRestart)).getOrElse(pipeRestart)
      pc := (queued =/= 0.U).?(buffer(0).pc, carryRestart)
      queued := 0.U
      held := 0.U
      pending := false.B
      carryValid.foreach(_ := false.B)
    }
    when(io.redirect) { pc := io.redirectPc; faultPending := false.B }
    if parameter.enableExternalResetVector then
      val bootReg = booted.asInstanceOf[Reg[Bool]]
      when(!bootReg) {
        bootReg := true.B
        when(!io.redirect) { pc := io.resetVector.get }
      }

    if wideC then
      DitDahA1CoreFormal.frontend(
        parameter, io, booted, returned, flush, stop, activePc, activeFault, pipeParcel.get,
        carryValid.get, carryHalf.get, carryPc.get, carryTag.get,
        carryOut, carryOutHalf, carryOutPc, (pipePacket.get.tag + wideCUnpackedCount).asBits.bits(7, 0).asUInt, fetchedEndPc,
        rawUnpackedCount, returnedCount, predicted, headPredTaken, incoming,
        accepted, pc, fbtbPredTaken,
        pipeValid.get, pipePacket.get, s2Trailing16b
      )
