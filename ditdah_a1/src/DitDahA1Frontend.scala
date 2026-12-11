// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

@generator
object DitDahA1Frontend extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1FrontendIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Frontend"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateFrontend()
    val io = summon[Interface[DitDahA1FrontendIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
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
    fetch.io.request.bits.tag := tag
    fetch.io.cancel := io.redirect
    if parameter.iCacheBytes != 0 || parameter.wideUncachedFetch then fetch.io.invalidate.get := io.invalidate.get
    io.memory :<>= fetch.io.memory
    fetch.io.fetchLine.foreach(_ := io.fetchLine.get)
    val width = parameter.issueWidth
    val words = parameter.frontendFetchWords
    val fetchCountBits = parameter.frontendFetchCountBits
    val twoOwners = parameter.fetchWords > 1
    val capacity = parameter.frontendCapacity
    val countBits = 32 - Integer.numberOfLeadingZeros(capacity + words)
    val queued = RegInit(0.U(countBits))
    val buffer = Reg(Vec(capacity, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    val held = RegInit(0.U(32 - Integer.numberOfLeadingZeros(width)))
    fetch.io.allowNonIdempotent.foreach(_ := io.backendIdle.get & (queued === 0.U) & (held === 0.U) & !fetch.io.localOutputValid.getOrElse(fetch.io.output.valid))
    val pending = RegInit(false.B)
    val pendingPc = Reg(UInt(64))
    val pendingCount = Option.when(twoOwners)(RegInit(0.U(2)))
    val cancelTail = Option.when(twoOwners)(RegInit(false.B))
    fetch.io.cancelYounger.foreach(_ := cancelTail.get)
    val reserved = Reg(UInt(fetchCountBits))
    val faultPending = RegInit(false.B)
    val flush = io.redirect | io.invalidate.getOrElse(false.B)
    val entries = parameter.branchPredictorEntries
    val useTage = entries >= 64
    val btbEntries = if useTage then 8 else entries
    val bhtIndexBits = if entries == 0 then 0 else Integer.numberOfTrailingZeros(entries)
    val btbIndexBits = if btbEntries == 0 then 0 else Integer.numberOfTrailingZeros(btbEntries)
    val alignBits = if parameter.enableC then 1 else 2
    val ghrBits = math.min(6, bhtIndexBits)
    val rasDepth = 8
    val ras = Option.when(useTage) {
      val stack = Reg(Vec(rasDepth, UInt(64)))
      val sp = RegInit(0.U(3))
      val cnt = RegInit(0.U(4))
      (stack, sp, cnt)
    }
    val useFbtb = twoOwners && parameter.enableBranchPrediction && !parameter.enableC && entries >= 64
    val fbtbEntries = 64
    val fbtbIndexBits = 6
    val fbtbTagBits = 12
    val fbtbTargetBits = 20
    val fbtb = Option.when(useFbtb) {
      val valid = RegInit(0.B(fbtbEntries))
      val tags = Reg(Vec(fbtbEntries, UInt(fbtbTagBits)))
      val offs = Reg(Vec(fbtbEntries, UInt(2)))
      val kinds = Reg(Vec(fbtbEntries, UInt(2)))
      val targets = Reg(Vec(fbtbEntries, UInt(fbtbTargetBits)))
      val headTaken = RegInit(false.B)
      val headPc = Reg(UInt(64))
      val tailTaken = RegInit(false.B)
      val tailPc = Reg(UInt(64))
      (valid, tags, offs, kinds, targets, headTaken, headPc, tailTaken, tailPc)
    }
    val t1Entries = 64
    val t2Entries = 64
    val tageTagBits = 7
    val predictor = io.prediction.map { update =>
      val bhtValid = RegInit(0.B(entries))
      val bhtHigh = RegInit(0.B(entries))
      val bhtLow = RegInit(0.B(entries))
      val specGhr = RegInit(0.U(20))
      val retGhr = RegInit(0.U(20))
      val btbValid = RegInit(0.B(btbEntries))
      val tags = Reg(Vec(btbEntries, UInt(64 - alignBits - btbIndexBits)))
      val targets = Reg(Vec(btbEntries, UInt(64)))
      val btbCond = Option.when(!useTage)(Reg(Vec(btbEntries, Bool())))
      val t1 = Option.when(useTage) {
        (RegInit(0.B(t1Entries)), Reg(Vec(t1Entries, UInt(tageTagBits))), RegInit(0.B(t1Entries)), RegInit(0.B(t1Entries)))
      }
      val t2 = Option.when(useTage) {
        (RegInit(0.B(t2Entries)), Reg(Vec(t2Entries, UInt(tageTagBits))), RegInit(0.B(t2Entries)), RegInit(0.B(t2Entries)))
      }
      def t1Idx(a: Referable[UInt], h: Referable[UInt]) =
        (a.asBits.bits(alignBits + 5, alignBits) ^ h.asBits.bits(5, 0) ^ h.asBits.bits(11, 6)).asUInt
      def t1Tag(a: Referable[UInt], h: Referable[UInt]) =
        (a.asBits.bits(alignBits + 12, alignBits + 6) ^ h.asBits.bits(6, 0) ^ (h.asBits.bits(11, 7) ## h.asBits.bits(1, 0))).asUInt
      def t2Idx(a: Referable[UInt], h: Referable[UInt]) =
        (a.asBits.bits(alignBits + 5, alignBits) ^ h.asBits.bits(5, 0) ^ h.asBits.bits(11, 6) ^ h.asBits.bits(17, 12) ^ (0.B(4) ## h.asBits.bits(19, 18))).asUInt
      def t2Tag(a: Referable[UInt], h: Referable[UInt]) =
        (a.asBits.bits(alignBits + 12, alignBits + 6) ^ h.asBits.bits(6, 0) ^ h.asBits.bits(13, 7) ^ (0.B(1) ## h.asBits.bits(19, 14))).asUInt
      val bhtIdx = update.pc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
      val btbIdx = update.pc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
      val btbTag = update.pc.asBits.bits(63, btbIndexBits + alignBits).asUInt
      val bhtHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0)
      val counter = ((bhtHigh.asUInt >> bhtIdx).asBits.bit(0).asBits ## (bhtLow.asUInt >> bhtIdx).asBits.bit(0).asBits).asUInt
      val increment = (counter === 3.U(2)).?(counter, (counter + 1.U(2)).asBits.bits(1, 0).asUInt)
      val decrement = (counter === 0.U(2)).?(counter, (counter - 1.U(2)).asBits.bits(1, 0).asUInt)
      val nextCnt = bhtHit.?(update.taken.?(increment, decrement), update.taken.?(2.U(2), 1.U(2)))
      val entryMask = (1.U(entries) << bhtIdx).asBits.bits(entries - 1, 0)
      val nextRetGhr = (update.history.asBits.bits(18, 0) ## update.taken.asBits).asUInt
      if useTage then
        val (t1v, t1t, t1h, t1l) = t1.get
        val (t2v, t2t, t2h, t2l) = t2.get
        val u1Idx = t1Idx(update.pc, update.history)
        val u1Tag = t1Tag(update.pc, update.history)
        val u1Hit = (t1v.asUInt >> u1Idx).asBits.bit(0) & (t1t.ref(u1Idx) === u1Tag)
        val u1Cnt = ((t1h.asUInt >> u1Idx).asBits.bit(0).asBits ## (t1l.asUInt >> u1Idx).asBits.bit(0).asBits).asUInt
        val u1Next = update.taken.?((u1Cnt === 3.U(2)).?(u1Cnt, (u1Cnt + 1.U(2)).asBits.bits(1, 0).asUInt),
          (u1Cnt === 0.U(2)).?(u1Cnt, (u1Cnt - 1.U(2)).asBits.bits(1, 0).asUInt))
        val u1Mask = (1.U(t1Entries) << u1Idx).asBits.bits(t1Entries - 1, 0)
        val u2Idx = t2Idx(update.pc, update.history)
        val u2Tag = t2Tag(update.pc, update.history)
        val u2Hit = (t2v.asUInt >> u2Idx).asBits.bit(0) & (t2t.ref(u2Idx) === u2Tag)
        val u2Cnt = ((t2h.asUInt >> u2Idx).asBits.bit(0).asBits ## (t2l.asUInt >> u2Idx).asBits.bit(0).asBits).asUInt
        val u2Next = update.taken.?((u2Cnt === 3.U(2)).?(u2Cnt, (u2Cnt + 1.U(2)).asBits.bits(1, 0).asUInt),
          (u2Cnt === 0.U(2)).?(u2Cnt, (u2Cnt - 1.U(2)).asBits.bits(1, 0).asUInt))
        val u2Mask = (1.U(t2Entries) << u2Idx).asBits.bits(t2Entries - 1, 0)
        when(update.valid & !update.clear & update.conditional) {
          retGhr := nextRetGhr
          when(u2Hit) {
            t2h := (t2h & ~u2Mask) | u2Next.asBits.bit(1).?(u2Mask, 0.B(t2Entries))
            t2l := (t2l & ~u2Mask) | u2Next.asBits.bit(0).?(u2Mask, 0.B(t2Entries))
          }.otherwise {
            when(u1Hit) {
              t1h := (t1h & ~u1Mask) | u1Next.asBits.bit(1).?(u1Mask, 0.B(t1Entries))
              t1l := (t1l & ~u1Mask) | u1Next.asBits.bit(0).?(u1Mask, 0.B(t1Entries))
              when(update.mispredicted) {
                t2v := t2v | u2Mask
                t2t.ref(u2Idx) := u2Tag
                t2h := (t2h & ~u2Mask) | update.taken.?(u2Mask, 0.B(t2Entries))
                t2l := (t2l & ~u2Mask) | (!update.taken).?(u2Mask, 0.B(t2Entries))
              }
            }.otherwise {
              bhtValid := bhtValid | entryMask
              bhtHigh := (bhtHigh & ~entryMask) | nextCnt.asBits.bit(1).?(entryMask, 0.B(entries))
              bhtLow := (bhtLow & ~entryMask) | nextCnt.asBits.bit(0).?(entryMask, 0.B(entries))
              when(update.mispredicted) {
                t1v := t1v | u1Mask
                t1t.ref(u1Idx) := u1Tag
                t1h := (t1h & ~u1Mask) | update.taken.?(u1Mask, 0.B(t1Entries))
                t1l := (t1l & ~u1Mask) | (!update.taken).?(u1Mask, 0.B(t1Entries))
              }
            }
          }
        }
      else
        val fullHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0) &
          (tags.ref(btbIdx) === btbTag) & (btbCond.get.ref(btbIdx) === update.conditional)
        val fullNextCnt = fullHit.?(update.taken.?(increment, decrement), update.taken.?(2.U(2), 1.U(2)))
        when(update.valid & !update.clear) {
          bhtValid := bhtValid | entryMask
          bhtHigh := (bhtHigh & ~entryMask) | fullNextCnt.asBits.bit(1).?(entryMask, 0.B(entries))
          bhtLow := (bhtLow & ~entryMask) | fullNextCnt.asBits.bit(0).?(entryMask, 0.B(entries))
          tags.ref(btbIdx) := btbTag
          targets.ref(btbIdx) := update.nextPc
          btbCond.get.ref(btbIdx) := update.conditional
          when(update.conditional) { retGhr := nextRetGhr }
        }
      if useTage then
        when(update.valid & !update.clear & !update.conditional) {
          btbValid := btbValid | (1.U(btbEntries) << btbIdx).asBits.bits(btbEntries - 1, 0)
          tags.ref(btbIdx) := btbTag
          targets.ref(btbIdx) := update.nextPc
        }
      when(update.clear) {
        bhtValid := 0.B(entries); btbValid := 0.B(btbEntries); specGhr := 0.U(20); retGhr := 0.U(20)
        t1.foreach(_._1 := 0.B(t1Entries)); t2.foreach(_._1 := 0.B(t2Entries))
      }
      (bhtValid, bhtHigh, specGhr, retGhr, nextRetGhr, btbValid, tags, targets, t1, t2, btbCond)
    }
    val queueCanReceive = if words > width then queued <= (capacity - words).U(countBits)
    else queued === 0.U
    val fetchReady = !flush & (if twoOwners then queueCanReceive else true.B)
    val returned = fetch.io.output.valid & fetchReady
    val localReturned = if twoOwners then fetch.io.localOutputValid.get & queueCanReceive
      else if parameter.fastFetchLocal then fetch.io.localOutputValid.get
      else returned
    val fetched = fetch.io.output.bits
    val nextSeqPc = if parameter.enableC && parameter.iCacheBytes != 0 then
      val nextOff13 = ((0.B(1) ## fetched.pc.asBits.bits(11, 0)).asUInt + fetched.length).asBits
      val nextHi52 = nextOff13.bit(12).?((fetched.pc.asBits.bits(63, 12).asUInt + 1.U(52)).asBits.bits(51, 0), fetched.pc.asBits.bits(63, 12))
      val nxt = (nextHi52 ## nextOff13.bits(11, 0)).asUInt
      when(localReturned) { requestPc := nxt }
      nxt
    else pc
    val incoming = Wire(Vec(words, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    for i <- 0 until words do
      incoming(i).pc := (fetched.pc + (4 * i).U(64)).asBits.bits(63, 0).asUInt
      incoming(i).tag := (fetched.tag + i.U(8)).asBits.bits(7, 0).asUInt
      incoming(i).predictedTaken := false.B
      incoming(i).predictedPc.get := 0.U(64)
      incoming(i).predictedHistory.get := 0.U(20)
      incoming(i).instruction := (if i == 0 then fetched.instruction else fetched.following.get(i - 1))
      incoming(i).length := (if parameter.enableC then fetched.length else 4.U(3))
      incoming(i).fault := (if i == 0 then fetched.fault else false.B)
      incoming(i).cause := (if i == 0 then fetched.cause else 0.U(64))
      incoming(i).tval := (if i == 0 then fetched.tval else 0.U(64))
      incoming(i).guestValue.foreach(_ := (if i == 0 then fetched.guestValue.get else 0.U(62)))
      incoming(i).implicitRead.foreach(_ := (if i == 0 then fetched.implicitRead.get else false.B))
      incoming(i).gva.foreach(_ := (if i == 0 then fetched.gva.get else false.B))
    val returnedCount = Wire(UInt(fetchCountBits))
    returnedCount := returned.?(fetched.count.getOrElse(1.U(1)), 0.U(fetchCountBits))
    val localReturnedCount = Wire(UInt(fetchCountBits))
    localReturnedCount := localReturned.?(fetched.count.getOrElse(1.U(1)), 0.U(fetchCountBits))
    val predicted = Wire(Bool())
    predicted := false.B
    val localPredicted = Wire(Bool())
    localPredicted := false.B
    val predMatchedTarget = Wire(Bool()); predMatchedTarget := false.B
    val localPredMatchedTarget = Wire(Bool()); localPredMatchedTarget := false.B
    val predSlotOff = Wire(UInt(2)); predSlotOff := 0.U(2)
    val predKind = Wire(UInt(2)); predKind := 0.U(2)
    val rasPush = Wire(Bool()); rasPush := false.B
    val rasPop = Wire(Bool()); rasPop := false.B
    val rasPushAddr = Wire(UInt(64)); rasPushAddr := 0.U(64)
    val headPredTaken = fbtb.map(_._6).getOrElse(false.B)
    val headPredPc = fbtb.map(_._7).getOrElse(0.U(64))
    if parameter.enableBranchPrediction then
      val curGhr = predictor.map(_._3).getOrElse(0.U(20))
      val takenVec = Wire(Vec(words, Bool()))
      val branchVec = Wire(Vec(words, Bool()))
      val dirVec = Wire(Vec(words, Bool()))
      val targetVec = Wire(Vec(words, UInt(64)))
      val matchVec = Wire(Vec(words, Bool()))
      val isCallVec = Wire(Vec(words, Bool()))
      val isRetVec = Wire(Vec(words, Bool()))
      val firstBrSlot = Wire(UInt(2)); firstBrSlot := 0.U(2)
      val firstBrPc = Wire(UInt(64)); firstBrPc := incoming(0).pc
      val hasBr = Wire(Bool()); hasBr := false.B
      for i <- (0 until words).reverse do
        val insnPre = if parameter.enableC then (incoming(i).length === 2.U(3)).?(DitDahA1Compressed(incoming(i).instruction, parameter), incoming(i).instruction.asBits) else incoming(i).instruction.asBits
        val isBrPre = (insnPre.bits(6, 0) === 0x63.B(7)) &
          ((insnPre.bits(14, 12) === 0.B(3)) | (insnPre.bits(14, 12) === 1.B(3)) | insnPre.bit(14))
        when(isBrPre) { firstBrSlot := i.U(2); firstBrPc := incoming(i).pc; hasBr := true.B }
      val sharedTageHit = Wire(Bool()); sharedTageHit := false.B
      val sharedTagePred = Wire(Bool()); sharedTagePred := false.B
      predictor.foreach { (_, _, _, _, _, _, _, _, t1, t2, _) =>
        if useTage then
          val (t1v, t1t, t1h, _) = t1.get
          val (t2v, t2t, t2h, _) = t2.get
          val i1 = (firstBrPc.asBits.bits(alignBits + 5, alignBits) ^ curGhr.asBits.bits(5, 0) ^ curGhr.asBits.bits(11, 6)).asUInt
          val g1 = (firstBrPc.asBits.bits(alignBits + 12, alignBits + 6) ^ curGhr.asBits.bits(6, 0) ^ (curGhr.asBits.bits(11, 7) ## curGhr.asBits.bits(1, 0))).asUInt
          val h1 = (t1v.asUInt >> i1).asBits.bit(0) & (t1t.ref(i1) === g1)
          val p1 = (t1h.asUInt >> i1).asBits.bit(0)
          val i2 = (firstBrPc.asBits.bits(alignBits + 5, alignBits) ^ curGhr.asBits.bits(5, 0) ^ curGhr.asBits.bits(11, 6) ^ curGhr.asBits.bits(17, 12) ^ (0.B(4) ## curGhr.asBits.bits(19, 18))).asUInt
          val g2 = (firstBrPc.asBits.bits(alignBits + 12, alignBits + 6) ^ curGhr.asBits.bits(6, 0) ^ curGhr.asBits.bits(13, 7) ^ (0.B(1) ## curGhr.asBits.bits(19, 14))).asUInt
          val h2 = (t2v.asUInt >> i2).asBits.bit(0) & (t2t.ref(i2) === g2)
          val p2 = (t2h.asUInt >> i2).asBits.bit(0)
          sharedTageHit := h2 | h1
          sharedTagePred := h2.?(p2, p1)
      }
      for i <- 0 until words do
        val insn = if parameter.enableC then (incoming(i).length === 2.U(3)).?(DitDahA1Compressed(incoming(i).instruction, parameter), incoming(i).instruction.asBits) else incoming(i).instruction.asBits
        val jump = insn.bits(6, 0) === 0x6f.B(7)
        val branch = (insn.bits(6, 0) === 0x63.B(7)) &
          ((insn.bits(14, 12) === 0.B(3)) | (insn.bits(14, 12) === 1.B(3)) | insn.bit(14))
        val indirect = (insn.bits(6, 0) === 0x67.B(7)) & (insn.bits(14, 12) === 0.B(3))
        val rd = insn.bits(11, 7).asUInt
        val rs1 = insn.bits(19, 15).asUInt
        val isLinkRd = (rd === 1.U(5)) | (rd === 5.U(5))
        val isLinkRs1 = (rs1 === 1.U(5)) | (rs1 === 5.U(5))
        isCallVec(i) := (jump | indirect) & isLinkRd
        isRetVec(i) := indirect & !isLinkRd & isLinkRs1
        val direction = Wire(Bool())
        val indirectHit = Wire(Bool())
        direction := insn.bit(31)
        indirectHit := false.B
        val branchOffset = (insn.bit(31).?(((BigInt(1) << 51) - 1).B(51), 0.B(51)) ## insn.bits(31, 31) ## insn.bits(7, 7) ## insn.bits(30, 25) ## insn.bits(11, 8) ## 0.B(1)).asUInt
        val jumpOffset = (insn.bit(31).?(((BigInt(1) << 43) - 1).B(43), 0.B(43)) ## insn.bits(31, 31) ## insn.bits(19, 12) ## insn.bits(20, 20) ## insn.bits(30, 21) ## 0.B(1)).asUInt
        val target = Wire(UInt(64))
        target := (incoming(i).pc + jump.?(jumpOffset, branchOffset)).asBits.bits(63, 0).asUInt
        incoming(i).predictedHistory.get := curGhr
        predictor.foreach { (bhtValid, bhtHigh, _, _, _, btbValid, tags, targets, _, _, btbCond) =>
          val bhtIdx = incoming(i).pc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
          val bhtHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0)
          val learnedDirection = (bhtHigh.asUInt >> bhtIdx).asBits.bit(0)
          val btbIdx = incoming(i).pc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
          if useTage then
            val basePred = bhtHit.?(learnedDirection, insn.bit(31))
            direction := (sharedTageHit & (firstBrSlot === i.U(2))).?(sharedTagePred, basePred)
            val btbHit = (btbValid.asUInt >> btbIdx).asBits.bit(0) &
              (tags.ref(btbIdx) === incoming(i).pc.asBits.bits(63, btbIndexBits + alignBits).asUInt)
            val rasHit = ras.map { (_, _, cnt) => isRetVec(i) & (cnt =/= 0.U(4)) }.getOrElse(false.B)
            indirectHit := indirect & (rasHit | btbHit)
            when(indirect & btbHit) { target := targets.ref(btbIdx) }
            ras.foreach { (stack, sp, _) =>
              val topIdx = (sp - 1.U(3)).asBits.bits(2, 0).asUInt
              when(rasHit) { target := stack.ref(topIdx) }
            }
          else
            val fullHit = bhtHit & (tags.ref(btbIdx) === incoming(i).pc.asBits.bits(63, btbIndexBits + alignBits).asUInt)
            direction := (fullHit & btbCond.get.ref(btbIdx)).?(learnedDirection, insn.bit(31))
            indirectHit := indirect & fullHit & !btbCond.get.ref(btbIdx)
            when(indirectHit) { target := targets.ref(btbIdx) }
        }
        branchVec(i) := branch
        dirVec(i) := direction
        val taken = jump | (branch & direction) | indirectHit
        takenVec(i) := taken
        targetVec(i) := target
        matchVec(i) := headPredPc === target
        incoming(i).predictedTaken := taken & !fetched.fault
        if entries != 0 then incoming(i).predictedPc.get := (taken & !fetched.fault).?(target, 0.U(64))
      for i <- (0 until words).reverse do
        when(returned & !fetched.fault & (i.U < fetched.count.getOrElse(1.U(1))) & takenVec(i)) {
          predicted := true.B
          predMatchedTarget := matchVec(i)
          predSlotOff := (fetched.pc.asBits.bits(3, 2).asUInt + i.U(2)).asBits.bits(1, 0).asUInt
          predKind := isRetVec(i).?(2.U(2), isCallVec(i).?(3.U(2), branchVec(i).?(1.U(2), 0.U(2))))
          returnedCount := (i + 1).U(fetchCountBits)
          predictedPc := targetVec(i)
          if !twoOwners then requestPc := targetVec(i)
          rasPush := isCallVec(i)
          rasPop := isRetVec(i) & !isCallVec(i)
          rasPushAddr := (incoming(i).pc + incoming(i).length).asBits.bits(63, 0).asUInt
        }
        when(localReturned & !fetched.fault & (i.U < fetched.count.getOrElse(1.U(1))) & takenVec(i)) {
          localPredicted := true.B
          localPredMatchedTarget := matchVec(i)
          localReturnedCount := (i + 1).U(fetchCountBits)
        }
      predictor.foreach { (_, _, specGhr, retGhr, nextRetGhr, _, _, _, _, _, _) =>
        val update = io.prediction.get
        var gStep: Referable[UInt] = specGhr
        for i <- 0 until words do
          incoming(i).predictedHistory.get := gStep
          val shifted = (gStep.asBits.bits(18, 0) ## dirVec(i).asBits).asUInt
          gStep = ((i.U < returnedCount) & branchVec(i)).?(shifted, gStep)
        when(returned & !flush & !fetched.fault) {
          specGhr := gStep
        }
        when(io.redirect & !update.clear) {
          specGhr := (update.valid & update.conditional).?(nextRetGhr, retGhr)
        }
      }
    ras.foreach { (stack, sp, cnt) =>
      when(flush) {
        sp := 0.U(3); cnt := 0.U(4)
      }.otherwise {
        when(rasPush) {
          stack.ref(sp) := rasPushAddr
          sp := (sp + 1.U(3)).asBits.bits(2, 0).asUInt
          when(cnt < rasDepth.U(4)) { cnt := (cnt + 1.U(4)).asBits.bits(3, 0).asUInt }
        }.otherwise {
          when(rasPop & (cnt =/= 0.U(4))) {
            sp := (sp - 1.U(3)).asBits.bits(2, 0).asUInt
            cnt := (cnt - 1.U(4)).asBits.bits(3, 0).asUInt
          }
        }
      }
    }
    val fbtbPredTaken = Wire(Bool()); fbtbPredTaken := false.B
    val fbtbNextPc = Wire(UInt(64)); fbtbNextPc := 0.U(64)
    fbtb.foreach { (fValid, fTags, fOffs, fKinds, fTargets, _, _, _, _) =>
      val idx = pc.asBits.bits(fbtbIndexBits + 3, 4).asUInt
      val tag = pc.asBits.bits(fbtbTagBits + fbtbIndexBits + 3, fbtbIndexBits + 4).asUInt
      val off = fOffs.ref(idx)
      val kind = fKinds.ref(idx)
      val hit = (fValid.asUInt >> idx).asBits.bit(0) & (fTags.ref(idx) === tag) & (off >= pc.asBits.bits(3, 2).asUInt)
      val condTaken = predictor.map { (bhtValid, bhtHigh, specGhr, _, _, _, _, _, t1, t2, _) =>
        val brPc = (pc.asBits.bits(63, 4) ## off.asBits ## 0.B(2)).asUInt
        val bhtIdx = brPc.asBits.bits(bhtIndexBits + 1, 2).asUInt
        val bHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0)
        val bHigh = (bhtHigh.asUInt >> bhtIdx).asBits.bit(0)
        val baseP = bHit.?(bHigh, true.B)
        if useTage then
          val (t1v, t1t, t1h, _) = t1.get
          val (t2v, t2t, t2h, _) = t2.get
          val i1 = (brPc.asBits.bits(7, 2) ^ specGhr.asBits.bits(5, 0) ^ specGhr.asBits.bits(11, 6)).asUInt
          val g1 = (brPc.asBits.bits(14, 8) ^ specGhr.asBits.bits(6, 0) ^ (specGhr.asBits.bits(11, 7) ## specGhr.asBits.bits(1, 0))).asUInt
          val h1 = (t1v.asUInt >> i1).asBits.bit(0) & (t1t.ref(i1) === g1)
          val p1 = (t1h.asUInt >> i1).asBits.bit(0)
          val i2 = (brPc.asBits.bits(7, 2) ^ specGhr.asBits.bits(5, 0) ^ specGhr.asBits.bits(11, 6) ^ specGhr.asBits.bits(17, 12) ^ (0.B(4) ## specGhr.asBits.bits(19, 18))).asUInt
          val g2 = (brPc.asBits.bits(14, 8) ^ specGhr.asBits.bits(6, 0) ^ specGhr.asBits.bits(13, 7) ^ (0.B(1) ## specGhr.asBits.bits(19, 14))).asUInt
          val h2 = (t2v.asUInt >> i2).asBits.bit(0) & (t2t.ref(i2) === g2)
          val p2 = (t2h.asUInt >> i2).asBits.bit(0)
          h2.?(p2, h1.?(p1, baseP))
        else baseP
      }.getOrElse(true.B)
      val tgtFull = (pc.asBits.bits(63, fbtbTargetBits + 2) ## fTargets.ref(idx).asBits ## 0.B(2)).asUInt
      val rasTop = ras.map { (stack, sp, _) => stack.ref((sp - 1.U(3)).asBits.bits(2, 0).asUInt) }.getOrElse(tgtFull)
      val rasHas = ras.map { (_, _, cnt) => cnt =/= 0.U(4) }.getOrElse(false.B)
      fbtbPredTaken := hit & ((kind =/= 1.U(2)) | condTaken)
      fbtbNextPc := ((kind === 2.U(2)) & rasHas).?(rasTop, tgtFull)
    }
    val available = (queued + returnedCount).asBits.bits(countBits - 1, 0).asUInt
    val view = Wire(Vec(capacity + words, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    for i <- 0 until capacity + words do
      view(i) :<= incoming.ref((i.U(countBits) - queued).asBits.bits(countBits - 1, 0).asUInt)
      if i < capacity then when(i.U(countBits) < queued) { view(i) :<= buffer(i) }
    val offered = (held =/= 0.U).?(held, (available >= width.U).?(width.U, available))
      .asBits.bits(31 - Integer.numberOfLeadingZeros(width), 0).asUInt
    val take = (io.output.valid & io.output.ready).?(offered, 0.U(countBits))
    val remaining = (available - take).asBits.bits(countBits - 1, 0).asUInt
    io.output.valid := (available =/= 0.U) & !flush
    io.output.bits.count := offered
    for i <- 0 until width do io.output.bits.packets(i) :<= view(i)
    fetch.io.output.ready := fetchReady
    val expected = if words == 1 then 1.U(fetchCountBits) else
      (words.U(fetchCountBits) - requestPc.asBits.bits(Integer.numberOfTrailingZeros(words) + 1, 2).asUInt)
        .asBits.bits(fetchCountBits - 1, 0).asUInt
    val localAvailable = (queued + localReturnedCount).asBits.bits(countBits - 1, 0).asUInt
    val owned = (if parameter.iCacheBytes != 0 && capacity > words then localAvailable else remaining) +
      (pending & !(if parameter.fastFetchLocal then localReturned else returned)).?(reserved, 0.U(fetchCountBits))
    val expectedReturn = if twoOwners then
      (words.U(fetchCountBits) - fetched.pc.asBits.bits(Integer.numberOfTrailingZeros(words) + 1, 2).asUInt)
    else reserved
    val predMatch = if useFbtb then headPredTaken & predicted & predMatchedTarget & !fetched.fault else false.B
    val localPredMatch = if useFbtb then headPredTaken & localPredicted & localPredMatchedTarget & !fetched.fault else false.B
    val fetchShort = returned & (fetched.count.getOrElse(1.U(1)) < expectedReturn)
    val localFetchShort = localReturned & (fetched.count.getOrElse(1.U(1)) < expectedReturn)
    val short = if useFbtb then fetchShort & !predicted else returned & (returnedCount < expectedReturn)
    val localShort = if useFbtb then localFetchShort & !localPredicted else localReturned & (localReturnedCount < expectedReturn)
    val predMismatch = if useFbtb then returned & !fetched.fault & ((predicted & !predMatch) | (headPredTaken & !predicted)) else predicted
    val localPredMismatch = if useFbtb then localReturned & !fetched.fault & ((localPredicted & !localPredMatch) | (headPredTaken & !localPredicted)) else localPredicted
    val stop = short | predMismatch | (returned & fetched.fault)
    val localStop = localShort | localPredMismatch | (localReturned & fetched.fault)
    val queuedFault = (0 until capacity).map(i => (i.U(countBits) < queued) & buffer(i).fault).reduce(_ | _)
    val admit = if twoOwners then !cancelTail.get & !localStop &
      (if words > width then !queuedFault else queued === 0.U) &
      ((pendingCount.get =/= 2.U(2)) | localReturned)
    else if parameter.fastFetchLocal && capacity >= 2 then !queuedFault & (queued <= (capacity - 2).U(countBits))
    else !queuedFault & !(returned & fetched.fault) & !short & (owned + expected <= capacity.U)
    fetch.io.localOutputReady.foreach(_ := (if twoOwners then queueCanReceive else true.B))
    fetch.io.localRequestValid.foreach(_ := !io.halt & !faultPending & admit)
    fetch.io.request.valid := booted & !flush & !io.halt & !faultPending & admit
    val accepted = fetch.io.request.valid & fetch.io.request.ready
    if twoOwners then {
      val count = pendingCount.get
      when(flush | stop) { count := 0.U(2) }.otherwise {
        count := (count + accepted.asBits.asUInt - returned.asBits.asUInt).asBits.bits(1, 0).asUInt
      }
      cancelTail.get := !flush & stop & (count === 2.U(2))
    }
    fbtb.foreach { (fValid, fTags, fOffs, fKinds, fTargets, headTaken, headPc, tailTaken, tailPc) =>
      when(returned) { headTaken := tailTaken; headPc := tailPc }
      when(accepted) {
        when((pendingCount.get === 0.U(2)) | (returned & (pendingCount.get === 1.U(2)))) {
          headTaken := fbtbPredTaken; headPc := fbtbNextPc
        }.otherwise {
          tailTaken := fbtbPredTaken; tailPc := fbtbNextPc
        }
      }
      when(flush | stop) { headTaken := false.B; tailTaken := false.B }
      val canTrainIf1 = returned & !flush & !fetched.fault & predicted & !predMatch &
        (predictedPc.asBits.bits(63, fbtbTargetBits + 2) === fetched.pc.asBits.bits(63, fbtbTargetBits + 2)) & (predictedPc.asBits.bits(1, 0) === 0.B(2))
      when(canTrainIf1) {
        val tidx = fetched.pc.asBits.bits(fbtbIndexBits + 3, 4).asUInt
        fValid := fValid | (1.U(fbtbEntries) << tidx).asBits.bits(fbtbEntries - 1, 0)
        fTags.ref(tidx) := fetched.pc.asBits.bits(fbtbTagBits + fbtbIndexBits + 3, fbtbIndexBits + 4).asUInt
        fOffs.ref(tidx) := predSlotOff
        fKinds.ref(tidx) := predKind
        fTargets.ref(tidx) := predictedPc.asBits.bits(fbtbTargetBits + 1, 2).asUInt
      }
      io.prediction.foreach { update =>
        val canTrainEx = update.valid & !update.clear & ((update.conditional & update.taken) | !update.conditional) &
          (update.nextPc.asBits.bits(63, fbtbTargetBits + 2) === update.pc.asBits.bits(63, fbtbTargetBits + 2)) & (update.nextPc.asBits.bits(1, 0) === 0.B(2))
        val eidx = update.pc.asBits.bits(fbtbIndexBits + 3, 4).asUInt
        val etag = update.pc.asBits.bits(fbtbTagBits + fbtbIndexBits + 3, fbtbIndexBits + 4).asUInt
        val eoff = update.pc.asBits.bits(3, 2).asUInt
        val keepRet = !update.conditional & (fValid.asUInt >> eidx).asBits.bit(0) &
          (fTags.ref(eidx) === etag) & (fOffs.ref(eidx) === eoff) & (fKinds.ref(eidx) === 2.U(2))
        when(canTrainEx & !keepRet) {
          fValid := fValid | (1.U(fbtbEntries) << eidx).asBits.bits(fbtbEntries - 1, 0)
          fTags.ref(eidx) := etag
          fOffs.ref(eidx) := eoff
          fKinds.ref(eidx) := update.conditional.?(1.U(2), 0.U(2))
          fTargets.ref(eidx) := update.nextPc.asBits.bits(fbtbTargetBits + 1, 2).asUInt
        }
        when(update.clear) { fValid := 0.B(fbtbEntries) }
      }
      io.invalidate.foreach { inv => when(inv) { fValid := 0.B(fbtbEntries) } }
    }
    when(!flush) {
      queued := remaining
      held := (io.output.valid & !io.output.ready).?(offered, 0.U)
      for i <- 0 until capacity do
        when(i.U(countBits) < remaining) { buffer(i) :<= view.ref((take + i.U(countBits)).asBits.bits(countBits - 1, 0).asUInt) }
    }
    when(io.output.valid & io.output.ready) {
      for i <- 0 until width do
        when((i.U < offered) & view(i).fault) { faultPending := true.B }
    }
    when(returned) {
      pending := false.B
      if parameter.enableC then pc := (fetched.pc + fetched.length).asBits.bits(63, 0).asUInt
      when(short | (headPredTaken & !predicted & !fetched.fault)) { pc := (fetched.pc + (returnedCount << 2)).asBits.bits(63, 0).asUInt }
      when(predicted & !predMatch) { pc := predictedPc }
    }
    when(accepted) {
      pending := true.B
      val acceptedPc = if parameter.enableC && parameter.iCacheBytes != 0 then returned.?(nextSeqPc, pc) else requestPc
      pendingPc := acceptedPc
      reserved := expected
      pc := (if parameter.enableC then acceptedPc else fbtbPredTaken.?(fbtbNextPc, (requestPc + (expected << 2)).asBits.bits(63, 0).asUInt))
      tag := (tag + expected).asBits.bits(7, 0).asUInt
    }
    when(flush) {
      val restart = pendingCount.map(count => (count =/= 0.U(2)).?(fetched.pc, pc)).getOrElse(pending.?(pendingPc, pc))
      pc := (queued =/= 0.U).?(buffer(0).pc, restart)
      queued := 0.U
      held := 0.U
      pending := false.B
    }
    when(io.redirect) { pc := io.redirectPc; faultPending := false.B }
    if parameter.enableExternalResetVector then
      val bootReg = booted.asInstanceOf[Reg[Bool]]
      when(!bootReg) {
        bootReg := true.B
        when(!io.redirect) { pc := io.resetVector.get }
      }
