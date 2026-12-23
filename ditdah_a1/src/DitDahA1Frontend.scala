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
    val uValid = Option.when(wideC)(RegInit(false.B))
    val uPackets = Option.when(wideC)(Reg(Vec(words, new FetchPacket(hypervisor = parameter.enableHypervisorMode))))
    val uFetchedPc = Option.when(wideC)(Reg(UInt(64)))
    val uFetchedCount = Option.when(wideC)(Reg(UInt(fetchCountBits)))
    val uFetchedFault = Option.when(wideC)(RegInit(false.B))
    val uFetchedEndPc = Option.when(wideC)(Reg(UInt(64)))
    val uRawCount = Option.when(wideC)(Reg(UInt(packetCountBits)))
    val uCarryOut = Option.when(wideC)(RegInit(false.B))
    val uCarryOutHalf = Option.when(wideC)(Reg(UInt(16)))
    val uCarryOutPc = Option.when(wideC)(Reg(UInt(64)))
    val uCarryOutTag = Option.when(wideC)(Reg(UInt(8)))
    val uPredTaken = Option.when(wideC)(RegInit(false.B))
    val uPredPc = Option.when(wideC)(Reg(UInt(64)))
    val uCarryValidSnap = Option.when(wideC)(RegInit(false.B))
    val uCarryHalfSnap = Option.when(wideC)(Reg(UInt(16)))
    val uCarryPcSnap = Option.when(wideC)(Reg(UInt(64)))
    val uParcelSnap = Option.when(wideC)(Reg(UInt(32 * parameter.fetchWords)))
    val uJump = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, Bool())))
    val uBranch = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, Bool())))
    val uIndirect = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, Bool())))
    val uCall = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, Bool())))
    val uRet = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, Bool())))
    val uStaticDir = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, Bool())))
    val uTarget = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, UInt(64))))
    val uLinkAddr = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, UInt(64))))
    val uSlotOff = Option.when(wideC && parameter.enableBranchPrediction)(Reg(Vec(words, UInt(2))))
    val uFirstBrSlot = Option.when(wideC && parameter.enableBranchPrediction)(Reg(UInt(2)))
    val uFirstBrPc = Option.when(wideC && parameter.enableBranchPrediction)(Reg(UInt(64)))
    val uIndHit = Option.when(wideC && parameter.enableBranchPrediction && parameter.branchPredictorEntries >= 64)(Reg(Vec(words, Bool())))
    val uIndTarget = Option.when(wideC && parameter.enableBranchPrediction && parameter.branchPredictorEntries >= 64)(Reg(Vec(words, UInt(64))))
    val uBaseDir = Option.when(wideC && parameter.enableBranchPrediction && parameter.branchPredictorEntries >= 64)(Reg(Vec(words, Bool())))
    fetch.io.allowNonIdempotent.foreach(_ := io.backendIdle.get & (queued === 0.U) & (held === 0.U) & !uValid.getOrElse(false.B) & !pipeValid.getOrElse(false.B) & !fetch.io.localOutputValid.getOrElse(fetch.io.output.valid))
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
    val useFbtb = twoOwners && parameter.enableBranchPrediction && entries >= 64
    val fbtbAlignBits = if parameter.enableC then 1 else 2
    val fbtbBlockBits = fbtbAlignBits + 2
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
      val nextRetGhr = (update.history.asBits.bits(18, 0) ## update.taken.asBits).asUInt
      if useTage then
        // Register table training inputs by 1 cycle to break execute -> TAGE update path;
        // retGhr / specGhr recovery remains immediate on the redirect cycle.
        val updValid = RegInit(false.B)
        val updPc = Reg(UInt(64))
        val updNextPc = Reg(UInt(64))
        val updCond = Reg(Bool())
        val updTaken = Reg(Bool())
        val updMispred = Reg(Bool())
        val updHist = Reg(UInt(20))
        updValid := update.valid & !update.clear
        when(update.valid & !update.clear) {
          updPc := update.pc
          updNextPc := update.nextPc
          updCond := update.conditional
          updTaken := update.taken
          updMispred := update.mispredicted
          updHist := update.history
        }
        when(update.valid & !update.clear & update.conditional) {
          retGhr := nextRetGhr
        }
        val bhtIdx = updPc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
        val btbIdx = updPc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
        val btbTag = updPc.asBits.bits(63, btbIndexBits + alignBits).asUInt
        val bhtHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0)
        val counter = ((bhtHigh.asUInt >> bhtIdx).asBits.bit(0).asBits ## (bhtLow.asUInt >> bhtIdx).asBits.bit(0).asBits).asUInt
        val increment = (counter === 3.U(2)).?(counter, (counter + 1.U(2)).asBits.bits(1, 0).asUInt)
        val decrement = (counter === 0.U(2)).?(counter, (counter - 1.U(2)).asBits.bits(1, 0).asUInt)
        val nextCnt = bhtHit.?(updTaken.?(increment, decrement), updTaken.?(2.U(2), 1.U(2)))
        val entryMask = (1.U(entries) << bhtIdx).asBits.bits(entries - 1, 0)
        val (t1v, t1t, t1h, t1l) = t1.get
        val (t2v, t2t, t2h, t2l) = t2.get
        val u1Idx = t1Idx(updPc, updHist)
        val u1Tag = t1Tag(updPc, updHist)
        val u1Hit = (t1v.asUInt >> u1Idx).asBits.bit(0) & (t1t.ref(u1Idx) === u1Tag)
        val u1Cnt = ((t1h.asUInt >> u1Idx).asBits.bit(0).asBits ## (t1l.asUInt >> u1Idx).asBits.bit(0).asBits).asUInt
        val u1Next = updTaken.?((u1Cnt === 3.U(2)).?(u1Cnt, (u1Cnt + 1.U(2)).asBits.bits(1, 0).asUInt),
          (u1Cnt === 0.U(2)).?(u1Cnt, (u1Cnt - 1.U(2)).asBits.bits(1, 0).asUInt))
        val u1Mask = (1.U(t1Entries) << u1Idx).asBits.bits(t1Entries - 1, 0)
        val u2Idx = t2Idx(updPc, updHist)
        val u2Tag = t2Tag(updPc, updHist)
        val u2Hit = (t2v.asUInt >> u2Idx).asBits.bit(0) & (t2t.ref(u2Idx) === u2Tag)
        val u2Cnt = ((t2h.asUInt >> u2Idx).asBits.bit(0).asBits ## (t2l.asUInt >> u2Idx).asBits.bit(0).asBits).asUInt
        val u2Next = updTaken.?((u2Cnt === 3.U(2)).?(u2Cnt, (u2Cnt + 1.U(2)).asBits.bits(1, 0).asUInt),
          (u2Cnt === 0.U(2)).?(u2Cnt, (u2Cnt - 1.U(2)).asBits.bits(1, 0).asUInt))
        val u2Mask = (1.U(t2Entries) << u2Idx).asBits.bits(t2Entries - 1, 0)
        when(updValid & !update.clear & updCond) {
          when(u2Hit) {
            t2h := (t2h & ~u2Mask) | u2Next.asBits.bit(1).?(u2Mask, 0.B(t2Entries))
            t2l := (t2l & ~u2Mask) | u2Next.asBits.bit(0).?(u2Mask, 0.B(t2Entries))
          }.otherwise {
            when(u1Hit) {
              t1h := (t1h & ~u1Mask) | u1Next.asBits.bit(1).?(u1Mask, 0.B(t1Entries))
              t1l := (t1l & ~u1Mask) | u1Next.asBits.bit(0).?(u1Mask, 0.B(t1Entries))
              when(updMispred) {
                t2v := t2v | u2Mask
                t2t.ref(u2Idx) := u2Tag
                t2h := (t2h & ~u2Mask) | updTaken.?(u2Mask, 0.B(t2Entries))
                t2l := (t2l & ~u2Mask) | (!updTaken).?(u2Mask, 0.B(t2Entries))
              }
            }.otherwise {
              bhtValid := bhtValid | entryMask
              bhtHigh := (bhtHigh & ~entryMask) | nextCnt.asBits.bit(1).?(entryMask, 0.B(entries))
              bhtLow := (bhtLow & ~entryMask) | nextCnt.asBits.bit(0).?(entryMask, 0.B(entries))
              when(updMispred) {
                t1v := t1v | u1Mask
                t1t.ref(u1Idx) := u1Tag
                t1h := (t1h & ~u1Mask) | updTaken.?(u1Mask, 0.B(t1Entries))
                t1l := (t1l & ~u1Mask) | (!updTaken).?(u1Mask, 0.B(t1Entries))
              }
            }
          }
        }
        when(updValid & !update.clear & !updCond) {
          btbValid := btbValid | (1.U(btbEntries) << btbIdx).asBits.bits(btbEntries - 1, 0)
          tags.ref(btbIdx) := btbTag
          targets.ref(btbIdx) := updNextPc
        }
      else
        val bhtIdx = update.pc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
        val btbIdx = update.pc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
        val btbTag = update.pc.asBits.bits(63, btbIndexBits + alignBits).asUInt
        val bhtHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0)
        val counter = ((bhtHigh.asUInt >> bhtIdx).asBits.bit(0).asBits ## (bhtLow.asUInt >> bhtIdx).asBits.bit(0).asBits).asUInt
        val increment = (counter === 3.U(2)).?(counter, (counter + 1.U(2)).asBits.bits(1, 0).asUInt)
        val decrement = (counter === 0.U(2)).?(counter, (counter - 1.U(2)).asBits.bits(1, 0).asUInt)
        val entryMask = (1.U(entries) << bhtIdx).asBits.bits(entries - 1, 0)
        val fullHit = bhtHit &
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
      when(update.clear) {
        bhtValid := 0.B(entries); btbValid := 0.B(btbEntries); specGhr := 0.U(20); retGhr := 0.U(20)
        t1.foreach(_._1 := 0.B(t1Entries)); t2.foreach(_._1 := 0.B(t2Entries))
      }
      (bhtValid, bhtHigh, specGhr, retGhr, nextRetGhr, btbValid, tags, targets, t1, t2, btbCond)
    }
    val queueCanReceive = if words > width then queued <= (capacity - words).U(countBits)
    else queued === 0.U
    val uCanRetire = uValid.map(_ & queueCanReceive).getOrElse(false.B)
    val pipeReady = uValid.map(!_ | queueCanReceive).getOrElse(false.B)
    val pipeFire = pipeValid.map(_ & pipeReady).getOrElse(false.B)
    val fetchReady = if wideC then !flush & (!pipeValid.get | pipeReady)
      else !flush & (if twoOwners then queueCanReceive else true.B)
    val fetchPop = fetch.io.output.valid & fetchReady
    val returned = if wideC then !flush & uCanRetire else fetch.io.output.valid & fetchReady
    val localReturned = if wideC then uCanRetire
      else if twoOwners then fetch.io.localOutputValid.get & queueCanReceive
      else if parameter.fastFetchLocal then fetch.io.localOutputValid.get
      else returned
    val fetched = fetch.io.output.bits
    val activePc = if wideC then uFetchedPc.get else fetched.pc
    val activeFault = if wideC then uFetchedFault.get else fetched.fault
    val activeCount = if wideC then uFetchedCount.get else fetched.count.getOrElse(1.U(1))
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
    val s2Pkt0 = Option.when(wideC)(Wire(new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    val s2Trailing16b = Wire(Bool()); s2Trailing16b := false.B
    val restoreCarryWire = Wire(Bool()); restoreCarryWire := false.B
    if wideC then
      val pPkt = pipePacket.get
      val parcel = pipeParcel.get
      val h = (0 until 4).map(k => parcel.asBits.bits(16 * k + 15, 16 * k).asUInt)
      val is32 = h.map(hw => hw.asBits.bits(1, 0) === 3.B(2))
      val validHalfs = ((pPkt.count.get.asBits ## 0.B(1)).asUInt - pPkt.pc.asBits.bit(1).asBits.asUInt).asBits.bits(2, 0).asUInt
      val cv = carryValid.get
      val s0 = !cv
      val s1 = !(s0 & is32(0))
      val s2 = !(s1 & is32(1))
      val s3 = !(s2 & is32(2))
      val starts = Vector(s0, s1, s2, s3)
      val comp0 = s0 & (!is32(0) | (validHalfs >= 2.U(3)))
      val comp1 = s1 & (validHalfs >= 2.U(3)) & (!is32(1) | (validHalfs >= 3.U(3)))
      val comp2 = s2 & (validHalfs >= 3.U(3)) & (!is32(2) | (validHalfs >= 4.U(3)))
      val comp3 = s3 & (validHalfs >= 4.U(3)) & !is32(3)
      val lastIs = (0 until 4).map(k => validHalfs === (k + 1).U(3))
      carryOut := !pPkt.fault & ((0 until 4).map(k => lastIs(k) & starts(k) & is32(k)).reduce(_ | _))
      s2Trailing16b := (0 until 4).map(k => lastIs(k) & starts(k) & !is32(k)).reduce(_ | _)
      carryOutHalf := (0 until 4).map(k => lastIs(k).?(h(k).asBits, 0.B(16))).reduce(_ | _).asUInt
      val carryOutOff = (validHalfs - 1.U(3)).asBits.bits(1, 0).asUInt
      val pcBlk = pPkt.pc.asBits.bits(63, 3)
      val pcOff = pPkt.pc.asBits.bits(2, 1).asUInt
      def blkPc(off: Referable[UInt]) = (pcBlk ## off.asBits.bits(1, 0) ## 0.B(1)).asUInt
      def fastInc(x: Referable[UInt], bits: Int): Referable[UInt] =
        if bits <= 8 then (x + 1.U(bits)).asBits.bits(bits - 1, 0).asUInt
        else
          val half = bits / 2
          val loBits = x.asBits.bits(half - 1, 0)
          val loInc = fastInc(loBits.asUInt, half)
          val loCarry = loBits === ((BigInt(1) << half) - 1).B(half)
          val hiBits = x.asBits.bits(bits - 1, half)
          val hiInc = fastInc(hiBits.asUInt, bits - half)
          (loCarry.?(hiInc.asBits, hiBits) ## loInc.asBits).asUInt
      def fastDec(x: Referable[UInt], bits: Int): Referable[UInt] =
        if bits <= 8 then (x - 1.U(bits)).asBits.bits(bits - 1, 0).asUInt
        else
          val half = bits / 2
          val loBits = x.asBits.bits(half - 1, 0)
          val loDec = fastDec(loBits.asUInt, half)
          val loBorrow = loBits === 0.B(half)
          val hiBits = x.asBits.bits(bits - 1, half)
          val hiDec = fastDec(hiBits.asUInt, bits - half)
          (loBorrow.?(hiDec.asBits, hiBits) ## loDec.asBits).asUInt
      def fastAddLen(pcVal: Referable[UInt], lenVal: Referable[UInt], hi52Same: Referable[UInt], hi52Inc: Referable[UInt]) =
        val lo7 = ((0.B(1) ## pcVal.asBits.bits(5, 0)).asUInt + lenVal).asBits
        val mid6 = pcVal.asBits.bits(11, 6)
        val mid6Inc = (mid6.asUInt + 1.U(6)).asBits.bits(5, 0)
        val midCarry = lo7.bit(6) & (mid6 === 63.B(6))
        val hi = midCarry.?(hi52Inc, hi52Same)
        (hi.asBits ## lo7.bit(6).?(mid6Inc, mid6) ## lo7.bits(5, 0)).asUInt
      val pktHi52 = pPkt.pc.asBits.bits(63, 12).asUInt
      val pktHi52Inc = fastInc(pktHi52, 52)
      carryOutPc := blkPc((pcOff + carryOutOff).asBits.bits(1, 0).asUInt)
      fetchedEndPc := fastAddLen(pPkt.pc, (validHalfs.asBits ## 0.B(1)).asUInt, pktHi52, pktHi52Inc)
      val has0 = cv | comp0
      wideCUnpackedCount := ((0.B(2) ## has0.asBits).asUInt + (0.B(2) ## comp1.asBits).asUInt +
        (0.B(2) ## comp2.asBits).asUInt + (0.B(2) ## comp3.asBits).asUInt).asBits.bits(packetCountBits - 1, 0).asUInt
      val s2RawCount = pPkt.fault.?(1.U(packetCountBits), wideCUnpackedCount)
      val slotCInsn = (h(0).asBits ## carryHalf.get.asBits).asUInt
      val slot0Insn = is32(0).?((h(1).asBits ## h(0).asBits).asUInt, (0.B(16) ## h(0).asBits).asUInt)
      val slot1Insn = is32(1).?((h(2).asBits ## h(1).asBits).asUInt, (0.B(16) ## h(1).asBits).asUInt)
      val slot2Insn = is32(2).?((h(3).asBits ## h(2).asBits).asUInt, (0.B(16) ## h(2).asBits).asUInt)
      val slot3Insn = (0.B(16) ## h(3).asBits).asUInt
      val slot0Len = is32(0).?(4.U(3), 2.U(3))
      val slot1Len = is32(1).?(4.U(3), 2.U(3))
      val slot2Len = is32(2).?(4.U(3), 2.U(3))
      val slot1Pc = blkPc((pcOff + 1.U(2)).asBits.bits(1, 0).asUInt)
      val slot2Pc = blkPc((pcOff + 2.U(2)).asBits.bits(1, 0).asUInt)
      val slot3Pc = blkPc((pcOff + 3.U(2)).asBits.bits(1, 0).asUInt)
      val sel1IsSlot2 = !cv & is32(0)
      val sel2IsSlot2 = !sel1IsSlot2 & !is32(1)
      val s2Pkts = Wire(Vec(words, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
      for i <- 0 until words do
        s2Pkts(i).predictedTaken := false.B
        s2Pkts(i).predictedPc.get := 0.U(64)
        s2Pkts(i).predictedHistory.get := 0.U(20)
        s2Pkts(i).fault := (if i == 0 then pPkt.fault else false.B)
        s2Pkts(i).cause := (if i == 0 then pPkt.cause else 0.U(64))
        s2Pkts(i).tval := (if i == 0 then pPkt.tval else 0.U(64))
        s2Pkts(i).guestValue.foreach(_ := (if i == 0 then pPkt.guestValue.get else 0.U(62)))
        s2Pkts(i).implicitRead.foreach(_ := (if i == 0 then pPkt.implicitRead.get else false.B))
        s2Pkts(i).gva.foreach(_ := (if i == 0 then pPkt.gva.get else false.B))
      s2Pkts(0).pc := cv.?(carryPc.get, pPkt.pc)
      s2Pkts(0).tag := cv.?(carryTag.get, pPkt.tag)
      s2Pkts(0).instruction := pPkt.fault.?(0.U(32), cv.?(slotCInsn, slot0Insn))
      s2Pkts(0).length := pPkt.fault.?(cv.?(4.U(3), 2.U(3)), cv.?(4.U(3), slot0Len))
      s2Pkts(1).pc := sel1IsSlot2.?(slot2Pc, slot1Pc)
      s2Pkts(1).tag := (pPkt.tag + 1.U(8)).asBits.bits(7, 0).asUInt
      s2Pkts(1).instruction := sel1IsSlot2.?(slot2Insn, slot1Insn)
      s2Pkts(1).length := sel1IsSlot2.?(slot2Len, slot1Len)
      s2Pkts(2).pc := sel2IsSlot2.?(slot2Pc, slot3Pc)
      s2Pkts(2).tag := (pPkt.tag + 2.U(8)).asBits.bits(7, 0).asUInt
      s2Pkts(2).instruction := sel2IsSlot2.?(slot2Insn, slot3Insn)
      s2Pkts(2).length := sel2IsSlot2.?(slot2Len, 2.U(3))
      s2Pkts(3).pc := slot3Pc
      s2Pkts(3).tag := (pPkt.tag + 3.U(8)).asBits.bits(7, 0).asUInt
      s2Pkts(3).instruction := slot3Insn
      s2Pkts(3).length := 2.U(3)
      s2Pkt0.get :<= s2Pkts(0)
      when(pipeFire) {
        uPackets.get :<= s2Pkts
        uFetchedPc.get := pPkt.pc
        uFetchedCount.get := pPkt.count.get
        uFetchedFault.get := pPkt.fault
        uFetchedEndPc.get := fetchedEndPc
        uRawCount.get := s2RawCount
        uCarryOut.get := carryOut
        uCarryOutHalf.get := carryOutHalf
        uCarryOutPc.get := carryOutPc
        uCarryOutTag.get := (pPkt.tag + wideCUnpackedCount).asBits.bits(7, 0).asUInt
        uPredTaken.get := pipePredTaken.get
        uPredPc.get := pipePredPc.get
        uCarryValidSnap.get := cv
        uCarryHalfSnap.get := carryHalf.get
        uCarryPcSnap.get := carryPc.get
        uParcelSnap.get := parcel
      }
      if parameter.enableBranchPrediction then
        def fastAddOff21(pcVal: Referable[UInt], off21: Referable[Bits], hiSame: Referable[UInt], hiInc: Referable[UInt], hiDec: Referable[UInt]) =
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
        val pktHi43 = pPkt.pc.asBits.bits(63, 21).asUInt
        val pktHi43Inc = fastInc(pktHi43, 43)
        val pktHi43Dec = fastDec(pktHi43, 43)
        val cHi43 = carryPc.get.asBits.bits(63, 21).asUInt
        val cHi43Inc = fastInc(cHi43, 43)
        val cHi43Dec = fastDec(cHi43, 43)
        val cHi52 = carryPc.get.asBits.bits(63, 12).asUInt
        val cHi52Inc = fastInc(cHi52, 52)
        def decodeRawSlot(
          raw: Referable[Bits],
          is16: Referable[Bool],
          slotPc: Referable[UInt],
          slotLen: Referable[UInt],
          hi43Same: Referable[UInt],
          hi43Inc: Referable[UInt],
          hi43Dec: Referable[UInt],
          hi52Same: Referable[UInt],
          hi52Inc: Referable[UInt]
        ) =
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
          // bit(14)==0 selects C.J vs C.BEQZ/C.BNEZ; bit(3)==1 selects JAL vs BRANCH.
          val off21 = is16.?((!raw.bit(14)).?(cJumpOff21, cBranchOff21), raw.bit(3).?(wJumpOff21, wBranchOff21))
          val target = fastAddOff21(slotPc, off21, hi43Same, hi43Inc, hi43Dec)
          val linkAddr = fastAddLen(slotPc, slotLen, hi52Same, hi52Inc)
          val (indHit, indTarget, baseDir) = if useTage then
            val (bhtValid, bhtHigh, _, _, _, btbValid, tags, targets, _, _, _) = predictor.get
            val s2BhtIdx = slotPc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
            val s2BhtHit = (bhtValid.asUInt >> s2BhtIdx).asBits.bit(0)
            val s2BhtHigh = (bhtHigh.asUInt >> s2BhtIdx).asBits.bit(0)
            val s2BtbIdx = slotPc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
            val s2BtbHit = (btbValid.asUInt >> s2BtbIdx).asBits.bit(0) &
              (tags.ref(s2BtbIdx) === slotPc.asBits.bits(63, btbIndexBits + alignBits).asUInt)
            (s2BtbHit, targets.ref(s2BtbIdx), s2BhtHit.?(s2BhtHigh, staticDir))
          else (false.B, 0.U(64), staticDir)
          (jump, branch, indirect, call, ret, staticDir, target, linkAddr, indHit, indTarget, baseDir)
        val dC = decodeRawSlot(slotCInsn.asBits, false.B, carryPc.get, 4.U(3), cHi43, cHi43Inc, cHi43Dec, cHi52, cHi52Inc)
        val d0 = decodeRawSlot(h(1).asBits ## h(0).asBits, !is32(0), pPkt.pc, slot0Len, pktHi43, pktHi43Inc, pktHi43Dec, pktHi52, pktHi52Inc)
        val d1 = decodeRawSlot(h(2).asBits ## h(1).asBits, !is32(1), slot1Pc, slot1Len, pktHi43, pktHi43Inc, pktHi43Dec, pktHi52, pktHi52Inc)
        val d2 = decodeRawSlot(h(3).asBits ## h(2).asBits, !is32(2), slot2Pc, slot2Len, pktHi43, pktHi43Inc, pktHi43Dec, pktHi52, pktHi52Inc)
        val d3 = decodeRawSlot(slot3Insn.asBits, true.B, slot3Pc, 2.U(3), pktHi43, pktHi43Inc, pktHi43Dec, pktHi52, pktHi52Inc)
        def muxSlot(
          sel: Referable[Bool],
          a: (Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[UInt], Referable[UInt], Referable[Bool], Referable[UInt], Referable[Bool]),
          b: (Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[UInt], Referable[UInt], Referable[Bool], Referable[UInt], Referable[Bool])
        ) = (
          sel.?(a._1, b._1), sel.?(a._2, b._2), sel.?(a._3, b._3), sel.?(a._4, b._4), sel.?(a._5, b._5),
          sel.?(a._6, b._6), sel.?(a._7, b._7), sel.?(a._8, b._8), sel.?(a._9, b._9), sel.?(a._10, b._10), sel.?(a._11, b._11)
        )
        val lane0D = muxSlot(cv, dC, d0)
        val lane1D = muxSlot(sel1IsSlot2, d2, d1)
        val lane2D = muxSlot(sel2IsSlot2, d2, d3)
        val laneDecs = Vector(lane0D, lane1D, lane2D, d3)
        val s2FirstBrSlot = Wire(UInt(2)); s2FirstBrSlot := 0.U(2)
        val s2FirstBrPc = Wire(UInt(64)); s2FirstBrPc := s2Pkts(0).pc
        for i <- (0 until words).reverse do
          val d = laneDecs(i)
          val slotOff = if i == 0 then cv.?(0.U(2), pPkt.pc.asBits.bits(2, 1).asUInt) else s2Pkts(i).pc.asBits.bits(2, 1).asUInt
          val laneJump = if i == 0 then !pPkt.fault & d._1 else d._1
          val laneBranch = if i == 0 then !pPkt.fault & d._2 else d._2
          val laneIndirect = if i == 0 then !pPkt.fault & d._3 else d._3
          val laneCall = if i == 0 then !pPkt.fault & d._4 else d._4
          val laneRet = if i == 0 then !pPkt.fault & d._5 else d._5
          when((i.U < s2RawCount) & laneBranch) { s2FirstBrSlot := i.U(2); s2FirstBrPc := s2Pkts(i).pc }
          when(pipeFire) {
            uJump.get(i) := laneJump
            uBranch.get(i) := laneBranch
            uIndirect.get(i) := laneIndirect
            uCall.get(i) := laneCall
            uRet.get(i) := laneRet
            uStaticDir.get(i) := d._6
            uTarget.get(i) := d._7
            uLinkAddr.get(i) := d._8
            uSlotOff.get(i) := slotOff
            if useTage then
              uIndHit.get(i) := d._9
              uIndTarget.get(i) := d._10
              uBaseDir.get(i) := d._11
          }
        when(pipeFire) {
          uFirstBrSlot.get := s2FirstBrSlot
          uFirstBrPc.get := s2FirstBrPc
        }
      rawUnpackedCount := uRawCount.get
      for i <- 0 until words do
        incoming(i) :<= uPackets.get(i)
    else
      rawUnpackedCount := fetched.count.getOrElse(1.U(1))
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
    val returnedCount = Wire(UInt(packetCountBits))
    returnedCount := returned.?(rawUnpackedCount, 0.U(packetCountBits))
    val localReturnedCount = Wire(UInt(packetCountBits))
    localReturnedCount := localReturned.?(rawUnpackedCount, 0.U(packetCountBits))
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
    val headPredTaken = if wideC then uPredTaken.get else fbtb.map(_._6).getOrElse(false.B)
    val headPredPc = if wideC then uPredPc.get else fbtb.map(_._7).getOrElse(0.U(64))
    val predShortOverride = Wire(Bool()); predShortOverride := false.B
    val predMismatchOverride = Wire(Bool()); predMismatchOverride := false.B
    val predStopOverride = Wire(Bool()); predStopOverride := false.B
    val predRestoreCarryOverride = Wire(Bool()); predRestoreCarryOverride := false.B
    val wideCFirstBrDir = Wire(Bool()); wideCFirstBrDir := false.B
    val wideCTaken0 = Wire(Vec(words, Bool()))
    val wideCTaken1 = Wire(Vec(words, Bool()))
    val wideCHist0 = Wire(Vec(words, UInt(20)))
    val wideCHist1 = Wire(Vec(words, UInt(20)))
    for i <- 0 until words do
      wideCTaken0(i) := false.B
      wideCTaken1(i) := false.B
      wideCHist0(i) := 0.U(20)
      wideCHist1(i) := 0.U(20)
    if parameter.enableBranchPrediction then
      val curGhr = predictor.map(_._3).getOrElse(0.U(20))
      val takenVec = Wire(Vec(words, Bool()))
      val branchVec = Wire(Vec(words, Bool()))
      val dirVec = Wire(Vec(words, Bool()))
      val targetVec = Wire(Vec(words, UInt(64)))
      val matchVec = Wire(Vec(words, Bool()))
      val isCallVec = Wire(Vec(words, Bool()))
      val isRetVec = Wire(Vec(words, Bool()))
      val indirectHitVec = Wire(Vec(words, Bool()))
      val firstBrSlot = Wire(UInt(2)); firstBrSlot := (if wideC then uFirstBrSlot.get else 0.U(2))
      val firstBrPc = Wire(UInt(64)); firstBrPc := (if wideC then uFirstBrPc.get else incoming(0).pc)
      val hasBr = Wire(Bool()); hasBr := false.B
      if !wideC then
        for i <- (0 until words).reverse do
          val rawPre = incoming(i).instruction.asBits
          val isBr32 = (rawPre.bits(6, 0) === 0x63.B(7)) &
            ((rawPre.bits(14, 12) === 0.B(3)) | (rawPre.bits(14, 12) === 1.B(3)) | rawPre.bit(14))
          val isBrPre = if parameter.enableC then
            (incoming(i).length === 2.U(3)).?((rawPre.bits(1, 0) === 1.B(2)) & ((rawPre.bits(15, 13) === 6.B(3)) | (rawPre.bits(15, 13) === 7.B(3))), isBr32)
          else isBr32
          when((i.U < rawUnpackedCount) & isBrPre) { firstBrSlot := i.U(2); firstBrPc := incoming(i).pc; hasBr := true.B }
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
        val jump = Wire(Bool())
        val branch = Wire(Bool())
        val indirect = Wire(Bool())
        val staticDir = Wire(Bool())
        val target = Wire(UInt(64))
        if wideC then
          jump := uJump.get(i)
          branch := uBranch.get(i)
          indirect := uIndirect.get(i)
          isCallVec(i) := uCall.get(i)
          isRetVec(i) := uRet.get(i)
          staticDir := uStaticDir.get(i)
          target := uTarget.get(i)
        else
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
          jump := (if parameter.enableC then is16.?((raw.bits(1, 0) === 1.B(2)) & (raw.bits(15, 13) === 5.B(3)), wJump) else wJump)
          branch := (if parameter.enableC then is16.?((raw.bits(1, 0) === 1.B(2)) & ((raw.bits(15, 13) === 6.B(3)) | (raw.bits(15, 13) === 7.B(3))), wBranch) else wBranch)
          val cIndirect = (raw.bits(1, 0) === 2.B(2)) & (raw.bits(15, 13) === 4.B(3)) & (raw.bits(6, 2) === 0.B(5)) & (raw.bits(11, 7) =/= 0.B(5))
          indirect := (if parameter.enableC then is16.?(cIndirect, wIndirect) else wIndirect)
          isCallVec(i) := (if parameter.enableC then is16.?(cIndirect & raw.bit(12), wCall) else wCall)
          isRetVec(i) := (if parameter.enableC then is16.?(cIndirect & !raw.bit(12) & isLinkRd, wRet) else wRet)
          staticDir := (if parameter.enableC then is16.?(raw.bit(12), raw.bit(31)) else raw.bit(31))
          val cJumpOffset = (raw.bit(12).?(((BigInt(1) << 52) - 1).B(52), 0.B(52)) ## raw.bits(12, 12) ## raw.bits(8, 8) ## raw.bits(10, 9) ## raw.bits(6, 6) ## raw.bits(7, 7) ## raw.bits(2, 2) ## raw.bits(11, 11) ## raw.bits(5, 3) ## 0.B(1)).asUInt
          val cBranchOffset = (raw.bit(12).?(((BigInt(1) << 55) - 1).B(55), 0.B(55)) ## raw.bits(12, 12) ## raw.bits(6, 5) ## raw.bits(2, 2) ## raw.bits(11, 10) ## raw.bits(4, 3) ## 0.B(1)).asUInt
          val offset = if parameter.enableC then is16.?(jump.?(cJumpOffset, cBranchOffset), wJump.?(wJumpOffset, wBranchOffset)) else wJump.?(wJumpOffset, wBranchOffset)
          target := (incoming(i).pc + offset).asBits.bits(63, 0).asUInt
        val direction = Wire(Bool())
        val indirectHit = Wire(Bool())
        direction := staticDir
        indirectHit := false.B
        incoming(i).predictedHistory.get := curGhr
        predictor.foreach { (bhtValid, bhtHigh, _, _, _, btbValid, tags, targets, _, _, btbCond) =>
          val bhtIdx = incoming(i).pc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
          val bhtHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0)
          val learnedDirection = (bhtHigh.asUInt >> bhtIdx).asBits.bit(0)
          val btbIdx = incoming(i).pc.asBits.bits(btbIndexBits + alignBits - 1, alignBits).asUInt
          if useTage then
            val basePred = if wideC then uBaseDir.get(i) else bhtHit.?(learnedDirection, staticDir)
            direction := (sharedTageHit & (firstBrSlot === i.U(2))).?(sharedTagePred, basePred)
            val btbHit = if wideC then uIndHit.get(i) else
              (btbValid.asUInt >> btbIdx).asBits.bit(0) &
                (tags.ref(btbIdx) === incoming(i).pc.asBits.bits(63, btbIndexBits + alignBits).asUInt)
            val rasHit = ras.map { (_, _, cnt) => isRetVec(i) & (cnt =/= 0.U(4)) }.getOrElse(false.B)
            indirectHit := indirect & (rasHit | btbHit)
            when(indirect & btbHit) { target := (if wideC then uIndTarget.get(i) else targets.ref(btbIdx)) }
            ras.foreach { (stack, sp, _) =>
              val topIdx = (sp - 1.U(3)).asBits.bits(2, 0).asUInt
              when(rasHit) { target := stack.ref(topIdx) }
            }
          else
            val fullHit = bhtHit & (tags.ref(btbIdx) === incoming(i).pc.asBits.bits(63, btbIndexBits + alignBits).asUInt)
            direction := (fullHit & btbCond.get.ref(btbIdx)).?(learnedDirection, staticDir)
            indirectHit := indirect & fullHit & !btbCond.get.ref(btbIdx)
            when(indirectHit) { target := targets.ref(btbIdx) }
        }
        branchVec(i) := branch
        dirVec(i) := direction
        indirectHitVec(i) := indirectHit
        val taken = jump | (branch & direction) | indirectHit
        takenVec(i) := taken
        targetVec(i) := target
        matchVec(i) := headPredPc === target
        incoming(i).predictedTaken := taken & !activeFault
        if entries != 0 then incoming(i).predictedPc.get := (if wideC && useTage then target else (taken & !activeFault).?(target, 0.U(64)))
      if wideC && useTage then
        val baseDirVec = (0 until words).map(i => uBaseDir.get(i))
        val firstBrBaseDir = (0 until words).map(i => (firstBrSlot === i.U(2)).?(baseDirVec(i), false.B)).reduce(_ | _)
        val firstBrDir = sharedTageHit.?(sharedTagePred, firstBrBaseDir)
        wideCFirstBrDir := firstBrDir
        val expRet = (parameter.fetchWords.U(fetchCountBits) - activePc.asBits.bits(Integer.numberOfTrailingZeros(parameter.fetchWords) + 1, 2).asUInt)
          .asBits.bits(fetchCountBits - 1, 0).asUInt
        val fShort = returned & (activeCount < expRet)
        def evalTaken(br0Dir: Referable[Bool]) =
          val dVec = (0 until words).map(i => (firstBrSlot === i.U(2)).?(br0Dir, baseDirVec(i)))
          val tRaw = (0 until words).map { i =>
            uJump.get(i) | (uBranch.get(i) & dVec(i)) | indirectHitVec(i)
          }
          val tMask = (0 until words).map(i => (i.U < rawUnpackedCount) & tRaw(i))
          val fHot = (0 until words).map { i =>
            val noEarlier = (0 until i).foldLeft[Referable[Bool]](true.B)((acc, j) => acc & !tMask(j))
            noEarlier & tMask(i)
          }
          val anyT = tMask.reduce(_ | _)
          val mTgt = (0 until words).map(i => fHot(i) & matchVec(i)).reduce(_ | _)
          val sOff = (0 until words).map(i => fHot(i).?(uSlotOff.get(i).asBits, 0.B(2))).reduce(_ | _).asUInt
          val kind = (0 until words).map(i => fHot(i).?(
            isRetVec(i).?(2.B(2), isCallVec(i).?(3.B(2), branchVec(i).?(1.B(2), 0.B(2)))), 0.B(2))).reduce(_ | _).asUInt
          val tCnt = (0 until words).map(i => fHot(i).?((i + 1).B(packetCountBits), 0.B(packetCountBits))).reduce(_ | _).asUInt
          val pPc = (0 until words).map(i => fHot(i).?(targetVec(i).asBits, 0.B(64))).reduce(_ | _).asUInt
          val rPush = (0 until words).map(i => fHot(i) & isCallVec(i)).reduce(_ | _)
          val rPop = (0 until words).map(i => fHot(i) & isRetVec(i) & !isCallVec(i)).reduce(_ | _)
          val rAddr = (0 until words).map(i => fHot(i).?(uLinkAddr.get(i).asBits, 0.B(64))).reduce(_ | _).asUInt
          val effCnt = anyT.?(tCnt, rawUnpackedCount)
          var gh: Referable[UInt] = curGhr
          val gPre = (0 until words).map { i =>
            val cur = gh
            val sh = (gh.asBits.bits(18, 0) ## dVec(i).asBits).asUInt
            gh = branchVec(i).?(sh, gh)
            cur
          }
          var ghA: Referable[UInt] = curGhr
          val gAfter = (0 until words).map { i =>
            val sh = (ghA.asBits.bits(18, 0) ## dVec(i).asBits).asUInt
            ghA = branchVec(i).?(sh, ghA)
            ghA
          }
          val gOut = Wire(UInt(20))
          gOut := curGhr
          for i <- 0 until words do
            when(effCnt === (i + 1).U(packetCountBits)) { gOut := gAfter(i) }
          val retT = returned & !activeFault & anyT
          val pMatch = if useFbtb then headPredTaken & retT & mTgt else false.B
          val sShort = fShort & !retT & !activeFault
          val pMis = if useFbtb then returned & !activeFault & ((retT & !pMatch) | (headPredTaken & !retT)) else retT
          val sStop = sShort | pMis | (returned & activeFault)
          val sRest = returned & !activeFault & !retT & (fShort | headPredTaken)
          (anyT, mTgt, sOff, kind, tCnt, pPc, rPush, rPop, rAddr, gOut, tRaw, gPre, sShort, pMis, sStop, sRest)
        val e0 = evalTaken(false.B)
        val e1 = evalTaken(true.B)
        for i <- 0 until words do
          wideCTaken0(i) := e0._11(i) & !activeFault
          wideCTaken1(i) := e1._11(i) & !activeFault
          wideCHist0(i) := e0._12(i)
          wideCHist1(i) := e1._12(i)
        val anyTaken = firstBrDir.?(e1._1, e0._1)
        val retTaken = returned & !activeFault & anyTaken
        val locTaken = localReturned & !activeFault & anyTaken
        predicted := retTaken
        localPredicted := locTaken
        predMatchedTarget := firstBrDir.?(e1._2, e0._2) & retTaken
        localPredMatchedTarget := firstBrDir.?(e1._2, e0._2) & locTaken
        predSlotOff := firstBrDir.?(e1._3, e0._3)
        predKind := firstBrDir.?(e1._4, e0._4)
        predShortOverride := firstBrDir.?(e1._13, e0._13)
        predMismatchOverride := firstBrDir.?(e1._14, e0._14)
        predStopOverride := firstBrDir.?(e1._15, e0._15)
        predRestoreCarryOverride := firstBrDir.?(e1._16, e0._16)
        val takenCount = firstBrDir.?(e1._5, e0._5)
        when(retTaken) {
          returnedCount := takenCount
          predictedPc := firstBrDir.?(e1._6, e0._6)
          rasPush := firstBrDir.?(e1._7, e0._7)
          rasPop := firstBrDir.?(e1._8, e0._8)
          rasPushAddr := firstBrDir.?(e1._9, e0._9)
        }
        when(locTaken) { localReturnedCount := takenCount }
        predictor.foreach { (_, _, specGhr, retGhr, nextRetGhr, _, _, _, _, _, _) =>
          val update = io.prediction.get
          for i <- 0 until words do
            incoming(i).predictedHistory.get := firstBrDir.?(wideCHist1(i), wideCHist0(i))
          when(returned & !flush & !activeFault) {
            specGhr := firstBrDir.?(e1._10, e0._10)
          }
          when(io.redirect & !update.clear) {
            specGhr := (update.valid & update.conditional).?(nextRetGhr, retGhr)
          }
        }
      else if wideC then
        val tMask = (0 until words).map(i => (i.U < rawUnpackedCount) & takenVec(i))
        val firstHot = (0 until words).map { i =>
          val noEarlier = (0 until i).foldLeft[Referable[Bool]](true.B)((acc, j) => acc & !tMask(j))
          noEarlier & tMask(i)
        }
        val anyTaken = tMask.reduce(_ | _)
        val retTaken = returned & !activeFault & anyTaken
        val locTaken = localReturned & !activeFault & anyTaken
        predicted := retTaken
        localPredicted := locTaken
        predMatchedTarget := (0 until words).map(i => firstHot(i) & matchVec(i)).reduce(_ | _) & retTaken
        localPredMatchedTarget := (0 until words).map(i => firstHot(i) & matchVec(i)).reduce(_ | _) & locTaken
        predSlotOff := (0 until words).map(i => firstHot(i).?(uSlotOff.get(i).asBits, 0.B(2))).reduce(_ | _).asUInt
        predKind := (0 until words).map(i => firstHot(i).?(
          isRetVec(i).?(2.B(2), isCallVec(i).?(3.B(2), branchVec(i).?(1.B(2), 0.B(2)))), 0.B(2))).reduce(_ | _).asUInt
        val takenCount = (0 until words).map(i => firstHot(i).?((i + 1).B(packetCountBits), 0.B(packetCountBits))).reduce(_ | _).asUInt
        when(retTaken) {
          returnedCount := takenCount
          predictedPc := (0 until words).map(i => firstHot(i).?(targetVec(i).asBits, 0.B(64))).reduce(_ | _).asUInt
          rasPush := (0 until words).map(i => firstHot(i) & isCallVec(i)).reduce(_ | _)
          rasPop := (0 until words).map(i => firstHot(i) & isRetVec(i) & !isCallVec(i)).reduce(_ | _)
          rasPushAddr := (0 until words).map(i => firstHot(i).?(uLinkAddr.get(i).asBits, 0.B(64))).reduce(_ | _).asUInt
        }
        when(locTaken) { localReturnedCount := takenCount }
        predictor.foreach { (_, _, specGhr, retGhr, nextRetGhr, _, _, _, _, _, _) =>
          val update = io.prediction.get
          var gHist: Referable[UInt] = specGhr
          val gAfter = (0 until words).map { i =>
            incoming(i).predictedHistory.get := gHist
            val shiftedHist = (gHist.asBits.bits(18, 0) ## dirVec(i).asBits).asUInt
            gHist = branchVec(i).?(shiftedHist, gHist)
            gHist
          }
          val gNext = Wire(UInt(20))
          gNext := specGhr
          for i <- 0 until words do
            when(returnedCount === (i + 1).U(packetCountBits)) { gNext := gAfter(i) }
          when(returned & !flush & !activeFault) {
            specGhr := gNext
          }
          when(io.redirect & !update.clear) {
            specGhr := (update.valid & update.conditional).?(nextRetGhr, retGhr)
          }
        }
      else
        for i <- (0 until words).reverse do
          when(returned & !activeFault & (i.U < rawUnpackedCount) & takenVec(i)) {
            predicted := true.B
            predMatchedTarget := matchVec(i)
            predSlotOff := (fetched.pc.asBits.bits(3, 2).asUInt + i.U(2)).asBits.bits(1, 0).asUInt
            predKind := isRetVec(i).?(2.U(2), isCallVec(i).?(3.U(2), branchVec(i).?(1.U(2), 0.U(2))))
            returnedCount := (i + 1).U(packetCountBits)
            predictedPc := targetVec(i)
            if !twoOwners then requestPc := targetVec(i)
            rasPush := isCallVec(i)
            rasPop := isRetVec(i) & !isCallVec(i)
            rasPushAddr := (incoming(i).pc + incoming(i).length).asBits.bits(63, 0).asUInt
          }
          when(localReturned & !activeFault & (i.U < rawUnpackedCount) & takenVec(i)) {
            localPredicted := true.B
            localPredMatchedTarget := matchVec(i)
            localReturnedCount := (i + 1).U(packetCountBits)
          }
        predictor.foreach { (_, _, specGhr, retGhr, nextRetGhr, _, _, _, _, _, _) =>
          val update = io.prediction.get
          var gStep: Referable[UInt] = specGhr
          for i <- 0 until words do
            incoming(i).predictedHistory.get := gStep
            val shifted = (gStep.asBits.bits(18, 0) ## dirVec(i).asBits).asUInt
            gStep = ((i.U < returnedCount) & branchVec(i)).?(shifted, gStep)
          when(returned & !flush & !activeFault) {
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
    val fbtbCond = Option.when(useFbtb && wideC) {
      val fHigh = RegInit(((BigInt(1) << fbtbEntries) - 1).B(fbtbEntries))
      val fLow = RegInit(0.B(fbtbEntries))
      (fHigh, fLow)
    }
    val fbtbPredTaken = Wire(Bool()); fbtbPredTaken := false.B
    val fbtbNextPc = Wire(UInt(64)); fbtbNextPc := 0.U(64)
    fbtb.foreach { (fValid, fTags, fOffs, fKinds, fTargets, _, _, _, _) =>
      val idx = pc.asBits.bits(fbtbIndexBits + fbtbBlockBits - 1, fbtbBlockBits).asUInt
      val tag = pc.asBits.bits(fbtbTagBits + fbtbIndexBits + fbtbBlockBits - 1, fbtbIndexBits + fbtbBlockBits).asUInt
      val off = fOffs.ref(idx)
      val kind = fKinds.ref(idx)
      val hit = (fValid.asUInt >> idx).asBits.bit(0) & (fTags.ref(idx) === tag) & (off >= pc.asBits.bits(fbtbBlockBits - 1, fbtbAlignBits).asUInt)
      val condTaken = if wideC then
        (fbtbCond.get._1.asUInt >> idx).asBits.bit(0)
      else predictor.map { (bhtValid, bhtHigh, specGhr, _, _, _, _, _, t1, t2, _) =>
        val brPc = (pc.asBits.bits(63, fbtbBlockBits) ## off.asBits ## 0.B(fbtbAlignBits)).asUInt
        val bhtIdx = brPc.asBits.bits(bhtIndexBits + alignBits - 1, alignBits).asUInt
        val bHit = (bhtValid.asUInt >> bhtIdx).asBits.bit(0)
        val bHigh = (bhtHigh.asUInt >> bhtIdx).asBits.bit(0)
        val baseP = bHit.?(bHigh, true.B)
        if useTage then
          val (t1v, t1t, t1h, _) = t1.get
          val (t2v, t2t, t2h, _) = t2.get
          val i1 = (brPc.asBits.bits(alignBits + 5, alignBits) ^ specGhr.asBits.bits(5, 0) ^ specGhr.asBits.bits(11, 6)).asUInt
          val g1 = (brPc.asBits.bits(alignBits + 12, alignBits + 6) ^ specGhr.asBits.bits(6, 0) ^ (specGhr.asBits.bits(11, 7) ## specGhr.asBits.bits(1, 0))).asUInt
          val h1 = (t1v.asUInt >> i1).asBits.bit(0) & (t1t.ref(i1) === g1)
          val p1 = (t1h.asUInt >> i1).asBits.bit(0)
          val i2 = (brPc.asBits.bits(alignBits + 5, alignBits) ^ specGhr.asBits.bits(5, 0) ^ specGhr.asBits.bits(11, 6) ^ specGhr.asBits.bits(17, 12) ^ (0.B(4) ## specGhr.asBits.bits(19, 18))).asUInt
          val g2 = (brPc.asBits.bits(alignBits + 12, alignBits + 6) ^ specGhr.asBits.bits(6, 0) ^ specGhr.asBits.bits(13, 7) ^ (0.B(1) ## specGhr.asBits.bits(19, 14))).asUInt
          val h2 = (t2v.asUInt >> i2).asBits.bit(0) & (t2t.ref(i2) === g2)
          val p2 = (t2h.asUInt >> i2).asBits.bit(0)
          h2.?(p2, h1.?(p1, baseP))
        else baseP
      }.getOrElse(true.B)
      val tgtFull = (pc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits) ## fTargets.ref(idx).asBits ## 0.B(fbtbAlignBits)).asUInt
      val rasTop = ras.map { (stack, sp, _) => stack.ref((sp - 1.U(3)).asBits.bits(2, 0).asUInt) }.getOrElse(tgtFull)
      val rasHas = ras.map { (_, _, cnt) => cnt =/= 0.U(4) }.getOrElse(false.B)
      fbtbPredTaken := hit & ((kind =/= 1.U(2)) | condTaken)
      fbtbNextPc := ((kind === 2.U(2)) & rasHas).?(rasTop, tgtFull)
    }
    val available = (queued + returnedCount).asBits.bits(countBits - 1, 0).asUInt
    val offered = Wire(UInt(32 - Integer.numberOfLeadingZeros(width)))
    val take = Wire(UInt(countBits))
    val remaining = Wire(UInt(countBits))
    val view = Option.when(!wideC)(Wire(Vec(capacity + words, new FetchPacket(hypervisor = parameter.enableHypervisorMode))))
    if wideC then
      offered := (held =/= 0.U).?(held, (queued >= width.U).?(width.U, queued))
        .asBits.bits(31 - Integer.numberOfLeadingZeros(width), 0).asUInt
      io.output.valid := (queued =/= 0.U) & !flush
      io.output.bits.count := offered
      for i <- 0 until width do io.output.bits.packets(i) :<= buffer(i)
      take := (io.output.valid & io.output.ready).?(offered, 0.U(countBits))
      val shiftedCount = (queued - take).asBits.bits(countBits - 1, 0).asUInt
      remaining := (shiftedCount + returnedCount).asBits.bits(countBits - 1, 0).asUInt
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
      for i <- 0 until width do io.output.bits.packets(i) :<= view.get(i)
    fetch.io.output.ready := fetchReady
    val expected = if parameter.frontendFetchWords == 1 then 1.U(fetchCountBits) else
      (parameter.frontendFetchWords.U(fetchCountBits) - requestPc.asBits.bits(Integer.numberOfTrailingZeros(parameter.frontendFetchWords) + 1, 2).asUInt)
        .asBits.bits(fetchCountBits - 1, 0).asUInt
    val expectedHalfs = if wideC then
      (4.U(3) - requestPc.asBits.bits(2, 1).asUInt).asBits.bits(2, 0).asUInt
    else 1.U(3)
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
    val short = if wideC && useTage then predShortOverride
      else if wideC then fetchShort & !predicted & !activeFault
      else if useFbtb then fetchShort & !predicted
      else returned & (returnedCount < expectedReturn)
    val localShort = if wideC then localFetchShort & !localPredicted & !activeFault
      else if useFbtb then localFetchShort & !localPredicted
      else localReturned & (localReturnedCount < expectedReturn)
    val predMismatch = if wideC && useTage then predMismatchOverride
      else if useFbtb then returned & !activeFault & ((predicted & !predMatch) | (headPredTaken & !predicted)) else predicted
    val localPredMismatch = if useFbtb then localReturned & !activeFault & ((localPredicted & !localPredMatch) | (headPredTaken & !localPredicted)) else localPredicted
    val stop = if wideC && useTage then predStopOverride else short | predMismatch | (returned & activeFault)
    val localStop = localShort | localPredMismatch | (localReturned & activeFault)
    val queuedFault = (0 until capacity).map(i => (i.U(countBits) < queued) & buffer(i).fault).reduce(_ | _)
    val admit = if wideC then !cancelTail.get & !queuedFault & (pendingCount.get =/= 2.U(2))
      else if twoOwners then !cancelTail.get & !localStop &
      (if words > width then !queuedFault else queued === 0.U) &
      ((pendingCount.get =/= 2.U(2)) | localReturned)
    else if parameter.fastFetchLocal && capacity >= 2 then !queuedFault & (queued <= (capacity - 2).U(countBits))
    else !queuedFault & !(returned & activeFault) & !short & (owned + expected <= capacity.U)
    fetch.io.localOutputReady.foreach(_ := (if wideC then !pipeValid.get | pipeReady else if twoOwners then queueCanReceive else true.B))
    fetch.io.localRequestValid.foreach(_ := booted & !io.halt & !faultPending & admit)
    fetch.io.request.valid := booted & !flush & !io.halt & !faultPending & admit
    val accepted = fetch.io.request.valid & fetch.io.request.ready
    if wideC then
      when(fetchPop) {
        pipePacket.get :<= fetch.io.output.bits
        pipeParcel.get := fetch.io.parcelData.get
        pipePredTaken.get := fbtb.map(_._6).getOrElse(false.B)
        pipePredPc.get := fbtb.map(_._7).getOrElse(0.U(64))
      }
      when(flush | (returned & stop)) {
        uValid.get := false.B
        pipeValid.get := false.B
      }.otherwise {
        when(pipeFire) {
          uValid.get := true.B
        }.otherwise {
          when(returned) { uValid.get := false.B }
        }
        when(fetchPop) {
          pipeValid.get := true.B
        }.otherwise {
          when(pipeFire) { pipeValid.get := false.B }
        }
      }
    if twoOwners then {
      val count = pendingCount.get
      val popEvt = if wideC then fetchPop else returned
      when(flush | stop) { count := 0.U(2) }.otherwise {
        count := (count + accepted.asBits.asUInt - popEvt.asBits.asUInt).asBits.bits(1, 0).asUInt
      }
      cancelTail.get := (if wideC then !flush & stop & ((count =/= 0.U(2)) | accepted)
        else !flush & stop & (count === 2.U(2)))
    }
    fbtb.foreach { (fValid, fTags, fOffs, fKinds, fTargets, headTaken, headPc, tailTaken, tailPc) =>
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
      val invalidate = io.prediction.get.clear | io.invalidate.getOrElse(false.B)
      def entryMask(idx: Referable[UInt]) = (1.U(fbtbEntries) << idx).asBits.bits(fbtbEntries - 1, 0)
      val (clearMask, trainMask) = if wideC then
        val trainValid = RegInit(false.B)
        val trainIdx = Reg(UInt(fbtbIndexBits))
        val trainTag = Reg(UInt(fbtbTagBits))
        val trainOff = Reg(UInt(2))
        val trainKind = Reg(UInt(2))
        val trainTgt = Reg(UInt(fbtbTargetBits))
        val clearValid = RegInit(false.B)
        val clearIdx = Reg(UInt(fbtbIndexBits))
        trainValid := canTrainIf1
        trainIdx := tidx
        trainTag := activePc.asBits.bits(fbtbTagBits + fbtbIndexBits + fbtbBlockBits - 1, fbtbIndexBits + fbtbBlockBits).asUInt
        trainOff := predSlotOff
        trainKind := predKind
        trainTgt := predictedPc.asBits.bits(fbtbTargetBits + fbtbAlignBits - 1, fbtbAlignBits).asUInt
        clearValid := returned & !flush & !activeFault & headPredTaken & !predicted & uCarryOut.get
        clearIdx := tidx
        when(trainValid) {
          fTags.ref(trainIdx) := trainTag
          fOffs.ref(trainIdx) := trainOff
          fKinds.ref(trainIdx) := trainKind
          fTargets.ref(trainIdx) := trainTgt
        }
        when(invalidate) { trainValid := false.B; clearValid := false.B }
        (clearValid.?(entryMask(clearIdx), 0.B(fbtbEntries)), trainValid.?(entryMask(trainIdx), 0.B(fbtbEntries)))
      else
        when(canTrainIf1) {
          fTags.ref(tidx) := activePc.asBits.bits(fbtbTagBits + fbtbIndexBits + fbtbBlockBits - 1, fbtbIndexBits + fbtbBlockBits).asUInt
          fOffs.ref(tidx) := predSlotOff
          fKinds.ref(tidx) := predKind
          fTargets.ref(tidx) := predictedPc.asBits.bits(fbtbTargetBits + fbtbAlignBits - 1, fbtbAlignBits).asUInt
        }
        (0.B(fbtbEntries), canTrainIf1.?(entryMask(tidx), 0.B(fbtbEntries)))
      io.prediction.foreach { update =>
        val canTrainEx = update.valid & !update.clear & ((update.conditional & update.taken) | !update.conditional) &
          (update.nextPc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits) === update.pc.asBits.bits(63, fbtbTargetBits + fbtbAlignBits)) &
          (if parameter.enableC then !update.nextPc.asBits.bit(0) else update.nextPc.asBits.bits(1, 0) === 0.B(2))
        val eidx = update.pc.asBits.bits(fbtbIndexBits + fbtbBlockBits - 1, fbtbBlockBits).asUInt
        val etag = update.pc.asBits.bits(fbtbTagBits + fbtbIndexBits + fbtbBlockBits - 1, fbtbIndexBits + fbtbBlockBits).asUInt
        val eoff = update.pc.asBits.bits(fbtbBlockBits - 1, fbtbAlignBits).asUInt
        val notTrailing = if wideC then eoff =/= 3.U(2) else true.B
        val keepRet = !update.conditional & (fValid.asUInt >> eidx).asBits.bit(0) &
          (fTags.ref(eidx) === etag) & (fOffs.ref(eidx) === eoff) & (fKinds.ref(eidx) === 2.U(2))
        val trainEx = canTrainEx & notTrailing & !keepRet
        val eMask = entryMask(eidx)
        val executeMask = trainEx.?(eMask, 0.B(fbtbEntries))
        fValid := invalidate.?(0.B(fbtbEntries), (fValid & ~clearMask) | trainMask | executeMask)
        when(trainEx) {
          fTags.ref(eidx) := etag
          fOffs.ref(eidx) := eoff
          fKinds.ref(eidx) := update.conditional.?(1.U(2), 0.U(2))
          fTargets.ref(eidx) := update.nextPc.asBits.bits(fbtbTargetBits + fbtbAlignBits - 1, fbtbAlignBits).asUInt
        }
        fbtbCond.foreach { (fHigh, fLow) =>
          val counterMask = (update.valid & update.conditional).?(eMask, 0.B(fbtbEntries))
          val fCur = ((fHigh.asUInt >> eidx).asBits.bit(0).asBits ## (fLow.asUInt >> eidx).asBits.bit(0).asBits).asUInt
          val fInc = (fCur === 3.U(2)).?(fCur, (fCur + 1.U(2)).asBits.bits(1, 0).asUInt)
          val fDec = (fCur === 0.U(2)).?(fCur, (fCur - 1.U(2)).asBits.bits(1, 0).asUInt)
          val fNxt = update.taken.?(fInc, fDec)
          fHigh := invalidate.?(((BigInt(1) << fbtbEntries) - 1).B(fbtbEntries),
            ((fHigh | trainMask) & ~counterMask) | fNxt.asBits.bit(1).?(counterMask, 0.B(fbtbEntries)))
          fLow := invalidate.?(0.B(fbtbEntries),
            (fLow & ~trainMask & ~counterMask) | fNxt.asBits.bit(0).?(counterMask, 0.B(fbtbEntries)))
        }
      }
    }
    when(!flush) {
      queued := remaining
      held := (io.output.valid & !io.output.ready).?(offered, 0.U)
      if wideC then
        val shiftedCount = (queued - take).asBits.bits(countBits - 1, 0).asUInt
        for i <- 0 until capacity do
          val fromBuf = i.U(countBits) < shiftedCount
          val bufSrc = buffer.ref((take + i.U(countBits)).asBits.bits(countBits - 1, 0).asUInt)
          val incIdx = (i.U(countBits) - shiftedCount).asBits.bits(1, 0).asUInt
          val incSrc = incoming.ref(incIdx)
          when(fromBuf) { buffer(i) :<= bufSrc }.otherwise { buffer(i) :<= incSrc }
          if useTage then
            val t0 = wideCTaken0.ref(incIdx)
            val t1 = wideCTaken1.ref(incIdx)
            val h0 = wideCHist0.ref(incIdx)
            val h1 = wideCHist1.ref(incIdx)
            val incT = wideCFirstBrDir.?(t1, t0)
            val incH = wideCFirstBrDir.?(h1, h0)
            buffer(i).predictedTaken := fromBuf.?(bufSrc.predictedTaken, incT)
            buffer(i).predictedPc.get := fromBuf.?(bufSrc.predictedPc.get, incT.?(incSrc.predictedPc.get, 0.U(64)))
            buffer(i).predictedHistory.get := fromBuf.?(bufSrc.predictedHistory.get, incH)
      else
        for i <- 0 until capacity do
          when(i.U(countBits) < remaining) { buffer(i) :<= view.get.ref((take + i.U(countBits)).asBits.bits(countBits - 1, 0).asUInt) }
    }
    when(io.output.valid & io.output.ready) {
      for i <- 0 until width do
        val outPkt = if wideC then buffer(i) else view.get(i)
        when((i.U < offered) & outPkt.fault) { faultPending := true.B }
    }
    if wideC then
      def incBlk(x: Referable[UInt], bits: Int): Referable[UInt] =
        if bits <= 8 then (x + 1.U(bits)).asBits.bits(bits - 1, 0).asUInt
        else
          val half = bits / 2
          val loBits = x.asBits.bits(half - 1, 0)
          val loInc = incBlk(loBits.asUInt, half)
          val loCarry = loBits === ((BigInt(1) << half) - 1).B(half)
          val hiBits = x.asBits.bits(bits - 1, half)
          val hiInc = incBlk(hiBits.asUInt, bits - half)
          (loCarry.?(hiInc.asBits, hiBits) ## loInc.asBits).asUInt
      val nextBlockPc = (incBlk(requestPc.asBits.bits(63, 3).asUInt, 61).asBits ## 0.B(3)).asUInt
      when(accepted) {
        pending := true.B
        pendingPc := requestPc
        reserved := expected
        pc := fbtbPredTaken.?(fbtbNextPc, nextBlockPc)
        tag := (tag + expectedHalfs).asBits.bits(7, 0).asUInt
      }
      val restoreCarry = if useTage then predRestoreCarryOverride
        else returned & !activeFault & !predicted & (fetchShort | headPredTaken)
      restoreCarryWire := restoreCarry
      when(pipeFire) {
        carryValid.get := !pipePacket.get.fault & !pipePredTaken.get & carryOut
        carryHalf.get := carryOutHalf
        carryPc.get := carryOutPc
        carryTag.get := (pipePacket.get.tag + wideCUnpackedCount).asBits.bits(7, 0).asUInt
      }
      when(restoreCarry) {
        carryValid.get := uCarryOut.get
        carryHalf.get := uCarryOutHalf.get
        carryPc.get := uCarryOutPc.get
        carryTag.get := uCarryOutTag.get
      }
      when(returned) {
        pending := false.B
        when(short | (headPredTaken & !predicted & !activeFault)) {
          pc := uFetchedEndPc.get
        }
        when(predicted & !predMatch) { pc := predictedPc }
        when(stop & (activeFault | predicted)) {
          carryValid.get := false.B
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
      val pipeRestart = pipeValid.map(v => v.?(pipePacket.get.pc, fetchRestart)).getOrElse(fetchRestart)
      val carryRestart = carryValid.map(v => v.?(carryPc.get, pipeRestart)).getOrElse(pipeRestart)
      val unpackRestart = uValid.map(v => v.?(uCarryValidSnap.get.?(uCarryPcSnap.get, uFetchedPc.get), carryRestart)).getOrElse(carryRestart)
      pc := (queued =/= 0.U).?(buffer(0).pc, unpackRestart)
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
        parameter, io, booted, returned, flush, stop, activePc, activeFault, uParcelSnap.get,
        carryValid.get, carryHalf.get, carryPc.get, carryTag.get,
        uValid.get, uCarryValidSnap.get, uCarryHalfSnap.get, uCarryPcSnap.get,
        uCarryOut.get, uCarryOutHalf.get, uCarryOutPc.get, uCarryOutTag.get, uFetchedEndPc.get,
        rawUnpackedCount, returnedCount, predicted, headPredTaken, incoming,
        accepted, pc, fbtbPredTaken,
        pipeValid.get, pipeFire, pipePacket.get, s2Pkt0.get, carryOut, s2Trailing16b, restoreCarryWire
      )
