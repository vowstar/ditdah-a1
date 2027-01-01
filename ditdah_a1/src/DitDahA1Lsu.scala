// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1LsuIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val reservation = Option.when(parameter.enableA)(Aligned(new ReservationPort))
  val reservationValid = Option.when(parameter.enableZawrs)(Aligned(Bool()))
  val debugMode = Option.when(parameter.enableDebugMemory)(Flipped(Bool()))
  val idle = Option.when(parameter.enableJtag)(Aligned(Bool()))
  val storeBufferEmpty = Option.when(parameter.storeBufferEntries > 0)(Aligned(Bool()))
  val snoopAlert = Option.when(parameter.storeBufferEntries > 0)(Flipped(new SnoopAlertPort))
  val lmbEmpty = Option.when(parameter.hasScoreboardLmb)(Aligned(Bool()))
  val lmbBusyMask = Option.when(parameter.hasScoreboardLmb)(Aligned(UInt(32)))
  val lmbWb = Option.when(parameter.hasScoreboardLmb)(Aligned(new LmbWriteback))
  val lmbDetached = Option.when(parameter.hasScoreboardLmb)(Aligned(Bool()))
  val lmbBlockMask = Option.when(parameter.hasScoreboardLmb)(Flipped(UInt(32)))
  val viptMiss = Option.when(parameter.hasScoreboardLmb && parameter.enableViptFast)(Flipped(Bool()))
  val pmp = Option.when(parameter.pmpEntries != 0)(Flipped(new PmpState(parameter)))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val privilege = Flipped(UInt(2))
  val virtualMode = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val pointerMask = Option.when(parameter.enableSsnpm)(Flipped(Bool()))
  val virtualPointers = Option.when(parameter.enableSsnpm && parameter.enableTranslation)(Flipped(Bool()))
  val input = Flipped(new Decoupled(new ResultPacket(parameter)))
  val output = Aligned(new Decoupled(new ResultPacket(parameter)))
  val storeAllowed = Flipped(Bool())
  val cancel = Option.when(parameter.loadQueueEntries >= 2)(Flipped(Bool()))
  val translation = Option.when(parameter.enableTranslation)(Aligned(new TranslationPort(parameter)))
  val bare = Option.when(parameter.enableTranslation && parameter.loadQueueEntries >= 2 && !parameter.enableHypervisorMode)(Flipped(Bool()))
  val memory = Aligned(new MemoryPort(parameter))

@generator
object DitDahA1Lsu extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1LsuIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Lsu"
  def executeLoad(parameter: DitDahA1Parameter, instruction: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val encoding = instruction.asBits & BigInt("fff0707f", 16).B(32)
    parameter.enableHypervisorMode.B & ((encoding === 0x64304073.B(32)) | (encoding === 0x68304073.B(32)))

  private def buildStoreBuffer(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    concurrent: Boolean,
    fastBareMode: Boolean,
    stateBits: Int,
    sbN: Int,
    sbBits: Int,
    state: Reg[UInt],
    packet: Reg[ResultPacket],
    packets: Seq[Reg[ResultPacket]],
    current: Referable[ResultPacket],
    owner: Option[Reg[UInt]],
    head: Option[Reg[UInt]],
    contexts: Option[Seq[Reg[UInt]]],
    offered: Option[Reg[Bool]],
    poisoned: Option[Reg[Bool]],
    demandOffered: Option[Reg[Bool]],
    vArr: Seq[Reg[Bool]],
    aArr: Seq[Reg[UInt]],
    dArr: Seq[Reg[UInt]],
    mArr: Seq[Reg[UInt]],
    pArr: Seq[Reg[Bool]],
    lArr: Seq[Reg[Bool]],
    headIdx: Reg[UInt],
    tailIdx: Reg[UInt],
    countReg: Reg[UInt],
    draining: Reg[Bool],
    drainOffered: Reg[Bool],
    snoopDrain: Reg[Bool],
    sbEmpty: Referable[Bool],
    sbFull: Referable[Bool],
    physicalAddress: Option[Reg[UInt]],
    currentAddress: Referable[UInt],
    currentSize: Referable[UInt],
    currentStore: Referable[Bool],
    currentLoad: Referable[Bool],
    currentAtomic: Referable[Bool],
    executeRead: Referable[Bool],
    block: Referable[Bool],
    split: Referable[Bool],
    pbmt: Option[Reg[UInt]],
    debugging: Referable[Bool],
    privilege: Option[Reg[UInt]],
    privileged: Option[Reg[Bool]],
    refillSize: Option[Reg[UInt]],
    reserved: Option[Reg[Bool]],
    reservedAddress: Referable[UInt],
    bareCanIssueWire: Referable[Bool],
    bareFastIssue: Referable[Bool],
    cancelledWire: Referable[Bool],
    aliasWire: Referable[Bool],
    allowedWire: Referable[Bool],
    normalReqValidWire: Referable[Bool],
    demandReqSelected: Wire[Bool],
    demandFireWire: Wire[Bool],
    sbEnqFireWire: Wire[Bool],
    stlfFireWire: Wire[Bool],
    stlfPartialIssueWire: Wire[Bool],
    stlfShiftedMaskWire: Wire[UInt],
    stlfShiftedDataWire: Wire[UInt],
    sbDrainRespWire: Wire[Bool],
    fastVipt: Boolean,
    m1UseTransPa: Referable[Bool],
    m1TransPa: Referable[UInt],
    m1FastStoreReady: Referable[Bool],
    m1FastLoadReady: Referable[Bool],
    m1FastMemReqValid: Referable[Bool],
    m1FastMemFireWire: Wire[Bool],
    m1FastStoreFireWire: Wire[Bool],
    m1FastStlfFireWire: Wire[Bool],
    stlfValueWire: Wire[UInt],
    stlfFullHitWire: Wire[Bool],
    stlfPartialHitWire: Wire[Bool],
    sbDrainBlockingWire: Wire[Bool],
    m1OutputBypassTaken: Referable[Bool],
    lmbStoreBlock: Referable[Bool],
    lmbEmptyIn: Referable[Bool],
    lmbDetachReq: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree]): Unit =
    def muxTreeBool(sel: Referable[UInt], items: Seq[Referable[Bool]], bitIdx: Int): Referable[Bool] =
      if items.length == 1 then items.head
      else
        val half = items.length / 2
        sel.asBits.bit(bitIdx).?(muxTreeBool(sel, items.drop(half), bitIdx - 1), muxTreeBool(sel, items.take(half), bitIdx - 1))
    def muxTreeBits(sel: Referable[UInt], items: Seq[Referable[Bits]], bitIdx: Int): Referable[Bits] =
      if items.length == 1 then items.head
      else
        val half = items.length / 2
        sel.asBits.bit(bitIdx).?(muxTreeBits(sel, items.drop(half), bitIdx - 1), muxTreeBits(sel, items.take(half), bitIdx - 1))
    def muxTreeUInt(sel: Referable[UInt], items: Seq[Referable[UInt]], bitIdx: Int): Referable[UInt] =
      if items.length == 1 then items.head
      else
        val half = items.length / 2
        sel.asBits.bit(bitIdx).?(muxTreeUInt(sel, items.drop(half), bitIdx - 1), muxTreeUInt(sel, items.take(half), bitIdx - 1))

    val request = io.memory.request
    val response = io.memory.response
    val sbDrainFault = RegInit(false.B)
    val sbDrainRetried = RegInit(false.B)
    val drainBeatFault = RegInit(false.B)
    val demandLocked = if concurrent then offered.get else demandOffered.get

    // Parallel per-slot address compare and direct byte-mask decode.
    val rawBaseAddr = physicalAddress.getOrElse(currentAddress)
    val sbBaseAddr = if fastVipt && parameter.enableTranslation then m1UseTransPa.?(m1TransPa, rawBaseAddr) else rawBaseAddr
    val ldDw = sbBaseAddr.asBits.bits(63, 3).asUInt
    val ldOff = sbBaseAddr.asBits.bits(2, 0).asUInt
    val isSz0 = currentSize === 0.U(3)
    val isSz1 = currentSize === 1.U(3)
    val isSz2 = currentSize === 2.U(3)
    val isSz3 = !(isSz0 | isSz1 | isSz2)
    val offEq = (0 until 8).map(k => ldOff === k.U(3))
    val ldReqBits = (0 until 8).map { b =>
      val m0 = offEq(b)
      val m1 = (math.max(0, b - 1) to b).map(offEq).reduce(_ | _)
      val m2 = (math.max(0, b - 3) to b).map(offEq).reduce(_ | _)
      val m3 = (0 to b).map(offEq).reduce(_ | _)
      (isSz0 & m0) | (isSz1 & m1) | (isSz2 & m2) | (isSz3 & m3)
    }
    val ldReqMask = ldReqBits.reverse.map[Referable[Bits]](_.asBits).reduce(_ ## _).asUInt

    def balOr(items: Seq[Referable[Bool]]): Referable[Bool] =
      if items.isEmpty then false.B
      else if items.length == 1 then items.head
      else
        val mid = items.length / 2
        balOr(items.take(mid)) | balOr(items.drop(mid))
    def balAnd(items: Seq[Referable[Bool]]): Referable[Bool] =
      if items.isEmpty then true.B
      else if items.length == 1 then items.head
      else
        val mid = items.length / 2
        balAnd(items.take(mid)) & balAnd(items.drop(mid))

    val slotHit = (0 until sbN).map(i => vArr(i) & (aArr(i) === ldDw))
    val slotByteHit = (0 until sbN).map(i => (0 until 8).map(b => slotHit(i) & mArr(i).asBits.bit(b)))
    val fwdByteMasks = (0 until 8).map(b => balOr((0 until sbN).map(i => slotByteHit(i)(b))))
    val fwdMask = fwdByteMasks.reverse.map[Referable[Bits]](_.asBits).reduce(_ ## _).asUInt

    val ageHit = (0 until sbN).map { age =>
      (0 until 8).map { b =>
        muxTreeBool(headIdx, (0 until sbN).map(h => slotByteHit((h + age) % sbN)(b)), sbBits - 1)
      }
    }
    val youngestAge = (0 until sbN).map { age =>
      (0 until 8).map { b =>
        if age == sbN - 1 then ageHit(age)(b)
        else ageHit(age)(b) & !balOr((age + 1 until sbN).map(k => ageHit(k)(b)))
      }
    }
    val ageData = (0 until sbN).map { age =>
      (0 until 8).map { b =>
        muxTreeBits(headIdx, (0 until sbN).map(h => dArr((h + age) % sbN).asBits.bits(8 * b + 7, 8 * b)), sbBits - 1)
      }
    }
    val fwdByteDatas = (0 until 8).map { b =>
      (0 until sbN).map(age => youngestAge(age)(b).?(ageData(age)(b), 0.B(8))).reduce(_ | _)
    }
    val fwdData = fwdByteDatas.reverse.reduce(_ ## _).asUInt
    val stlfAnyHit = balOr((0 until 8).map(b => ldReqBits(b) & fwdByteMasks(b)))
    val stlfFullHit = balAnd((0 until 8).map(b => !ldReqBits(b) | fwdByteMasks(b)))
    val stlfPartialHit = stlfAnyHit & !stlfFullHit

    val curAligned8 = (sbBaseAddr.asBits.bits(63, 3) ## 0.B(3)).asUInt
    val curPbmt = pbmt.getOrElse(0.U(2))
    val curDevice = DitDahA1Memory.device(parameter, sbBaseAddr, curPbmt)
    val curDebugWin = debugging & DitDahA1Memory.debugWindow(parameter, sbBaseAddr, currentSize)
    val curWritableCacheable = if parameter.dCacheWriteback && parameter.dCacheBytes != 0 then
      val writable = parameter.copy(memoryRegions = parameter.memoryRegions.filter(_.writable))
      DitDahA1Memory.dataCacheable(writable, curAligned8, 8)
    else false.B
    val curStoreCommitOk = if concurrent then (owner.get === head.get) & (allowedWire | io.storeAllowed) else true.B
    val m1StoreCommitOk = if concurrent then (owner.get === head.get) & allowedWire else true.B
    val curNotCancelled = if concurrent then !cancelledWire & !poisoned.get else true.B
    val curReady = (state === 1.U(stateBits)) & bareCanIssueWire & curNotCancelled & !demandLocked
    // Full-SB coalescing uses state 1 so fast M1 store bypass avoids SB CAM delay.
    val m1StBufEligible = m1FastStoreReady & !sbDrainFault & !lmbStoreBlock & m1StoreCommitOk & !sbFull
    val stBufEligible = ((curReady & !sbDrainFault & !lmbStoreBlock & currentStore & !currentLoad & !currentAtomic & !block & !split &
      (currentSize <= 3.U(3)) & (curPbmt === 0.U(2)) & !curDevice & !curDebugWin & curWritableCacheable & curStoreCommitOk) |
      m1StBufEligible)
    val ldIsOrdinaryCacheable = ((state === 1.U(stateBits)) & bareCanIssueWire & curNotCancelled &
      currentLoad & !currentStore & !currentAtomic & !block & !split & !executeRead &
      (currentSize <= 3.U(3)) & (curPbmt === 0.U(2)) & !curDevice & !curDebugWin & !aliasWire &
      DitDahA1Memory.dataCacheable(parameter, curAligned8, 8)) | m1FastLoadReady
    val ldStlfEligible = ldIsOrdinaryCacheable & !demandLocked
    val stlfFire = ldStlfEligible & stlfFullHit
    stlfFireWire := stlfFire
    stlfFullHitWire := stlfFullHit
    stlfPartialHitWire := stlfPartialHit

    val ldOffBits = ldOff.asBits
    val sb0 = muxTreeBits(ldOff, fwdByteDatas, 2)
    val sb1 = muxTreeBits(ldOffBits.bits(2, 1).asUInt, Seq(fwdByteDatas(1), fwdByteDatas(3), fwdByteDatas(5), fwdByteDatas(7)), 1)
    val sb2 = ldOffBits.bit(2).?(fwdByteDatas(6), fwdByteDatas(2))
    val sb3 = ldOffBits.bit(2).?(fwdByteDatas(7), fwdByteDatas(3))
    val stlfShifted = (fwdByteDatas(7) ## fwdByteDatas(6) ## fwdByteDatas(5) ## fwdByteDatas(4) ## sb3 ## sb2 ## sb1 ## sb0).asUInt
    val stlfShiftedMask = (fwdMask >> ldOff).asBits.bits(7, 0).asUInt
    stlfShiftedMaskWire := stlfShiftedMask
    stlfShiftedDataWire := stlfShifted
    stlfPartialIssueWire := ldIsOrdinaryCacheable & stlfPartialHit
    val stlfSized = (0 to 2).map { size =>
      val bits = 8 << size
      val low = stlfShifted.asBits.bits(bits - 1, 0)
      val high = ((if parameter.floatingPointBits > bits then current.fpWrite.get else false.B) |
        (!current.unsignedLoad & low.bit(bits - 1))).?(((BigInt(1) << (64 - bits)) - 1).B(64 - bits), 0.B(64 - bits))
      (high ## low).asUInt
    } :+ stlfShifted
    val stlfValue = muxTreeUInt(currentSize.asBits.bits(1, 0).asUInt, stlfSized, 1)
    stlfValueWire := stlfValue

    val stPrivVal = privilege.map(_ =/= 0.U(2)).getOrElse(privileged.getOrElse(true.B))
    val ageSlotHit = (0 until sbN).map { age =>
      muxTreeBool(headIdx, (0 until sbN).map(h => slotHit((h + age) % sbN)), sbBits - 1)
    }
    val agePrivMatch = (0 until sbN).map { age =>
      muxTreeBool(headIdx, (0 until sbN).map(h => pArr((h + age) % sbN) === stPrivVal), sbBits - 1)
    }
    val youngestMatchAge = (0 until sbN).map { age =>
      if age == sbN - 1 then ageSlotHit(age)
      else ageSlotHit(age) & !balOr((age + 1 until sbN).map(ageSlotHit))
    }
    val anyCoalHit = balOr((1 until sbN).map(age => youngestMatchAge(age) & agePrivMatch(age)))
    val coalSlot = (0 until sbN).map { i =>
      muxTreeBool(headIdx, (0 until sbN).map { h =>
        val age = (i - h + sbN) % sbN
        if age == 0 then false.B else youngestMatchAge(age)
      }, sbBits - 1)
    }
    // Never coalesce into sbHead so drain payload is immutable on Cycle T and while draining.
    val canCoalesce = (countReg > 1.U(sbBits + 1)) & anyCoalHit & !snoopDrain
    val sbEnqFire = stBufEligible & (canCoalesce | !sbFull)
    val sbAllocNew = sbEnqFire & !canCoalesce
    val sbCoalesceFire = sbEnqFire & canCoalesce
    sbEnqFireWire := sbEnqFire
    m1FastStoreFireWire := m1StBufEligible
    m1FastStlfFireWire := m1FastLoadReady & !demandLocked & stlfFullHit

    val stMask8 = ldReqMask
    val stData64 = (current.storeData << (ldOff.asBits ## 0.B(3)).asUInt).asBits.bits(63, 0).asUInt
    val stLineAllocVal = (m1UseTransPa | (refillSize.getOrElse(0.U(3)) >= 6.U(3))) & (parameter.dCacheWriteAllocate && parameter.dCacheWriteback && parameter.enableDataBurstRefill).B

    // Ordinary cacheable loads may bypass a non-empty store buffer on miss or partial STLF (merging SB bytes on response).
    val demandIssueNormal = normalReqValidWire & !stBufEligible &
      (sbEmpty | (ldIsOrdinaryCacheable & !stlfFullHit)) & (if !concurrent then !draining else true.B)
    val m1DemandIssue = m1FastMemReqValid & !stlfFullHit
    val demandIssueAny = demandIssueNormal | m1DemandIssue | (if fastBareMode then bareFastIssue else false.B)
    val sbDrainCanStart = (countReg =/= 0.U(sbBits + 1)) & !draining & (if !concurrent then (state =/= 2.U(stateBits)) else true.B)
    val sbBlocksDemand = sbDrainCanStart & (snoopDrain | sbFull)
    val sbDrainReqValid = drainOffered | (!demandLocked & sbDrainCanStart & (snoopDrain | sbFull | !demandIssueAny))
    sbDrainBlockingWire := drainOffered | sbBlocksDemand
    val demandReqValid = demandLocked | (!drainOffered & !sbBlocksDemand & demandIssueAny)
    demandReqSelected := !sbDrainReqValid
    // Either contender makes the port valid independently of which request wins.
    request.valid := demandLocked | drainOffered | sbDrainCanStart | demandIssueAny
    demandFireWire := demandReqValid & request.ready
    m1FastMemFireWire := !demandLocked & !drainOffered & !sbBlocksDemand & m1DemandIssue & request.ready
    val sbDrainFire = sbDrainReqValid & request.ready

    val headAddr = muxTreeUInt(headIdx, aArr, sbBits - 1)
    val headData = muxTreeUInt(headIdx, dArr, sbBits - 1)
    val headMask = muxTreeUInt(headIdx, mArr, sbBits - 1)
    val headPriv = muxTreeBool(headIdx, pArr, sbBits - 1)
    val headLine = muxTreeBool(headIdx, lArr, sbBits - 1)
    when(sbDrainReqValid) {
      request.bits.address := (headAddr.asBits ## 0.B(3)).asUInt
      request.bits.data := headData
      request.bits.size := 3.U(3)
      request.bits.mask := headMask
      request.bits.tag := 3.U(8)
      request.bits.write := true.B
      request.bits.fetch := false.B
      request.bits.privileged := headPriv
      request.bits.atomic := false.B
      request.bits.atomicOperation := 0.U(5)
      request.bits.cacheOperation := 0.U(2)
      request.bits.scEligible := false.B
      request.bits.wide.foreach(_ := false.B)
      request.bits.refillSize := (headLine & !sbDrainRetried & !sbDrainFault).?(6.U(3), 0.U(3))
      request.bits.pbmt.foreach(_ := 0.U(2))
      request.bits.debug.foreach(_ := false.B)
    }

    if !concurrent then
      response.ready := (state === 2.U(stateBits)) | draining
      when(demandReqValid & !request.ready) { demandOffered.get := true.B }
      when(demandFireWire) { demandOffered.get := false.B }
    val sbDrainResp = response.valid & response.ready & draining &
      (if concurrent then response.bits.tag === 3.U(8) else true.B)
    sbDrainRespWire := sbDrainResp
    val drainError = response.bits.fault | (response.bits.tag =/= 3.U(8))
    val drainDone = sbDrainResp & response.bits.last
    val drainHadFault = drainError | drainBeatFault
    // Retry a faulted line-allocating store once without refill; pop on a second fault so interrupts never lock up.
    val sbDrainRetryNow = drainDone & drainHadFault & !sbDrainRetried
    val sbDrainPop = drainDone & (!drainHadFault | sbDrainRetried)

    when(sbDrainReqValid & !request.ready) { drainOffered := true.B }
    when(sbDrainFire) { drainOffered := false.B; draining := true.B }
    when(sbDrainResp & drainError) { drainBeatFault := true.B }
    when(drainDone) {
      draining := false.B
      drainBeatFault := false.B
      when(sbDrainRetryNow) { sbDrainRetried := true.B }
      when(drainHadFault & sbDrainRetried) { sbDrainFault := true.B }
    }
    when(sbDrainPop) {
      sbDrainRetried := false.B
      headIdx := (headIdx + 1.U(sbBits)).asBits.bits(sbBits - 1, 0).asUInt
      for i <- 0 until sbN do when(headIdx === i.U(sbBits)) { vArr(i) := false.B }
    }

    when(sbAllocNew) {
      tailIdx := (tailIdx + 1.U(sbBits)).asBits.bits(sbBits - 1, 0).asUInt
      for i <- 0 until sbN do
        when(tailIdx === i.U(sbBits)) {
          vArr(i) := true.B
          aArr(i) := ldDw
          dArr(i) := stData64
          mArr(i) := stMask8
          pArr(i) := stPrivVal
          lArr(i) := stLineAllocVal
        }
    }
    when(sbCoalesceFire) {
      for i <- 0 until sbN do
        when(coalSlot(i)) {
          val merged = (0 until 8).reverse.map { b =>
            stMask8.asBits.bit(b).?(stData64.asBits.bits(8 * b + 7, 8 * b), dArr(i).asBits.bits(8 * b + 7, 8 * b))
          }.reduce(_ ## _).asUInt
          dArr(i) := merged
          mArr(i) := (mArr(i).asBits | stMask8.asBits).asUInt
          lArr(i) := lArr(i) | stLineAllocVal
        }
    }
    when(sbAllocNew & !sbDrainPop) { countReg := (countReg + 1.U(sbBits + 1)).asBits.bits(sbBits, 0).asUInt }
    when(!sbAllocNew & sbDrainPop) { countReg := (countReg - 1.U(sbBits + 1)).asBits.bits(sbBits, 0).asUInt }

    val snoopHitAny = io.snoopAlert.get.valid &
      (0 until sbN).map(i => vArr(i) & (aArr(i).asBits.bits(60, 3) === io.snoopAlert.get.lineAddr.asBits)).reduce(_ | _)
    val willBeEmpty = ((countReg === 0.U(sbBits + 1)) | ((countReg === 1.U(sbBits + 1)) & sbDrainPop)) & !sbAllocNew
    when(willBeEmpty) { snoopDrain := false.B }
    when(snoopHitAny & !willBeEmpty) { snoopDrain := true.B }

    when(sbEnqFire) {
      if !concurrent then state := 3.U(stateBits)
      else
        state := 0.U(stateBits)
        val sbHeadBypass = fastVipt.B & (if parameter.enableTranslation then m1FastStoreReady else true.B) &
          (owner.get === head.get) & allowedWire & io.output.ready
        for n <- 0 until 2 do
          when((owner.get === n.U(1)) & !sbHeadBypass) { contexts.get(n) := 3.U(2) }
      if parameter.enableA then
        when(reserved.get & (ldDw === reservedAddress.asBits.bits(63, 3).asUInt)) { reserved.get := false.B }
    }
    when(stlfFire) {
      if !concurrent then
        packet.value := stlfValue
        state := 3.U(stateBits)
      else
        state := 0.U(stateBits)
        val stlfHeadBypass = fastVipt.B & (if parameter.enableTranslation then m1FastLoadReady else true.B) &
          (owner.get === head.get) & io.output.ready
        for n <- 0 until 2 do
          when(owner.get === n.U(1)) {
            packets(n).value := stlfValue
            when(!stlfHeadBypass) { contexts.get(n) := 3.U(2) }
          }
    }
    DitDahA1CoreFormal.lsu(
      parameter, io, vArr, aArr, dArr, mArr, headIdx, countReg, draining, snoopDrain,
      demandLocked, demandReqSelected, demandFireWire, stlfFire, stlfPartialHit,
      sbEnqFire, sbCoalesceFire, sbDrainFire, ldDw, ldReqMask, fwdMask, fwdData,
      currentAtomic, block
    )
  private def buildLmbResponse(
    hasStoreBuffer: Boolean,
    lmbN: Int,
    response: Referable[Decoupled[MemoryResponse]],
    poisoned: Referable[Bool],
    lmbValid: Seq[Reg[Bool]],
    lmbRd: Seq[Reg[UInt]],
    lmbSize: Seq[Reg[UInt]],
    lmbUnsigned: Seq[Reg[Bool]],
    lmbMergeMask: Option[Seq[Reg[UInt]]],
    lmbMergeData: Option[Seq[Reg[UInt]]],
    lmbWbValid: Reg[Bool],
    lmbWbRd: Reg[UInt],
    lmbWbData: Reg[UInt],
    lmbWbFault: Reg[Bool],
    lmbRespHits: Seq[Referable[Bool]],
    lmbRespAny: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext): Unit =
    lmbWbValid := false.B
    lmbWbFault := false.B
    when(response.valid & response.ready & lmbRespAny) {
      val hitRd = (0 until lmbN).map(k => lmbRespHits(k).?(lmbRd(k).asBits, 0.B(5))).reduce(_ | _).asUInt
      val hitSize = (0 until lmbN).map(k => lmbRespHits(k).?(lmbSize(k).asBits, 0.B(3))).reduce(_ | _).asUInt
      val hitUns = (0 until lmbN).map(k => lmbRespHits(k) & lmbUnsigned(k)).reduce(_ | _)
      val rawVal = if hasStoreBuffer then
        val hm = (0 until lmbN).map(k => lmbRespHits(k).?(lmbMergeMask.get(k).asBits, 0.B(8))).reduce(_ | _).asUInt
        val hd = (0 until lmbN).map(k => lmbRespHits(k).?(lmbMergeData.get(k).asBits, 0.B(64))).reduce(_ | _).asUInt
        (0 until 8).reverse.map { b =>
          hm.asBits.bit(b).?(hd.asBits.bits(8 * b + 7, 8 * b), response.bits.data.asBits.bits(8 * b + 7, 8 * b))
        }.reduce(_ ## _).asUInt
      else response.bits.data
      val sizedVal = Wire(UInt(64))
      sizedVal := rawVal
      for size <- 0 to 2 do
        val bits = 8 << size
        val low = rawVal.asBits.bits(bits - 1, 0)
        val high = (!hitUns & low.bit(bits - 1)).?(((BigInt(1) << (64 - bits)) - 1).B(64 - bits), 0.B(64 - bits))
        when(hitSize === size.U(3)) { sizedVal := (high ## low).asUInt }
      lmbWbValid := hitRd =/= 0.U(5)
      lmbWbRd := hitRd
      lmbWbData := sizedVal
      lmbWbFault := response.bits.fault | poisoned
      for k <- 0 until lmbN do
        when(lmbRespHits(k)) { lmbValid(k) := false.B }
    }

  private def buildFastViptTail(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    hasStoreBuffer: Boolean,
    lineRefill: Boolean,
    stateBits: Int,
    m1State: Int,
    offsetBits: Int,
    state: Reg[UInt],
    packets: Seq[Reg[ResultPacket]],
    owner: Reg[UInt],
    head: Reg[UInt],
    contexts: Seq[Reg[UInt]],
    pending: Seq[Referable[Bool]],
    killed: Seq[Reg[Bool]],
    poisoned: Reg[Bool],
    m1Queued: Reg[Bool],
    qSlot: Reg[UInt],
    qPriv: Option[Reg[UInt]],
    qPrivBool: Option[Reg[Bool]],
    qVirt: Option[Reg[Bool]],
    qDebug: Option[Reg[Bool]],
    activeAddress: Reg[UInt],
    activeTransAddress: Option[Reg[UInt]],
    activeSize: Reg[UInt],
    activeStore: Reg[Bool],
    activeLoad: Reg[Bool],
    activeAtomic: Reg[Bool],
    activeZero: Option[Reg[Bool]],
    activeManagement: Option[Reg[Bool]],
    activeExecuteRead: Option[Reg[Bool]],
    privilege: Option[Reg[UInt]],
    privileged: Option[Reg[Bool]],
    virtualMode: Option[Reg[Bool]],
    debugOrigin: Option[Reg[Bool]],
    splitting: Option[Reg[Bool]],
    offset: Option[Reg[UInt]],
    scEligible: Option[Reg[Bool]],
    refillSize: Option[Reg[UInt]],
    m1ViptRespWire: Referable[Bool],
    stlfPartialHitWire: Referable[Bool],
    stlfShiftedMaskWire: Referable[UInt],
    stlfShiftedDataWire: Referable[UInt],
    admitted: Referable[Bool],
    canAdmitInM1Wire: Referable[Bool],
    m1DoneWire: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext): Unit =
    val response = io.memory.response
    when(m1ViptRespWire) {
      val vRaw = if hasStoreBuffer then
        mergePartialStlf(response.bits.data, stlfShiftedMaskWire, stlfShiftedDataWire)
      else response.bits.data
      val viptHeadBypass = (owner === head) & io.output.ready
      for n <- 0 until 2 do
        when(owner === n.U(1)) {
          when(!viptHeadBypass) {
            val p = packets(n)
            val vSized = (0 to 2).map { size =>
              val bits = 8 << size
              val low = vRaw.asBits.bits(bits - 1, 0)
              val high = ((if parameter.floatingPointBits > bits then p.fpWrite.get else false.B) |
                (!p.unsignedLoad & low.bit(bits - 1))).?(((BigInt(1) << (64 - bits)) - 1).B(64 - bits), 0.B(64 - bits))
              (high ## low).asUInt
            } :+ vRaw
            val pSel = p.memorySize.asBits
            p.value := pSel.bit(1).?(pSel.bit(0).?(vSized(3), vSized(2)), pSel.bit(0).?(vSized(1), vSized(0)))
            when(response.bits.fault | poisoned) {
              p.instruction.fault := true.B
              p.instruction.cause := 5.U(64)
              p.instruction.tval := p.address
            }
            contexts(n) := 3.U(2)
          }.otherwise {
            contexts(n) := 0.U(2)
            killed(n) := false.B
          }
        }
    }
    when(admitted & canAdmitInM1Wire & m1DoneWire) {
      state := m1State.U(stateBits)
    }
    val olderStorePending = (0 until 2).map(n => pending(n) & packets(n).store).reduce(_ | _)
    when(m1Queued & (state === 0.U(stateBits)) & !olderStorePending) {
      val qp = Wire(new ResultPacket(parameter))
      qp :<= packets(0)
      when(qSlot === 1.U(1)) { qp :<= packets(1) }
      owner := qSlot
      activeAddress := qp.address
      activeTransAddress.foreach(_ := qp.address)
      activeSize := qp.memorySize
      activeStore := qp.store
      activeLoad := qp.load
      activeAtomic := false.B
      activeZero.foreach(_ := false.B)
      activeManagement.foreach(_ := false.B)
      activeExecuteRead.foreach(_ := false.B)
      privilege.foreach(_ := qPriv.get)
      privileged.foreach(_ := qPrivBool.get)
      virtualMode.foreach(_ := qVirt.get)
      debugOrigin.foreach(_ := qDebug.get)
      splitting.foreach(_ := false.B)
      offset.foreach(_ := 0.U(offsetBits))
      scEligible.foreach(_ := false.B)
      if !parameter.enableTranslation then
        refillSize.foreach(_ := (if lineRefill then 6.U(3) else (qp.memorySize < 3.U(3)).?(3.U(3), 0.U(3))))
      state := m1State.U(stateBits)
      m1Queued := false.B
    }

  private def buildTranslationPath(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    fastVipt: Boolean,
    hasStoreBuffer: Boolean,
    lineRefill: Boolean,
    stateBits: Int,
    state: Reg[UInt],
    request: Referable[Decoupled[MemoryRequest]],
    offered: Option[Reg[Bool]],
    poisoned: Option[Reg[Bool]],
    contexts: Option[Seq[Reg[UInt]]],
    pending: Option[Seq[Referable[Bool]]],
    owner: Option[Reg[UInt]],
    address: Option[Seq[Reg[UInt]]],
    physicalAddress: Option[Reg[UInt]],
    pbmt: Option[Reg[UInt]],
    refillSize: Option[Reg[UInt]],
    scEligible: Option[Reg[Bool]],
    barePending: Option[Reg[Bool]],
    privilege: Option[Reg[UInt]],
    virtualMode: Option[Reg[Bool]],
    currentAddress: Referable[UInt],
    activeTransAddress: Option[Reg[UInt]],
    serviceAddress: Referable[UInt],
    faultAddress: Referable[UInt],
    reservedAddress: Referable[UInt],
    currentSize: Referable[UInt],
    currentStore: Referable[Bool],
    currentLoad: Referable[Bool],
    currentAtomic: Referable[Bool],
    executeRead: Referable[Bool],
    block: Referable[Bool],
    split: Referable[Bool],
    management: Referable[Bool],
    pmpAnyLocked: Referable[Bool],
    pmpPermitted: Referable[Bool],
    denied: Referable[Bool],
    initialState: Referable[UInt],
    initialGrant: Referable[UInt],
    cancelledWire: Referable[Bool],
    olderStoreLive: Referable[Bool],
    stlfFullHitWire: Referable[Bool],
    sbDrainBlockingWire: Referable[Bool],
    m1FastStoreFireWire: Referable[Bool],
    m1FastStlfFireWire: Referable[Bool],
    m1FastMemFireWire: Referable[Bool],
    faultUpdate: Option[Wire[Bool]],
    guestUpdate: Option[Wire[Bool]],
    updated: Referable[ResultPacket],
    m1FastGrantWire: Wire[UInt],
    m1UseTransPaWire: Wire[Bool],
    m1TransPaWire: Wire[UInt],
    m1FastLoadReadyWire: Wire[Bool],
    m1FastStoreReadyWire: Wire[Bool],
    m1FastMemReqValidWire: Wire[Bool],
    m1DoneWire: Wire[Bool],
    staged: Option[Reg[TranslationResponse]],
    stagedValid: Option[Reg[Bool]],
    m1BareCheck: Wire[Bool]
  )(using Arena, Context, Block, InstanceContext): Unit =
    io.translation.foreach { t =>
      val reply = staged.getOrElse(t.response.bits)
      val replyValid = stagedValid.getOrElse(t.response.valid)
      if fastVipt then
        val m1Active = state === 4.U(stateBits)
        val m1Cancelled = m1Active & !offered.get & (cancelledWire | poisoned.get)
        // M-mode uses the captured effective privilege (including MPRV).
        // Other accesses keep their slot until the registered hit or walk returns.
        val machine = (privilege.get === 3.U(2)) & !virtualMode.getOrElse(false.B)
        t.request.valid := m1Active & !m1Cancelled & !machine & !replyValid
        t.request.bits.address := activeTransAddress.getOrElse(block.?(currentAddress, serviceAddress))
        t.request.bits.privilege := privilege.get
        t.request.bits.virtualMode.foreach(_ := virtualMode.get)
        t.request.bits.executeRead.foreach(_ := executeRead)
        t.request.bits.fetch := false.B
        t.request.bits.write := currentStore
        t.request.bits.atomic := currentAtomic
        t.request.bits.management.foreach(_ := management)
        val m1Ready = m1Active & !m1Cancelled & (machine | replyValid)
        val m1Pa = machine.?(activeTransAddress.get, reply.address)
        val m1Fault = !machine & reply.fault
        val m1Pbmt = machine.?(0.U(2), reply.pbmt.getOrElse(0.U(2)))
        val m1Translated = !machine & reply.translated.get
        val m1DataReadOk = reply.dataReadOk.get
        val m1DataWriteOk = reply.dataWriteOk.get
        m1BareCheck := m1Ready & !m1Translated & !m1Fault
        val m1Cache64 = DitDahA1Memory.dataCacheable(parameter, (m1Pa.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64)
        val m1WrCache64 = {
          val wr = parameter.copy(memoryRegions = parameter.memoryRegions.filter(_.writable))
          DitDahA1Memory.dataCacheable(wr, (m1Pa.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64)
        }
        // Bypass PMP combinational check when bare M-mode has no active entries or entry 0 covers all physical space.
        val pmpEntry0AllMem = if parameter.pmpEntries == 0 then false.B else
          val cfg0 = io.pmp.get.config.asBits.bits(7, 0)
          val mask0 = io.pmp.get.napotMask.asBits.bits(parameter.physicalAddressBits - 2, 0)
          (cfg0.bits(4, 3) === 3.B(2)) & (mask0 === 0.B(parameter.physicalAddressBits - 1))
        val pmpEntry0Read = if parameter.pmpEntries == 0 then false.B else
          val cfg0 = io.pmp.get.config.asBits.bits(7, 0)
          pmpEntry0AllMem & (((privilege.get === 3.U(2)) & !cfg0.bit(7)) | cfg0.bit(0))
        val pmpEntry0Write = if parameter.pmpEntries == 0 then false.B else
          val cfg0 = io.pmp.get.config.asBits.bits(7, 0)
          pmpEntry0AllMem & (((privilege.get === 3.U(2)) & !cfg0.bit(7)) | (cfg0.bit(0) & cfg0.bit(1)))
        val m1BareReadOk = ((privilege.get === 3.U(2)) & !pmpAnyLocked) | pmpEntry0Read
        val m1BareWriteOk = ((privilege.get === 3.U(2)) & !pmpAnyLocked) | pmpEntry0Write
        val m1ReadOk = m1Translated.?(m1DataReadOk, m1BareReadOk & (m1Pbmt === 0.U(2)) & m1Cache64)
        val m1WriteOk = m1Translated.?(m1DataWriteOk, m1BareWriteOk & (m1Pbmt === 0.U(2)) & m1WrCache64)
        if parameter.enableL1DPrefetch && lineRefill then
          val m1PagePfSafe = m1Translated.?(m1DataReadOk, (privilege.get === 3.U(2)) & !pmpAnyLocked)
          m1FastGrantWire := m1PagePfSafe.?(7.U(3), 6.U(3))
        val m1Alias = (0 until 2).map(n => pending.get(n) & (owner.get =/= n.U(1)) &
          (address.get(n) === m1Pa.asBits.bits(63, 3).asUInt)).reduce(_ | _)
        val m1FastOrdLoad = m1Ready & !m1Fault & !offered.get & currentLoad & !currentStore & !currentAtomic &
          !block & !split & !executeRead & (currentSize <= 3.U(3)) & (m1Pbmt === 0.U(2)) & m1ReadOk & !m1Alias & !olderStoreLive
        val m1FastOrdStore = m1Ready & !m1Fault & !offered.get & hasStoreBuffer.B & currentStore & !currentLoad &
          !currentAtomic & !block & !split & (currentSize <= 3.U(3)) & (m1Pbmt === 0.U(2)) & m1WriteOk
        m1UseTransPaWire := m1Active
        m1TransPaWire := m1Pa
        m1FastLoadReadyWire := m1FastOrdLoad
        m1FastStoreReadyWire := m1FastOrdStore
        m1FastMemReqValidWire := m1FastOrdLoad & !stlfFullHitWire
        val m1FastFault = m1Ready & m1Fault
        val m1FastMemStall = m1FastMemReqValidWire & !sbDrainBlockingWire & !request.ready
        val m1FastCompleted = m1FastFault | m1FastStoreFireWire | m1FastStlfFireWire | m1FastMemFireWire | m1Cancelled
        m1DoneWire := m1FastCompleted
        t.response.ready := ((state === 5.U(stateBits)) & !replyValid) | (t.request.valid & t.request.ready)
        when(m1Cancelled) {
          state := 0.U(stateBits)
          for n <- 0 until 2 do when(owner.get === n.U(1)) { contexts.get(n) := 3.U(2) }
          when(poisoned.get) {
            faultUpdate.foreach(_ := true.B)
            updated.instruction.fault := true.B; updated.instruction.cause := 5.U(64); updated.instruction.tval := currentAddress
          }
        }
        when(t.request.valid & t.request.ready & !t.response.valid) { state := 5.U(stateBits) }
        when(m1Ready) {
          when(m1FastFault) {
            faultUpdate.foreach(_ := true.B)
            guestUpdate.foreach(_ := true.B)
            updated.instruction.fault := true.B
            updated.instruction.cause := reply.cause
            updated.instruction.tval := faultAddress
            updated.instruction.guestValue.foreach(_ := reply.guestValue.get)
            updated.instruction.implicitRead.foreach(_ := reply.implicitRead.get)
            state := 0.U(stateBits)
            for n <- 0 until 2 do when(owner.get === n.U(1)) { contexts.get(n) := 3.U(2) }
          }.otherwise { when(m1FastStoreFireWire | m1FastStlfFireWire | m1FastMemFireWire) {
          }.otherwise { when(m1FastMemStall | (m1FastMemReqValidWire & sbDrainBlockingWire)) {
            physicalAddress.get := m1Pa
            pbmt.foreach(_ := 0.U(2))
            refillSize.foreach(_ := m1FastGrantWire)
            state := 1.U(stateBits)
          }.otherwise {
            physicalAddress.get := m1Pa
            pbmt.foreach(_ := m1Pbmt)
            scEligible.foreach(value => value := value & (m1Pa === reservedAddress))
            when(block) {
              state := (if parameter.pmpEntries != 0 then 7 else 6).U(stateBits)
            }.otherwise {
              when(m1Translated) {
                barePending.get := true.B
                state := 1.U(stateBits)
              }.otherwise {
                state := initialState
                refillSize.foreach(_ := initialGrant)
                when(denied) {
                  faultUpdate.foreach(_ := true.B)
                  updated.instruction.fault := true.B
                  updated.instruction.cause := currentStore.?(7.U(64), 5.U(64))
                  updated.instruction.tval := faultAddress
                  state := 3.U(stateBits)
                }
              }
            }
          } } }
        }
      else
        t.request.valid := state === 4.U(stateBits)
        t.request.bits.address := activeTransAddress.getOrElse(block.?(currentAddress, serviceAddress))
        t.request.bits.privilege := privilege.get
        t.request.bits.virtualMode.foreach(_ := virtualMode.get)
        t.request.bits.executeRead.foreach(_ := executeRead)
        t.request.bits.fetch := false.B
        t.request.bits.write := currentStore
        t.request.bits.atomic := currentAtomic
        t.request.bits.management.foreach(_ := management)
        t.response.ready := state === 5.U(stateBits)
        when(t.request.valid & t.request.ready) { state := 5.U(stateBits) }
      when((state === 5.U(stateBits)) & replyValid) {
        faultUpdate.foreach(_ := true.B)
        guestUpdate.foreach(_ := true.B)
        pbmt.foreach(_ := reply.pbmt.get)
        physicalAddress.get := reply.address
        scEligible.foreach(value => value := value & (reply.address === reservedAddress))
        updated.instruction.fault := reply.fault
        updated.instruction.cause := reply.fault.?(reply.cause, 0.U(64))
        updated.instruction.tval := reply.fault.?(faultAddress, 0.U(64))
        updated.instruction.guestValue.foreach(_ := reply.fault.?(reply.guestValue.get, 0.U(62)))
        updated.instruction.implicitRead.foreach(_ := reply.fault & reply.implicitRead.get)
        state := block.?((if parameter.pmpEntries != 0 then 7 else 6).U(stateBits), initialState)
        val walkPfSafe = if parameter.enableL1DPrefetch && lineRefill then
          reply.dataReadOk.getOrElse(false.B) & !currentStore & !currentAtomic & !block & !split &
            !executeRead & (currentSize <= 3.U(3)) & (reply.pbmt.getOrElse(0.U(2)) === 0.U(2)) &
            !reply.fault & !denied &
            DitDahA1Memory.dataCacheable(parameter, (reply.address.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64)
        else false.B
        refillSize.foreach(_ := walkPfSafe.?(7.U(3), initialGrant))
        when(!reply.fault & denied) {
          updated.instruction.fault := true.B
          updated.instruction.cause := currentStore.?(7.U(64), 5.U(64))
          updated.instruction.tval := faultAddress
          state := 3.U(stateBits)
        }
        when(reply.fault) { state := 3.U(stateBits) }
      }
    }

  private def mergePartialStlf(memData: Referable[UInt], mask: Referable[UInt], sbData: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until 8).reverse.map { b =>
      mask.asBits.bit(b).?(sbData.asBits.bits(8 * b + 7, 8 * b), memData.asBits.bits(8 * b + 7, 8 * b))
    }.reduce(_ ## _).asUInt

  private def buildDemandFireAndResponse(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    concurrent: Boolean,
    fastBareMode: Boolean,
    fastVipt: Boolean,
    hasStoreBuffer: Boolean,
    hasLmb: Boolean,
    fragments: Boolean,
    lmbN: Int,
    lmbBits: Int,
    stateBits: Int,
    m1State: Int,
    offsetBits: Int,
    state: Reg[UInt],
    packets: Seq[Reg[ResultPacket]],
    current: Referable[ResultPacket],
    owner: Option[Reg[UInt]],
    head: Option[Reg[UInt]],
    tail: Option[Reg[UInt]],
    contexts: Option[Seq[Reg[UInt]]],
    pending: Option[Seq[Referable[Bool]]],
    killed: Option[Seq[Reg[Bool]]],
    address: Option[Seq[Reg[UInt]]],
    offered: Option[Reg[Bool]],
    poisoned: Option[Reg[Bool]],
    reserved: Option[Reg[Bool]],
    scEligible: Option[Reg[Bool]],
    splitting: Option[Reg[Bool]],
    offset: Option[Reg[UInt]],
    stlfMergeMask: Option[Seq[Reg[UInt]]],
    stlfMergeData: Option[Seq[Reg[UInt]]],
    sbDraining: Option[Reg[Bool]],
    lmbValid: Option[Seq[Reg[Bool]]],
    lmbRd: Option[Seq[Reg[UInt]]],
    lmbSize: Option[Seq[Reg[UInt]]],
    lmbUnsigned: Option[Seq[Reg[Bool]]],
    lmbLineAddr: Option[Seq[Reg[UInt]]],
    lmbMergeMask: Option[Seq[Reg[UInt]]],
    lmbMergeData: Option[Seq[Reg[UInt]]],
    lmbWbValid: Option[Reg[Bool]],
    lmbWbRd: Option[Reg[UInt]],
    lmbWbData: Option[Reg[UInt]],
    lmbWbFault: Option[Reg[Bool]],
    slotDetached: Option[Seq[Reg[Bool]]],
    lmbAnyValid: Referable[Bool],
    activeLmbDetachWire: Referable[Bool],
    activeLmbSlotWire: Referable[UInt],
    m1ViptRespWire: Referable[Bool],
    demandFireWire: Referable[Bool],
    demandReqSelected: Referable[Bool],
    bareFastIssue: Referable[Bool],
    bareCheck: Referable[Bool],
    stlfPartialIssueWire: Referable[Bool],
    stlfShiftedMaskWire: Referable[UInt],
    stlfShiftedDataWire: Referable[UInt],
    sbDrainRespWire: Referable[Bool],
    headRespBypass: Referable[Bool],
    currentSize: Referable[UInt],
    serviceSize: Referable[UInt],
    split: Referable[Bool],
    management: Referable[Bool],
    zero: Referable[Bool],
    finalFragment: Referable[Bool],
    nextOffset: Option[Referable[UInt]],
    faultAddress: Referable[UInt],
    baseAddress: Referable[UInt],
    activeTransAddress: Option[Reg[UInt]],
    pointerMask: Option[Reg[Bool]],
    virtualPointers: Option[Reg[Bool]]
  )(using Arena, Context, Block, InstanceContext): Unit =
    val request = io.memory.request
    val response = io.memory.response
    when(demandFireWire) {
      state := (if concurrent then (if fastBareMode then (!bareFastIssue & split).?(2.U(stateBits), 0.U(stateBits)) else split.?(2.U(stateBits), 0.U(stateBits))) else 2.U(stateBits))
      if concurrent then
        val reqSlot = if fastBareMode then bareFastIssue.?(tail.get, owner.get) else owner.get
        val issueMergeMask = if fastBareMode then bareFastIssue.?(0.U(8), stlfPartialIssueWire.?(stlfShiftedMaskWire, 0.U(8)))
          else stlfPartialIssueWire.?(stlfShiftedMaskWire, 0.U(8))
        val detachNow = if hasLmb then activeLmbDetachWire & !m1ViptRespWire else false.B
        if hasLmb then
          when(detachNow) {
            for k <- 0 until lmbN do
              when(activeLmbSlotWire === k.U(lmbBits)) {
                lmbValid.get(k) := true.B
                lmbRd.get(k) := current.rd
                lmbSize.get(k) := currentSize
                lmbUnsigned.get(k) := current.unsignedLoad
                lmbLineAddr.get(k) := request.bits.address.asBits.bits(63, 6).asUInt
                lmbMergeMask.foreach(_(k) := issueMergeMask)
                lmbMergeData.foreach(_(k) := stlfShiftedDataWire)
              }
            val detachHeadTake = (owner.get === head.get) & io.output.ready
            for n <- 0 until 2 do
              when(reqSlot === n.U(1)) {
                when(!detachHeadTake) {
                  contexts.get(n) := 3.U(2)
                  slotDetached.get(n) := true.B
                }.otherwise {
                  contexts.get(n) := 0.U(2)
                  killed.get(n) := false.B
                  slotDetached.get(n) := false.B
                }
              }
          }
        when(!detachNow) {
          for n <- 0 until 2 do
            when(reqSlot === n.U(1)) {
              contexts.get(n) := 2.U(2)
              address.foreach(_(n) := request.bits.address.asBits.bits(63, 3).asUInt)
              stlfMergeMask.foreach(_(n) := issueMergeMask)
              stlfMergeData.foreach(_(n) := stlfShiftedDataWire)
            }
        }
      else
        stlfMergeMask.foreach(_(0) := stlfPartialIssueWire.?(stlfShiftedMaskWire, 0.U(8)))
        stlfMergeData.foreach(_(0) := stlfShiftedDataWire)
    }
    if concurrent then
      val sbDrainMatch = if hasStoreBuffer then sbDraining.get & (response.bits.tag === 3.U(8)) else false.B
      val m1RespListen = if fastVipt then (state === m1State.U(stateBits)) & !bareCheck else false.B
      val lmbRespHits = if hasLmb then (0 until lmbN).map(k => lmbValid.get(k) & (response.bits.tag === (8 + k).U(8))) else Seq.empty
      val lmbRespAny = if hasLmb then lmbRespHits.reduce(_ | _) else false.B
      response.ready := pending.get.foldLeft[Referable[Bool]](false.B)(_ | _) | (if hasStoreBuffer then sbDraining.get else false.B) | m1RespListen | lmbAnyValid
      val known = (0 until 2).map(n => pending.get(n) & (response.bits.tag === n.U(8))).reduce(_ | _) | sbDrainMatch | m1ViptRespWire | lmbRespAny
      when(response.valid & response.ready & !known) { poisoned.get := true.B; reserved.foreach(_ := false.B) }
      if hasLmb then
        buildLmbResponse(
          hasStoreBuffer, lmbN, response, poisoned.get,
          lmbValid.get, lmbRd.get, lmbSize.get, lmbUnsigned.get,
          lmbMergeMask, lmbMergeData,
          lmbWbValid.get, lmbWbRd.get, lmbWbData.get, lmbWbFault.get,
          lmbRespHits, lmbRespAny
        )
    for n <- packets.indices do
      val completed = packets(n)
      val identity = if concurrent then n.U(8) else completed.instruction.tag
      val matching = if concurrent then pending.get(n) & (response.bits.tag === identity) else !sbDrainRespWire
      when(response.valid & response.ready & matching) {
        val respData = if hasStoreBuffer then mergePartialStlf(response.bits.data, stlfMergeMask.get(n), stlfMergeData.get(n)) else response.bits.data
        val value = if !parameter.enableMisaligned then respData else
          val fragment = Wire(UInt(64))
          fragment := respData
          for size <- 0 to 2 do
            val bits = 8 << size
            when(serviceSize === size.U(3)) { fragment := (0.B(64 - bits) ## respData.asBits.bits(bits - 1, 0)).asUInt }
          split.?((completed.value.asBits | (fragment << (offset.get.asBits.bits(2, 0) ## 0.B(3)).asUInt).asBits.bits(63, 0)).asUInt, respData)
        when(completed.load | completed.atomic) {
          completed.value := value
          for size <- 0 to 2 do
            val bits = 8 << size
            val low = value.asBits.bits(bits - 1, 0)
            val high = ((if parameter.floatingPointBits > bits then completed.fpWrite.get else false.B) | (!completed.unsignedLoad & low.bit(bits - 1))).?(((BigInt(1) << (64 - bits)) - 1).B(64 - bits), 0.B(64 - bits))
            val signDone = if parameter.enableMisaligned then !split | finalFragment else true.B
            when(signDone & (completed.memorySize === size.U(3))) { completed.value := (high ## low).asUInt }
        }
        when(response.bits.fault | poisoned.getOrElse(false.B) | (if concurrent then !response.bits.last else false.B) | (response.bits.tag =/= identity)) {
          completed.instruction.fault := true.B
          completed.instruction.cause := completed.store.?(7.U(64), 5.U(64))
          completed.instruction.tval := split.?(faultAddress, completed.address)
        }
        when(completed.atomic & (completed.instruction.instruction.asBits.bits(31, 27).asUInt === 2.U(5)) &
          (response.bits.fault | (response.bits.tag =/= identity) | !response.bits.last | completed.instruction.fault |
            poisoned.getOrElse(false.B) | (if concurrent then killed.get(n) | io.cancel.get else false.B))) {
          reserved.foreach(_ := false.B)
        }
        if !concurrent then state := 3.U(stateBits)
        else
          when(response.bits.last & !(headRespBypass & io.output.ready & (head.get === n.U(1)))) {
            contexts.get(n) := 3.U(2)
            when(split) { state := 3.U(stateBits) }
          }
        if fragments then
          when(split & !management & !finalFragment & !response.bits.fault & response.bits.last & (response.bits.tag === identity) &
            !completed.instruction.fault & !poisoned.getOrElse(false.B) &
            (if concurrent then !killed.get(n) & !io.cancel.get else true.B)) {
            offset.get := nextOffset.get.asBits.bits(offsetBits - 1, 0).asUInt
            activeTransAddress.foreach { ata =>
              when(!zero) {
                val nextOff = nextOffset.get.asBits.bits(offsetBits - 1, 0).asUInt
                val nextRaw = if parameter.enableMisaligned then (baseAddress + nextOff).asBits.bits(63, 0).asUInt else baseAddress
                ata := DitDahA1Memory.maskedAddress(parameter, nextRaw,
                  pointerMask.getOrElse(false.B), virtualPointers.getOrElse(false.B))
              }
            }
            state := zero.?(6.U(stateBits), 4.U(stateBits))
            contexts.foreach(_(n) := 1.U(2))
          }
      }
    when(io.output.valid & io.output.ready) { splitting.foreach(_ := false.B); offset.foreach(_ := 0.U(offsetBits)) }
    if !concurrent then
      when(io.output.valid & io.output.ready) { state := 0.U(stateBits) }
    else
      when(io.cancel.get) { reserved.foreach(_ := false.B) }
    io.reservation.foreach { port =>
      when(port.invalidate) {
        reserved.get := false.B
        when(!(demandReqSelected & request.valid)) { scEligible.get := false.B }
      }
    }

  private def buildAdmitAndPrepare(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    concurrent: Boolean,
    fastBareMode: Boolean,
    fastVipt: Boolean,
    fragments: Boolean,
    checkRefill: Boolean,
    lineRefill: Boolean,
    stateBits: Int,
    offsetBits: Int,
    state: Reg[UInt],
    incoming: Referable[ResultPacket] & Writable[ResultPacket],
    updated: Referable[ResultPacket] & Writable[ResultPacket],
    admitted: Referable[Bool],
    canAdmitInM1Wire: Referable[Bool],
    m1DoneWire: Referable[Bool],
    tail: Option[Reg[UInt]],
    poisoned: Option[Reg[Bool]],
    activeAddress: Option[Reg[UInt]],
    activeTransAddress: Option[Reg[UInt]],
    activeSize: Option[Reg[UInt]],
    activeStore: Option[Reg[Bool]],
    activeLoad: Option[Reg[Bool]],
    activeAtomic: Option[Reg[Bool]],
    activeZero: Option[Reg[Bool]],
    activeManagement: Option[Reg[Bool]],
    activeExecuteRead: Option[Reg[Bool]],
    activeOperation: Option[Reg[UInt]],
    privileged: Option[Reg[Bool]],
    debugOrigin: Option[Reg[Bool]],
    privilege: Option[Reg[UInt]],
    virtualMode: Option[Reg[Bool]],
    pointerMask: Option[Reg[Bool]],
    virtualPointers: Option[Reg[Bool]],
    splitting: Option[Reg[Bool]],
    offset: Option[Reg[UInt]],
    refillSize: Option[Reg[UInt]],
    scEligible: Option[Reg[Bool]],
    reserved: Option[Reg[Bool]],
    reservedAddress: Referable[UInt],
    reservedDoubleword: Option[Reg[Bool]],
    physicalAddress: Option[Reg[UInt]],
    pbmt: Option[Reg[UInt]],
    barePending: Option[Reg[Bool]],
    m1Queued: Option[Reg[Bool]],
    qSlot: Option[Reg[UInt]],
    qPriv: Option[Reg[UInt]],
    qPrivBool: Option[Reg[Bool]],
    qVirt: Option[Reg[Bool]],
    qDebug: Option[Reg[Bool]],
    blockPermissions: Option[Reg[UInt]],
    faultUpdate: Option[Wire[Bool]],
    inputAddress: Referable[UInt],
    inputZero: Referable[Bool],
    inputManagement: Referable[Bool],
    inputExecuteRead: Referable[Bool],
    inputOperation: Referable[UInt],
    inputSplit: Referable[Bool],
    inputBlock: Referable[Bool],
    inputScElig: Referable[Bool],
    misaligned: Referable[Bool],
    pmpAnyLocked: Referable[Bool],
    bareFastIssue: Referable[Bool],
    fastGrant: Referable[UInt],
    initialState: Referable[UInt],
    initialGrant: Referable[UInt],
    denied: Referable[Bool],
    permitted: Referable[Bool],
    preparing: Referable[Bool],
    refilling: Referable[Bool],
    exact: Referable[Bool],
    block: Referable[Bool],
    currentStore: Referable[Bool],
    currentAddress: Referable[UInt],
    faultAddress: Referable[UInt],
    pmpPermissions: Referable[UInt],
    finalFragment: Referable[Bool],
    nextOffset: Option[Referable[UInt]]
  )(using Arena, Context, Block, InstanceContext): Unit =
    val admitToActive = admitted & (!canAdmitInM1Wire | m1DoneWire)
    val admitToQueue = admitted & canAdmitInM1Wire & !m1DoneWire
    when(admitToActive) {
      activeAddress.foreach(_ := inputAddress)
      activeTransAddress.foreach(_ := inputAddress)
      activeSize.foreach(_ := io.input.bits.memorySize)
      activeStore.foreach(_ := io.input.bits.store)
      activeLoad.foreach(_ := io.input.bits.load)
      activeAtomic.foreach(_ := io.input.bits.atomic)
      activeZero.foreach(_ := inputZero)
      activeManagement.foreach(_ := inputManagement)
      activeExecuteRead.foreach(_ := inputExecuteRead)
      activeOperation.foreach(_ := inputOperation)
      privileged.foreach(_ := (io.privilege =/= 0.U(2)))
      debugOrigin.foreach(_ := io.debugMode.get)
      privilege.foreach(_ := io.privilege)
      virtualMode.foreach(_ := io.virtualMode.get)
      if !concurrent then incoming :<= io.input.bits
      when(!io.input.bits.instruction.fault) {
        incoming.instruction.gva.foreach(_ := io.virtualMode.get)
        incoming.instruction.guestValue.foreach(_ := 0.U(62))
        incoming.instruction.implicitRead.foreach(_ := false.B)
      }
      incoming.address := inputAddress
      pointerMask.foreach(_ := io.pointerMask.get & !inputExecuteRead)
      virtualPointers.foreach(_ := io.virtualPointers.get)
      splitting.foreach(_ := inputSplit)
      offset.foreach(_ := 0.U(offsetBits))
      when(inputSplit) { incoming.value := 0.U(64) }
      refillSize.foreach(_ := (if !parameter.enableTranslation then initialGrant else 0.U(3)))
      scEligible.foreach(_ := io.input.bits.atomic & (inputOperation === 3.U(5)) & reserved.get & !io.reservation.get.invalidate &
        (if parameter.enableTranslation then true.B else inputAddress === reservedAddress) &
        (io.input.bits.memorySize === reservedDoubleword.get.?(3.U(3), 2.U(3))))
      when(io.input.bits.atomic) { reserved.foreach(_ := false.B) }
      state := (if parameter.enableTranslation then 4.U(stateBits) else initialState)
      if fastBareMode then
        val bareAdmit = io.bare.get & !io.input.bits.instruction.fault & !misaligned & !inputSplit & !inputBlock & !io.cancel.get & !poisoned.get
        val bareNoPmpNeeded = (io.privilege === 3.U(2)) & !pmpAnyLocked
        when(bareAdmit) {
          physicalAddress.get := inputAddress
          pbmt.foreach(_ := 0.U(2))
          scEligible.foreach(_ := inputScElig)
          barePending.get := !bareFastIssue & !bareNoPmpNeeded
          when(bareFastIssue | bareNoPmpNeeded) { refillSize.foreach(_ := fastGrant) }
          state := 1.U(stateBits)
        }
      if parameter.pmpEntries != 0 && !parameter.enableTranslation then
        when(!io.input.bits.instruction.fault & !inputSplit & denied) {
          incoming.instruction.fault := true.B
          incoming.instruction.cause := io.input.bits.store.?(7.U(64), 5.U(64))
          incoming.instruction.tval := inputAddress
          state := 3.U(stateBits)
        }
      if fragments then when(inputSplit) { state := inputBlock.?((if parameter.enableTranslation then 4 else if parameter.pmpEntries != 0 then 7 else 6).U(stateBits), 4.U(stateBits)) }
      when(!io.input.bits.instruction.fault & misaligned & !inputSplit) {
        incoming.instruction.fault := true.B
        incoming.instruction.cause := io.input.bits.store.?(6.U(64), 4.U(64))
        incoming.instruction.tval := inputAddress
        state := 3.U(stateBits)
      }
      when(io.input.bits.instruction.fault) { state := 3.U(stateBits) }
    }
    if fastVipt then
      when(admitToQueue) {
        incoming.address := inputAddress
        when(!io.input.bits.instruction.fault) {
          incoming.instruction.gva.foreach(_ := io.virtualMode.get)
          incoming.instruction.guestValue.foreach(_ := 0.U(62))
          incoming.instruction.implicitRead.foreach(_ := false.B)
        }
        m1Queued.get := true.B
        qSlot.get := tail.get
        qPriv.foreach(_ := io.privilege)
        qPrivBool.foreach(_ := (io.privilege =/= 0.U(2)))
        qVirt.foreach(_ := io.virtualMode.get)
        qDebug.foreach(_ := io.debugMode.get)
      }
    if fragments then
      when(preparing) {
        state := denied.?(3.U(stateBits), 1.U(stateBits))
        when(block & (state === 7.U(stateBits)) & !denied) {
          blockPermissions.foreach(p => when(offset.get === 0.U(offsetBits)) { p := pmpPermissions })
          state := finalFragment.?(6.U(stateBits), 7.U(stateBits))
          offset.get := finalFragment.?(0.U(offsetBits), nextOffset.get.asBits.bits(offsetBits - 1, 0).asUInt)
        }
        when(denied) {
          faultUpdate.foreach(_ := true.B)
          updated.instruction.fault := true.B
          updated.instruction.cause := currentStore.?(7.U(64), 5.U(64))
          updated.instruction.tval := faultAddress
        }
      }
    if checkRefill then
      when(refilling) {
        refillSize.get := permitted.?(3.U(3), 0.U(3))
        state := (if lineRefill then permitted.?(1.U(stateBits), 7.U(stateBits)) else 1.U(stateBits))
      }
      if lineRefill then
        when(exact) {
          refillSize.get := 0.U(3)
          state := permitted.?(1.U(stateBits), 3.U(stateBits))
          when(!permitted) {
            faultUpdate.foreach(_ := true.B)
            updated.instruction.fault := true.B; updated.instruction.cause := currentStore.?(7.U(64), 5.U(64)); updated.instruction.tval := currentAddress
          }
        }

  private def buildConcurrentControl(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    fastBareMode: Boolean,
    fastVipt: Boolean,
    hasStoreBuffer: Boolean,
    hasLmb: Boolean,
    stateBits: Int,
    m1State: Int,
    state: Reg[UInt],
    packets: Seq[Reg[ResultPacket]],
    owner: Reg[UInt],
    head: Reg[UInt],
    tail: Reg[UInt],
    contexts: Seq[Reg[UInt]],
    live: Seq[Referable[Bool]],
    pending: Seq[Referable[Bool]],
    done: Seq[Referable[Bool]],
    killed: Seq[Reg[Bool]],
    effect: Seq[Reg[Bool]],
    address: Option[Seq[Reg[UInt]]],
    offered: Reg[Bool],
    poisoned: Reg[Bool],
    barePending: Option[Reg[Bool]],
    refillSize: Option[Reg[UInt]],
    stlfMergeMask: Option[Seq[Reg[UInt]]],
    stlfMergeData: Option[Seq[Reg[UInt]]],
    slotDetached: Option[Seq[Reg[Bool]]],
    offeredIsLmb: Option[Reg[Bool]],
    offeredLmbSlot: Option[Reg[UInt]],
    pbmt: Option[Reg[UInt]],
    incoming: Referable[ResultPacket],
    updated: Referable[ResultPacket] & Writable[ResultPacket],
    faultUpdate: Wire[Bool],
    guestUpdate: Wire[Bool],
    inputAddress: Referable[UInt],
    heldAddress: Referable[UInt],
    currentAddress: Referable[UInt],
    faultAddress: Referable[UInt],
    currentLoad: Referable[Bool],
    currentStore: Referable[Bool],
    currentAtomic: Referable[Bool],
    split: Referable[Bool],
    block: Referable[Bool],
    inputSplit: Referable[Bool],
    inputBlock: Referable[Bool],
    misaligned: Referable[Bool],
    pmpAnyLocked: Referable[Bool],
    bareCheck: Referable[Bool],
    m1QueuedVal: Referable[Bool],
    sbEmpty: Referable[Bool],
    denied: Referable[Bool],
    initialState: Referable[UInt],
    initialGrant: Referable[UInt],
    lmbEmptyVal: Referable[Bool],
    lmbStoreBlockWire: Referable[Bool],
    activeLmbDetachWire: Referable[Bool],
    activeLmbSlotWire: Referable[UInt],
    lmbTagWire: Referable[UInt],
    demandReqSelected: Referable[Bool],
    demandFireWire: Referable[Bool],
    sbEnqFireWire: Referable[Bool],
    stlfFireWire: Referable[Bool],
    stlfValueWire: Referable[UInt],
    stlfPartialHitWire: Referable[Bool],
    stlfShiftedMaskWire: Referable[UInt],
    stlfShiftedDataWire: Referable[UInt],
    m1FastMemReqValidWire: Referable[Bool],
    m1FastStoreFireWire: Referable[Bool],
    m1FastStlfFireWire: Referable[Bool],
    m1DoneWire: Referable[Bool],
    m1FastMemFireWire: Wire[Bool],
    m1ViptRespWire: Wire[Bool],
    m1OutputBypassTakenWire: Wire[Bool],
    canAdmitInM1Wire: Wire[Bool],
    headRespBypass: Wire[Bool],
    cancelledWire: Wire[Bool],
    aliasWire: Wire[Bool],
    allowedWire: Wire[Bool],
    bareCanIssueWire: Wire[Bool],
    normalReqValidWire: Wire[Bool],
    bareFastIssue: Wire[Bool],
    scAcceptWaitVal: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext): Unit =
    val request = io.memory.request
    val response = io.memory.response
    val busy = live.foldLeft[Referable[Bool]](false.B)(_ | _)
    val serial = (0 until 2).map(n => live(n) & (packets(n).atomic | (packets(n).store & (contexts(n) === 1.U(2))))).reduce(_ | _)
    val abandoned = (0 until 2).map(n => live(n) & killed(n)).reduce(_ | _)
    val available = (0 until 2).map(n => (tail === n.U(1)) & !live(n)).reduce(_ | _)
    val headPending = (0 until 2).map(n => (head === n.U(1)) & pending(n)).reduce(_ | _)
    val headRespMatch = headPending & response.valid & !split & response.bits.last & (response.bits.tag === (0.B(7) ## head.asBits).asUInt)
    headRespBypass := headRespMatch
    val headPkt = Wire(new ResultPacket(parameter))
    headPkt :<= packets(0)
    when(head === 1.U(1)) { headPkt :<= packets(1) }
    val directPkt = Wire(new ResultPacket(parameter))
    directPkt :<= headPkt
    val bypassRespData = if hasStoreBuffer then
      val hm = (head === 1.U(1)).?(stlfMergeMask.get(1), stlfMergeMask.get(0))
      val hd = (head === 1.U(1)).?(stlfMergeData.get(1), stlfMergeData.get(0))
      mergePartialStlf(response.bits.data, hm, hd)
    else response.bits.data
    val viptRespData = if hasStoreBuffer then
      mergePartialStlf(response.bits.data, stlfShiftedMaskWire, stlfShiftedDataWire)
    else response.bits.data
    val m1ViptResp = if fastVipt then
      val fireNow = if parameter.enableTranslation then m1FastMemFireWire else (demandFireWire & (state === 1.U(stateBits)) & !bareCheck & currentLoad & !currentStore & !currentAtomic & !split & !block)
      val expectedM1Tag = if hasLmb then activeLmbDetachWire.?(lmbTagWire, (0.B(7) ## owner.asBits).asUInt) else (0.B(7) ## owner.asBits).asUInt
      fireNow & response.valid & response.bits.last & (response.bits.tag === expectedM1Tag)
    else false.B
    m1ViptRespWire := m1ViptResp
    val lmbDetachFire = if hasLmb then demandFireWire & activeLmbDetachWire & !m1ViptResp else false.B
    val lmbDetachHeadBypass = lmbDetachFire & (owner === head)
    val m1ViptBypass = m1ViptResp & (owner === head)
    val m1StlfBypass = if fastVipt then (if parameter.enableTranslation then m1FastStlfFireWire else stlfFireWire) & (owner === head) else false.B
    val m1StoreBypass = if fastVipt then (if parameter.enableTranslation then m1FastStoreFireWire else sbEnqFireWire & allowedWire) & (owner === head) else false.B
    val m1OutputBypass = m1ViptBypass | m1StlfBypass | m1StoreBypass | lmbDetachHeadBypass
    m1OutputBypassTakenWire := m1OutputBypass & io.output.ready
    io.lmbDetached.foreach { det =>
      val slotDetHead = (head === 1.U(1)).?(slotDetached.get(1), slotDetached.get(0))
      det := lmbDetachHeadBypass | (!headRespMatch & !m1ViptBypass & !m1StlfBypass & !m1StoreBypass & slotDetHead)
    }
    val rawRespForHead = (m1ViptBypass | m1StlfBypass).?(viptRespData, bypassRespData)
    when(headPkt.load | headPkt.atomic) {
      val sizedResp = (0 to 2).map { size =>
        val bits = 8 << size
        val low = rawRespForHead.asBits.bits(bits - 1, 0)
        val high = ((if parameter.floatingPointBits > bits then headPkt.fpWrite.get else false.B) |
          (!headPkt.unsignedLoad & low.bit(bits - 1))).?(((BigInt(1) << (64 - bits)) - 1).B(64 - bits), 0.B(64 - bits))
        (high ## low).asUInt
      } :+ rawRespForHead
      val szSel = headPkt.memorySize.asBits
      val loPair = szSel.bit(0).?(sizedResp(1), sizedResp(0))
      val hiPair = szSel.bit(0).?(sizedResp(3), sizedResp(2))
      directPkt.value := szSel.bit(1).?(hiPair, loPair)
    }
    when(!m1StlfBypass & (response.bits.fault | poisoned)) {
      directPkt.instruction.fault := true.B
      directPkt.instruction.cause := headPkt.store.?(7.U(64), 5.U(64))
      directPkt.instruction.tval := headPkt.address
    }
    val inputOrdinaryStore = io.input.bits.store & !io.input.bits.atomic & !inputBlock & !inputSplit
    val inputOrdinary = !io.input.bits.instruction.fault & !misaligned & !inputSplit & !inputBlock & !io.input.bits.atomic &
      (io.input.bits.load | io.input.bits.store) & (io.input.bits.memorySize <= 3.U(3))
    val canAdmitInM1 = if fastVipt then
      val barePmpSafe = if !parameter.enableTranslation && parameter.pmpEntries != 0 then (io.privilege === 3.U(2)) & !pmpAnyLocked else true.B
      (state === m1State.U(stateBits)) & !m1QueuedVal & !bareCheck & barePmpSafe & available & !split & !block & !currentAtomic &
        (if hasStoreBuffer then true.B else !currentStore) &
        inputOrdinary & !executeLoad(parameter, io.input.bits.instruction.instruction) & !io.cancel.get & !poisoned & !abandoned &
        (!io.input.bits.store | (hasStoreBuffer.B & io.storeAllowed))
    else false.B
    canAdmitInM1Wire := canAdmitInM1
    val normalInputReady = (state === 0.U(stateBits)) & !m1QueuedVal & available & !serial & !split & (!inputSplit | !busy) & !io.cancel.get & !poisoned & !abandoned &
      (!(io.input.bits.store | io.input.bits.atomic) | (io.storeAllowed & (!busy | inputOrdinaryStore)))
    io.input.ready := normalInputReady | canAdmitInM1
    io.output.valid := (0 until 2).map(n => (head === n.U(1)) & done(n)).reduce(_ | _) | headRespMatch | m1OutputBypass
    val admitted = io.input.valid & io.input.ready
    for n <- 0 until 2 do
      when(head === n.U(1)) { io.output.bits :<= packets(n) }
    when(headRespMatch | m1ViptBypass | m1StlfBypass) { io.output.bits :<= directPkt }
    val otherLive = (0 until 2).map(k => (head =/= k.U(1)) & live(k)).reduce(_ | _)
    for n <- 0 until 2 do
      when((!admitted | (tail =/= n.U(1))) & faultUpdate & (owner === n.U(1))) {
        val instruction = packets(n).instruction
        instruction.fault := updated.instruction.fault
        instruction.cause := updated.instruction.cause
        instruction.tval := updated.instruction.tval
      }
      when((!admitted | (tail =/= n.U(1))) & guestUpdate & (owner === n.U(1))) {
        val instruction = packets(n).instruction
        instruction.guestValue.foreach(_ := updated.instruction.guestValue.get)
        instruction.implicitRead.foreach(_ := updated.instruction.implicitRead.get)
      }
      when(admitted & (tail === n.U(1))) {
        packets(n) :<= incoming
        contexts(n) := 1.U(2); killed(n) := false.B
        slotDetached.foreach(_(n) := false.B)
        effect(n) := (!busy | (io.output.valid & io.output.ready & !otherLive)) & io.storeAllowed
      }
      when(live(n) & (head === n.U(1)) & io.storeAllowed) { effect(n) := true.B }
      when(io.cancel.get & live(n)) { killed(n) := true.B }
      when((state === 3.U(stateBits)) & (owner === n.U(1))) { contexts(n) := 3.U(2) }
      when(io.output.valid & io.output.ready & (head === n.U(1))) {
        contexts(n) := 0.U(2); killed(n) := false.B
        slotDetached.foreach(_(n) := false.B)
      }
    when(io.input.valid & io.input.ready) {
      when(!canAdmitInM1 | m1DoneWire) { owner := tail }
      tail := (~tail.asBits).asUInt
    }
    when(io.output.valid & io.output.ready) { head := (~head.asBits).asUInt }
    when(state === 3.U(stateBits)) { state := 0.U(stateBits) }
    val device = DitDahA1Memory.device(parameter, heldAddress, pbmt.getOrElse(0.U(2)))
    val cancelled = io.cancel.get | (0 until 2).map(n => (owner === n.U(1)) & killed(n)).reduce(_ | _)
    val alias = (0 until 2).map(n => pending(n) & (owner =/= n.U(1)) &
      (address.map(_(n)).getOrElse(packets(n).address.asBits.bits(63, 3).asUInt) === heldAddress.asBits.bits(63, 3).asUInt)).reduce(_ | _)
    val allowed = (0 until 2).map(n => (owner === n.U(1)) & effect(n)).reduce(_ | _)
    val bareCanIssue = !bareCheck
    cancelledWire := cancelled
    aliasWire := alias
    allowedWire := allowed
    bareCanIssueWire := bareCanIssue
    val lmbOrderBlock = if hasLmb then
      (!lmbEmptyVal & (device | currentAtomic | block | split)) | (currentStore & lmbStoreBlockWire)
    else false.B
    val normalReqValid = (state === 1.U(stateBits)) & bareCanIssue & !scAcceptWaitVal & (offered |
      (!cancelled & !poisoned & !alias & !lmbOrderBlock & (!(device | currentStore) | ((owner === head) & (allowed | io.storeAllowed)))))
    normalReqValidWire := normalReqValid
    if fastBareMode then
      val bareAdmitHere = admitted & io.bare.get & !io.input.bits.instruction.fault & !misaligned & !inputSplit & !inputBlock & !io.cancel.get & !poisoned
      val fastAlias = (0 until 2).map(n => pending(n) & (tail =/= n.U(1)) &
        (address.map(_(n)).getOrElse(packets(n).address.asBits.bits(63, 3).asUInt) === inputAddress.asBits.bits(63, 3).asUInt)).reduce(_ | _)
      val fastDevice = DitDahA1Memory.device(parameter, inputAddress, 0.U(2))
      val bareStoreOk = if hasStoreBuffer then !io.input.bits.store & sbEmpty else true.B
      bareFastIssue := bareAdmitHere & bareStoreOk & !io.input.bits.atomic & (io.privilege === 3.U(2)) & !pmpAnyLocked & !fastAlias &
        (!(fastDevice | io.input.bits.store) | (!busy & io.storeAllowed))
      request.valid := normalReqValid | bareFastIssue
    else
      request.valid := normalReqValid | (if fastVipt && parameter.enableTranslation then m1FastMemReqValidWire else false.B)
    m1FastMemFireWire := !offered & m1FastMemReqValidWire & request.ready
    when(demandReqSelected & request.valid & !request.ready) {
      offered := true.B
      offeredIsLmb.foreach(_ := activeLmbDetachWire)
      offeredLmbSlot.foreach(_ := activeLmbSlotWire)
    }
    if fastBareMode || (fastVipt && parameter.enableTranslation) then
      when(bareCheck) {
        barePending.get := false.B
        refillSize.foreach(_ := initialGrant)
        when(!cancelled & !poisoned) {
          when(denied) {
            faultUpdate := true.B
            updated.instruction.fault := true.B
            updated.instruction.cause := currentStore.?(7.U(64), 5.U(64))
            updated.instruction.tval := faultAddress
            state := 3.U(stateBits)
          }.otherwise {
            when(initialState =/= 1.U(stateBits)) { state := initialState }
          }
        }
      }
    when((state === 1.U(stateBits)) & !offered & (cancelled | poisoned)) { state := 3.U(stateBits) }
    when((state === 1.U(stateBits)) & !offered & poisoned) {
      faultUpdate := true.B
      updated.instruction.fault := true.B; updated.instruction.cause := 5.U(64); updated.instruction.tval := currentAddress
    }
    when(demandFireWire) { offered := false.B; offeredIsLmb.foreach(_ := false.B) }
    when(state === 3.U(stateBits)) { offered := false.B; offeredIsLmb.foreach(_ := false.B) }

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1LsuIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val checkRefill = parameter.dCacheBytes != 0 && parameter.pmpEntries != 0
    val lineRefill = parameter.dCacheBytes != 0 && parameter.enableDataBurstRefill
    val cacheBlocks = parameter.enableZicboz || parameter.enableZicbom
    val fragments = parameter.enableMisaligned || cacheBlocks
    val inputExecuteRead = executeLoad(parameter, io.input.bits.instruction.instruction)
    val pointerMask = Option.when(parameter.enableSsnpm && fragments)(Reg(Bool()))
    val virtualPointers = Option.when(parameter.enableSsnpm && fragments && parameter.enableTranslation)(Reg(Bool()))
    val inputAddress = DitDahA1Memory.maskedAddress(parameter, io.input.bits.address,
      io.pointerMask.getOrElse(false.B) & !inputExecuteRead, io.virtualPointers.getOrElse(false.B))
    val offsetBits = if cacheBlocks then 6 else 3
    val stateBits = if parameter.enableTranslation || checkRefill || fragments then 3 else 2
    val state = RegInit(0.U(stateBits))
    val concurrent = parameter.loadQueueEntries >= 2
    val hasLmb = parameter.hasScoreboardLmb
    val lmbN = if hasLmb then parameter.loadQueueEntries else 1
    val lmbBits = math.max(1, 32 - Integer.numberOfLeadingZeros(lmbN - 1))
    val lmbValid = Option.when(hasLmb)(Seq.fill(lmbN)(RegInit(false.B)))
    val lmbRd = Option.when(hasLmb)(Seq.fill(lmbN)(Reg(UInt(5))))
    val lmbSize = Option.when(hasLmb)(Seq.fill(lmbN)(Reg(UInt(3))))
    val lmbUnsigned = Option.when(hasLmb)(Seq.fill(lmbN)(Reg(Bool())))
    val lmbLineAddr = Option.when(hasLmb)(Seq.fill(lmbN)(Reg(UInt(58))))
    val lmbMergeMask = Option.when(hasLmb && parameter.storeBufferEntries > 0)(Seq.fill(lmbN)(RegInit(0.U(8))))
    val lmbMergeData = Option.when(hasLmb && parameter.storeBufferEntries > 0)(Seq.fill(lmbN)(Reg(UInt(64))))
    val lmbWbValid = Option.when(hasLmb)(RegInit(false.B))
    val lmbWbRd = Option.when(hasLmb)(Reg(UInt(5)))
    val lmbWbData = Option.when(hasLmb)(Reg(UInt(64)))
    val lmbWbFault = Option.when(hasLmb)(RegInit(false.B))
    val slotDetached = Option.when(hasLmb)(Seq.fill(2)(RegInit(false.B)))
    val offeredIsLmb = Option.when(hasLmb)(RegInit(false.B))
    val offeredLmbSlot = Option.when(hasLmb)(RegInit(0.U(lmbBits)))
    val lmbAnyValid = lmbValid.map(_.foldLeft[Referable[Bool]](false.B)(_ | _)).getOrElse(false.B)
    val lmbEmptyVal = if hasLmb then !lmbAnyValid & !lmbWbValid.get else true.B
    io.lmbEmpty.foreach(_ := lmbEmptyVal)
    io.lmbBusyMask.foreach { maskPort =>
      val bits = (1 until 32).reverse.map { r =>
        (0 until lmbN).map(k => lmbValid.get(k) & (lmbRd.get(k) === r.U(5))).reduce(_ | _).asBits
      }.reduce(_ ## _) ## 0.B(1)
      maskPort := bits.asUInt
    }
    io.lmbWb.foreach { wb =>
      wb.valid := lmbWbValid.get
      wb.rd := lmbWbRd.get
      wb.data := lmbWbData.get
      wb.fault := lmbWbFault.get
    }
    val lmbHasFree = lmbValid.map(vs => vs.foldLeft[Referable[Bool]](false.B)((acc, v) => acc | !v)).getOrElse(false.B)
    val lmbFreeSlot = if !hasLmb then 0.U(1) else
      (0 until lmbN).reverse.foldLeft[Referable[UInt]](0.U(lmbBits)) { (acc, k) => (!lmbValid.get(k)).?(k.U(lmbBits), acc) }
    val activeLmbDetachWire = Wire(Bool()); activeLmbDetachWire := false.B
    val activeLmbSlotWire = Wire(UInt(lmbBits)); activeLmbSlotWire := 0.U(lmbBits)
    val lmbTagWire = (8.B(8) | (0.B(8 - lmbBits) ## activeLmbSlotWire.asBits)).asUInt
    val lmbStoreBlockWire = Wire(Bool()); lmbStoreBlockWire := false.B
    val packet = Reg(new ResultPacket(parameter))
    val packets = Seq(packet) ++ Option.when(concurrent)(Reg(new ResultPacket(parameter)))
    val owner = Option.when(concurrent)(RegInit(0.U(1)))
    val head = Option.when(concurrent)(RegInit(0.U(1)))
    val tail = Option.when(concurrent)(RegInit(0.U(1)))
    val contexts = Option.when(concurrent)(Seq.fill(2)(RegInit(0.U(2))))
    val live = contexts.map(_.map(_ =/= 0.U(2)))
    val hasStoreBuffer = parameter.storeBufferEntries > 0
    val sbN = parameter.storeBufferEntries
    val sbBits = if hasStoreBuffer then Integer.numberOfTrailingZeros(sbN) else 1
    val sbValid = Option.when(hasStoreBuffer)(Seq.fill(sbN)(RegInit(false.B)))
    val sbAddr = Option.when(hasStoreBuffer)(Seq.fill(sbN)(Reg(UInt(61))))
    val sbData = Option.when(hasStoreBuffer)(Seq.fill(sbN)(Reg(UInt(64))))
    val sbMask = Option.when(hasStoreBuffer)(Seq.fill(sbN)(Reg(UInt(8))))
    val sbPriv = Option.when(hasStoreBuffer)(Seq.fill(sbN)(Reg(Bool())))
    val sbLineAlloc = Option.when(hasStoreBuffer)(Seq.fill(sbN)(RegInit(false.B)))
    val sbHead = Option.when(hasStoreBuffer)(RegInit(0.U(sbBits)))
    val sbTail = Option.when(hasStoreBuffer)(RegInit(0.U(sbBits)))
    val sbCount = Option.when(hasStoreBuffer)(RegInit(0.U(sbBits + 1)))
    val sbDraining = Option.when(hasStoreBuffer)(RegInit(false.B))
    val sbDrainOffered = Option.when(hasStoreBuffer)(RegInit(false.B))
    val sbSnoopDrain = Option.when(hasStoreBuffer)(RegInit(false.B))
    val stlfMergeMask = Option.when(hasStoreBuffer)(Seq.fill(if concurrent then 2 else 1)(RegInit(0.U(8))))
    val stlfMergeData = Option.when(hasStoreBuffer)(Seq.fill(if concurrent then 2 else 1)(Reg(UInt(64))))
    val demandOffered = Option.when(hasStoreBuffer && !concurrent)(RegInit(false.B))
    val sbEmpty = if hasStoreBuffer then (sbCount.get === 0.U(sbBits + 1)) & !sbDraining.get else true.B
    val sbFull = if hasStoreBuffer then sbCount.get === sbN.U(sbBits + 1) else false.B
    io.storeBufferEmpty.foreach(_ := sbEmpty)
    io.idle.foreach(_ := (state === 0.U(stateBits)) & !live.map(_.reduce(_ | _)).getOrElse(false.B) & sbEmpty & lmbEmptyVal)
    val pending = contexts.map(_.map(_ === 2.U(2)))
    val done = contexts.map(_.map(_ === 3.U(2)))
    val killed = Option.when(concurrent)(Seq.fill(2)(RegInit(false.B)))
    val effect = Option.when(concurrent)(Seq.fill(2)(RegInit(false.B)))
    val address = Option.when(concurrent && parameter.enableTranslation)(Seq.fill(2)(Reg(UInt(61))))
    val offered = Option.when(concurrent)(RegInit(false.B))
    val poisoned = Option.when(concurrent)(RegInit(false.B))
    val current = if !concurrent then packet else
      val selected = Wire(new ResultPacket(parameter))
      selected :<= packet
      when(owner.get === 1.U(1)) { selected :<= packets(1) }
      selected
    val activeAddress = Option.when(concurrent)(Reg(UInt(64)))
    val activeTransAddress = Option.when(concurrent && parameter.enableTranslation)(Reg(UInt(64)))
    val activeSize = Option.when(concurrent)(Reg(UInt(3)))
    val activeStore = Option.when(concurrent)(Reg(Bool()))
    val activeLoad = Option.when(concurrent)(Reg(Bool()))
    val activeAtomic = Option.when(concurrent)(Reg(Bool()))
    val activeZero = Option.when(concurrent && parameter.enableZicboz)(Reg(Bool()))
    val activeManagement = Option.when(concurrent && parameter.enableZicbom)(Reg(Bool()))
    val activeExecuteRead = Option.when(concurrent && parameter.enableHypervisorMode)(Reg(Bool()))
    val activeOperation = Option.when(concurrent && parameter.enableA)(Reg(UInt(5)))
    val currentAddress = activeAddress.getOrElse(current.address)
    val currentSize = activeSize.getOrElse(current.memorySize)
    val currentStore = activeStore.getOrElse(current.store)
    val currentLoad = activeLoad.getOrElse(current.load)
    val currentAtomic = activeAtomic.getOrElse(current.atomic)
    val executeRead = activeExecuteRead.getOrElse(executeLoad(parameter, current.instruction.instruction))
    val faultUpdate = Option.when(concurrent)(Wire(Bool()))
    val guestUpdate = Option.when(concurrent)(Wire(Bool()))
    faultUpdate.foreach(_ := false.B)
    guestUpdate.foreach(_ := false.B)
    val updated = if !concurrent then packet else
      val next = Wire(new ResultPacket(parameter))
      next :<= packet
      next.instruction.fault := false.B
      next.instruction.cause := 0.U(64)
      next.instruction.tval := 0.U(64)
      next.instruction.guestValue.foreach(_ := 0.U(62))
      next.instruction.implicitRead.foreach(_ := false.B)
      next
    val incoming = if !concurrent then updated else
      val next = Wire(new ResultPacket(parameter))
      next :<= io.input.bits
      next
    val zero = activeZero.getOrElse(parameter.enableZicboz.B & current.store & !current.atomic &
      ((current.instruction.instruction.asBits & BigInt("fff07fff", 16).B(32)) === 0x0040200f.B(32)))
    val inputZero = parameter.enableZicboz.B & io.input.bits.store & !io.input.bits.atomic &
      ((io.input.bits.instruction.instruction.asBits & BigInt("fff07fff", 16).B(32)) === 0x0040200f.B(32))
    val management = activeManagement.getOrElse(parameter.enableZicbom.B & current.store & !current.atomic &
      ((current.instruction.instruction.asBits & BigInt("ffc07fff", 16).B(32)) === 0x0000200f.B(32)) &
      (current.instruction.instruction.asBits.bits(21, 20) =/= 3.B(2)))
    val inputManagement = parameter.enableZicbom.B & io.input.bits.store & !io.input.bits.atomic &
      ((io.input.bits.instruction.instruction.asBits & BigInt("ffc07fff", 16).B(32)) === 0x0000200f.B(32)) &
      (io.input.bits.instruction.instruction.asBits.bits(21, 20) =/= 3.B(2))
    val block = zero | management
    val inputBlock = inputZero | inputManagement
    val splitting = Option.when(fragments)(RegInit(false.B))
    val offset = Option.when(fragments)(RegInit(0.U(offsetBits)))
    val split = splitting.getOrElse(false.B)
    val baseAddress = block.?((currentAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt, currentAddress)
    val serviceAddress = DitDahA1Memory.maskedAddress(parameter,
      offset.map(n => if !parameter.enableMisaligned then
        block.?((currentAddress.asBits.bits(63, 6) ## n.asBits.bits(5, 0)).asUInt, currentAddress)
      else
        (baseAddress + n).asBits.bits(63, 0).asUInt).getOrElse(currentAddress),
      pointerMask.getOrElse(false.B), virtualPointers.getOrElse(false.B))
    val faultAddress = block.?(currentAddress, serviceAddress)
    val serviceSize = Wire(UInt(3))
    serviceSize := currentSize
    val nextOffset = Option.when(fragments) {
      if !parameter.enableMisaligned then
        when(block) { serviceSize := 3.U(3) }
        (offset.get + 8.U(offsetBits)).asBits.bits(offsetBits - 1, 0).asUInt
      else
        val ordinaryBytes = (1.U(offsetBits + 1) << currentSize).asBits.bits(offsetBits, 0).asUInt
        val fragmentBytes = if cacheBlocks then block.?(64.U(7), ordinaryBytes) else ordinaryBytes
        val remaining = fragmentBytes - offset.get
        when(split) {
          serviceSize := 0.U(3)
          for size <- 1 to 2 do
            when((remaining >= (1 << size).U(4)) & (serviceAddress.asBits.bits(size - 1, 0) === 0.B(size))) {
              serviceSize := size.U(3)
            }
        }
        when(block) { serviceSize := 3.U(3) }
        offset.get + (1.U(offsetBits + 1) << serviceSize)
    }
    val finalFragment = nextOffset.map { next =>
      if !parameter.enableMisaligned then offset.get === 56.U(offsetBits)
      else
        val ordinaryBytes = (1.U(offsetBits + 1) << currentSize).asBits.bits(offsetBits, 0).asUInt
        val fragmentBytes = if cacheBlocks then block.?(64.U(7), ordinaryBytes) else ordinaryBytes
        next === fragmentBytes
    }.getOrElse(true.B)
    val alignment = Wire(UInt(64))
    alignment := 7.U(64)
    for size <- 0 to 2 do
      when(io.input.bits.memorySize === size.U(3)) { alignment := ((1 << size) - 1).U(64) }
    val misaligned = (io.input.bits.address.asBits & alignment.asBits).asUInt =/= 0.U(64)
    val inputSplit = inputBlock | (parameter.enableMisaligned.B & misaligned & !io.input.bits.atomic &
      (io.input.bits.load | io.input.bits.store) & (io.input.bits.memorySize <= 3.U(3)))
    val privileged = Option.when(parameter.enableUserMode && !parameter.enableTranslation && !checkRefill && !fragments)(Reg(Bool()))
    val privilege = Option.when(parameter.enableTranslation || checkRefill || fragments)(Reg(UInt(2)))
    val virtualMode = Option.when(parameter.enableHypervisorMode)(Reg(Bool()))
    val debugOrigin = Option.when(parameter.enableDebugMemory)(Reg(Bool()))
    val physicalAddress = Option.when(parameter.enableTranslation)(Reg(UInt(64)))
    val pbmt = Option.when(parameter.enableSvpbmt)(Reg(UInt(2)))
    val refillSize = Option.when(parameter.dCacheBytes != 0)(RegInit(0.U(3)))
    val reserved = Option.when(parameter.enableA)(RegInit(false.B))
    io.reservationValid.foreach(_ := reserved.get & !io.reservation.get.invalidate)
    val reservedWord = Option.when(parameter.enableA)(Reg(UInt(parameter.physicalAddressBits - 2)))
    val reservedDoubleword = Option.when(parameter.enableA)(Reg(Bool()))
    val scEligible = Option.when(parameter.enableA)(Reg(Bool()))
    val scAcceptWait = Option.when(parameter.enableA && parameter.hartCount > 1 && !parameter.clusterInterconnect)(RegInit(false.B))
    val scAcceptWaitVal: Referable[Bool] = scAcceptWait.getOrElse(false.B)
    val reservedAddress = reservedWord.map(word => (0.B(64 - parameter.physicalAddressBits) ## word.asBits ## 0.B(2)).asUInt).getOrElse(0.U(64))
    val inputOperation = io.input.bits.instruction.instruction.asBits.bits(31, 27).asUInt
    val operation = activeOperation.getOrElse(current.instruction.instruction.asBits.bits(31, 27).asUInt)
    val request = io.memory.request
    val response = io.memory.response
    val refilling = if checkRefill then !block & (state === 6.U(stateBits)) else false.B
    val exact = if checkRefill && lineRefill then !block & (state === 7.U(stateBits)) else false.B
    val preparing = (if fragments && !parameter.enableTranslation then split & (state === 4.U(stateBits)) else false.B) |
      (if cacheBlocks then block & ((state === 6.U(stateBits)) | (state === 7.U(stateBits))) else false.B)
    val fastVipt = parameter.enableViptFast
    val fastBareMode = concurrent && parameter.enableTranslation && !parameter.enableHypervisorMode && !fastVipt
    val barePending = Option.when(fastBareMode || (fastVipt && parameter.enableTranslation))(RegInit(false.B))
    val bareCheck = barePending.map(_ & (state === 1.U(stateBits))).getOrElse(false.B)
    val bareFastIssue = Wire(Bool()); bareFastIssue := false.B
    val m1State = if parameter.enableTranslation then 4 else 1
    val m1Queued = Option.when(fastVipt)(RegInit(false.B))
    val qSlot = Option.when(fastVipt)(RegInit(0.U(1)))
    val qPriv = Option.when(fastVipt && (parameter.enableTranslation || checkRefill || fragments))(Reg(UInt(2)))
    val qPrivBool = Option.when(fastVipt && parameter.enableUserMode && !parameter.enableTranslation && !checkRefill && !fragments)(Reg(Bool()))
    val qVirt = Option.when(fastVipt && parameter.enableHypervisorMode)(Reg(Bool()))
    val qDebug = Option.when(fastVipt && parameter.enableDebugMemory)(Reg(Bool()))
    val m1QueuedVal = m1Queued.getOrElse(false.B)
    val pmpAnyLocked: Referable[Bool] = if parameter.pmpEntries == 0 then false.B else io.pmp.get.anyActive
    val fastCacheable64 = DitDahA1Memory.dataCacheable(parameter, (inputAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64)
    val fastCacheable8 = DitDahA1Memory.dataCacheable(parameter, (inputAddress.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8)
    val heldAddress = physicalAddress.map(a => if cacheBlocks then
      block.?(((a.asBits.bits(63, 6) ## 0.B(6)).asUInt + offset.get).asBits.bits(63, 0).asUInt, a) else a).getOrElse(serviceAddress)
    // Register the whole response, including walk results used by PMP.
    // State 4 consumes hits and state 5 consumes delayed responses.
    val staged = Option.when(fastVipt && parameter.enableTranslation)(Reg(new TranslationResponse(parameter)))
    val stagedValid = Option.when(staged.isDefined)(RegInit(false.B))
    staged.foreach { bits =>
      val response = io.translation.get.response
      stagedValid.get := response.valid & response.ready
      when(response.valid & response.ready) { bits :<= response.bits }
    }
    val translationReply = io.translation.map(t => staged.getOrElse(t.response.bits))
    val translatedAddress = translationReply.map(r => block.?((r.address.asBits.bits(63, 6) ## 0.B(6)).asUInt, r.address))
    val m1PmpCheckBare = if fastVipt && parameter.enableTranslation then state === 4.U(stateBits) else false.B
    val demandAddress = translatedAddress.map(a =>
      (bareCheck | preparing).?(heldAddress, (if fastVipt then m1PmpCheckBare.?(activeTransAddress.get, a) else a))
    ).getOrElse(split.?(serviceAddress, inputAddress))
    val demandPbmt = if parameter.enableSvpbmt then
      (bareCheck | preparing | refilling | exact).?(pbmt.get, (if fastVipt then m1PmpCheckBare.?(0.U(2), translationReply.get.pbmt.get) else translationReply.get.pbmt.get))
    else 0.U(2)
    val demandSize = if parameter.enableTranslation then serviceSize else preparing.?(serviceSize, io.input.bits.memorySize)
    val demandStore = if parameter.enableTranslation then currentStore else (preparing | exact).?(currentStore, io.input.bits.store)
    val demandLoad = if parameter.enableTranslation then currentLoad else preparing.?(currentLoad, io.input.bits.load)
    val demandAtomic = if parameter.enableTranslation then currentAtomic else preparing.?(currentAtomic, io.input.bits.atomic)
    val demandManagement = if parameter.enableTranslation then management else (state === 0.U(stateBits)).?(inputManagement, management)
    val refillCandidate = if parameter.dCacheBytes != 0 then
      (demandPbmt === 0.U(2)) & !executeRead & demandLoad & !demandStore & !demandAtomic & !split & (if parameter.enableTranslation then true.B else !inputSplit) & (demandSize < 3.U(3)) &
        DitDahA1Memory.dataCacheable(parameter, (demandAddress.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8)
    else false.B
    val writeAllocLine = parameter.dCacheWriteAllocate && parameter.dCacheWriteback && lineRefill
    val storeLineCandidate = if writeAllocLine then
      (demandPbmt === 0.U(2)) & !executeRead & !demandLoad & demandStore & !demandAtomic & !split &
        (if parameter.enableTranslation then !block else !inputSplit) & (demandSize <= 3.U(3)) &
        DitDahA1Memory.dataCacheable(parameter, (demandAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64)
    else false.B
    val lineCandidate = if lineRefill then
      ((demandPbmt === 0.U(2)) & !executeRead & demandLoad & !demandStore & !demandAtomic & !split & (if parameter.enableTranslation then true.B else !inputSplit) & (demandSize <= 3.U(3)) &
        DitDahA1Memory.dataCacheable(parameter, (demandAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64)) | storeLineCandidate
    else false.B
    val (scalarCrossesPage, splitPmpSize) = computeSplitPmp(
      parameter, split, block, offset, offsetBits, currentSize, serviceSize, demandSize, demandAddress
    )
    val initialSize = if lineRefill then lineCandidate.?(6.U(3), refillCandidate.?(3.U(3), splitPmpSize)) else splitPmpSize
    val initialAddress = if lineRefill then lineCandidate.?(
      (demandAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt,
      refillCandidate.?((demandAddress.asBits.bits(63, 3) ## 0.B(3)).asUInt, demandAddress)) else demandAddress
    val checkedAddress = refilling.?((heldAddress.asBits.bits(63, 3) ## 0.B(3)).asUInt, exact.?(heldAddress, initialAddress))
    val checkedSize = refilling.?(3.U(3), exact.?(currentSize, initialSize))
    val blockPermissions = Option.when(cacheBlocks && parameter.pmpEntries != 0)(Reg(UInt(3)))
    val pmpPermissions = Wire(UInt(3))
    pmpPermissions := 7.U(3)
    val m1BareCheck = Wire(Bool())
    m1BareCheck := false.B
    val pmpPermitted = wirePmp(
      parameter, io, state, stateBits, checkRefill, fragments, refilling, exact, preparing,
      split, block, offset, offsetBits, currentSize, demandAddress, checkedAddress, checkedSize,
      demandStore, demandLoad, demandAtomic, demandManagement, executeRead, privilege, pmpPermissions, scalarCrossesPage, m1BareCheck, staged, stagedValid
    )
    val debugging = if parameter.enableTranslation then debugOrigin.getOrElse(false.B)
      else if checkRefill || fragments then (refilling | exact | preparing).?(debugOrigin.getOrElse(false.B), io.debugMode.getOrElse(false.B))
      else io.debugMode.getOrElse(false.B)
    val executePermitted = (0 to 3).map(n => (checkedSize === n.U(3)) &
      DitDahA1Memory.executable(parameter, checkedAddress, 1 << n, true)).reduce(_ | _)
    val permitted = (pmpPermitted | (debugging & !executeRead & DitDahA1Memory.debugWindow(parameter, checkedAddress, checkedSize))) &
      (!executeRead | executePermitted)
    val initialState = if checkRefill && lineRefill then
      permitted.?(1.U(stateBits), (lineCandidate & refillCandidate).?(6.U(stateBits), 7.U(stateBits)))
    else if checkRefill then refillCandidate.?(6.U(stateBits), 1.U(stateBits)) else 1.U(stateBits)
    val splitAllowed = parameter.blockMemoryRegions.filter(_.size >= 8).foldLeft[Referable[Bool]](false.B) { (allowed, region) =>
      val supported = management.?(((region.readable || region.writable) && (!region.writable || region.readable)).B,
        (region.readable && region.writable && !region.device).B)
      allowed | (block.?(supported & (region.size >= 64).B &
        ((demandAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt >= region.base.U(64)) &
        ((demandAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt <= (region.base + region.size - 64).max(BigInt(0)).U(64)),
        !region.device.B & (demandAddress >= region.base.U(64)) & (demandAddress < (region.base + region.size).U(64))))
    }
    val mixedPermissions = blockPermissions.map(p => block & (state === 7.U(stateBits)) &
      (offset.get =/= 0.U(offsetBits)) & (pmpPermissions =/= p)).getOrElse(false.B)
    val denied = (!permitted & (if lineRefill then !lineCandidate & !refillCandidate else true.B)) | (split &
      (!splitAllowed | (!block & DitDahA1Memory.device(parameter, demandAddress, demandPbmt)))) | mixedPermissions
    val initialGrant = if lineRefill then
      val barePfSafe = if parameter.enableL1DPrefetch then
        (!parameter.enableTranslation).B & (io.privilege === 3.U(2)) & !pmpAnyLocked & !demandStore
      else false.B
      val lineGrant = barePfSafe.?(7.U(3), 6.U(3))
      permitted.?(lineCandidate.?(lineGrant, refillCandidate.?(3.U(3), 0.U(3))), 0.U(3))
    else if !checkRefill then refillCandidate.?(3.U(3), 0.U(3)) else 0.U(3)
    io.input.ready := (state === 0.U(stateBits)) & (io.input.bits.instruction.fault | !io.input.bits.store | io.storeAllowed)
    io.output.valid := state === 3.U(stateBits)
    io.output.bits :<= packet
    val normalReqValidWire = Wire(Bool())
    normalReqValidWire := (state === 1.U(stateBits)) & !scAcceptWaitVal
    val demandReqSelected = Wire(Bool())
    demandReqSelected := true.B
    val demandFireWire = Wire(Bool())
    demandFireWire := request.valid & request.ready
    val sbEnqFireWire = Wire(Bool()); sbEnqFireWire := false.B
    val stlfFireWire = Wire(Bool()); stlfFireWire := false.B
    val stlfPartialIssueWire = Wire(Bool()); stlfPartialIssueWire := false.B
    val stlfShiftedMaskWire = Wire(UInt(8)); stlfShiftedMaskWire := 0.U(8)
    val stlfShiftedDataWire = Wire(UInt(64)); stlfShiftedDataWire := 0.U(64)
    val sbDrainRespWire = Wire(Bool()); sbDrainRespWire := false.B
    val m1UseTransPaWire = Wire(Bool()); m1UseTransPaWire := false.B
    val m1TransPaWire = Wire(UInt(64)); m1TransPaWire := currentAddress
    val m1FastStoreReadyWire = Wire(Bool()); m1FastStoreReadyWire := false.B
    val m1FastLoadReadyWire = Wire(Bool()); m1FastLoadReadyWire := false.B
    val m1FastMemReqValidWire = Wire(Bool()); m1FastMemReqValidWire := false.B
    val m1FastMemFireWire = Wire(Bool()); m1FastMemFireWire := false.B
    val m1FastStoreFireWire = Wire(Bool()); m1FastStoreFireWire := false.B
    val m1FastStlfFireWire = Wire(Bool()); m1FastStlfFireWire := false.B
    val stlfValueWire = Wire(UInt(64)); stlfValueWire := 0.U(64)
    val stlfFullHitWire = Wire(Bool()); stlfFullHitWire := false.B
    val stlfPartialHitWire = Wire(Bool()); stlfPartialHitWire := false.B
    val sbDrainBlockingWire = Wire(Bool()); sbDrainBlockingWire := false.B
    val m1OutputBypassTakenWire = Wire(Bool()); m1OutputBypassTakenWire := false.B
    val m1DoneWire = Wire(Bool()); m1DoneWire := false.B
    val m1ViptRespWire = Wire(Bool()); m1ViptRespWire := false.B
    val canAdmitInM1Wire = Wire(Bool()); canAdmitInM1Wire := false.B
    val m1FastGrantWire = Wire(UInt(3)); m1FastGrantWire := (if lineRefill then 6.U(3) else if checkRefill then 0.U(3) else (currentSize < 3.U(3)).?(3.U(3), 0.U(3)))
    def mergePartialStlf(memData: Referable[UInt], mask: Referable[UInt], sbData: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
      (0 until 8).reverse.map { b =>
        mask.asBits.bit(b).?(sbData.asBits.bits(8 * b + 7, 8 * b), memData.asBits.bits(8 * b + 7, 8 * b))
      }.reduce(_ ## _).asUInt
    val headRespBypass = Wire(Bool())
    headRespBypass := false.B
    val cancelledWire = Wire(Bool()); cancelledWire := false.B
    val aliasWire = Wire(Bool()); aliasWire := false.B
    val allowedWire = Wire(Bool()); allowedWire := io.storeAllowed
    val bareCanIssueWire = Wire(Bool()); bareCanIssueWire := true.B
    request.valid := normalReqValidWire
    if concurrent then
      buildConcurrentControl(
        parameter, io, fastBareMode, fastVipt, hasStoreBuffer, hasLmb, stateBits, m1State,
        state, packets, owner.get, head.get, tail.get, contexts.get, live.get, pending.get, done.get,
        killed.get, effect.get, address, offered.get, poisoned.get, barePending, refillSize,
        stlfMergeMask, stlfMergeData, slotDetached, offeredIsLmb, offeredLmbSlot, pbmt,
        incoming, updated, faultUpdate.get, guestUpdate.get,
        inputAddress, heldAddress, currentAddress, faultAddress,
        currentLoad, currentStore, currentAtomic, split, block, inputSplit, inputBlock,
        misaligned, pmpAnyLocked, bareCheck, m1QueuedVal, sbEmpty, denied, initialState, initialGrant,
        lmbEmptyVal, lmbStoreBlockWire, activeLmbDetachWire, activeLmbSlotWire, lmbTagWire,
        demandReqSelected, demandFireWire, sbEnqFireWire, stlfFireWire,
        stlfValueWire, stlfPartialHitWire, stlfShiftedMaskWire, stlfShiftedDataWire,
        m1FastMemReqValidWire, m1FastStoreFireWire, m1FastStlfFireWire, m1DoneWire,
        m1FastMemFireWire, m1ViptRespWire, m1OutputBypassTakenWire, canAdmitInM1Wire,
        headRespBypass, cancelledWire, aliasWire, allowedWire, bareCanIssueWire,
        normalReqValidWire, bareFastIssue, scAcceptWaitVal
      )
    val inputMask = Wire(UInt(8))
    inputMask := 0.U(8)
    for size <- 0 to 3 do
      when(io.input.bits.store & !inputManagement & (io.input.bits.memorySize === size.U(3))) { inputMask := ((1 << (1 << size)) - 1).U(8) }
    val normalMask = Wire(UInt(8))
    normalMask := 0.U(8)
    for size <- 0 to 3 do
      when(currentStore & !management & (serviceSize === size.U(3))) { normalMask := ((1 << (1 << size)) - 1).U(8) }
    val inputScElig = if parameter.enableA then
      io.input.bits.atomic & (inputOperation === 3.U(5)) & reserved.get & !io.reservation.get.invalidate &
        (inputAddress === reservedAddress) & (io.input.bits.memorySize === reservedDoubleword.get.?(3.U(3), 2.U(3)))
    else false.B
    val fastLineCand = lineRefill.B & !io.input.bits.atomic & (io.input.bits.load | (writeAllocLine.B & io.input.bits.store)) &
      (io.input.bits.memorySize <= 3.U(3)) & fastCacheable64
    val fastWordCand = (parameter.dCacheBytes != 0).B & io.input.bits.load & !io.input.bits.store & !io.input.bits.atomic &
      (io.input.bits.memorySize < 3.U(3)) & fastCacheable8
    val fastGrant = if lineRefill then fastLineCand.?(6.U(3), fastWordCand.?(3.U(3), 0.U(3))) else fastWordCand.?(3.U(3), 0.U(3))
    val useM1Req = fastVipt.B & m1FastMemReqValidWire & !offered.getOrElse(false.B)
    request.bits.address := (if fastBareMode then bareFastIssue.?(inputAddress, heldAddress) else useM1Req.?(m1TransPaWire, heldAddress))
    request.bits.data := (if fastBareMode then bareFastIssue.?(io.input.bits.storeData, offset.map(n => (current.storeData >> (n.asBits.bits(2, 0) ## 0.B(3)).asUInt).asBits.bits(63, 0).asUInt).getOrElse(current.storeData))
      else offset.map(n => (current.storeData >> (n.asBits.bits(2, 0) ## 0.B(3)).asUInt).asBits.bits(63, 0).asUInt).getOrElse(current.storeData))
    request.bits.size := (if fastBareMode then bareFastIssue.?(io.input.bits.memorySize, serviceSize) else useM1Req.?(currentSize, serviceSize))
    request.bits.mask := (if fastBareMode then bareFastIssue.?(inputMask, normalMask) else useM1Req.?(0.U(8), normalMask))
    request.bits.tag := (if fastBareMode then bareFastIssue.?(tail.get, owner.get)
      else if hasLmb then activeLmbDetachWire.?(lmbTagWire, owner.get)
      else owner.getOrElse(current.instruction.tag))
    request.bits.write := (if fastBareMode then bareFastIssue.?(io.input.bits.store & !inputManagement, currentStore & !management) else useM1Req.?(false.B, currentStore & !management))
    request.bits.fetch := false.B
    request.bits.privileged := (if fastBareMode then bareFastIssue.?(io.privilege =/= 0.U(2), privilege.map(_ =/= 0.U(2)).getOrElse(privileged.getOrElse(true.B)))
      else privilege.map(_ =/= 0.U(2)).getOrElse(privileged.getOrElse(true.B)))
    request.bits.atomic := (if fastBareMode then bareFastIssue.?(io.input.bits.atomic, currentAtomic) else useM1Req.?(false.B, currentAtomic))
    request.bits.atomicOperation := (if fastBareMode then bareFastIssue.?(io.input.bits.atomic.?(inputOperation, 0.U(5)), currentAtomic.?(operation, 0.U(5))) else useM1Req.?(0.U(5), currentAtomic.?(operation, 0.U(5))))
    request.bits.cacheOperation := (if fastBareMode then bareFastIssue.?(inputManagement.?(3.U(2), 0.U(2)), management.?(3.U(2), 0.U(2))) else useM1Req.?(0.U(2), management.?(3.U(2), 0.U(2))))
    val normalScElig = scEligible.getOrElse(false.B)
    request.bits.scEligible := (if fastBareMode then bareFastIssue.?(inputScElig, normalScElig) else useM1Req.?(false.B, normalScElig))
    request.bits.wide.foreach(_ := false.B)
    request.bits.refillSize := (if fastBareMode then bareFastIssue.?(fastGrant, refillSize.getOrElse(0.U(3))) else useM1Req.?(m1FastGrantWire, refillSize.getOrElse(0.U(3))))
    request.bits.pbmt.foreach(_ := (if fastBareMode then bareFastIssue.?(0.U(2), pbmt.get) else useM1Req.?(0.U(2), pbmt.get)))
    request.bits.debug.foreach(_ := (if fastBareMode then bareFastIssue.?(io.debugMode.get, debugOrigin.get) else debugOrigin.get))
    response.ready := state === 2.U(stateBits)
    val admitted = io.input.valid & io.input.ready
    val olderStoreLive = if concurrent then
      (owner.get =/= head.get) & (0 until 2).map(n => (head.get === n.U(1)) & live.get(n) & packets(n).store).reduce(_ | _)
    else false.B
    buildTranslationPath(
      parameter, io, fastVipt, hasStoreBuffer, lineRefill, stateBits,
      state, request, offered, poisoned, contexts, pending, owner, address,
      physicalAddress, pbmt, refillSize, scEligible, barePending, privilege, virtualMode,
      currentAddress, activeTransAddress, serviceAddress, faultAddress, reservedAddress,
      currentSize, currentStore, currentLoad, currentAtomic, executeRead, block, split, management,
      pmpAnyLocked, pmpPermitted, denied, initialState, initialGrant,
      cancelledWire, olderStoreLive, stlfFullHitWire, sbDrainBlockingWire,
      m1FastStoreFireWire, m1FastStlfFireWire, m1FastMemFireWire,
      faultUpdate, guestUpdate, updated,
      m1FastGrantWire, m1UseTransPaWire, m1TransPaWire, m1FastLoadReadyWire,
      m1FastStoreReadyWire, m1FastMemReqValidWire, m1DoneWire, staged, stagedValid, m1BareCheck
    )
    if fastVipt && !parameter.enableTranslation then
      val m1BareCancelled = (state === 1.U(stateBits)) & !offered.get & (cancelledWire | poisoned.get)
      m1DoneWire := sbEnqFireWire | stlfFireWire | demandFireWire | m1BareCancelled
    io.reservation.foreach { port =>
      val lr = currentAtomic & (operation === 2.U(5))
      val watched = lr.?(physicalAddress.getOrElse(currentAddress), reservedAddress)
      val doubleword = lr.?(currentSize === 3.U(3), reservedDoubleword.get)
      port.address := (watched.asBits.bits(63, 3) ## 0.B(3)).asUInt
      port.mask := (doubleword.?(255.U(8), 15.U(8)) << watched.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
      val live = if !concurrent then (state === 2.U(stateBits)) | (request.valid & request.ready & sbEmpty) else
        (0 until 2).map(n => (owner.get === n.U(1)) & !killed.get(n) &
          (pending.get(n) | (request.valid & request.ready & sbEmpty))).reduce(_ | _)
      when(port.begin & lr & live & !current.instruction.fault & !poisoned.getOrElse(false.B) & !io.cancel.getOrElse(false.B)) {
        reserved.get := true.B
        reservedWord.get := watched.asBits.bits(parameter.physicalAddressBits - 1, 2).asUInt
        reservedDoubleword.get := doubleword
      }
    }
    buildAdmitAndPrepare(
      parameter, io, concurrent, fastBareMode, fastVipt, fragments, checkRefill, lineRefill,
      stateBits, offsetBits, state, incoming, updated, admitted, canAdmitInM1Wire, m1DoneWire,
      tail, poisoned, activeAddress, activeTransAddress, activeSize, activeStore, activeLoad, activeAtomic,
      activeZero, activeManagement, activeExecuteRead, activeOperation,
      privileged, debugOrigin, privilege, virtualMode, pointerMask, virtualPointers,
      splitting, offset, refillSize, scEligible, reserved, reservedAddress, reservedDoubleword,
      physicalAddress, pbmt, barePending, m1Queued, qSlot, qPriv, qPrivBool, qVirt, qDebug,
      blockPermissions, faultUpdate, inputAddress, inputZero, inputManagement, inputExecuteRead,
      inputOperation, inputSplit, inputBlock, inputScElig, misaligned, pmpAnyLocked,
      bareFastIssue, fastGrant, initialState, initialGrant, denied, permitted,
      preparing, refilling, exact, block, currentStore, currentAddress, faultAddress,
      pmpPermissions, finalFragment, nextOffset
    )
    if hasLmb then
      val checkStoreAddr = if fastVipt && parameter.enableTranslation then m1UseTransPaWire.?(m1TransPaWire, physicalAddress.getOrElse(currentAddress)) else physicalAddress.getOrElse(currentAddress)
      val storeLine = checkStoreAddr.asBits.bits(63, 6).asUInt
      lmbStoreBlockWire := (0 until lmbN).map(k => lmbValid.get(k) & (lmbLineAddr.get(k) === storeLine)).reduce(_ | _)
      val curCacheable = DitDahA1Memory.dataCacheable(parameter, (heldAddress.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8)
      val curDev = DitDahA1Memory.device(parameter, heldAddress, pbmt.getOrElse(0.U(2)))
      val rdYoungerWrite = (io.lmbBlockMask.get >> current.rd).asBits.bit(0)
      val curNonSpec = (owner.get === head.get) & (allowedWire | io.storeAllowed) & !cancelledWire & !poisoned.get & !debugging &
        !current.fpWrite.getOrElse(false.B) & !olderStoreLive & !rdYoungerWrite
      val m1ConfirmedMiss = if fastVipt then (io.viptMiss.get | !lmbEmptyVal) else true.B
      val m1RawDetach = m1FastMemReqValidWire & m1ConfirmedMiss & lmbHasFree & (owner.get === head.get) & (allowedWire | io.storeAllowed) &
        !cancelledWire & !poisoned.get & !debugging & !current.fpWrite.getOrElse(false.B) & !rdYoungerWrite
      val st1RawDetach = normalReqValidWire & !m1FastMemReqValidWire & lmbHasFree & curNonSpec &
        currentLoad & !currentStore & !currentAtomic & !block & !split & !executeRead & (currentSize <= 3.U(3)) &
        (pbmt.getOrElse(0.U(2)) === 0.U(2)) & !curDev & curCacheable & !aliasWire
      val rawLmbDetach = m1RawDetach | st1RawDetach
      activeLmbDetachWire := offered.get.?(offeredIsLmb.get, rawLmbDetach)
      activeLmbSlotWire := offered.get.?(offeredLmbSlot.get, lmbFreeSlot)
    buildDemandFireAndResponse(
      parameter, io, concurrent, fastBareMode, fastVipt, hasStoreBuffer, hasLmb, fragments,
      lmbN, lmbBits, stateBits, m1State, offsetBits,
      state, packets, current, owner, head, tail, contexts, pending, killed, address,
      offered, poisoned, reserved, scEligible, splitting, offset, stlfMergeMask, stlfMergeData, sbDraining,
      lmbValid, lmbRd, lmbSize, lmbUnsigned, lmbLineAddr, lmbMergeMask, lmbMergeData,
      lmbWbValid, lmbWbRd, lmbWbData, lmbWbFault, slotDetached,
      lmbAnyValid, activeLmbDetachWire, activeLmbSlotWire, m1ViptRespWire,
      demandFireWire, demandReqSelected, bareFastIssue, bareCheck,
      stlfPartialIssueWire, stlfShiftedMaskWire, stlfShiftedDataWire, sbDrainRespWire, headRespBypass,
      currentSize, serviceSize, split, management, zero, finalFragment, nextOffset, faultAddress,
      baseAddress, activeTransAddress, pointerMask, virtualPointers
    )
    scAcceptWait.foreach(_ := admitted & io.input.bits.atomic & (inputOperation === 3.U(5)))
    if hasStoreBuffer then
      buildStoreBuffer(
        parameter, io, concurrent, fastBareMode, stateBits, sbN, sbBits,
        state, packet, packets, current, owner, head, contexts, offered, poisoned, demandOffered,
        sbValid.get, sbAddr.get, sbData.get, sbMask.get, sbPriv.get, sbLineAlloc.get,
        sbHead.get, sbTail.get, sbCount.get, sbDraining.get, sbDrainOffered.get, sbSnoopDrain.get,
        sbEmpty, sbFull, physicalAddress, currentAddress, currentSize, currentStore, currentLoad,
        currentAtomic, executeRead, block, split, pbmt, debugging, privilege, privileged, refillSize,
        reserved, reservedAddress, bareCanIssueWire, bareFastIssue, cancelledWire, aliasWire,
        allowedWire, normalReqValidWire, demandReqSelected, demandFireWire, sbEnqFireWire,
        stlfFireWire, stlfPartialIssueWire, stlfShiftedMaskWire, stlfShiftedDataWire, sbDrainRespWire,
        fastVipt, m1UseTransPaWire, m1TransPaWire, m1FastStoreReadyWire, m1FastLoadReadyWire,
        m1FastMemReqValidWire, m1FastMemFireWire, m1FastStoreFireWire, m1FastStlfFireWire,
        stlfValueWire, stlfFullHitWire, stlfPartialHitWire, sbDrainBlockingWire, m1OutputBypassTakenWire,
        lmbStoreBlockWire, lmbEmptyVal, activeLmbDetachWire
      )
    staged.foreach { reply =>
      val port = io.translation.get
      val valid = stagedValid.get
      val machine = (privilege.get === 3.U(2)) & !virtualMode.getOrElse(false.B)
      val bypass = m1FastMemFireWire | m1FastStlfFireWire | m1FastStoreFireWire
      DitDahA1Formal.safety(parameter):
        val lastOwner = Reg(UInt(1))
        lastOwner := owner.get
        DitDahA1Formal.assertActive(!valid | (lastOwner === owner.get), "lsu_translation_keeps_owner")
        DitDahA1Formal.assertActive(!valid | (!port.request.valid & !port.response.ready),
          "lsu_translation_no_reissue")
        DitDahA1Formal.assertActive(!bypass | machine | (valid & !reply.fault),
          "lsu_vipt_requires_translation")
        DitDahA1Formal.assertActive(!m1FastMemFireWire |
          (io.memory.request.bits.address === machine.?(activeTransAddress.get, reply.address)),
          "lsu_vipt_request_address")
      DitDahA1Formal.cover(parameter):
        DitDahA1Formal.coverActive(valid & m1FastMemFireWire & reply.translated.get, "lsu_vipt_translated_load")
        DitDahA1Formal.coverActive(valid & cancelledWire, "lsu_cancel_staged_translation")
    }
    if fastVipt && parameter.enableTranslation && parameter.enableMisaligned && parameter.pmpEntries >= 2 then
      val otherSlotLive = (owner.get === 1.U(1)).?(live.get(0), live.get(1))
      DitDahA1CoreFormal.lsuBareSplitPmp(
        parameter, io.pmp.get, split & !block, m1BareCheck,
        state, stateBits, offset.get, offsetBits,
        serviceAddress, activeTransAddress.get, demandAddress, checkedAddress, checkedSize,
        currentStore, executeRead, privilege.get, pmpPermitted, denied,
        debugging & !executeRead & DitDahA1Memory.debugWindow(parameter, checkedAddress, checkedSize),
        currentAtomic, pending.get.reduce(_ | _), otherSlotLive
      )
    if fastVipt then
      buildFastViptTail(
        parameter, io, hasStoreBuffer, lineRefill, stateBits, m1State, offsetBits,
        state, packets, owner.get, head.get, contexts.get, pending.get, killed.get, poisoned.get,
        m1Queued.get, qSlot.get, qPriv, qPrivBool, qVirt, qDebug,
        activeAddress.get, activeTransAddress, activeSize.get, activeStore.get, activeLoad.get, activeAtomic.get,
        activeZero, activeManagement, activeExecuteRead,
        privilege, privileged, virtualMode, debugOrigin,
        splitting, offset, scEligible, refillSize,
        m1ViptRespWire, stlfPartialHitWire, stlfShiftedMaskWire, stlfShiftedDataWire,
        admitted, canAdmitInM1Wire, m1DoneWire
      )

  private def computeSplitPmp(
    parameter: DitDahA1Parameter,
    split: Referable[Bool],
    block: Referable[Bool],
    offset: Option[Reg[UInt]],
    offsetBits: Int,
    currentSize: Referable[UInt],
    serviceSize: Referable[UInt],
    demandSize: Referable[UInt],
    demandAddress: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt]) =
    if !parameter.enableMisaligned then (false.B, demandSize)
    else
      val crosses =
        ((currentSize === 1.U(3)) & (demandAddress.asBits.bits(11, 0) === 0xfff.B(12))) |
          ((currentSize === 2.U(3)) & (demandAddress.asBits.bits(11, 2) === 0x3ff.B(10)) & (demandAddress.asBits.bits(1, 0) =/= 0.B(2))) |
          ((currentSize === 3.U(3)) & (demandAddress.asBits.bits(11, 3) === 0x1ff.B(9)) & (demandAddress.asBits.bits(2, 0) =/= 0.B(3)))
      val page0WordSpan = (currentSize === 3.U(3)) & (demandAddress.asBits.bits(11, 2) === 0x3fe.B(10))
      val page1DoubleWord = (currentSize === 3.U(3)) & (offset.get <= 3.U(offsetBits))
      val atStart = offset.get === 0.U(offsetBits)
      val atNextPage = !atStart & (demandAddress.asBits.bits(11, 0) === 0.B(12))
      val sz = (split & !block).?(
        atStart.?(crosses.?(page0WordSpan.?(2.U(3), serviceSize), currentSize),
          atNextPage.?(page1DoubleWord.?(3.U(3), serviceSize), serviceSize)),
        demandSize
      )
      (crosses, sz)

  private def wirePmp(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    state: Reg[UInt],
    stateBits: Int,
    checkRefill: Boolean,
    fragments: Boolean,
    refilling: Referable[Bool],
    exact: Referable[Bool],
    preparing: Referable[Bool],
    split: Referable[Bool],
    block: Referable[Bool],
    offset: Option[Reg[UInt]],
    offsetBits: Int,
    currentSize: Referable[UInt],
    demandAddress: Referable[UInt],
    checkedAddress: Referable[UInt],
    checkedSize: Referable[UInt],
    demandStore: Referable[Bool],
    demandLoad: Referable[Bool],
    demandAtomic: Referable[Bool],
    demandManagement: Referable[Bool],
    executeRead: Referable[Bool],
    privilege: Option[Reg[UInt]],
    pmpPermissions: Wire[UInt],
    scalarCrossesPage: Referable[Bool],
    m1BareCheck: Referable[Bool],
    staged: Option[Reg[TranslationResponse]],
    stagedValid: Option[Reg[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[Bool] =
    if parameter.pmpEntries == 0 then true.B
    else
      val pmp = DitDahA1Pmp.instantiate(parameter)
      pmp.io.state :<= io.pmp.get
      pmp.io.address := checkedAddress
      pmp.io.size := checkedSize
      pmp.io.pageSize.foreach(_ := 0.U(3))
      pmp.io.write := !refilling & demandStore
      pmp.io.fetch := false.B
      pmp.io.alignedAccess.foreach(_ := false.B)
      pmp.io.executeRead.foreach(_ := executeRead)
      pmp.io.atomic := !refilling & !exact & demandAtomic & demandLoad & demandStore
      pmp.io.management.foreach(_ := demandManagement)
      pmp.io.privilege := (if parameter.enableTranslation then privilege.get
        else if checkRefill || fragments then (refilling | exact | preparing).?(privilege.get, io.privilege) else io.privilege)
      pmp.io.permissions.foreach(pmpPermissions := _)
      DitDahA1CoreFormal.lsuPmp(parameter, io.pmp.get, checkedAddress, checkedSize, pmp.io.privilege, pmp.io.allowed)
      if parameter.enableMisaligned then
        val splitPmpActive = if parameter.enableTranslation then
          val response = io.translation.get.response
          m1BareCheck | ((state === 5.U(stateBits)) & stagedValid.getOrElse(response.valid) &
            !staged.getOrElse(response.bits).fault)
        else preparing
        DitDahA1CoreFormal.lsuMisalignedPmp(
          parameter, io.pmp.get, split & !block, splitPmpActive,
          offset.get, offsetBits, currentSize, demandAddress, checkedAddress, checkedSize,
          pmp.io.alignedAccess.getOrElse(false.B), pmp.io.write, executeRead,
          pmp.io.privilege, pmp.io.allowed, scalarCrossesPage
        )
      pmp.io.allowed
