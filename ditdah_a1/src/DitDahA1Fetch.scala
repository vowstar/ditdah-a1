// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.Block

class DitDahA1FetchIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val virtualMode = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val allowNonIdempotent = Option.when(parameter.enableSvpbmt)(Flipped(Bool()))
  val debugMode = Option.when(parameter.enableDebugMemory)(Flipped(Bool()))
  val pmp = Option.when(parameter.pmpEntries != 0)(Flipped(new PmpState(parameter)))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val privilege = Flipped(UInt(2))
  val request = Flipped(new Decoupled(new FetchRequest))
  val idlePc = Option.when((parameter.iCacheBytes != 0 && parameter.enableC && parameter.fetchWords == 1) ||
    (parameter.iCacheBytes == 0 && !parameter.wideUncachedFetch))(Flipped(UInt(64)))
  val parcelMode = Option.when(parameter.fetchWords > 1 && parameter.enableC)(Flipped(Bool()))
  val localRequestValid = Option.when(parameter.fastFetchLocal)(Flipped(Bool()))
  val output = Aligned(new Decoupled(new FetchPacket(parameter.frontendFetchWords, hypervisor = parameter.enableHypervisorMode)))
  val parcelData = Option.when(parameter.fetchWords > 1 && parameter.enableC)(Aligned(UInt(32 * parameter.fetchWords)))
  val localOutputReady = Option.when(parameter.fastFetchLocal)(Flipped(Bool()))
  val localOutputValid = Option.when(parameter.fastFetchLocal)(Aligned(Bool()))
  val cancel = Flipped(Bool())
  val cancelYounger = Option.when(parameter.fetchWords > 1)(Flipped(Bool()))
  val invalidate = Option.when(parameter.iCacheBytes != 0 || parameter.wideUncachedFetch)(Flipped(Bool()))
  val translation = Option.when(parameter.enableTranslation)(Aligned(new TranslationPort(parameter)))
  val translationLocalReady = Option.when(parameter.enableTranslation && parameter.fastFetchLocal)(Flipped(Bool()))
  val translationLocalResponseValid = Option.when(parameter.enableTranslation && parameter.fastFetchLocal)(Flipped(Bool()))
  val memory = Aligned(new MemoryPort(parameter))
  val iCacheMiss = Option.when(parameter.enableCounters && parameter.hpmCounters > 0 && parameter.iCacheBytes != 0)(Aligned(Bool()))
  val fetchLine = Option.when(parameter.wideUncachedFetch)(Flipped(UInt(512)))

private class FetchOwner(parameter: DitDahA1Parameter) extends Bundle:
  val pc = Aligned(UInt(64))
  val tag = Aligned(UInt(8))
  val privilege = Option.when(parameter.enableUserMode)(Aligned(UInt(2)))
  val virtualMode = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val debug = Option.when(parameter.enableDebugMemory)(Aligned(Bool()))

@generator
object DitDahA1Fetch extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1FetchIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Fetch"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1FetchIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val wide = parameter.fetchWords > 1
    val wideC = wide && parameter.enableC
    val bankBits = Integer.numberOfTrailingZeros(parameter.fetchWords)
    val stateBits = if parameter.enableTranslation || wide || parameter.enableC then 3 else 2
    val state = RegInit(0.U(stateBits))
    val packet = Reg(new FetchPacket(hypervisor = parameter.enableHypervisorMode))
    val second = Option.when(parameter.enableC)(RegInit(false.B))
    val activeSecond = second.map(value => if wideC then value & !io.parcelMode.get else value)
    val parcelAddress = activeSecond.map(value => (packet.pc + value.?(2.U(64), 0.U(64))).asBits.bits(63, 0).asUInt).getOrElse(packet.pc)
    val parcelCheck = if parameter.enableC then (if wideC then (state === 4.U(stateBits)) & !io.parcelMode.get else state === 4.U(stateBits)) else false.B
    val killed = RegInit(false.B)
    val cancel = io.cancel | io.cancelYounger.getOrElse(false.B)
    val flush = cancel | io.invalidate.getOrElse(false.B)
    val draining = Option.when(wide)(RegInit(false.B))
    val discard = flush | draining.getOrElse(killed)
    val owners = Option.when(wide)(RegInit(0.U(2)))
    val head = owners.map(_ => Reg(new FetchOwner(parameter)))
    val tail = owners.map(_ => Reg(new FetchOwner(parameter)))
    val cacheOwned = owners.map(_ =/= 0.U(2)).getOrElse(state === 2.U(stateBits))
    val cacheEmpty = owners.map(_ === 0.U(2)).getOrElse(true.B)
    val cached = parameter.iCacheBytes != 0
    val pipelined = cached && (!parameter.enableC || wide)
    val fastC = cached && parameter.enableC && !wide
    val wideUncached = parameter.wideUncachedFetch
    val wideUncachedMulti = wideUncached && parameter.wideUncachedWords > 1
    val wideFollowing = Option.when(wideUncachedMulti)(Reg(Vec(parameter.wideUncachedWords - 1, UInt(32))))
    val wideCount = Option.when(wideUncachedMulti)(Reg(UInt(parameter.frontendFetchCountBits)))
    val fastDirect = pipelined || fastC
    val accepting = Wire(Bool())
    val localAccepting = Wire(Bool())
    val idle = state === 0.U(stateBits)
    val idleData = if wide || fastC then idle else localAccepting
    val idleReqPc = io.idlePc.getOrElse(io.request.bits.pc)
    val wordSnapshot = if parameter.enableC then !idleData.?(idleReqPc, packet.pc).asBits.bit(1) else true.B
    val demandSize = wordSnapshot.?(2.U(3), 1.U(3))
    val narrowSize = if parameter.enableC then demandSize else 2.U(3)
    val wholeBlock = Option.when(wide)(Reg(Bool()))
    val privilege = Option.when(parameter.enableUserMode)(Reg(UInt(2)))
    val virtualMode = Option.when(parameter.enableHypervisorMode)(Reg(Bool()))
    val debugOrigin = Option.when(parameter.enableDebugMemory)(Reg(Bool()))
    val debugging = idleData.?(io.debugMode.getOrElse(false.B), debugOrigin.getOrElse(false.B))
    val physicalAddress = Option.when(parameter.enableTranslation)(Reg(UInt(64)))
    val pbmt = Option.when(parameter.enableSvpbmt)(Reg(UInt(2)))
    val cache = Option.when(parameter.iCacheBytes != 0)(DitDahA1InstructionCache.instantiate(parameter))
    val request = cache.map(_.io.upstream.request).getOrElse(io.memory.request)
    val response = cache.map(_.io.upstream.response).getOrElse(io.memory.response)
    val fastPmp = parameter.enableTranslation && (wide || fastC)
    val deferPmp = !fastDirect && !wideUncached && parameter.enableTranslation
    val hasRecheck = wide || fastPmp
    val rechecking = if hasRecheck then state === 6.U(stateBits) else false.B
    val translating = if parameter.enableTranslation then state === 5.U(stateBits) else false.B
    val checkingDemand = accepting | translating | rechecking | parcelCheck
    val refillCheck = cache.flatMap(_.io.checkValid).getOrElse(false.B)
    val localRefillCheck = cache.flatMap(_.io.localCheckValid).getOrElse(refillCheck)
    val checkDemand = if wide then !localRefillCheck else checkingDemand
    val demandPrivilege = idleData.?(io.privilege, privilege.getOrElse(3.U(2)))
    val refillPrivilege = head.flatMap(_.privilege).getOrElse(demandPrivilege)
    val refillDebug = head.flatMap(_.debug).getOrElse(debugging)
    val demandAddress = io.translation.map(t => (idleData | translating | parcelCheck).?(t.response.bits.address,
      physicalAddress.get)).getOrElse(idleData.?(idleReqPc, parcelAddress))
    val demandPbmt = if parameter.enableSvpbmt then (idleData | translating | parcelCheck).?(io.translation.get.response.bits.pbmt.get, pbmt.get) else 0.U(2)
    // Non-default memory types take the registered, narrow PMP check.
    // Keep live translation attributes out of the block comparator.
    val secondParcel = activeSecond.getOrElse(false.B)
    val narrowDemand = if wide then rechecking | secondParcel else false.B
    val allowDemand = (demandPbmt =/= 2.U(2)) | (cacheEmpty & io.allowNonIdempotent.getOrElse(true.B))
    val pmpDemandAddress = if deferPmp then physicalAddress.get
      else if fastPmp then
        // A bare reply has the original address. Translated requests
        // use cached execute permission or retry with the saved PA.
        val useParcel = if wide then translating | parcelCheck else parcelCheck
        idleData.?(idleReqPc, useParcel.?(parcelAddress, physicalAddress.get))
      else demandAddress
    val checkedAddress = if wide then narrowDemand.?(demandAddress,
      (demandAddress.asBits.bits(63, bankBits + 2) ## 0.B(bankBits + 2)).asUInt) else demandAddress
    val pmpCheckedAddress = if deferPmp || fastPmp then (if wide then narrowDemand.?(pmpDemandAddress,
      (pmpDemandAddress.asBits.bits(63, bankBits + 2) ## 0.B(bankBits + 2)).asUInt) else pmpDemandAddress) else checkedAddress
    val checkedSize = if wide then narrowDemand.?(narrowSize, (bankBits + 2).U(3)) else demandSize
    val pmpCheckedSize = if deferPmp && parameter.enableC then (!packet.pc.asBits.bit(1)).?(2.U(3), 1.U(3)) else checkedSize
    val pmpPermitted = if parameter.pmpEntries == 0 then true.B else
      val pmp = DitDahA1Pmp.instantiate(parameter)
      pmp.io.state :<= io.pmp.get
      pmp.io.address := cache.map(c => checkDemand.?(pmpCheckedAddress, c.io.checkAddress)).getOrElse(pmpCheckedAddress)
      pmp.io.size := cache.map(c => checkDemand.?(pmpCheckedSize, c.io.checkSize)).getOrElse(pmpCheckedSize)
      pmp.io.pageSize.foreach(_ := 0.U(3))
      pmp.io.write := false.B
      pmp.io.fetch := true.B
      pmp.io.alignedAccess.foreach(_ := false.B)
      pmp.io.executeRead.foreach(_ := false.B)
      pmp.io.atomic := false.B
      pmp.io.management.foreach(_ := false.B)
      pmp.io.privilege := checkDemand.?(demandPrivilege, refillPrivilege)
      pmp.io.allowed
    val permitted = pmpPermitted | (debugging & DitDahA1Memory.debugWindow(parameter, pmpCheckedAddress, checkedSize))
    cache.foreach { c =>
      c.io.clock := io.clock
      c.io.reset := io.reset
      c.io.cancel := cancel
      c.io.invalidate := io.invalidate.get
      val ordinary = if parameter.enableBurstRefill then (c.io.checkSize === 6.U(3)).?(
        DitDahA1Memory.executable(parameter, c.io.checkAddress, 64), DitDahA1Memory.executable(parameter, c.io.checkAddress, 4))
      else DitDahA1Memory.executable(parameter, c.io.checkAddress, 4)
      val narrow = if parameter.enableC then (c.io.checkSize === 1.U(3)).?(DitDahA1Memory.executable(parameter, c.io.checkAddress, 2), ordinary) else ordinary
      val permitted = (pmpPermitted & narrow) | (refillDebug & DitDahA1Memory.debugWindow(parameter, c.io.checkAddress, c.io.checkSize))
      c.io.allowed := (if wide then refillCheck & permitted else permitted)
      io.iCacheMiss.foreach(_ := c.io.miss.get)
      io.memory :<>= c.io.downstream
    }
    val ordinaryDemand = if wide then narrowDemand.?(
      if parameter.enableC then wordSnapshot.?(DitDahA1Memory.executable(parameter, pmpDemandAddress, 4),
        DitDahA1Memory.executable(parameter, pmpDemandAddress, 2))
      else DitDahA1Memory.executable(parameter, pmpDemandAddress, 4),
      DitDahA1Memory.executable(parameter, pmpCheckedAddress, 4 * parameter.fetchWords))
      else if parameter.enableC then wordSnapshot.?(DitDahA1Memory.executable(parameter, pmpDemandAddress, 4),
        DitDahA1Memory.executable(parameter, pmpDemandAddress, 2))
      else DitDahA1Memory.executable(parameter, pmpDemandAddress, 4)
    val debugDemand = debugging & DitDahA1Memory.debugWindow(parameter, pmpCheckedAddress, checkedSize)
    val rawDemandPermitted = if cache.isDefined then (permitted & ordinaryDemand) | debugDemand else permitted
    val translatedDemand = if fastPmp then (idleData | translating | parcelCheck) & io.translation.get.response.bits.translated.get & !debugging else false.B
    val permittedNow = if fastPmp then
      val reply = io.translation.get.response.bits
      val fastAllowed = translatedDemand.?(reply.execAllowed.get,
        (if wide then true.B else !translating) & rawDemandPermitted)
      if wide then
        val fresh = idleData | translating | parcelCheck
        val needsPhysical = reply.translated.get & debugging
        fastAllowed & (!fresh |
          ((demandPbmt === 0.U(2)) & !needsPhysical))
      else fastAllowed
    else rawDemandPermitted
    val demandPermitted = !localRefillCheck & permittedNow
    val localResponseValid = cache.flatMap(_.io.localResponseValid).getOrElse(response.valid)
    val wideCStraddle = if wideC then
      !io.parcelMode.get & cacheOwned & localResponseValid & !second.get &
        !(response.bits.fault | (response.bits.tag =/= head.get.tag)) &
        head.get.pc.asBits.bit(1) & (response.bits.count.get === 1.U(parameter.fetchCountBits)) &
        (response.bits.data.asBits.bits(1, 0) === 3.B(2))
    else false.B
    val localResponseReady = if wide then cacheOwned & (draining.get | wideCStraddle | io.localOutputReady.get) else response.ready
    cache.foreach(_.io.localResponseReady.foreach(_ := localResponseReady))
    cache.foreach(_.io.deferRefill.foreach(_ := !localResponseReady))
    val popped = response.valid & response.ready
    val localPopped = if wide then localResponseValid & localResponseReady else popped
    val room = owners.map(value => (value =/= 2.U(2)) | popped).getOrElse(true.B)
    val localRoom = owners.map(value => (value =/= 2.U(2)) | localPopped).getOrElse(true.B)
    val lineValid = Option.when(wideUncached)(RegInit(false.B))
    val lineBase = Option.when(wideUncached)(Reg(UInt(58)))
    val lineData = Option.when(wideUncached)(Reg(UInt(512)))
    val linePriv = Option.when(wideUncached)(Reg(UInt(2)))
    val lineFetch = Option.when(wideUncached)(RegInit(false.B))
    def selectLineWord(data: Referable[UInt], idx: Referable[UInt])(using Block) =
      (0 until 16).map(w => (idx === w.U(4)).?(data.asBits.bits(32 * w + 31, 32 * w), 0.B(32))).reduce(_ | _).asUInt
    def fillWideLine(data: Referable[UInt], wordIdx: Referable[UInt])(using Block): Unit =
      packet.instruction := selectLineWord(data, wordIdx)
      wideFollowing.foreach { fw =>
        val rem = (4.U(3) - wordIdx.asBits.bits(1, 0).asUInt).asBits.bits(2, 0).asUInt
        wideCount.get := rem
        for i <- 0 until parameter.wideUncachedWords - 1 do
          fw(i) := selectLineWord(data, (wordIdx + (i + 1).U(4)).asBits.bits(3, 0).asUInt)
      }
    val lineBaseAddr = (demandAddress.asBits.bits(63, 6) ## 0.B(6)).asUInt
    def balOr(xs: Seq[Referable[Bool]])(using Block): Referable[Bool] =
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
      cur.head
    val pmpSplitsLine = if wideUncached then io.pmp.map { cfg =>
      val wb = parameter.physicalAddressBits - 2
      balOr((0 until parameter.pmpEntries).map(i => cfg.address.asBits.bits((i + 1) * wb - 1, i * wb + 4) ===
        demandAddress.asBits.bits(parameter.physicalAddressBits - 1, 6)))
    }.getOrElse(false.B) else false.B
    val lineOk = if wideUncached then
      DitDahA1Memory.executable(parameter, lineBaseAddr, 64) & (demandPbmt === 0.U(2)) & !debugging & !pmpSplitsLine
    else false.B
    val cStraddle = if fastC then
      cacheOwned & localResponseValid & !second.get & !(response.bits.fault | (response.bits.tag =/= packet.tag)) &
        packet.pc.asBits.bit(1) & (response.bits.data.asBits.bits(1, 0) === 3.B(2))
    else false.B
    val cacheResponse = if wideC then cacheOwned & response.valid & !wideCStraddle
      else if pipelined then cacheOwned & response.valid
      else if fastC then cacheOwned & response.valid & !cStraddle
      else false.B
    val localCacheResponse = if wideC then cacheOwned & localResponseValid & !wideCStraddle
      else if pipelined then cacheOwned & localResponseValid
      else if fastC then cacheOwned & localResponseValid & !cStraddle
      else false.B
    val fastPageOk = Option.when(fastC)(RegInit(false.B))
    val pmpAnyLocked = if parameter.pmpEntries == 0 then false.B else
      balOr((0 until parameter.pmpEntries).map(i => io.pmp.get.config.asBits.bit(i * 8 + 7)))
    val curPhys = physicalAddress.getOrElse(packet.pc)
    val fastLen = (response.bits.data.asBits.bits(1, 0) === 3.B(2)).?(4.U(12), 2.U(12))
    val samePageOff = (packet.pc.asBits.bits(11, 0).asUInt + fastLen).asBits.bits(11, 0)
    val samePagePc = (packet.pc.asBits.bits(63, 12) ## samePageOff).asUInt
    val samePagePhys = (curPhys.asBits.bits(63, 12) ## samePageOff).asUInt
    val samePageSize = (!samePageOff.bit(1)).?(2.U(3), 1.U(3))
    val samePageCand = fastPageOk.map { ok =>
      (!parameter.enableBranchPrediction).B & ok & !second.get & (packet.pc.asBits.bits(11, 2) =/= 0x3ff.B(10)) &
        (io.privilege === privilege.getOrElse(3.U(2))) &
        (io.virtualMode.getOrElse(false.B) === virtualMode.getOrElse(false.B)) &
        !io.debugMode.getOrElse(false.B)
    }.getOrElse(false.B)
    val localFastSamePageFire = if fastC then
      localCacheResponse & io.localOutputReady.get & !(response.bits.fault | (response.bits.tag =/= packet.tag)) & !killed & samePageCand
    else false.B
    val fastSamePageFire = localFastSamePageFire & !flush & io.output.ready
    val faultResponse = (state === 3.U(stateBits)) & cacheEmpty
    val singleOwner = if wideC then !io.parcelMode.get else false.B
    accepting := (if wide then idle & room & (!singleOwner | cacheEmpty) & !discard & !activeSecond.getOrElse(false.B)
      else idle |
        (if pipelined then io.output.valid & io.output.ready & !io.output.bits.fault
         else if fastC then fastSamePageFire
         else if wideUncached then faultResponse & io.output.ready & !packet.fault & !discard
         else false.B))
    localAccepting := (if wide then idle & localRoom & (!singleOwner | cacheEmpty) & !draining.get & !activeSecond.getOrElse(false.B) else if fastC then idle | localFastSamePageFire else accepting)
    val aligned = if parameter.enableC then !idleReqPc.asBits.bit(0) else idleReqPc.asBits.bits(1, 0) === 0.B(2)
    val localRequestReady = if wide then localAccepting & io.translationLocalReady.map(_ | !aligned).getOrElse(!localRefillCheck)
      else if fastC then (idle & io.translationLocalReady.map(_ | !aligned).getOrElse(true.B)) | localFastSamePageFire
      else accepting & io.translation.map(t => t.request.ready | !aligned).getOrElse(if fastDirect then request.ready else true.B)
    io.request.ready := localRequestReady & !flush
    val localAccepted = if wide || fastC then io.localRequestValid.get & localRequestReady else io.request.valid & localRequestReady
    val accepted = localAccepted & !flush
    io.localOutputValid.foreach(_ := (faultResponse | localCacheResponse) & !draining.getOrElse(killed))
    io.output.valid := (faultResponse | cacheResponse) & !discard
    for field <- Seq("pc", "tag", "instruction", "length", "cause", "tval") do
      io.output.bits.asRecord.field[UInt](field) := packet.asRecord.field[UInt](field)
    io.output.bits.fault := packet.fault
    io.output.bits.guestValue.foreach(_ := packet.guestValue.get)
    io.output.bits.implicitRead.foreach(_ := packet.implicitRead.get)
    io.output.bits.gva.foreach(_ := packet.gva.get)
    io.output.bits.predictedTaken := false.B
    io.output.bits.predictedPc.get := 0.U(64)
    io.output.bits.predictedHistory.get := 0.U(64)
    io.output.bits.rasSp.get := 0.U(4)
    io.output.bits.rasCnt.get := 0.U(5)
    io.output.bits.count.foreach(_ := wideCount.getOrElse(1.U(parameter.frontendFetchCountBits)))
    io.output.bits.following.foreach { words =>
      for i <- 0 until parameter.frontendFetchWords - 1 do
        words(i) := wideFollowing.map(_(i)).getOrElse(0.U(32))
    }
    io.parcelData.foreach(_ := 0.U(32 * parameter.fetchWords))
    if fastDirect then
      when(cacheOwned) {
        val pc = head.map(_.pc).getOrElse(packet.pc)
        val responseTag = head.map(_.tag).getOrElse(packet.tag)
        val failed = response.bits.fault | (response.bits.tag =/= responseTag)
        io.output.bits.pc := pc
        io.output.bits.tag := responseTag
        if wide && !wideC then io.output.bits.length := 4.U(3)
        if fastC || wideC then
          val is32 = response.bits.data.asBits.bits(1, 0) === 3.B(2)
          io.output.bits.instruction := failed.?(0.U(32), activeSecond.get.?(
            (response.bits.data.asBits.bits(15, 0) ## packet.instruction.asBits.bits(15, 0)).asUInt,
            is32.?(response.bits.data.asBits.bits(31, 0).asUInt, (0.B(16) ## response.bits.data.asBits.bits(15, 0)).asUInt)))
          io.output.bits.length := (activeSecond.get | is32).?(4.U(3), 2.U(3))
          io.output.bits.tval := failed.?(if wideC then activeSecond.get.?(parcelAddress, pc) else parcelAddress, 0.U(64))
          io.parcelData.foreach(_ := failed.?(0.U(32 * parameter.fetchWords), response.bits.data))
        else
          io.output.bits.instruction := failed.?(0.U(32), response.bits.data.asBits.bits(31, 0).asUInt)
          io.output.bits.tval := failed.?(pc, 0.U(64))
        io.output.bits.fault := failed
        io.output.bits.cause := failed.?(1.U(64), 0.U(64))
        if wide then {
          io.output.bits.guestValue.foreach(_ := 0.U(62))
          io.output.bits.implicitRead.foreach(_ := false.B)
        }
        io.output.bits.gva.foreach(_ := failed & head.flatMap(_.virtualMode).getOrElse(virtualMode.get))
        io.output.bits.count.foreach(_ := (failed | activeSecond.getOrElse(false.B)).?(1.U(parameter.fetchCountBits), response.bits.count.get))
        io.output.bits.following.foreach { words =>
          for i <- 0 until parameter.fetchWords - 1 do
            words(i) := failed.?(0.U(32), response.bits.data.asBits.bits(32 * (i + 2) - 1, 32 * (i + 1)).asUInt)
        }
      }
    val translated = io.translation.map(t => t.response.valid & !t.response.bits.fault).getOrElse(true.B)
    val localTranslated = if wide || fastC then
      io.translation.map(t => io.translationLocalResponseValid.get & !t.response.bits.fault).getOrElse(true.B)
    else translated
    val lineHit = if wideUncached then
      lineValid.get & (demandAddress.asBits.bits(63, 6).asUInt === lineBase.get) &
        (demandPrivilege === linePriv.get) & demandPermitted & translated & !debugging & (demandPbmt === 0.U(2))
    else false.B
    val direct = ((if wide then accepted else if fastC then idle & accepted else io.request.valid & accepting) & aligned) |
      (if parameter.enableTranslation && !wide then translating & !discard else false.B)
    val localDirect = if wide then (localAccepted & aligned)
      else if fastC then ((idle & io.localRequestValid.get & localRequestReady & aligned) | (if parameter.enableTranslation then translating & !killed else false.B))
      else direct
    val prepared = state === 1.U(stateBits)
    val reqOffered = RegInit(false.B)
    val newDemand = if fastDirect then direct & !flush & demandPermitted & translated & allowDemand
      else if wideUncached then direct & !flush & demandPermitted & translated & allowDemand & !lineHit
      else false.B
    val localNewDemand = if (wide && pipelined) || fastC then localDirect & demandPermitted & localTranslated & allowDemand else newDemand
    val retry = if wide then rechecking & demandPermitted else false.B
    val preparedDemand = prepared & (reqOffered | ((if deferPmp then demandPermitted else true.B) & allowDemand & !killed & !flush))
    val localRequestValidToCache = if wide then (prepared | retry | localNewDemand) & localRoom & !draining.get & allowDemand
      else if fastC then preparedDemand | localNewDemand | (localFastSamePageFire & io.localRequestValid.get)
      else preparedDemand | newDemand
    request.valid := (if wide then localRequestValidToCache & !flush else localRequestValidToCache)
    if wide then
      // A probe may read the arrays but cannot allocate a cache owner.
      val probe = prepared | rechecking | (idle & io.localRequestValid.get)
      cache.get.io.probe.get := probe
      DitDahA1Formal.safety(parameter):
        DitDahA1Formal.assertActive(!request.valid | probe,
          "fetch_request_has_probe")
        DitDahA1Formal.assertActive(!request.valid |
          (demandPbmt === 0.U(2)) | (!idle & !wholeBlock.get & allowDemand),
          "fetch_typed_request_checked")
    when(state === 0.U(stateBits)) { reqOffered := false.B }
    when(request.valid & !request.ready & !flush) { reqOffered := true.B }
    when(request.valid & request.ready) { reqOffered := false.B }
    val directOrWide = fastDirect || wideUncached
    // A way can span several pages. Only the offset comes from the PC.
    val probeAddress = if wide && parameter.enableTranslation then
      val page = io.translation.get.response.bits.address.asBits.bits(63, 12)
      (page ## idleReqPc.asBits.bits(11, 0)).asUInt
    else io.request.bits.pc
    request.bits.address := (if wide && pipelined then
      idleData.?(probeAddress, physicalAddress.getOrElse(parcelAddress))
      else if wideUncached then (newDemand.?(lineOk, lineFetch.get)).?(lineBaseAddr, demandAddress)
      else if fastC then localFastSamePageFire.?(samePagePhys, demandAddress)
      else if fastDirect then demandAddress else physicalAddress.getOrElse(parcelAddress))
    request.bits.data := 0.U(64)
    request.bits.size := (if wide then (!narrowDemand & (idleData | translating).?(true.B, wholeBlock.get)).?((bankBits + 2).U(3), narrowSize)
      else if wideUncached then (newDemand.?(lineOk, lineFetch.get)).?(6.U(3), 2.U(3))
      else if fastC then localFastSamePageFire.?(samePageSize, demandSize)
      else demandSize)
    request.bits.mask := 0.U(8)
    request.bits.tag := (if fastC then (idleData | localFastSamePageFire).?(io.request.bits.tag, packet.tag)
      else if directOrWide then idleData.?(io.request.bits.tag, packet.tag) else packet.tag)
    request.bits.fetch := true.B
    request.bits.privileged := (if fastC && parameter.enableUserMode then
      (idleData | localFastSamePageFire).?(io.privilege, privilege.get) =/= 0.U(2)
      else if directOrWide && parameter.enableUserMode then
        idleData.?(io.privilege, privilege.get) =/= 0.U(2)
      else privilege.map(_ =/= 0.U(2)).getOrElse(true.B))
    request.bits.write := false.B
    request.bits.atomic := false.B
    request.bits.atomicOperation := 0.U(5)
    request.bits.cacheOperation := 0.U(2)
    request.bits.scEligible := false.B
    request.bits.wide.foreach(_ := false.B)
    request.bits.refillSize := 0.U(3)
    request.bits.pbmt.foreach(_ := (if fastC then localFastSamePageFire.?(0.U(2), demandPbmt) else demandPbmt))
    request.bits.debug.foreach(_ := (if fastC then localFastSamePageFire.?(false.B, debugging) else if directOrWide then debugging else debugOrigin.get))
    response.ready := cacheOwned & (if wideC then discard | wideCStraddle | io.output.ready else if pipelined then discard | io.output.ready else if fastC then discard | cStraddle | io.output.ready else true.B)
    val enqueued = if wide then localRequestValidToCache & !flush & cache.map(_.io.localRequestReady.get).getOrElse(request.ready)
      else request.valid & request.ready
    val dropped = cache.flatMap(_.io.discardedPending).getOrElse(false.B)
    val remainingOwners = owners.map(count =>
      (count - popped.asBits.asUInt - dropped.asBits.asUInt).asBits.bits(1, 0).asUInt)
    owners.foreach { count =>
      val next = Wire(new FetchOwner(parameter))
      next.pc := idleData.?(io.request.bits.pc, packet.pc)
      next.tag := request.bits.tag
      next.privilege.foreach(_ := demandPrivilege)
      next.virtualMode.foreach(_ := idleData.?(io.virtualMode.get, virtualMode.get))
      next.debug.foreach(_ := debugging)
      when(popped) { head.get :<= tail.get }
      when(enqueued) {
        when(cacheEmpty | (localPopped & (count === 1.U(2)))) { head.get :<= next }
          .otherwise { tail.get :<= next }
      }
      count := (remainingOwners.get + enqueued.asBits.asUInt).asBits.bits(1, 0).asUInt
    }
    io.translation.foreach { t =>
      t.request.valid := (((if wide then localAccepting & io.localRequestValid.get else if fastC then idle & io.localRequestValid.get else accepting & io.request.valid) & aligned) | (parcelCheck & !killed)) & !flush
      t.request.bits.address := idleData.?(idleReqPc, parcelAddress)
      t.request.bits.privilege := idleData.?(io.privilege, privilege.getOrElse(3.U(2)))
      t.request.bits.virtualMode.foreach(_ := idleData.?(io.virtualMode.get, virtualMode.get))
      t.request.bits.fetch := true.B
      t.request.bits.executeRead.foreach(_ := false.B)
      t.request.bits.write := false.B
      t.request.bits.atomic := false.B
      t.request.bits.management.foreach(_ := false.B)
      t.response.ready := (if wide then (translating | (accepted & aligned) | (parcelCheck & !killed & !flush)) &
        (discard | (!refillCheck & (allowDemand | t.response.bits.fault)))
      else if fastC then (translating | (((idle & io.localRequestValid.get & aligned) | (parcelCheck & !killed)) & !flush)) &
        (allowDemand | t.response.bits.fault | flush | (translating & killed))
      else (translating | (((accepting & io.request.valid & aligned) | (parcelCheck & !killed)) & !flush)) &
        (allowDemand | t.response.bits.fault | flush | (translating & killed)))
      when(parcelCheck & t.request.valid & t.request.ready) { state := 5.U(stateBits) }
    }
    if hasRecheck then
      when(rechecking & !refillCheck) {
        state := 1.U(stateBits)
        when(!demandPermitted) {
          if parameter.enableC then packet.instruction := 0.U(32)
          packet.fault := true.B
          packet.cause := 1.U(64)
          packet.tval := (if parameter.enableC then parcelAddress else packet.pc)
          packet.gva.foreach(_ := virtualMode.get)
          state := 3.U(stateBits)
        }
        when(killed | flush) { state := 0.U(stateBits); if fastC then second.foreach(_ := false.B) }
      }
    if parameter.enableC && !parameter.enableTranslation then
      when(parcelCheck) {
        state := 1.U(stateBits)
        when(!demandPermitted) { packet.instruction := 0.U(32); packet.fault := true.B; packet.cause := 1.U(64); packet.tval := parcelAddress; packet.gva.foreach(_ := virtualMode.get); state := 3.U(stateBits) }
        when(killed | flush) { state := 0.U(stateBits); if fastC then second.foreach(_ := false.B) }
      }
    if parameter.enableC && parameter.enableTranslation then
      when(parcelCheck & (killed | flush)) { state := 0.U(stateBits); if fastC then second.foreach(_ := false.B) }
    when(enqueued) { state := (if wide then 0 else 2).U(stateBits) }
    if wideC then
      when(popped) {
        when(second.get) { second.get := false.B }
        when(wideCStraddle & !discard) {
          packet.pc := head.get.pc
          packet.tag := head.get.tag
          packet.instruction := (0.B(16) ## response.bits.data.asBits.bits(15, 0)).asUInt
          packet.length := 4.U(3)
          packet.fault := false.B
          packet.cause := 0.U(64)
          packet.tval := 0.U(64)
          packet.guestValue.foreach(_ := 0.U(62))
          packet.implicitRead.foreach(_ := false.B)
          packet.gva.foreach(_ := false.B)
          privilege.foreach(_ := head.get.privilege.get)
          virtualMode.foreach(_ := head.get.virtualMode.get)
          debugOrigin.foreach(_ := head.get.debug.get)
          killed := false.B
          second.get := true.B
          wholeBlock.get := false.B
          state := 4.U(stateBits)
        }
      }
    if !wide then when(popped) {
      if fastC then
        state := 0.U(stateBits)
        when(second.get) { second.get := false.B }
        when(cStraddle & !killed & !flush) {
          packet.instruction := (0.B(16) ## response.bits.data.asBits.bits(15, 0)).asUInt
          packet.length := 4.U(3)
          second.get := true.B
          state := 4.U(stateBits)
        }
      else if parameter.enableC then
        val fault = response.bits.fault | (response.bits.tag =/= packet.tag)
        packet.instruction := second.get.?(response.bits.data.asBits.bits(15, 0) ## packet.instruction.asBits.bits(15, 0),
          (wordSnapshot & (response.bits.data.asBits.bits(1, 0) === 3.B(2))).?(response.bits.data.asBits.bits(31, 0), 0.B(16) ## response.bits.data.asBits.bits(15, 0))).asUInt
        packet.fault := fault
        packet.cause := fault.?(1.U(64), 0.U(64))
        packet.tval := fault.?(parcelAddress, 0.U(64))
        packet.gva.foreach(_ := fault & virtualMode.get)
        state := 3.U(stateBits)
        when(!second.get & !fault & (response.bits.data.asBits.bits(1, 0) === 3.B(2))) {
          second.get := !wordSnapshot
          packet.length := 4.U(3)
          when(!wordSnapshot) { state := 4.U(stateBits) }
        }
        when(fault) { packet.instruction := 0.U(32) }
        when(killed | flush) { state := 0.U(stateBits) }
      else
        state := (if cached then 0 else 3).U(stateBits)
        if !cached then
          val tagMismatch = response.bits.tag =/= packet.tag
          val retryLine = lineFetch.getOrElse(false.B) & response.bits.fault & !tagMismatch
          val fault = (response.bits.fault & !retryLine) | tagMismatch
          packet.instruction := fault.?(0.U(32), response.bits.data.asBits.bits(31, 0).asUInt)
          if wideUncached then
            lineFetch.get := false.B
            when(discard) { state := 0.U(stateBits) }
            when(retryLine & !discard) { state := 1.U(stateBits) }
            when(lineFetch.get & !response.bits.fault & !tagMismatch & !discard) {
              lineValid.get := true.B
              lineBase.get := physicalAddress.getOrElse(packet.pc).asBits.bits(63, 6).asUInt
              lineData.get := io.fetchLine.get
              linePriv.get := privilege.getOrElse(3.U(2))
              fillWideLine(io.fetchLine.get, packet.pc.asBits.bits(5, 2).asUInt)
            }
          packet.fault := fault
          packet.cause := fault.?(1.U(64), 0.U(64))
          packet.tval := fault.?(packet.pc, 0.U(64))
          packet.gva.foreach(_ := fault & virtualMode.get)
    }
    if wideUncached then when(io.invalidate.get) { lineValid.get := false.B }
    when(flush & (state =/= 0.U(stateBits))) { killed := true.B }
    when(flush) {
      fastPageOk.foreach(_ := false.B)
      if fastC then second.foreach(_ := false.B)
    }
    if !wide then when(prepared & !reqOffered & (killed | flush)) { state := 0.U(stateBits); if fastC then second.foreach(_ := false.B) }
    if deferPmp then
      when(prepared & !reqOffered & !killed & !flush & !demandPermitted) {
        if parameter.enableC then packet.instruction := 0.U(32)
        packet.fault := true.B
        packet.cause := 1.U(64)
        packet.tval := parcelAddress
        packet.gva.foreach(_ := virtualMode.get)
        state := 3.U(stateBits)
      }
    when(faultResponse & (discard | io.output.ready)) { state := 0.U(stateBits); second.foreach(_ := false.B) }
    when(accepted) {
      privilege.foreach(_ := io.privilege)
      virtualMode.foreach(_ := io.virtualMode.get)
      debugOrigin.foreach(_ := io.debugMode.get)
      packet.pc := idleReqPc
      packet.tag := io.request.bits.tag
      packet.instruction := 0.U(32)
      packet.length := (if parameter.enableC then 2 else 4).U(3)
      packet.fault := false.B
      packet.cause := 0.U(64)
      packet.tval := 0.U(64)
      packet.guestValue.foreach(_ := 0.U(62))
      packet.implicitRead.foreach(_ := false.B)
      packet.gva.foreach(_ := false.B)
      killed := false.B
      second.foreach(_ := false.B)
      wholeBlock.foreach(_ := true.B)
      lineFetch.foreach(_ := false.B)
      wideCount.foreach(_ := 1.U(parameter.frontendFetchCountBits))
      state := (if parameter.enableTranslation then 5.U(stateBits)
        else if fastDirect && !wide then enqueued.?(2.U(stateBits), 1.U(stateBits))
        else 1.U(stateBits))
      if fastC then
        when(fastSamePageFire) {
          packet.pc := samePagePc
          physicalAddress.foreach(_ := samePagePhys)
          state := enqueued.?(2.U(stateBits), 1.U(stateBits))
        }.otherwise {
          fastPageOk.foreach(_ := false.B)
          if !parameter.enableTranslation then
            val pageBase = (demandAddress.asBits.bits(63, 12) ## 0.B(12)).asUInt
            when(enqueued) {
              fastPageOk.foreach(_ := (demandPrivilege === 3.U(2)) & !pmpAnyLocked & !debugging &
                DitDahA1Memory.executable(parameter, pageBase, 4096))
            }
        }
      if wide && !parameter.enableTranslation then when(enqueued) { state := 0.U(stateBits) }
      if wideUncached && !parameter.enableTranslation then
        when(aligned & demandPermitted) {
          when(lineHit) {
            fillWideLine(lineData.get, demandAddress.asBits.bits(5, 2).asUInt)
            state := 3.U(stateBits)
          }.otherwise {
            lineFetch.get := lineOk
            state := enqueued.?(2.U(stateBits), 1.U(stateBits))
          }
        }
      if !parameter.enableTranslation && (parameter.pmpEntries != 0 || cache.isDefined) then
        when(!demandPermitted) {
          if wide then
            wholeBlock.get := false.B
            state := 6.U(stateBits)
          else
            packet.fault := true.B
            packet.cause := 1.U(64)
            packet.tval := idleReqPc
            packet.gva.foreach(_ := io.virtualMode.get)
            state := 3.U(stateBits)
        }
      when(!aligned) {
        packet.fault := true.B
        packet.cause := 0.U(64)
        packet.tval := idleReqPc
        packet.gva.foreach(_ := io.virtualMode.get)
        state := 3.U(stateBits)
      }
    }
    io.translation.foreach { t =>
      when(t.response.valid & t.response.ready) {
        pbmt.foreach(_ := t.response.bits.pbmt.get)
        wholeBlock.foreach(value => when(t.response.bits.pbmt.getOrElse(0.U(2)) =/= 0.U(2)) { value := false.B })
        val va = idleData.?(idleReqPc, parcelAddress)
        physicalAddress.get := t.response.bits.address
        packet.fault := t.response.bits.fault
        packet.cause := t.response.bits.fault.?(t.response.bits.cause, 0.U(64))
        packet.tval := t.response.bits.fault.?(va, 0.U(64))
        packet.guestValue.foreach(_ := t.response.bits.fault.?(t.response.bits.guestValue.get, 0.U(62)))
        packet.implicitRead.foreach(_ := t.response.bits.fault & t.response.bits.implicitRead.get)
        packet.gva.foreach(_ := idleData.?(io.virtualMode.get, virtualMode.get) & (t.response.bits.fault | (if deferPmp then false.B else !demandPermitted)))
        if parameter.enableC then when(t.response.bits.fault | (if deferPmp then false.B else (!demandPermitted & !(if fastPmp then translatedDemand | translating else false.B)))) { packet.instruction := 0.U(32) }
        state := enqueued.?((if wide then 0 else 2).U(stateBits), 1.U(stateBits))
        if wideUncached then
          when(!t.response.bits.fault & demandPermitted) {
            when(lineHit) {
              fillWideLine(lineData.get, demandAddress.asBits.bits(5, 2).asUInt)
              state := 3.U(stateBits)
            }.otherwise {
              lineFetch.get := lineOk
            }
          }
        if !deferPmp then
          when(!t.response.bits.fault & !demandPermitted) {
            if wide then
              wholeBlock.get := false.B
              state := 6.U(stateBits)
            else if fastPmp then
              when(translatedDemand | translating) {
                state := 6.U(stateBits)
              }.otherwise {
                packet.fault := true.B
                packet.cause := 1.U(64)
                packet.tval := va
                state := 3.U(stateBits)
              }
            else
              packet.fault := true.B
              packet.cause := 1.U(64)
              packet.tval := va
              state := 3.U(stateBits)
          }
        if fastC then
          val pageBase = (t.response.bits.address.asBits.bits(63, 12) ## 0.B(12)).asUInt
          val barePageOk = (demandPrivilege === 3.U(2)) & !pmpAnyLocked & !debugging &
            (t.response.bits.pbmt.getOrElse(0.U(2)) === 0.U(2)) &
            DitDahA1Memory.executable(parameter, pageBase, 4096)
          val pagedPageOk = t.response.bits.execAllowed.get & !debugging &
            (t.response.bits.pbmt.getOrElse(0.U(2)) === 0.U(2))
          fastPageOk.foreach(_ := enqueued & !second.get & !t.response.bits.fault &
            t.response.bits.translated.get.?(pagedPageOk, barePageOk))
        when(t.response.bits.fault | (if wide then discard else (!accepting & killed) | flush)) { state := 3.U(stateBits) }
      }
    }
    draining.foreach { active =>
      val waitTranslation = translating & !io.translation.map(t => t.response.valid & t.response.ready).getOrElse(false.B)
      when(discard) {
        active := (remainingOwners.get =/= 0.U(2)) | waitTranslation
        second.foreach(_ := false.B)
        when(!waitTranslation) { state := 0.U(stateBits) }
      }
    }

    DitDahA1CoreFormal.fetch(parameter, io, allowDemand, demandPbmt, cacheEmpty, stateBits, state, enqueued, popped, flush, packet, second, samePageCand)
