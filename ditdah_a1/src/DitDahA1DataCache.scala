// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1DataCacheIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val earlyLoad = Option.when(parameter.enableEarlyLoad)(Flipped(new EarlyLoadPort))
  val viptHint = Option.when(parameter.enableViptFast)(Flipped(new ViptHintPort))
  val snoopAlert = Option.when(parameter.storeBufferEntries > 0)(Aligned(new SnoopAlertPort))
  val writeEvent = Option.when(parameter.enableA && parameter.dCacheWriteback && !parameter.clusterInterconnect)(Aligned(new MemoryWriteEvent(parameter)))
  val reservationWatch = Option.when(parameter.enableA && parameter.clusterInterconnect)(Aligned(new ReservationWatchPort))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val upstream = Flipped(new MemoryPort(parameter))
  val downstream = Aligned(new MemoryPort(parameter))
  val wb = Option.when(parameter.hasWritebackBuffer)(Aligned(new WritebackBurstPort))
  val probe = Flipped(new CacheProbePort(parameter))
  val idle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))
  val miss = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Aligned(Bool()))

class DataCacheContext(parameter: DitDahA1Parameter) extends Bundle:
  private val wayBits = if parameter.dCacheWays <= 1 then 1 else Integer.numberOfTrailingZeros(parameter.dCacheWays)
  val way = Option.when(parameter.dCacheWays > 1)(Aligned(UInt(wayBits)))
  val request = Aligned(new MemoryRequest(parameter))
  val fault = Aligned(Bool())
  val invalidated = Aligned(Bool())
  val sameTag = Aligned(Bool())
  val expanded = Aligned(Bool())
  val pendingReq = Option.when(parameter.dCacheMshrs > 1)(Aligned(Bool()))
  val storeHit = Option.when(parameter.dCacheMshrs > 1)(Aligned(Bool()))
  val acquiring = Option.when(parameter.dCacheMshrs > 1 && parameter.dCacheWriteback)(Aligned(Bool()))
  val storedDirty = Option.when(parameter.dCacheMshrs > 1 && parameter.dCacheWriteback)(Aligned(UInt(8)))
  val writeAlloc = Option.when(parameter.dCacheMshrs > 1 && parameter.dCacheWriteAllocate && parameter.dCacheWriteback)(Aligned(Bool()))
  val data = Option.when(parameter.enableDataBurstRefill || parameter.dCacheMshrs > 1)(Aligned(UInt(64)))
  val line = Option.when(parameter.enableDataBurstRefill)(Aligned(Bool()))
  val beat = Option.when(parameter.enableDataBurstRefill)(Aligned(UInt(3)))
  val draining = Option.when(parameter.enableDataBurstRefill)(Aligned(Bool()))
  val releasing = Option.when(parameter.dCacheWriteback)(Aligned(Bool()))
  val releaseRetries = Option.when(parameter.dCacheWriteback)(Aligned(UInt(2)))
  val victim = Option.when(parameter.dCacheWriteback)(Aligned(UInt(64)))

class DitDahA1DataCacheProbe(parameter: DitDahA1Parameter) extends DVBundle[DitDahA1Parameter, DitDahA1Layers](parameter):
  private def dv = layers("DV")
  val sampleValid = ProbeRead(Bool(), dv)
  val sampleAddress = ProbeRead(UInt(64), dv)
  val sampleData = ProbeRead(UInt(64), dv)
  val sampleSize = ProbeRead(UInt(3), dv)
  val sampleTag = ProbeRead(UInt(8), dv)

@generator
object DitDahA1DataCache extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1DataCacheIO, DitDahA1DataCacheProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1DataCache"
  private def buildHitRaw(hitWord: Referable[UInt], hitOff: Referable[Bits])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val wrBytes = (0 until 8).map(b => hitWord.asBits.bits(8 * b + 7, 8 * b))
    val hb0_01 = hitOff.bit(0).?(wrBytes(1), wrBytes(0))
    val hb0_23 = hitOff.bit(0).?(wrBytes(3), wrBytes(2))
    val hb0_45 = hitOff.bit(0).?(wrBytes(5), wrBytes(4))
    val hb0_67 = hitOff.bit(0).?(wrBytes(7), wrBytes(6))
    val hb0_03 = hitOff.bit(1).?(hb0_23, hb0_01)
    val hb0_47 = hitOff.bit(1).?(hb0_67, hb0_45)
    val hb0 = hitOff.bit(2).?(hb0_47, hb0_03)
    val hb1_01 = hitOff.bit(1).?(wrBytes(3), wrBytes(1))
    val hb1_23 = hitOff.bit(1).?(wrBytes(7), wrBytes(5))
    val hb1 = hitOff.bit(2).?(hb1_23, hb1_01)
    val hb2 = hitOff.bit(2).?(wrBytes(6), wrBytes(2))
    val hb3 = hitOff.bit(2).?(wrBytes(7), wrBytes(3))
    (wrBytes(7) ## wrBytes(6) ## wrBytes(5) ## wrBytes(4) ## hb3 ## hb2 ## hb1 ## hb0).asUInt

  private def buildDropSetMask(dropIndex: Referable[UInt], dLen: Referable[UInt], indexBits: Int, wayWords: Int, ways: Int)
    (using Arena, Context, Block, InstanceContext): Referable[Bits] =
    val setMask = (0 until 8).map { k =>
      val idx = (dropIndex + k.U(indexBits)).asBits.bits(indexBits - 1, 0)
      val m = (255.U(wayWords) << (idx ## 0.B(3)).asUInt).asBits.bits(wayWords - 1, 0)
      (k.U(3) <= dLen).?(m, 0.B(wayWords))
    }.reduce(_ | _)
    Seq.fill(ways)(setMask).reduce(_ ## _)

  private def computeChosenWay(
    ways: Int, wayBits: Int, index: Referable[UInt],
    wayPresent: Seq[Referable[Bool]], wayMatches: Seq[Referable[Bool]],
    lru: Option[Referable[Bits]], plru: Option[Seq[Referable[Bits]]]
  )(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val victimWay: Referable[UInt] = if ways == 2 then
      (!wayPresent(0)).?(0.U(1), (!wayPresent(1)).?(1.U(1), (lru.get.asUInt >> index).asBits.bit(0).?(1.U(1), 0.U(1))))
    else
      val b0 = (plru.get(0).asUInt >> index).asBits.bit(0)
      val b1 = (plru.get(1).asUInt >> index).asBits.bit(0)
      val b2 = (plru.get(2).asUInt >> index).asBits.bit(0)
      val plruWay = (!b0).?((!b1).?(0.U(2), 1.U(2)), (!b2).?(2.U(2), 3.U(2)))
      val invLo = !wayPresent(0) | !wayPresent(1)
      val invAny = invLo | !wayPresent(2) | !wayPresent(3)
      val invWay = invLo.?((!wayPresent(0)).?(0.U(2), 1.U(2)), (!wayPresent(2)).?(2.U(2), 3.U(2)))
      invAny.?(invWay, plruWay)
    if ways == 4 then
      val hitLo = wayMatches(0) | wayMatches(1)
      val hitAny = hitLo | wayMatches(2) | wayMatches(3)
      val hitWay = hitLo.?(wayMatches(0).?(0.U(2), 1.U(2)), wayMatches(2).?(2.U(2), 3.U(2)))
      hitAny.?(hitWay, victimWay)
    else
      (0 until ways).reverse.foldLeft[Referable[UInt]](victimWay) { (acc, w) =>
        wayMatches(w).?(w.U(wayBits), acc)
      }

  private def driveDownstreamRequest(
    parameter: DitDahA1Parameter,
    req: Ref[MemoryRequest],
    transmit: Referable[MemoryRequest],
    transmitWriteAlloc: Referable[Bool],
    transmitExpanded: Referable[Bool],
    transmitLine: Referable[Bool],
    transmitAcquiring: Referable[Bool],
    transmitRelease: Referable[Bool],
    transmitFault: Referable[Bool],
    transmitVictim: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): Unit =
    req :<= transmit
    when(transmitWriteAlloc & !transmitRelease) {
      req.write := false.B; req.data := 0.U(64); req.mask := 0.U(8); req.cacheOperation := 0.U(2)
    }
    when(transmitExpanded | transmitLine) {
      req.address := (transmit.address.asBits.bits(63, 3) ## 0.B(3)).asUInt
      req.size := 3.U(3); req.refillSize := 3.U(3)
    }
    when(transmitLine) {
      req.address := (transmit.address.asBits.bits(63, 6) ## 0.B(6)).asUInt
      req.size := 6.U(3); req.refillSize := 6.U(3)
    }
    if parameter.dCacheWriteback then
      when(transmitAcquiring & !transmitRelease & !transmitWriteAlloc) {
        req.cacheOperation := 1.U(2); req.refillSize := 0.U(3)
      }
      when(transmitRelease) {
        req.debug.foreach(_ := false.B); req.cacheOperation := 2.U(2); req.address := transmitVictim
        req.data := 0.U(64); req.mask := 0.U(8); req.size := 3.U(3)
        req.write := false.B; req.fetch := false.B; req.atomic := false.B
        req.atomicOperation := 0.U(5); req.scEligible := false.B; req.refillSize := 0.U(3)
        req.pbmt.foreach(_ := 0.U(2))
      }
    when(transmitFault) { req.refillSize := 0.U(3) }

  private def buildWritebackBuffer(
    parameter: DitDahA1Parameter,
    ways: Int,
    wbPort: Referable[WritebackBurstPort],
    wv: Seq[Reg[Bool]],
    wa: Seq[Reg[UInt]],
    wd: Seq[Seq[Reg[UInt]]],
    wm: Seq[Seq[Reg[UInt]]],
    wh: Reg[UInt],
    wt: Reg[UInt],
    wc: Reg[UInt],
    wif: Reg[Bool],
    wret: Reg[UInt],
    cs: Reg[UInt],
    cw: Reg[UInt],
    cc: Reg[Bool],
    ccw: Reg[UInt],
    wbbFull: Referable[Bool],
    wbbCopyFinish: Referable[Bool],
    wbbSkipCopy: Wire[Bool],
    state: Reg[UInt],
    sameTag: Reg[Bool],
    invalidated: Reg[Bool],
    fault: Reg[Bool],
    dirtyLines: Referable[Bits],
    valid: Referable[Bits],
    lineIndex: Referable[UInt],
    index: Referable[UInt],
    selectedWay: Referable[UInt],
    victim: Referable[UInt],
    wordRead: Referable[UInt],
    dirtyRead: Referable[UInt],
    commitActive: Referable[Bool],
    probeActive: Referable[Bool],
    probeReqValid: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val headValid = (wh === 0.U(1)).?(wv(0), wv(1))
    val headAddr = (wh === 0.U(1)).?(wa(0), wa(1))
    val headData = (0 until 8).reverse.map(i => (wh === 0.U(1)).?(wd(0)(i).asBits, wd(1)(i).asBits)).reduce(_ ## _).asUInt
    val headMask = (0 until 8).reverse.map(i => (wh === 0.U(1)).?(wm(0)(i).asBits, wm(1)(i).asBits)).reduce(_ ## _).asUInt
    wbPort.request.valid := headValid & !wif
    wbPort.request.bits.address := (0.B(64 - parameter.physicalAddressBits) ## headAddr.asBits ## 0.B(6)).asUInt
    wbPort.request.bits.data := headData
    wbPort.request.bits.mask := headMask
    wbPort.response.ready := wif
    val wbReqFire = wbPort.request.valid & wbPort.request.ready
    val wbRespFire = wbPort.response.valid & wbPort.response.ready
    val wbRetryNow = wbRespFire & wbPort.response.bits & (wret =/= 2.U(2))
    val wbbPop = wbRespFire & !wbRetryNow
    when(wbReqFire) { wif := true.B }
    when(wbRespFire) {
      wif := false.B
      when(wbRetryNow) { wret := (wret + 1.U(2)).asBits.bits(1, 0).asUInt }
      when(wbbPop) {
        wret := 0.U(2)
        wh := (~wh.asBits).asUInt
        when(wh === 0.U(1)) { wv(0) := false.B }.otherwise { wv(1) := false.B }
      }
    }
    val curVictimDirty = (dirtyLines.asUInt >> lineIndex).asBits.bit(0)
    val wbbCopyStart = (state === 6.U(3)) & (cs === 0.U(2)) & !wbbFull & !commitActive & !probeActive & !probeReqValid
    wbbSkipCopy := wbbCopyStart & !curVictimDirty
    when(wbbCopyStart) {
      when(curVictimDirty) {
        cs := 1.U(2)
        cw := 0.U(3)
        cc := false.B
      }.otherwise {
        sameTag := false.B
        invalidated := false.B
        fault := false.B
        state := 2.U(3)
      }
    }
    when(cs === 1.U(2)) {
      cc := true.B
      ccw := cw
      when(cw === 7.U(3)) { cs := 2.U(2) }
        .otherwise { cw := (cw + 1.U(3)).asBits.bits(2, 0).asUInt }
    }
    val capSector = if ways == 1 then (index.asBits ## ccw.asBits).asUInt else (selectedWay.asBits ## index.asBits ## ccw.asBits).asUInt
    val capValid = (valid.asUInt >> capSector).asBits.bit(0)
    val capDirty = capValid.?(dirtyRead, 0.U(8))
    when(cc) {
      for slot <- 0 until 2 do
        when(wt === slot.U(1)) {
          for w <- 0 until 8 do
            when(ccw === w.U(3)) {
              wd(slot)(w) := wordRead
              wm(slot)(w) := capDirty
            }
        }
    }
    when(wbbCopyFinish) {
      for slot <- 0 until 2 do
        when(wt === slot.U(1)) {
          wv(slot) := true.B
          wa(slot) := victim.asBits.bits(parameter.physicalAddressBits - 1, 6).asUInt
        }
      wt := (~wt.asBits).asUInt
      cs := 0.U(2)
      cc := false.B
      sameTag := false.B
      invalidated := false.B
      fault := false.B
      state := 2.U(3)
    }
    when(wbbCopyFinish & !wbbPop) { wc := (wc + 1.U(2)).asBits.bits(1, 0).asUInt }
    when(!wbbCopyFinish & wbbPop) { wc := (wc - 1.U(2)).asBits.bits(1, 0).asUInt }

  private def buildMultiMshr(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1DataCacheIO],
    indexBits: Int,
    tagBits: Int,
    concurrent: Boolean,
    singleHartWriteback: Boolean,
    numParked: Int,
    state: Reg[UInt],
    request: Reg[MemoryRequest],
    data: Reg[UInt],
    fault: Reg[Bool],
    valid: Referable[Bits],
    invalidated: Reg[Bool],
    sameTag: Reg[Bool],
    storeHit: Reg[Bool],
    expanded: Reg[Bool],
    way: Option[Reg[UInt]],
    acquiring: Option[Reg[Bool]],
    releasing: Option[Reg[Bool]],
    releaseRetries: Option[Reg[UInt]],
    victim: Option[Reg[UInt]],
    storedDirty: Option[Reg[UInt]],
    writeAlloc: Option[Reg[Bool]],
    line: Option[Reg[Bool]],
    beat: Option[Reg[UInt]],
    parked: Seq[Reg[DataCacheContext]],
    parkedValid: Seq[Reg[Bool]],
    anyParkedValid: Referable[Bool],
    replayValid: Option[Reg[Bool]],
    replayReq: Option[Reg[MemoryRequest]],
    replayFire: Wire[Bool],
    offered: Reg[Bool],
    offerTag: Reg[UInt],
    poisoned: Reg[Bool],
    earlyPending: Option[Reg[Bool]],
    earlyWordValid: Option[Reg[Bool]],
    earlyLineIdx: Option[Reg[UInt]],
    earlyFire: Wire[Bool],
    index: Referable[UInt],
    invalidateIndex: Referable[UInt],
    mshrInvalidating: Referable[Bool],
    invalidating: Referable[Bool],
    collision: Referable[Bool],
    waiting: Referable[Bool],
    offerBlocksResp: Referable[Bool],
    offerBlocksActive: Referable[Bool],
    currentMatch: Referable[Bool],
    capture: Referable[Bool],
    reading: Referable[Bool],
    responding: Referable[Bool],
    eligible: Referable[Bool],
    cacheable: Referable[Bool],
    hitResponse: Referable[Bool],
    pipeMiss: Referable[Bool],
    commitActive: Referable[Bool],
    commitConflict: Referable[Bool],
    storeSameWord: Referable[Bool],
    probeActive: Referable[Bool],
    upWbbBlock: Referable[Bool],
    replayWbbBlock: Referable[Bool],
    wbbEmpty: Referable[Bool],
    wbbCopyBusy: Referable[Bool],
    tagReads: Seq[Referable[UInt]],
    wordReads: Seq[Referable[UInt]],
    parkWire: Wire[Bool],
    switchWire: Wire[Bool],
    restoreWire: Wire[Bool],
    matchSelWires: Seq[Wire[Bool]],
    firstSelWires: Seq[Wire[Bool]],
    normalUpReadyWire: Wire[Bool],
    viptUsePort: Referable[Bool],
    viptHitNow: Referable[Bool],
    earlyRespBusy: Referable[Bool],
    activeComplete: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val up = io.upstream
    val down = io.downstream
    val extraIndices = (0 until numParked).map(p => parked(p).request.address.asBits.bits(indexBits + 5, 6).asUInt)
    val extraCollisions = (0 until numParked).map(p => mshrInvalidating & (invalidateIndex === extraIndices(p)))
    val extraMatches = (0 until numParked).map(p => parkedValid(p) & (down.response.bits.tag === parked(p).request.tag) & !offerBlocksResp)
    val anyExtraMatch = extraMatches.reduce(_ | _)
    val unknown = !currentMatch & !anyExtraMatch & !offerBlocksResp
    val hasFreeParked = parkedValid.foldLeft[Referable[Bool]](false.B)((acc, v) => acc | !v)
    val allowParkStore = parameter.dCacheMshrs > 1
    def parkable(value: Referable[MemoryRequest])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      val device = DitDahA1Memory.device(parameter, value.address, value.pbmt.getOrElse(0.U(2)))
      val storeOk = if allowParkStore then
        !value.write | ((value.pbmt.getOrElse(0.U(2)) === 0.U(2)) &
          DitDahA1Memory.dataCacheable(parameter, (value.address.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8))
      else !value.write
      storeOk & !value.atomic & !value.fetch & (value.cacheOperation === 0.U(2)) & (value.size <= 3.U(3)) & !device
    val upSetIdx = up.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt
    val disjointTag = (up.request.bits.tag =/= request.tag) &
      (0 until numParked).map(p => !parkedValid(p) | (up.request.bits.tag =/= parked(p).request.tag)).reduce(_ & _)
    val disjointSet = (upSetIdx =/= index) &
      (0 until numParked).map(p => !parkedValid(p) | (upSetIdx =/= extraIndices(p))).reduce(_ & _)
    val park = waiting & !offered & !earlyRespBusy & hasFreeParked & !down.response.valid & parkable(request) & parkable(up.request.bits) &
      disjointTag & disjointSet
    val switch = (waiting | ((state === 2.U(3)) & offered)) & !earlyRespBusy & down.response.valid & anyExtraMatch & !currentMatch
    val restore = activeComplete & anyParkedValid
    parkWire := park
    switchWire := switch
    restoreWire := restore
    val activeReqClearInv = down.request.valid & down.request.ready & offered & (offerTag === request.tag) &
      !acquiring.getOrElse(false.B) & !storeHit & !releasing.getOrElse(false.B)
    def saveContextInto(dst: Referable[DataCacheContext])(using Arena, Context, Block, InstanceContext): Unit =
      dst.request :<= request
      dst.fault := fault; dst.invalidated := (invalidated & !activeReqClearInv) | collision; dst.sameTag := sameTag; dst.expanded := expanded
      dst.pendingReq.foreach(_ := state === 2.U(3))
      dst.storeHit.foreach(_ := storeHit)
      dst.acquiring.foreach(_ := acquiring.get)
      dst.storedDirty.foreach(_ := storedDirty.get)
      dst.writeAlloc.foreach(_ := writeAlloc.get)
      dst.way.foreach(_ := way.get)
      dst.data.foreach(_ := data); dst.line.foreach(_ := line.get); dst.beat.foreach(_ := beat.get)
      dst.draining.foreach(_ := state === 5.U(3))
      dst.releasing.foreach(_ := releasing.get); dst.victim.foreach(_ := victim.get)
      dst.releaseRetries.foreach(_ := releaseRetries.get)
    def restoreContextFrom(src: Referable[DataCacheContext], col: Referable[Bool])(using Arena, Context, Block, InstanceContext): Unit =
      request :<= src.request
      fault := src.fault; invalidated := src.invalidated | col; sameTag := src.sameTag; expanded := src.expanded
      storeHit := src.storeHit.getOrElse(false.B)
      acquiring.foreach(a => a := src.acquiring.getOrElse(false.B))
      storedDirty.foreach(d => d := src.storedDirty.getOrElse(0.U(8)))
      writeAlloc.foreach(w => w := src.writeAlloc.getOrElse(false.B))
      src.way.foreach(value => way.get := value)
      src.data.foreach(value => data := value); src.line.foreach(value => line.get := value); src.beat.foreach(value => beat.get := value)
      val waitState = src.draining.map(_.?(5.U(3), 3.U(3))).getOrElse(3.U(3))
      state := src.pendingReq.map(_.?(2.U(3), waitState)).getOrElse(waitState)
      src.releasing.foreach(value => releasing.get := value); src.victim.foreach(value => victim.get := value)
      src.releaseRetries.foreach(value => releaseRetries.get := value)
    if concurrent then
      replayFire := replayValid.get & ((state === 0.U(3)) | ((state === 4.U(3)) & up.response.ready)) &
        !anyParkedValid & !commitActive & !poisoned & !replayWbbBlock & (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
    val pipeEligible = eligible | (singleHartWriteback.B & request.write & cacheable)
    val pipeReadReady = if concurrent then
      (state === 1.U(3)) & pipeEligible & !anyParkedValid & !commitActive & up.response.ready &
        !up.request.bits.atomic & (up.request.bits.cacheOperation === 0.U(2)) & (up.request.bits.tag =/= request.tag)
    else false.B
    val multiNormalReady = ((((state === 0.U(3)) | (!commitActive & (state === 4.U(3)) & up.response.ready)) & !anyParkedValid) | (!commitActive & park) | pipeReadReady) &
      !commitConflict & !replayValid.getOrElse(false.B) & !storeSameWord & !poisoned & !upWbbBlock &
      (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
    normalUpReadyWire := multiNormalReady
    up.request.ready := multiNormalReady
    if concurrent then
      when(pipeMiss) { replayValid.get := true.B; replayReq.get :<= up.request.bits }
      when(replayFire) { replayValid.get := false.B }
    down.response.ready := ((waiting & !probeActive & currentMatch) | (unknown & (waiting | anyParkedValid))) & !offerBlocksResp & !commitActive
    when(capture) { offered := true.B; offerTag := request.tag }
    when(down.request.valid & down.request.ready) { offered := false.B }
    val freeSel = (0 until numParked).map(p => !parkedValid(p) & (0 until p).foldLeft[Referable[Bool]](true.B)((acc, q) => acc & parkedValid(q)))
    val firstSel = (0 until numParked).map(p => parkedValid(p) & (0 until p).foldLeft[Referable[Bool]](true.B)((acc, q) => acc & !parkedValid(q)))
    val matchSel = (0 until numParked).map(p => extraMatches(p) & (0 until p).foldLeft[Referable[Bool]](true.B)((acc, q) => acc & !extraMatches(q)))
    for p <- 0 until numParked do
      matchSelWires(p) := matchSel(p)
      firstSelWires(p) := firstSel(p)
    for p <- 0 until numParked do
      when(reading & park & freeSel(p)) { saveContextInto(parked(p)); parkedValid(p) := true.B }
      when(switch & matchSel(p)) { saveContextInto(parked(p)); restoreContextFrom(parked(p), extraCollisions(p)) }
      when(restore & firstSel(p)) { restoreContextFrom(parked(p), extraCollisions(p)); parkedValid(p) := false.B }
      val parkedReqClearInv = down.request.valid & down.request.ready & offered & parkedValid(p) &
        (offerTag === parked(p).request.tag) &
        !parked(p).acquiring.getOrElse(false.B) & !parked(p).storeHit.getOrElse(false.B) & !parked(p).releasing.getOrElse(false.B)
      when(parkedReqClearInv & !(switch & matchSel(p)) & !(restore & firstSel(p))) {
        parked(p).invalidated := false.B
      }
      when(parkedValid(p) & extraCollisions(p) & !(switch & matchSel(p)) & !(restore & firstSel(p))) {
        parked(p).invalidated := true.B
      }
    when(down.response.valid & down.response.ready & unknown) { poisoned := true.B }
    when(((state === 2.U(3)) | (responding & down.response.bits.last)) & poisoned & !offerBlocksActive) {
      fault := true.B; data := 0.U(64); state := 4.U(3); expanded := false.B; line.foreach(_ := false.B); writeAlloc.foreach(_ := false.B)
    }
    io.earlyLoad.foreach { e =>
      val earlyCanRead = ((state === 0.U(3)) | ((state === 1.U(3)) & eligible & !anyParkedValid & up.response.ready)) &
        !commitActive & !replayValid.get & !poisoned & !invalidating & wbbEmpty & !wbbCopyBusy & (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
      e.reqReady := earlyCanRead & !up.request.valid
      earlyFire := e.reqValid & e.reqReady
      earlyPending.get := earlyFire & !((state === 1.U(3)) & !hitResponse)
      earlyWordValid.get := (valid.asUInt >> e.reqAddr.asBits.bits(indexBits + 5, 3).asUInt).asBits.bit(0)
      earlyLineIdx.get := e.reqAddr.asBits.bits(indexBits + 5, 6).asUInt
      e.respValid := earlyPending.get & !(invalidating & (invalidateIndex === earlyLineIdx.get)) &
        !io.probe.dropSet.getOrElse(false.B) & (if parameter.dCacheWriteback then !probeActive else true.B)
      e.respWordValid := earlyWordValid.get
      e.respTag := (0.B(48 - tagBits) ## tagReads.head.asBits).asUInt
      e.respData := wordReads.head
    }

  private def connectViptAndRepl(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1DataCacheIO],
    ways: Int,
    wayBits: Int,
    indexBits: Int,
    wayWords: Int,
    sets: Int,
    state: Reg[UInt],
    valid: Reg[Bits],
    index: Referable[UInt],
    selectedWay: Referable[UInt],
    lru: Option[Reg[Bits]],
    plru: Option[Seq[Reg[Bits]]],
    viptValid: Option[Reg[Bool]],
    viptWord: Option[Reg[UInt]],
    viptWordValids: Option[Reg[Bits]],
    viptFire: Referable[Bool],
    viptReadWord: Referable[UInt],
    anyParkedValid: Referable[Bool],
    commitActive: Referable[Bool],
    replayValid: Option[Reg[Bool]],
    poisoned: Option[Reg[Bool]],
    invalidating: Referable[Bool],
    wbbCopyBusy: Referable[Bool],
    upWbbBlock: Referable[Bool],
    probeActive: Referable[Bool],
    tagReads: Seq[Referable[UInt]],
    wordReads: Seq[Referable[UInt]],
    hitResponse: Referable[Bool],
    wordFilling: Referable[Bool],
    publish: Referable[Bool],
    storeUpdating: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt]) =
    val up = io.upstream
    val (viptHitNow, viptHitData, viptHitSetIdx, viptHitWay) = if parameter.enableViptFast then
      val uAddr = up.request.bits.address
      val uWordIdx = uAddr.asBits.bits(indexBits + 5, 3).asUInt
      val uSetIdx = uAddr.asBits.bits(indexBits + 5, 6).asUInt
      val uTag = uAddr.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt
      val uUpperZero = if parameter.physicalAddressBits < 64 then uAddr.asBits.bits(63, parameter.physicalAddressBits) === 0.B(64 - parameter.physicalAddressBits) else true.B
      val uCacheable = (up.request.bits.pbmt.getOrElse(0.U(2)) === 0.U(2)) & (up.request.bits.cacheOperation === 0.U(2)) &
        !up.request.bits.fetch & !up.request.bits.atomic & !up.request.bits.write & (up.request.bits.size <= 3.U(3)) &
        uUpperZero & DitDahA1Memory.permitted(parameter, up.request.bits) &
        DitDahA1Memory.dataCacheable(parameter, (uAddr.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8)
      val vMatches = (0 until ways).map(w => viptWordValids.get.bit(w) & (tagReads(w) === uTag))
      val vAnyHit = vMatches.reduce(_ | _)
      val vClean = (state === 0.U(3)) & !anyParkedValid & !commitActive & !replayValid.getOrElse(false.B) &
        !poisoned.getOrElse(false.B) & !invalidating & !wbbCopyBusy & !upWbbBlock &
        (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
      val vHit = viptValid.get & vClean & up.request.valid & uCacheable & (uWordIdx === viptWord.get) & vAnyHit
      val vWord = if ways == 1 then wordReads.head else
        val bits = (0 until ways).map(w => vMatches(w).?(wordReads(w).asBits, 0.B(64)))
        Iterator.iterate(bits)(_.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g.head).toIndexedSeq)
          .dropWhile(_.size > 1).next().head.asUInt
      val vRaw = buildHitRaw(vWord, uAddr.asBits.bits(2, 0))
      val vMask = Wire(UInt(64))
      vMask := ((BigInt(1) << 64) - 1).U(64)
      for size <- 0 to 2 do
        when(up.request.bits.size === size.U(3)) { vMask := ((BigInt(1) << (8 << size)) - 1).U(64) }
      val vData = (vRaw.asBits & vMask.asBits).asUInt
      val vWay: Referable[UInt] = if ways == 1 then 0.U(1)
        else if ways == 2 then vMatches(1).?(1.U(1), 0.U(1))
        else
          val lo = vMatches(0) | vMatches(1)
          lo.?(vMatches(0).?(0.U(2), 1.U(2)), vMatches(2).?(2.U(2), 3.U(2)))
      val nextViptValids = (0 until ways).reverse.map { w =>
        val waySlice = valid.bits((w + 1) * wayWords - 1, w * wayWords)
        (waySlice.asUInt >> viptReadWord).asBits.bit(0).asBits
      }.reduce(_ ## _)
      viptValid.get := viptFire
      when(viptFire) {
        viptWord.get := viptReadWord
        viptWordValids.get := nextViptValids
      }
      (vHit, vData, uSetIdx, vWay)
    else (false.B, 0.U(64), index, 0.U(wayBits))
    if ways == 2 then
      val replIdx = viptHitNow.?(viptHitSetIdx, index)
      val replWay = viptHitNow.?(viptHitWay, selectedWay)
      val bit = (1.U(sets) << replIdx).asBits.bits(sets - 1, 0)
      when((viptHitNow & up.response.ready) | hitResponse | wordFilling | publish | storeUpdating) {
        lru.get := (lru.get & ~bit) | (replWay === 0.U(1)).?(bit, 0.B(sets))
      }
    else if ways == 4 then
      val replIdx = viptHitNow.?(viptHitSetIdx, index)
      val replWay = viptHitNow.?(viptHitWay, selectedWay)
      val bit = (1.U(sets) << replIdx).asBits.bits(sets - 1, 0)
      val p = plru.get
      when((viptHitNow & up.response.ready) | hitResponse | wordFilling | publish | storeUpdating) {
        when(replWay === 0.U(2)) { p(0) := p(0) | bit; p(1) := p(1) | bit }
        when(replWay === 1.U(2)) { p(0) := p(0) | bit; p(1) := p(1) & ~bit }
        when(replWay === 2.U(2)) { p(0) := p(0) & ~bit; p(2) := p(2) | bit }
        when(replWay === 3.U(2)) { p(0) := p(0) & ~bit; p(2) := p(2) & ~bit }
      }
    (viptHitNow, viptHitData)

  private def connectProbeAndWatch(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1DataCacheIO],
    ways: Int,
    indexBits: Int,
    tagBits: Int,
    words: Int,
    probeWords: Int,
    state: Reg[UInt],
    request: Reg[MemoryRequest],
    valid: Reg[Bits],
    dirtyLines: Option[Reg[Bits]],
    probeState: Option[Reg[UInt]],
    probeRequest: Option[Reg[CacheProbeRequest]],
    probeWord: Option[Reg[UInt]],
    probeMatch: Option[Reg[Bool]],
    probeData: Option[Reg[UInt]],
    probeMask: Option[Reg[UInt]],
    probeAddress: Referable[UInt],
    probeSelection: Referable[UInt],
    probeLineIndex: Referable[UInt],
    probeLineMask: Referable[Bits],
    probeSector: Referable[UInt],
    probeAccepted: Referable[Bool],
    probeCompleted: Referable[Bool],
    probeWbbHit: Referable[Bool],
    commitActive: Referable[Bool],
    wbbCopyBusy: Referable[Bool],
    wbbCopyFinish: Referable[Bool],
    tagReads: Seq[Referable[UInt]],
    wordRead: Referable[UInt],
    wideProbeDataRead: Option[Referable[UInt]],
    dirtyRead: Option[Referable[UInt]],
    wideProbeDirtyRead: Option[Referable[UInt]],
    lineIndex: Referable[UInt],
    storeUpdating: Referable[Bool],
    acquireActive: Referable[Bool],
    localStoreHit: Referable[Bool],
    waSingleCommit: Referable[Bool],
    storeComplete: Referable[Bool],
    responseFault: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val down = io.downstream
    def selTag(elems: Seq[Referable[UInt]], sel: Referable[UInt]): Referable[UInt] =
      if ways == 1 then elems.head
      else
        val wb = Integer.numberOfTrailingZeros(ways)
        (1 until ways).foldLeft[Referable[UInt]](elems.head)((acc, w) => (sel === w.U(wb)).?(elems(w), acc))
    if parameter.dCacheWriteback then
      val ps = probeState.get
      val pw = probeWord.get
      val dirtyLine = (dirtyLines.get.asUInt >> probeLineIndex).asBits.bit(0)
      io.probe.request.ready := (ps === 0.U(3)) & !((state === 1.U(3)) & request.write) & !commitActive &
        !wbbCopyBusy & !probeWbbHit & !(down.response.valid & down.response.ready)
      io.probe.response.valid := ps === 4.U(3)
      io.probe.response.bits.data := probeData.get
      io.probe.response.bits.mask := probeMask.get
      io.probe.response.bits.word := pw
      io.probe.response.bits.last := !probeMatch.get | !dirtyLine | (pw === (8 - probeWords).U(3))
      val probeTag = selTag(tagReads, probeSelection)
      when(probeAccepted) { probeRequest.get :<= io.probe.request.bits; ps := 1.U(3) }
      when(ps === 1.U(3)) {
        val probeUpperZero =
          if parameter.physicalAddressBits < 64 then probeAddress.asBits.bits(63, parameter.physicalAddressBits) === 0.B(64 - parameter.physicalAddressBits)
          else true.B
        val matching = probeUpperZero &
          (probeTag === probeAddress.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt) &
          ((valid & probeLineMask) =/= 0.B(words))
        probeMatch.get := matching
        pw := 0.U(3)
        probeData.get := 0.U(parameter.probeDataBits)
        probeMask.get := 0.U(parameter.probeDataBits / 8)
        ps := (matching & dirtyLine).?(2.U(3), 4.U(3))
      }
      when(ps === 2.U(3)) { ps := 3.U(3) }
      when(ps === 3.U(3)) {
        probeData.get := wideProbeDataRead.getOrElse(wordRead)
        probeMask.get := wideProbeDirtyRead.getOrElse((valid.asUInt >> probeSector).asBits.bit(0).?(dirtyRead.get, 0.U(8)))
        ps := 4.U(3)
      }
      when(probeCompleted) {
        when(io.probe.response.bits.last) { ps := 0.U(3) }
          .otherwise { pw := (pw + probeWords.U(3)).asBits.bits(2, 0).asUInt; ps := 2.U(3) }
      }
      val bit = (1.U(words / 8) << lineIndex).asBits.bits(words / 8 - 1, 0)
      val probeBit = (1.U(words / 8) << probeLineIndex).asBits.bits(words / 8 - 1, 0)
      when((storeUpdating & acquireActive) | localStoreHit | waSingleCommit) { dirtyLines.get := dirtyLines.get | bit }
      when(probeCompleted & io.probe.response.bits.last & probeMatch.get) { dirtyLines.get := dirtyLines.get & ~probeBit }
      when(wbbCopyFinish) { dirtyLines.get := dirtyLines.get & ~bit }
    else
      val probePending = RegInit(false.B)
      io.probe.request.ready := !probePending | io.probe.response.ready
      io.probe.response.valid := probePending
      io.probe.response.bits.data := 0.U(parameter.probeDataBits)
      io.probe.response.bits.mask := 0.U(parameter.probeDataBits / 8)
      io.probe.response.bits.word := 0.U(3)
      io.probe.response.bits.last := true.B
      when(probeCompleted) { probePending := false.B }
      when(probeAccepted) { probePending := true.B }
    io.reservationWatch.foreach { watch =>
      val localStoreCommit = (storeUpdating & acquireActive) | localStoreHit | waSingleCommit | (storeComplete & !acquireActive & !responseFault)
      val localOverlap = localStoreCommit &
        ((request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt === watch.address) &
        (((request.mask << request.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0) & watch.mask.asBits) =/= 0.B(8))
      val probeLineHit = probeAccepted & io.probe.request.bits.invalidate &
        (io.probe.request.bits.address.asBits.bits(63, 6) === watch.address.asBits.bits(63, 6))
      watch.invalidate := localOverlap | probeLineHit
    }

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateDataCache()
    require(parameter.dCacheBytes != 0, "Data cache requires nonzero capacity")
    val io = summon[Interface[DitDahA1DataCacheIO]]
    val probe = summon[ProbeInterface[DitDahA1DataCacheProbe]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val ways = parameter.dCacheWays
    val wayBits = if ways == 1 then 1 else Integer.numberOfTrailingZeros(ways)
    val indexBits = Integer.numberOfTrailingZeros(parameter.dCacheBytes / ways) - 6
    val words = parameter.dCacheBytes / 8
    val wayWords = words / ways
    val sets = wayWords / 8
    def selectWay(elems: Seq[Referable[UInt]], sel: Referable[UInt], width: Int)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
      if ways == 1 then elems.head
      else
        (1 until ways).foldLeft[Referable[UInt]](elems.head) { (acc, w) =>
          (sel === w.U(wayBits)).?(elems(w), acc)
        }
    val way = Option.when(ways > 1)(Reg(UInt(wayBits)))
    val selectedWay = Wire(UInt(wayBits))
    selectedWay := way.getOrElse(0.U(wayBits))
    val lru = Option.when(ways == 2)(RegInit(0.B(sets)))
    val plru = Option.when(ways == 4)(Seq.fill(3)(RegInit(0.B(sets))))
    val probeWay = Option.when(ways > 1 && parameter.dCacheWriteback)(Reg(UInt(wayBits)))
    val probeSelection = Wire(UInt(wayBits))
    probeSelection := probeWay.getOrElse(0.U(wayBits))
    val tagBits = parameter.physicalAddressBits - indexBits - 6
    val state = RegInit(0.U(3))
    val request = Reg(new MemoryRequest(parameter))
    val data = Reg(UInt(64))
    val fault = Reg(Bool())
    val valid = RegInit(0.B(words))
    val readWordValid = Option.when(ways == 1)(RegInit(false.B))
    val invalidated = RegInit(false.B)
    val sameTag = Reg(Bool())
    val storeHit = Reg(Bool())
    val acquiring = Option.when(parameter.dCacheWriteback)(Reg(Bool()))
    val releasing = Option.when(parameter.dCacheWriteback)(Reg(Bool()))
    val releaseRetries = Option.when(parameter.dCacheWriteback)(Reg(UInt(2)))
    val victim = Option.when(parameter.dCacheWriteback)(Reg(UInt(64)))
    val storedDirty = Option.when(parameter.dCacheWriteback)(Reg(UInt(8)))
    val dirtyLines = Option.when(parameter.dCacheWriteback)(RegInit(0.B(words / 8)))
    val writeAlloc = Option.when(parameter.dCacheWriteAllocate && parameter.dCacheWriteback)(RegInit(false.B))
    val writeAllocActive = writeAlloc.getOrElse(false.B)
    val probeState = Option.when(parameter.dCacheWriteback)(RegInit(0.U(3)))
    val probeRequest = Option.when(parameter.dCacheWriteback)(Reg(new CacheProbeRequest))
    val probeWord = Option.when(parameter.dCacheWriteback)(Reg(UInt(3)))
    val probeWords = parameter.probeDataBits / 64
    val probeData = Option.when(parameter.dCacheWriteback)(Reg(UInt(parameter.probeDataBits)))
    val probeMask = Option.when(parameter.dCacheWriteback)(Reg(UInt(parameter.probeDataBits / 8)))
    val probeMatch = Option.when(parameter.dCacheWriteback)(Reg(Bool()))
    val probeActive = probeState.map(_ =/= 0.U(3)).getOrElse(false.B)
    val releaseActive = releasing.getOrElse(false.B)
    val acquireActive = acquiring.getOrElse(false.B)
    val expanded = RegInit(false.B)
    val line = Option.when(parameter.enableDataBurstRefill)(RegInit(false.B))
    val beat = Option.when(parameter.enableDataBurstRefill)(RegInit(0.U(3)))
    val lineActive = line.getOrElse(false.B)
    val lastWord = beat.map(_ === 7.U(3)).getOrElse(false.B)
    val up = io.upstream
    val down = io.downstream
    val concurrent = parameter.loadQueueEntries == 2
    val hasMultiMshr = concurrent || parameter.dCacheMshrs > 1
    val numParked = if !hasMultiMshr then 0 else math.max(if concurrent then 1 else 0, parameter.dCacheMshrs - 1)
    val parked = Seq.fill(numParked)(Reg(new DataCacheContext(parameter)))
    val parkedValid = Seq.fill(numParked)(RegInit(false.B))
    val anyParkedValid = parkedValid.foldLeft[Referable[Bool]](false.B)(_ | _)
    val replayValid = Option.when(concurrent)(RegInit(false.B))
    val replayReq = Option.when(concurrent)(Reg(new MemoryRequest(parameter)))
    val replayFire = Wire(Bool()); replayFire := false.B
    val offered = Option.when(hasMultiMshr)(RegInit(false.B))
    val offerTag = Option.when(hasMultiMshr)(Reg(UInt(8)))
    val poisoned = Option.when(hasMultiMshr)(RegInit(false.B))
    val earlyPending = Option.when(parameter.enableEarlyLoad)(RegInit(false.B))
    val earlyWordValid = Option.when(parameter.enableEarlyLoad)(RegInit(false.B))
    val earlyLineIdx = Option.when(parameter.enableEarlyLoad)(Reg(UInt(indexBits)))
    val earlyFire = Wire(Bool()); earlyFire := false.B
    val hasEarlyRestart = parameter.enableViptFast && parameter.dCacheWriteback && parameter.dCacheWriteAllocate &&
      parameter.enableDataBurstRefill && !parameter.clusterInterconnect
    val earlyRespSent = Option.when(hasEarlyRestart)(RegInit(false.B))
    val earlyRespPending = Option.when(hasEarlyRestart)(RegInit(false.B))
    val earlyRespBusy = earlyRespSent.getOrElse(false.B) | earlyRespPending.getOrElse(false.B)
    val viptValid = Option.when(parameter.enableViptFast)(RegInit(false.B))
    val viptWord = Option.when(parameter.enableViptFast)(Reg(UInt(indexBits + 3)))
    val viptWordValids = Option.when(parameter.enableViptFast)(RegInit(0.B(ways)))
    val viptHitNowWire = Wire(Bool()); viptHitNowWire := false.B
    val viptUsePortWire = Wire(Bool()); viptUsePortWire := false.B
    val normalUpReadyWire = Wire(Bool()); normalUpReadyWire := false.B
    val commitValid = Option.when(parameter.dCacheWriteback)(RegInit(false.B))
    val commitWay = Option.when(parameter.dCacheWriteback && ways > 1)(Reg(UInt(wayBits)))
    val commitWord = Option.when(parameter.dCacheWriteback)(Reg(UInt(indexBits + 3)))
    val commitData = Option.when(parameter.dCacheWriteback)(Reg(UInt(64)))
    val commitDirty = Option.when(parameter.dCacheWriteback)(Reg(UInt(8)))
    val commitActive = commitValid.getOrElse(false.B)
    val commitDrain = Wire(Bool()); commitDrain := false.B
    val commitConflict = commitValid.map(cv => cv & (up.request.bits.address.asBits.bits(indexBits + 5, 3).asUInt === commitWord.get)).getOrElse(false.B)
    val hasWbb = parameter.hasWritebackBuffer
    val wbbAddrBits = parameter.physicalAddressBits - 6
    val wbbValid = Option.when(hasWbb)(Seq.fill(2)(RegInit(false.B)))
    val wbbAddr = Option.when(hasWbb)(Seq.fill(2)(Reg(UInt(wbbAddrBits))))
    val wbbData = Option.when(hasWbb)(Seq.fill(2)(Seq.fill(8)(Reg(UInt(64)))))
    val wbbMask = Option.when(hasWbb)(Seq.fill(2)(Seq.fill(8)(Reg(UInt(8)))))
    val wbbHead = Option.when(hasWbb)(RegInit(0.U(1)))
    val wbbTail = Option.when(hasWbb)(RegInit(0.U(1)))
    val wbbCount = Option.when(hasWbb)(RegInit(0.U(2)))
    val wbbInFlight = Option.when(hasWbb)(RegInit(false.B))
    val wbbRetries = Option.when(hasWbb)(RegInit(0.U(2)))
    val wbbCopyState = Option.when(hasWbb)(RegInit(0.U(2)))
    val wbbCopyWord = Option.when(hasWbb)(RegInit(0.U(3)))
    val wbbCopyCap = Option.when(hasWbb)(RegInit(false.B))
    val wbbCopyCapWord = Option.when(hasWbb)(RegInit(0.U(3)))
    val wbbEmpty = wbbCount.map(_ === 0.U(2)).getOrElse(true.B)
    val wbbFull = wbbCount.map(_ === 2.U(2)).getOrElse(false.B)
    val wbbCopyBusy = wbbCopyState.map(_ =/= 0.U(2)).getOrElse(false.B)
    val wbbRdEn = wbbCopyState.map(_ === 1.U(2)).getOrElse(false.B)
    val wbbCopyFinish = wbbCopyState.map(s => (s === 2.U(2)) & wbbCopyCap.get).getOrElse(false.B)
    val wbbSkipCopy = Wire(Bool()); wbbSkipCopy := false.B
    val upReqLineAddr = up.request.bits.address.asBits.bits(parameter.physicalAddressBits - 1, 6).asUInt
    val upWbbHit = if hasWbb then (0 until 2).map(k => wbbValid.get(k) & (wbbAddr.get(k) === upReqLineAddr)).reduce(_ | _) else false.B
    val upWbbBlock = if hasWbb then upWbbHit | ((up.request.bits.cacheOperation === 3.U(2)) & !wbbEmpty) else false.B
    val replayWbbBlock = if hasWbb && concurrent then
      val rAddr = replayReq.get.address.asBits.bits(parameter.physicalAddressBits - 1, 6).asUInt
      val rHit = (0 until 2).map(k => wbbValid.get(k) & (wbbAddr.get(k) === rAddr)).reduce(_ | _)
      rHit | ((replayReq.get.cacheOperation === 3.U(2)) & !wbbEmpty)
    else false.B
    val probeLineAddr = io.probe.request.bits.address.asBits.bits(parameter.physicalAddressBits - 1, 6).asUInt
    val probeWbbHit = if hasWbb then (0 until 2).map(k => wbbValid.get(k) & (wbbAddr.get(k) === probeLineAddr)).reduce(_ | _) else false.B
    val storeSameWord = (state === 1.U(3)) & request.write &
      (up.request.bits.address.asBits.bits(indexBits + 5, 3).asUInt === request.address.asBits.bits(indexBits + 5, 3).asUInt)
    io.snoopAlert.foreach { s =>
      s.valid := io.probe.request.valid
      s.lineAddr := io.probe.request.bits.address.asBits.bits(63, 6).asUInt
    }
    io.probe.clean.foreach { clean =>
      clean := (dirtyLines.get === 0.B(words / 8)) & (state === 0.U(3)) & !probeActive & !commitActive &
        wbbEmpty & !wbbCopyBusy & !up.request.valid & !anyParkedValid & !replayValid.getOrElse(false.B) &
        !earlyPending.getOrElse(false.B)
    }
    io.idle.foreach { cacheIdle =>
      cacheIdle := (state === 0.U(3)) & !probeActive & !io.probe.request.valid & !commitActive &
        wbbEmpty & !wbbCopyBusy & !up.request.valid & !anyParkedValid & !replayValid.getOrElse(false.B) &
        !earlyPending.getOrElse(false.B)
    }
    val waiting = (state === 3.U(3)) | (if parameter.enableDataBurstRefill then state === 5.U(3) else false.B)
    val offerBlocksResp = if hasMultiMshr then offered.get & (down.response.bits.tag === offerTag.get) else false.B
    val offerBlocksActive = if hasMultiMshr then offered.get & (offerTag.get === request.tag) else false.B
    val currentMatch = (down.response.bits.tag === request.tag) & !offerBlocksResp
    val capture = if hasMultiMshr then (state === 2.U(3)) & !offered.get & !poisoned.get else
      down.request.valid & down.request.ready
    val index = request.address.asBits.bits(indexBits + 5, 6).asUInt
    val arrayWord = request.address.asBits.bits(indexBits + 5, 3).asUInt
    val word = if ways == 1 then arrayWord else (selectedWay.asBits ## arrayWord.asBits).asUInt
    val lineIndex = if ways == 1 then index else (selectedWay.asBits ## index.asBits).asUInt
    val mask = (1.U(words) << word).asBits.bits(words - 1, 0)
    val lineShift = (lineIndex.asBits ## 0.B(3)).asUInt
    val lineMask = (255.U(words) << lineShift).asBits.bits(words - 1, 0)
    val probeAccepted = io.probe.request.valid & io.probe.request.ready
    val probeCompleted = io.probe.response.valid & io.probe.response.ready
    val probeInvalidating = if parameter.dCacheWriteback then
      probeCompleted & io.probe.response.bits.last & probeMatch.get & probeRequest.get.invalidate
    else probeAccepted & io.probe.request.bits.invalidate
    val probeMshrInvalidating = if parameter.dCacheWriteback then
      probeCompleted & io.probe.response.bits.last & probeRequest.get.invalidate
    else probeAccepted & io.probe.request.bits.invalidate
    val invalidating = probeInvalidating | io.probe.dropSet.getOrElse(false.B)
    val mshrInvalidating = probeMshrInvalidating | io.probe.dropSet.getOrElse(false.B)
    val probeAddress = probeRequest.map(_.address).getOrElse(io.probe.request.bits.address)
    val invalidateIndex = probeAddress.asBits.bits(indexBits + 5, 6).asUInt
    val probeLineIndex = if ways == 1 then invalidateIndex else (probeSelection.asBits ## invalidateIndex.asBits).asUInt
    val invalidateShift = (probeLineIndex.asBits ## 0.B(3)).asUInt
    val probeLineMask = (255.U(words) << invalidateShift).asBits.bits(words - 1, 0)
    val matchedMask = if ways > 1 && !parameter.dCacheWriteback then
      (0 until ways).map(w => (probeLineMask.asUInt << (w * wayWords)).asBits.bits(words - 1, 0)).reduce(_ | _)
    else probeLineMask
    // A coherent store can evict all clean ways before a tag lookup when the cache is idle.
    val invalidateMask = io.probe.dropSet.map { drop =>
      val dropIndex = io.probe.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt
      drop.?(buildDropSetMask(dropIndex, io.probe.dropLen.get, indexBits, wayWords, ways), matchedMask)
    }.getOrElse(matchedMask)
    val collision = mshrInvalidating & (invalidateIndex === index)
    val refill = Wire(new MemoryRequest(parameter))
    refill :<= request
    refill.address := (request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt
    refill.size := 3.U(3)
    refill.refillSize := 3.U(3)
    if parameter.enableDataBurstRefill then
      when(lineActive) {
        refill.address := (request.address.asBits.bits(63, 6) ## 0.B(6)).asUInt
        refill.size := 6.U(3)
        refill.refillSize := 6.U(3)
      }
    val cacheable = (request.pbmt.getOrElse(0.U(2)) === 0.U(2)) & (request.cacheOperation === 0.U(2)) & !request.fetch & !request.atomic & (request.size <= 3.U(3)) &
      DitDahA1Memory.permitted(parameter, request) &
        DitDahA1Memory.dataCacheable(parameter, (request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8)
    val singleHartWriteback = (parameter.hartCount == 1) && parameter.dCacheWriteback && !parameter.clusterInterconnect
    val eligible = !request.write & cacheable
    val widening = eligible & (request.size < 3.U(3)) &
      ((request.refillSize === 3.U(3)) | (request.refillSize === 6.U(3))) & DitDahA1Memory.permitted(parameter, refill)
    val lineCandidate = if parameter.enableDataBurstRefill then eligible & (request.refillSize === 6.U(3)) &
      DitDahA1Memory.dataCacheable(parameter, (request.address.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64) else false.B
    val writeAllocLineCand = if parameter.dCacheWriteAllocate && parameter.dCacheWriteback && parameter.enableDataBurstRefill then
      request.write & cacheable & (request.refillSize === 6.U(3)) &
        DitDahA1Memory.dataCacheable(parameter, (request.address.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64)
    else false.B
    val writeAllocWordCand = if parameter.dCacheWriteAllocate && parameter.dCacheWriteback && !parameter.enableDataBurstRefill then
      request.write & cacheable & ((request.size === 3.U(3)) | (request.refillSize === 3.U(3)))
    else false.B
    val writeAllocCand = writeAllocLineCand | writeAllocWordCand
    val responseFault = down.response.bits.fault | (down.response.bits.tag =/= request.tag) | poisoned.getOrElse(false.B)
    val lineFault = responseFault | (down.response.bits.last =/= lastWord)
    val responding = down.response.valid & down.response.ready & (if hasMultiMshr then currentMatch else true.B)
    val responseCollision = if parameter.dCacheWriteback then probeActive else collision
    val wordFilling = (state === 3.U(3)) & responding & !releaseActive & !responseFault & !lineActive & !fault & (eligible | writeAllocActive) &
      ((request.size === 3.U(3)) | expanded) & !invalidated & !responseCollision
    val lineFilling = (state === 3.U(3)) & responding & !releaseActive & lineActive & !lineFault & !fault & !invalidated & !responseCollision
    val publish = lineFilling & lastWord & down.response.bits.last
    val localStoreHit = Wire(Bool())
    localStoreHit := false.B
    val storeComplete = (state === 3.U(3)) & responding & !releaseActive & request.write & !writeAllocActive
    val storeUpdating = storeComplete & storeHit & !responseFault & !fault & !invalidated & !responseCollision
    val storeFailed = if parameter.dCacheWriteback then false.B else storeComplete & responseFault
    val releaseDone = if parameter.dCacheWriteback then
      (state === 3.U(3)) & responding & releaseActive & down.response.bits.last &
        !fault & !responseFault & !(dirtyLines.get.asUInt >> lineIndex).asBits.bit(0)
    else false.B
    val waSingleLineMerge = if parameter.dCacheWriteAllocate && parameter.dCacheWriteback && parameter.enableDataBurstRefill then
      singleHartWriteback.B & lineFilling & writeAllocActive & (beat.get === request.address.asBits.bits(5, 3).asUInt)
    else false.B
    val waSingleWordMerge = if parameter.dCacheWriteAllocate && parameter.dCacheWriteback && !parameter.enableDataBurstRefill then
      singleHartWriteback.B & wordFilling & writeAllocActive
    else false.B
    val waSingleCommit = (singleHartWriteback.B & publish & writeAllocActive) | waSingleWordMerge
    io.writeEvent.foreach { event =>
      event.valid := (storeUpdating & acquireActive) | localStoreHit | waSingleCommit
      event.address := (request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt
      event.mask := (request.mask << request.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
    }
    val filling = wordFilling | lineFilling | storeUpdating
    val viptTaken = viptHitNowWire & up.response.ready
    val reading = up.request.valid & up.request.ready & !viptTaken
    val tag = request.address.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt
    val writeWord = beat.map(b => lineActive.?((index.asBits ## b.asBits).asUInt, arrayWord)).getOrElse(arrayWord)
    val shift = (request.address.asBits.bits(2, 0) ## 0.B(3)).asUInt
    val byteMask = (0 until 8).reverse.map(byte => request.mask.asBits.bit(byte).?(255.B(8), 0.B(8))).reduce(_ ## _)
    val storeMask = (byteMask.asUInt << shift).asBits.bits(63, 0)
    val storeData = ((data.asBits & ~storeMask) | ((request.data << shift).asBits.bits(63, 0) & storeMask)).asUInt
    val waMergedData = ((down.response.bits.data.asBits & ~storeMask) | ((request.data << shift).asBits.bits(63, 0) & storeMask)).asUInt
    val storeDataHit = Wire(UInt(64))
    val probeReading = probeState.map(_ === 2.U(3)).getOrElse(false.B)
    val probeArraySector = probeWord.map(w => (invalidateIndex.asBits ## w.asBits).asUInt).getOrElse(arrayWord)
    val probeSector = if ways == 1 then probeArraySector else (probeSelection.asBits ## probeArraySector.asBits).asUInt
    val nextReadAddr = if concurrent then replayFire.?(replayReq.get.address, up.request.bits.address) else up.request.bits.address
    val earlyReadWord = io.earlyLoad.map(_.reqAddr.asBits.bits(indexBits + 5, 3).asUInt).getOrElse(0.U(indexBits + 3))
    val earlyReadIdx = io.earlyLoad.map(_.reqAddr.asBits.bits(indexBits + 5, 6).asUInt).getOrElse(0.U(indexBits))
    val wbbCopyReadWord = wbbCopyWord.map(w => (index.asBits ## w.asBits).asUInt).getOrElse(arrayWord)
    val viptCanRead = if parameter.enableViptFast then
      ((state === 0.U(3)) | (!commitActive & (state === 4.U(3)) & up.response.ready)) &
        !anyParkedValid & !commitActive & !replayValid.getOrElse(false.B) & !poisoned.getOrElse(false.B) &
        !invalidating & !wbbCopyBusy & (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
    else false.B
    val viptFire = if parameter.enableViptFast then viptCanRead & io.viptHint.get.valid & (!up.request.valid | viptTaken) else false.B
    viptUsePortWire := viptFire
    val viptReadWord = io.viptHint.map(_.word.asBits.bits(indexBits + 2, 0).asUInt).getOrElse(0.U(indexBits + 3))
    val viptReadIdx = io.viptHint.map(_.word.asBits.bits(indexBits + 2, 3).asUInt).getOrElse(0.U(indexBits))
    val upSramRead = up.request.valid & normalUpReadyWire & !viptTaken
    val readWord = wbbRdEn.?(wbbCopyReadWord, probeReading.?(probeArraySector,
      viptFire.?(viptReadWord, (upSramRead | replayFire).?(nextReadAddr.asBits.bits(indexBits + 5, 3).asUInt, earlyReadWord))))
    val bankBits = if probeWords > 1 then Integer.numberOfTrailingZeros(probeWords) else 0
    val readBank = if probeWords > 1 then
      val reg = RegInit(0.U(bankBits))
      when(upSramRead | replayFire | earlyFire | viptFire) { reg := readWord.asBits.bits(bankBits - 1, 0).asUInt }
      Some(reg)
    else None
    val dataRdEn = upSramRead | replayFire | probeReading | earlyFire | wbbRdEn | viptFire
    commitDrain := commitActive & !dataRdEn
    val dataWrAddr = commitDrain.?(commitWord.getOrElse(writeWord), writeWord)
    val dataWrEnPerWay = (0 until ways).map { w =>
      (filling & (if ways == 1 then true.B else selectedWay === w.U(wayBits))) |
        (commitDrain & (if ways == 1 then true.B else commitWay.get === w.U(wayBits)))
    }
    val dataWriteVal = commitDrain.?(commitData.getOrElse(data),
      storeUpdating.?(storeData, (waSingleLineMerge | waSingleWordMerge).?(waMergedData, down.response.bits.data)))
    val (wordReads, wideProbeWordReads) = if probeWords == 1 then
      val reads = (0 until ways).map { w =>
        StorageArray("data", wayWords, 64, readWord, dataWrAddr,
          dataWriteVal, dataWrEnPerWay(w), dataRdEn, io.clock)
      }
      (reads, None)
    else
      val bankReadAddr = readWord.asBits.bits(indexBits + 2, bankBits).asUInt
      val bankWriteAddr = dataWrAddr.asBits.bits(indexBits + 2, bankBits).asUInt
      val writeBank = dataWrAddr.asBits.bits(bankBits - 1, 0).asUInt
      val bankedReads = (0 until ways).map { w =>
        (0 until probeWords).map { b =>
          StorageArray(s"data_b$b", wayWords / probeWords, 64, bankReadAddr, bankWriteAddr,
            dataWriteVal,
            dataWrEnPerWay(w) & (writeBank === b.U(bankBits)),
            dataRdEn, io.clock)
        }
      }
      val muxedReads = bankedReads.map { banks =>
        val out = Wire(UInt(64))
        out := banks.head
        for b <- 1 until probeWords do when(readBank.get === b.U(bankBits)) { out := banks(b) }
        out
      }
      val wideReads = bankedReads.map(banks => banks.reverse.map(_.asBits).reduce(_ ## _).asUInt)
      (muxedReads, Some(wideReads))
    val probeIndex = io.probe.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt
    val probeTagReading = if parameter.dCacheWriteback then probeAccepted else false.B
    val tagReadIdx = probeTagReading.?(probeIndex, viptFire.?(viptReadIdx, (upSramRead | replayFire).?(nextReadAddr.asBits.bits(indexBits + 5, 6).asUInt, earlyReadIdx)))
    val tagRdEn = upSramRead | replayFire | probeTagReading | earlyFire | viptFire
    val tagWrEnPerWay = (0 until ways).map(w => (wordFilling | publish) & (if ways == 1 then true.B else selectedWay === w.U(wayBits)))
    val tagReads = (0 until ways).map { w =>
      StorageArray("dataTags", sets, tagBits,
        tagReadIdx, index, tag, tagWrEnPerWay(w), tagRdEn, io.clock)
    }
    val wordOff = request.address.asBits.bits(5, 3).asUInt
    val wayLineValids = (0 until ways).map { w =>
      val waySlice = valid.bits((w + 1) * wayWords - 1, w * wayWords)
      (waySlice.asUInt >> (index.asBits ## 0.B(3)).asUInt).asBits.bits(7, 0)
    }
    val wayWordValids = wayLineValids.map(lv => (lv.asUInt >> wordOff).asBits.bit(0))
    val wayTagEq = (0 until ways).map(w => tagReads(w) === tag)
    val wayPresent = wayLineValids.map(_ =/= 0.B(8))
    val wayMatches = (0 until ways).map(w => wayPresent(w) & wayTagEq(w))
    val wayDirtyBits = dirtyLines.map { d =>
      (0 until ways).map { w =>
        val dSlice = d.bits((w + 1) * sets - 1, w * sets)
        (dSlice.asUInt >> index).asBits.bit(0)
      }
    }
    if ways > 1 then
      val chosenWay = computeChosenWay(ways, wayBits, index, wayPresent, wayMatches, lru, plru)
      when(state === 1.U(3)) {
        selectedWay := chosenWay
        way.get := selectedWay
      }
      if parameter.dCacheWriteback then
        val probeUpperZero =
          if parameter.physicalAddressBits < 64 then probeAddress.asBits.bits(63, parameter.physicalAddressBits) === 0.B(64 - parameter.physicalAddressBits)
          else true.B
        val matching = (0 until ways).map { w =>
          val pSlice = valid.bits((w + 1) * wayWords - 1, w * wayWords)
          probeUpperZero &
            (tagReads(w) === probeAddress.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt) &
            ((pSlice.asUInt >> (invalidateIndex.asBits ## 0.B(3)).asUInt).asBits.bits(7, 0) =/= 0.B(8))
        }
        val matchedProbeWay = (0 until ways).reverse.foldLeft[Referable[UInt]](0.U(wayBits)) { (acc, w) =>
          matching(w).?(w.U(wayBits), acc)
        }
        when(probeState.get === 1.U(3)) { probeSelection := matchedProbeWay; probeWay.get := probeSelection }
    val tagRead = selectWay(tagReads, selectedWay, tagBits)
    val arraySelection = probeActive.?(probeSelection, selectedWay)
    val wordRead = selectWay(wordReads, arraySelection, 64)
    val wideProbeDataRead = wideProbeWordReads.map(wrs => selectWay(wrs, arraySelection, parameter.probeDataBits))
    val dirtyRdEn = upSramRead | replayFire | probeReading | wbbRdEn
    val clearingDirty = if parameter.dCacheWriteback then probeCompleted & (io.probe.response.bits.mask =/= 0.U(parameter.probeDataBits / 8)) else false.B
    val dirtyWrAddr = clearingDirty.?(probeArraySector, dataWrAddr)
    val dirtyWrEnPerWay = (0 until ways).map { w =>
      dataWrEnPerWay(w) | (clearingDirty & (if ways == 1 then true.B else probeSelection === w.U(wayBits)))
    }
    val nextLocalDirty = Option.when(parameter.dCacheWriteback)(Wire(UInt(8)))
    val (dirtyRead, wideProbeDirtyRead) = if !parameter.dCacheWriteback then (None, None) else
      val accessMask = (request.mask << request.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
      val dirtyWriteVal = commitDrain.?(commitDirty.get,
        (waSingleLineMerge | waSingleWordMerge).?(accessMask,
          (storeUpdating & acquireActive).?((storedDirty.get.asBits | accessMask.asBits).asUInt, 0.U(8))))
      if probeWords == 1 then
        val reads = (0 until ways).map { w =>
          StorageArray("dataDirty", wayWords, 8, readWord, dirtyWrAddr,
            clearingDirty.?(0.U(8), dirtyWriteVal), dirtyWrEnPerWay(w), dirtyRdEn, io.clock)
        }
        val readVal = selectWay(reads, arraySelection, 8)
        nextLocalDirty.get := (readVal.asBits | accessMask.asBits).asUInt
        (Some(readVal), None)
      else
        val bankReadAddr = readWord.asBits.bits(indexBits + 2, bankBits).asUInt
        val bankWriteAddr = dirtyWrAddr.asBits.bits(indexBits + 2, bankBits).asUInt
        val writeBank = dataWrAddr.asBits.bits(bankBits - 1, 0).asUInt
        val bankedDirty = (0 until ways).map { w =>
          (0 until probeWords).map { b =>
            StorageArray(s"dataDirty_b$b", wayWords / probeWords, 8, bankReadAddr, bankWriteAddr,
              clearingDirty.?(0.U(8), dirtyWriteVal),
              (dataWrEnPerWay(w) & (writeBank === b.U(bankBits))) |
                (clearingDirty & (if ways == 1 then true.B else probeSelection === w.U(wayBits))),
              dirtyRdEn, io.clock)
          }
        }
        val muxedDirty = bankedDirty.map { banks =>
          val out = Wire(UInt(8))
          out := banks.head
          for b <- 1 until probeWords do when(readBank.get === b.U(bankBits)) { out := banks(b) }
          out
        }
        val readVal = selectWay(muxedDirty, arraySelection, 8)
        nextLocalDirty.get := (readVal.asBits | accessMask.asBits).asUInt
        val sectorBits = indexBits + 3 + (if ways == 1 then 0 else wayBits)
        val wideMasks = bankedDirty.map { banks =>
          (0 until probeWords).reverse.map { b =>
            val sectorValid = (valid.asUInt >> (probeSector + b.U(sectorBits)).asBits.bits(sectorBits - 1, 0).asUInt).asBits.bit(0)
            sectorValid.?(banks(b).asBits, 0.B(8))
          }.reduce(_ ## _).asUInt
        }
        val wideVal = selectWay(wideMasks, arraySelection, parameter.probeDataBits / 8)
        (Some(readVal), Some(wideVal))
    val hit = (if ways == 1 then readWordValid.get & wayTagEq.head
      else (0 until ways).map(w => wayWordValids(w) & wayTagEq(w)).reduce(_ | _)) & !responseCollision & !invalidated
    val anyWayTagMatch = wayMatches.reduce(_ | _)
    val curLineDirty = wayDirtyBits.map { bits =>
      if ways == 1 then bits.head
      else (1 until ways).foldLeft[Referable[Bool]](bits.head)((acc, w) => (selectedWay === w.U(wayBits)).?(bits(w), acc))
    }.getOrElse(false.B)
    val canLocalStoreHit = (singleHartWriteback.B | (parameter.dCacheWriteback.B & curLineDirty)) & !probeActive
    val hitWord = if ways == 1 then wordReads.head else
      val hitBits = (0 until ways).map(w => wayMatches(w).?(wordReads(w).asBits, 0.B(64)))
      Iterator.iterate(hitBits)(_.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g.head).toIndexedSeq)
        .dropWhile(_.size > 1).next().head.asUInt
    storeDataHit := ((hitWord.asBits & ~storeMask) | ((request.data << shift).asBits.bits(63, 0) & storeMask)).asUInt
    localStoreHit := canLocalStoreHit & (state === 1.U(3)) & request.write & cacheable & hit
    val hitRaw = buildHitRaw(hitWord, request.address.asBits.bits(2, 0))
    val readMask = Wire(UInt(64))
    readMask := ((BigInt(1) << 64) - 1).U(64)
    for size <- 0 to 2 do
      when(request.size === size.U(3)) { readMask := ((BigInt(1) << (8 << size)) - 1).U(64) }
    val hitData = (hitRaw.asBits & readMask.asBits).asUInt
    val refillData = ((down.response.bits.data >> shift).asBits & readMask.asBits).asUInt
    val hitResponse = (state === 1.U(3)) & cacheable & hit & (!request.write | canLocalStoreHit)
    io.miss.foreach(_ := (state === 1.U(3)) & cacheable & !hit)
    val (viptHitNow, viptHitData) = connectViptAndRepl(
      parameter, io, ways, wayBits, indexBits, wayWords, sets, state, valid, index, selectedWay,
      lru, plru, viptValid, viptWord, viptWordValids, viptFire, viptReadWord, anyParkedValid,
      commitActive, replayValid, poisoned, invalidating, wbbCopyBusy, upWbbBlock, probeActive,
      tagReads, wordReads, hitResponse, wordFilling, publish, storeUpdating
    )
    viptHitNowWire := viptHitNow
    val needsRelease = if !parameter.dCacheWriteback then false.B else
      (eligible | writeAllocCand) & !hit & curLineDirty & (lineCandidate | writeAllocLineCand | !anyWayTagMatch)
    val startLine = (state === 1.U(3)) & !hitResponse & !hit & (lineCandidate | writeAllocLineCand) & !needsRelease
    connectProbeAndWatch(
      parameter, io, ways, indexBits, tagBits, words, probeWords, state, request, valid, dirtyLines,
      probeState, probeRequest, probeWord, probeMatch, probeData, probeMask, probeAddress,
      probeSelection, probeLineIndex, probeLineMask, probeSector, probeAccepted, probeCompleted,
      probeWbbHit, commitActive, wbbCopyBusy, wbbCopyFinish, tagReads, wordRead, wideProbeDataRead,
      dirtyRead, wideProbeDirtyRead, lineIndex, storeUpdating, acquireActive, localStoreHit,
      waSingleCommit, storeComplete, responseFault
    )
    val critBeatNow = if hasEarlyRestart then
      lineFilling & !writeAllocActive & !earlyRespSent.get & !earlyRespPending.get &
        (beat.get === request.address.asBits.bits(5, 3).asUInt)
    else false.B
    val beat7Direct = if parameter.enableDataBurstRefill then
      publish & !earlyRespSent.getOrElse(false.B) & !earlyRespPending.getOrElse(false.B) &
        !critBeatNow & (!writeAllocActive | singleHartWriteback.B)
    else false.B
    val earlyRespNow = critBeatNow | earlyRespPending.getOrElse(false.B)
    val singleNormalReady = ((state === 0.U(3)) | (!commitActive & up.response.valid & up.response.ready & ((state === 4.U(3)) | hitResponse | beat7Direct))) &
      !commitConflict & !storeSameWord & !upWbbBlock & (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
    normalUpReadyWire := singleNormalReady
    up.request.ready := singleNormalReady
    up.response.valid := (state === 4.U(3)) | hitResponse | viptHitNow | earlyRespNow | beat7Direct
    val normalRespData = (request.write & !request.atomic).?(0.U(64),
      hitResponse.?(hitData,
        critBeatNow.?(refillData,
          beat7Direct.?((beat.getOrElse(0.U(3)) === request.address.asBits.bits(5, 3).asUInt).?(refillData, data), data))))
    up.response.bits.data := viptHitNow.?(viptHitData, normalRespData)
    up.response.bits.fault := !(hitResponse | viptHitNow | earlyRespNow | beat7Direct) & fault
    up.response.bits.tag := viptHitNow.?(up.request.bits.tag, request.tag)
    up.response.bits.last := true.B
    val transmit = if !hasMultiMshr then request else
      val selected = Wire(new MemoryRequest(parameter))
      selected :<= request
      for p <- 0 until numParked do
        when(offered.get & parkedValid(p) & (offerTag.get === parked(p).request.tag)) { selected :<= parked(p).request }
      selected
    def transmitFlag(active: Referable[Bool], saved: Referable[DataCacheContext] => Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
      if !hasMultiMshr then active else
        (0 until numParked).foldLeft[Referable[Bool]](active) { (acc, p) =>
          (offered.get & parkedValid(p) & (offerTag.get === parked(p).request.tag)).?(saved(parked(p)), acc)
        }
    val transmitExpanded = transmitFlag(expanded, _.expanded)
    val transmitLine = transmitFlag(lineActive, _.line.getOrElse(false.B))
    val transmitRelease = transmitFlag(releaseActive, _.releasing.getOrElse(false.B))
    val transmitAcquiring = transmitFlag(acquireActive, _.acquiring.getOrElse(false.B))
    val transmitWriteAlloc = transmitFlag(writeAllocActive, _.writeAlloc.getOrElse(false.B))
    val transmitFault = transmitFlag(fault, _.fault)
    val transmitVictim = if !parameter.dCacheWriteback then 0.U(64) else if !hasMultiMshr then victim.get else
      val out = Wire(UInt(64))
      out := victim.get
      for p <- 0 until numParked do
        when(offered.get & parkedValid(p) & (offerTag.get === parked(p).request.tag)) { out := parked(p).victim.get }
      out
    down.request.valid := offered.getOrElse(state === 2.U(3))
    driveDownstreamRequest(parameter, down.request.bits, transmit, transmitWriteAlloc,
      transmitExpanded, transmitLine, transmitAcquiring, transmitRelease, transmitFault, transmitVictim)
    down.response.ready := ((state === 3.U(3)) | (if parameter.enableDataBurstRefill then state === 5.U(3) else false.B)) & !probeActive & !commitActive
    when(state === 1.U(3)) {
      sameTag := tagRead === tag
      storeHit := request.write & cacheable & hit
      acquiring.foreach(_ := request.write & cacheable & hit & !localStoreHit)
      releasing.foreach(_ := (if hasWbb then false.B else needsRelease))
      storedDirty.foreach(_ := dirtyRead.get)
      victim.foreach(_ := (0.B(64 - parameter.physicalAddressBits) ## tagRead.asBits ## index.asBits ## 0.B(6)).asUInt)
      data := request.write.?(wordRead, hitData)
      when(hitResponse) {
        fault := false.B; state := 4.U(3)
      }.otherwise {
        expanded := (widening & !lineCandidate) | (writeAllocWordCand & !hit)
        line.foreach(_ := lineCandidate | (writeAllocLineCand & !hit))
        writeAlloc.foreach(_ := writeAllocCand & !hit)
        state := (if hasWbb then needsRelease.?(6.U(3), 2.U(3)) else 2.U(3))
      }
    }
    if hasWbb then
      buildWritebackBuffer(
        parameter, ways, io.wb.get, wbbValid.get, wbbAddr.get, wbbData.get, wbbMask.get,
        wbbHead.get, wbbTail.get, wbbCount.get, wbbInFlight.get, wbbRetries.get,
        wbbCopyState.get, wbbCopyWord.get, wbbCopyCap.get, wbbCopyCapWord.get,
        wbbFull, wbbCopyFinish, wbbSkipCopy, state, sameTag, invalidated, fault,
        dirtyLines.get, valid, lineIndex, index, selectedWay, victim.get, wordRead,
        dirtyRead.get, commitActive, probeActive, io.probe.request.valid
      )
    commitValid.foreach { cv =>
      when(commitDrain) { cv := false.B }
      when(localStoreHit) {
        cv := true.B
        commitWay.foreach(_ := selectedWay)
        commitWord.get := arrayWord
        commitData.get := storeDataHit
        commitDirty.get := nextLocalDirty.get
      }
    }
    when(capture) { state := 3.U(3); when(releaseActive) { fault := false.B } }
    val activeDownReqFire = down.request.valid & down.request.ready & offered.map(_ => offerTag.get === request.tag).getOrElse(true.B)
    when(activeDownReqFire & !acquireActive & !storeHit & !releaseActive) { invalidated := false.B }
    when(responding) {
      when(releaseActive) {
        if parameter.dCacheWriteback then
          fault := fault | responseFault | !down.response.bits.last
          when(down.response.bits.last) {
            state := 2.U(3)
            when(releaseDone) {
              releasing.get := false.B; invalidated := false.B; sameTag := false.B; fault := false.B
            }.otherwise {
              val retries = releaseRetries.get
              when(retries === 3.U(2)) {
                releasing.get := false.B
                expanded := false.B
                line.foreach(_ := false.B)
                writeAlloc.foreach(_ := false.B)
                fault := true.B
                state := 4.U(3)
              }.otherwise {
                retries := (retries + 1.U(2)).asBits.bits(1, 0).asUInt
              }
            }
          }
      }.otherwise { when(lineActive) {
        if parameter.enableDataBurstRefill then
          val earlyAlreadyDone = earlyRespSent.getOrElse(false.B) | (critBeatNow & up.response.ready)
          fault := fault | lineFault | invalidated | collision
          when((state === 3.U(3)) & (beat.get === request.address.asBits.bits(5, 3).asUInt)) {
            data := writeAllocActive.?(down.response.bits.data, refillData)
          }
          if hasEarlyRestart then
            when(critBeatNow) {
              when(up.response.ready) { earlyRespSent.get := true.B }
                .otherwise { earlyRespPending.get := true.B }
            }
          when(down.response.bits.last) {
            line.get := false.B
            when(earlyAlreadyDone) {
              writeAlloc.foreach(_ := false.B)
              earlyRespSent.foreach(_ := false.B)
              earlyRespPending.foreach(_ := false.B)
              fault := false.B
              state := 0.U(3)
            }.otherwise { when(earlyRespPending.getOrElse(false.B)) {
              writeAlloc.foreach(_ := false.B)
              earlyRespPending.foreach(_ := false.B)
              earlyRespSent.foreach(_ := false.B)
              fault := false.B
              state := up.response.ready.?(0.U(3), 4.U(3))
            }.otherwise { when((state === 5.U(3)) | lineFault | fault | invalidated | collision) {
              writeAlloc.foreach(_ := false.B)
              fault := true.B; state := 2.U(3)
            }.otherwise {
              when(writeAllocActive) {
                writeAlloc.foreach(_ := false.B)
                if singleHartWriteback then
                  data := 0.U(64); fault := false.B; state := (beat7Direct & up.response.ready).?(0.U(3), 4.U(3))
                else
                  storeHit := true.B
                  acquiring.foreach(_ := true.B)
                  storedDirty.foreach(_ := 0.U(8))
                  state := 2.U(3)
              }.otherwise { state := (beat7Direct & up.response.ready).?(0.U(3), 4.U(3)) }
            } } }
          }.otherwise {
            when(state === 3.U(3)) {
              when(lastWord) { state := 5.U(3) }
                .otherwise { beat.get := (beat.get + 1.U(3)).asBits.bits(2, 0).asUInt }
            }
          }
      }.otherwise {
        when(writeAllocActive) {
          writeAlloc.foreach(_ := false.B)
          expanded := false.B
          when(responseFault | invalidated | collision) {
            storeHit := false.B; acquiring.foreach(_ := false.B); fault := true.B; state := 2.U(3)
          }.otherwise {
            if singleHartWriteback then
              data := 0.U(64); fault := false.B; state := 4.U(3)
            else
              data := down.response.bits.data
              storeHit := true.B
              acquiring.foreach(_ := true.B)
              storedDirty.foreach(_ := 0.U(8))
              state := 2.U(3)
          }
        }.otherwise {
          when(acquireActive & !responseFault & (invalidated | collision)) {
            acquiring.foreach(_ := false.B); storeHit := false.B; state := 2.U(3)
          }.otherwise { when(expanded & responseFault) { expanded := false.B; fault := true.B; state := 2.U(3) }
            .otherwise {
              data := expanded.?(refillData, down.response.bits.data)
              fault := responseFault
              state := 4.U(3)
            }
          }
        }
      } }
    }
    if hasEarlyRestart then
      when(earlyRespPending.get & up.response.ready & !(responding & lineActive & down.response.bits.last)) {
        earlyRespPending.get := false.B
        earlyRespSent.get := true.B
      }
    val earlyBgFinish = if hasEarlyRestart then
      responding & !releaseActive & lineActive & down.response.bits.last &
        (earlyRespSent.get | (critBeatNow & up.response.ready) | (earlyRespPending.get & up.response.ready))
    else false.B
    val activeComplete = (up.response.valid & up.response.ready & ((state === 4.U(3)) | hitResponse | beat7Direct)) | earlyBgFinish
    val allocated = sameTag.?(valid, valid & ~lineMask) | mask
    val clearLine = startLine | storeFailed | releaseDone | wbbCopyFinish | wbbSkipCopy
    val nextValid = clearLine.?(valid & ~lineMask, publish.?(valid | lineMask, wordFilling.?(allocated, valid)))
    when(clearLine | publish | wordFilling | invalidating) { valid := invalidating.?(nextValid & ~invalidateMask, nextValid) }
    when(up.response.valid & up.response.ready & ((state === 4.U(3)) | hitResponse | beat7Direct)) { state := 0.U(3) }
    when(mshrInvalidating) {
      when((state =/= 0.U(3)) & (invalidateIndex === index)) { invalidated := true.B }
    }
    val pipeMiss = if concurrent then reading & (state === 1.U(3)) & !hitResponse else false.B
    val loadReq = (reading & !pipeMiss & !viptHitNow) | replayFire
    val loadedReq = if concurrent then replayFire.?(replayReq.get, up.request.bits) else up.request.bits
    when(loadReq) {
      request :<= loadedReq
      readWordValid.foreach(_ := (valid.asUInt >> loadedReq.address.asBits.bits(indexBits + 5, 3).asUInt).asBits.bit(0))
      invalidated := mshrInvalidating &
        (invalidateIndex === loadedReq.address.asBits.bits(indexBits + 5, 6).asUInt)
      expanded := false.B
      line.foreach(_ := false.B)
      beat.foreach(_ := 0.U(3))
      earlyRespSent.foreach(_ := false.B)
      earlyRespPending.foreach(_ := false.B)
      fault := false.B
      storeHit := false.B
      acquiring.foreach(_ := false.B)
      releasing.foreach(_ := false.B)
      releaseRetries.foreach(_ := 0.U(2))
      writeAlloc.foreach(_ := false.B)
      state := 1.U(3)
    }
    val parkWire = Option.when(hasMultiMshr)(Wire(Bool()))
    parkWire.foreach(_ := false.B)
    val switchWire = Option.when(hasMultiMshr)(Wire(Bool()))
    switchWire.foreach(_ := false.B)
    val restoreWire = Option.when(hasMultiMshr)(Wire(Bool()))
    restoreWire.foreach(_ := false.B)
    val matchSelWires = Seq.fill(numParked)(Wire(Bool()))
    matchSelWires.foreach(_ := false.B)
    val firstSelWires = Seq.fill(numParked)(Wire(Bool()))
    firstSelWires.foreach(_ := false.B)
    if hasMultiMshr then
      buildMultiMshr(
        parameter, io, indexBits, tagBits, concurrent, singleHartWriteback, numParked,
        state, request, data, fault, valid, invalidated, sameTag, storeHit, expanded,
        way, acquiring, releasing, releaseRetries, victim, storedDirty, writeAlloc, line, beat,
        parked, parkedValid, anyParkedValid, replayValid, replayReq, replayFire,
        offered.get, offerTag.get, poisoned.get, earlyPending, earlyWordValid, earlyLineIdx, earlyFire,
        index, invalidateIndex, mshrInvalidating, invalidating, collision, waiting,
        offerBlocksResp, offerBlocksActive, currentMatch, capture, reading, responding,
        eligible, cacheable, hitResponse, pipeMiss, commitActive, commitConflict, storeSameWord,
        probeActive, upWbbBlock, replayWbbBlock, wbbEmpty, wbbCopyBusy, tagReads, wordReads,
        parkWire.get, switchWire.get, restoreWire.get, matchSelWires, firstSelWires,
        normalUpReadyWire, viptUsePortWire, viptHitNowWire, earlyRespBusy, activeComplete
      )
    layer("DV"):
      val sampleValid = Wire(Bool())
      val sampleAddress = Wire(UInt(64))
      val sampleData = Wire(UInt(64))
      val sampleSize = Wire(UInt(3))
      val sampleTag = Wire(UInt(8))
      val viptSample = viptHitNow & up.response.ready
      sampleValid := (hitResponse & !request.write) | viptSample
      sampleAddress := viptSample.?(up.request.bits.address, request.address)
      sampleData := viptSample.?(viptHitData, hitData)
      sampleSize := viptSample.?(up.request.bits.size, request.size)
      sampleTag := viptSample.?(up.request.bits.tag, request.tag)
      probe.sampleValid <== sampleValid
      probe.sampleAddress <== sampleAddress
      probe.sampleData <== sampleData
      probe.sampleSize <== sampleSize
      probe.sampleTag <== sampleTag
    DitDahA1CoreFormal.dataCache(
      parameter, io, indexBits, words, state, valid, dirtyLines, probeState,
      Option.when(numParked > 0)(anyParkedValid), replayValid, earlyPending,
      dataRdEn, dataWrEnPerWay, readWord, dataWrAddr,
      tagRdEn, tagWrEnPerWay, tagReadIdx, index,
      dirtyRdEn, dirtyWrEnPerWay, readWord, dirtyWrAddr,
      parkedValid, parked, request, hitResponse, waSingleCommit | (storeUpdating & acquireActive),
      parkWire, offered, probeMshrInvalidating, probeMatch, invalidateIndex,
      invalidated, switchWire, restoreWire, matchSelWires, firstSelWires,
      wbbValid, wbbAddr, wbbHead, wbbCount, wbbInFlight, Option.when(hasWbb)(wbbCopyFinish)
    )
