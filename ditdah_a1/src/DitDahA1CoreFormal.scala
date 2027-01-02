// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Whitebox Formal-layer properties for scalar core, cache, coherence, and CSR units. */
object DitDahA1CoreFormal:
  def dataCache(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1DataCacheIO],
    indexBits: Int,
    words: Int,
    state: Referable[UInt],
    valid: Referable[Bits],
    dirtyLines: Option[Referable[Bits]],
    probeState: Option[Referable[UInt]],
    parkedValid: Option[Referable[Bool]],
    replayValid: Option[Referable[Bool]],
    earlyPending: Option[Referable[Bool]],
    dataRdEn: Referable[Bool],
    dataWrEnPerWay: Seq[Referable[Bool]],
    dataRdAddr: Referable[UInt],
    dataWrAddr: Referable[UInt],
    tagRdEn: Referable[Bool],
    tagWrEnPerWay: Seq[Referable[Bool]],
    tagRdAddr: Referable[UInt],
    tagWrAddr: Referable[UInt],
    dirtyRdEn: Referable[Bool],
    dirtyWrEnPerWay: Seq[Referable[Bool]],
    dirtyRdAddr: Referable[UInt],
    dirtyWrAddr: Referable[UInt],
    parkedValidVec: Seq[Referable[Bool]],
    parkedCtxVec: Seq[Referable[DataCacheContext]],
    activeRequest: Referable[MemoryRequest],
    hitResponse: Referable[Bool],
    storeCommitEvent: Referable[Bool],
    parkSignal: Option[Referable[Bool]],
    offeredSignal: Option[Referable[Bool]],
    probeMshrInvalidating: Referable[Bool],
    probeMatch: Option[Referable[Bool]],
    invalidateIndex: Referable[UInt],
    activeInvalidated: Referable[Bool],
    switchSignal: Option[Referable[Bool]],
    restoreSignal: Option[Referable[Bool]],
    matchSelVec: Seq[Referable[Bool]],
    firstSelVec: Seq[Referable[Bool]],
    beat7Direct: Referable[Bool],
    acquireActive: Referable[Bool],
    storeHit: Referable[Bool],
    releaseActive: Referable[Bool],
    collision: Referable[Bool],
    wbbValid: Option[Seq[Referable[Bool]]] = None,
    wbbAddr: Option[Seq[Referable[UInt]]] = None,
    wbbHead: Option[Referable[UInt]] = None,
    wbbCount: Option[Referable[UInt]] = None,
    wbbInFlight: Option[Referable[Bool]] = None,
    wbbCopyFinish: Option[Referable[Bool]] = None,
    isPrefetch: Option[Referable[Bool]] = None,
    coalValid: Option[Seq[Referable[Bool]]] = None,
    coalTag: Option[Seq[Referable[UInt]]] = None,
    coalReady: Option[Seq[Referable[Bool]]] = None,
    coalRespTake: Option[Referable[Bool]] = None
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val ways = parameter.dCacheWays
    if parkedValidVec.isEmpty then
      DitDahA1Formal.safety(parameter):
        if parameter.enableDataBurstRefill then
          DitDahA1Formal.assertActive(!beat7Direct | !io.upstream.request.ready, "dcache_direct_blocks_accept")
        val checkNext = RegInit(false.B)
        val expected = RegInit(false.B)
        checkNext := (state === 2.U(3)) & io.downstream.request.valid & io.downstream.request.ready &
          !acquireActive & !storeHit & !releaseActive
        expected := collision | (activeInvalidated & (!parameter.dCacheWriteback).B)
        DitDahA1Formal.assertActive(!checkNext | (activeInvalidated === expected), "dcache_invalidation_on_accept")
      DitDahA1Formal.cover(parameter):
        if parameter.enableDataBurstRefill then
          DitDahA1Formal.coverActive(beat7Direct & io.upstream.response.ready & io.upstream.request.valid, "dcache_direct_contended")
        DitDahA1Formal.coverActive((state === 2.U(3)) & io.downstream.request.valid & io.downstream.request.ready &
          !acquireActive & !storeHit & !releaseActive & activeInvalidated & !collision, "dcache_accept_after_inv")
    // READ_FIRST SRAM zero-RUW invariants across all ways and arrays.
    DitDahA1Formal.safety(parameter):
      for w <- 0 until ways do
        DitDahA1Formal.assertActive(
          !(dataRdEn & dataWrEnPerWay(w) & (dataRdAddr === dataWrAddr)),
          s"dcache_no_ruw_data_way_$w"
        )
        DitDahA1Formal.assertActive(
          !(tagRdEn & tagWrEnPerWay(w) & (tagRdAddr === tagWrAddr)),
          s"dcache_no_ruw_tag_way_$w"
        )
        if parameter.dCacheWriteback then
          DitDahA1Formal.assertActive(
            !(dirtyRdEn & dirtyWrEnPerWay(w) & (dirtyRdAddr === dirtyWrAddr)),
            s"dcache_no_ruw_dirty_way_$w"
          )
      if parkedValidVec.nonEmpty then
        val activeIdx = activeRequest.address.asBits.bits(indexBits + 5, 6).asUInt
        val activeBusy = state =/= 0.U(3)
        for p <- parkedValidVec.indices do
          val pIdx = parkedCtxVec(p).request.address.asBits.bits(indexBits + 5, 6).asUInt
          DitDahA1Formal.assertActive(
            !(activeBusy & parkedValidVec(p)) | (activeRequest.tag =/= parkedCtxVec(p).request.tag),
            s"dcache_mshr_distinct_tag_active_p$p"
          )
          DitDahA1Formal.assertActive(
            !(activeBusy & parkedValidVec(p)) | (activeIdx =/= pIdx),
            s"dcache_mshr_distinct_set_active_p$p"
          )
          for q <- (p + 1) until parkedValidVec.size do
            val qIdx = parkedCtxVec(q).request.address.asBits.bits(indexBits + 5, 6).asUInt
            DitDahA1Formal.assertActive(
              !(parkedValidVec(p) & parkedValidVec(q)) | (parkedCtxVec(p).request.tag =/= parkedCtxVec(q).request.tag),
              s"dcache_mshr_distinct_tag_p${p}_p$q"
            )
            DitDahA1Formal.assertActive(
              !(parkedValidVec(p) & parkedValidVec(q)) | (pIdx =/= qIdx),
              s"dcache_mshr_distinct_set_p${p}_p$q"
            )
        // Never park while a downstream offer is pending.
        parkSignal.foreach { p =>
          offeredSignal.foreach { o =>
            DitDahA1Formal.assertActive(!p | !o, "dcache_park_requires_not_offered")
          }
        }
        // Invalidating probe matching an in-flight or parked MSHR line sets invalidated even when probeMatch is false.
        val probeMissInv = probeMshrInvalidating & !probeMatch.getOrElse(false.B)
        val waitingActive = (state === 3.U(3)) | (if parameter.enableDataBurstRefill then state === 5.U(3) else false.B)
        val activeMatchInv = probeMissInv & waitingActive & (activeIdx === invalidateIndex)
        val sw = switchSignal.getOrElse(false.B)
        val rst = restoreSignal.getOrElse(false.B)
        val prevActiveHitNoSw = RegInit(false.B)
        val noActChange = !sw & !(io.upstream.request.valid & io.upstream.request.ready) & !(io.downstream.response.valid & io.downstream.response.ready)
        prevActiveHitNoSw := activeMatchInv & noActChange
        DitDahA1Formal.assertActive(!prevActiveHitNoSw | activeInvalidated, "dcache_probe_miss_invalidates_active_mshr")
        for p <- parkedValidVec.indices do
          val pIdx = parkedCtxVec(p).request.address.asBits.bits(indexBits + 5, 6).asUInt
          val parkedMatchInv = probeMissInv & parkedValidVec(p) & (pIdx === invalidateIndex)
          val prevParkedStay = RegInit(false.B)
          prevParkedStay := parkedMatchInv & !(sw & matchSelVec(p)) & !(rst & firstSelVec(p))
          DitDahA1Formal.assertActive(!prevParkedStay | parkedCtxVec(p).invalidated, s"dcache_probe_miss_invalidates_parked_mshr_$p")
          val prevSwToParked = RegInit(false.B)
          prevSwToParked := activeMatchInv & sw & matchSelVec(p)
          DitDahA1Formal.assertActive(!prevSwToParked | parkedCtxVec(p).invalidated, s"dcache_probe_miss_invalidates_switched_to_parked_$p")
          val prevSwToActive = RegInit(false.B)
          prevSwToActive := parkedMatchInv & sw & matchSelVec(p)
          DitDahA1Formal.assertActive(!prevSwToActive | activeInvalidated, s"dcache_probe_miss_invalidates_switched_to_active_$p")
          val prevRestore = RegInit(false.B)
          prevRestore := rst & firstSelVec(p) & (parkedMatchInv | parkedCtxVec(p).invalidated)
          DitDahA1Formal.assertActive(!prevRestore | activeInvalidated, s"dcache_probe_invalidated_restore_to_active_$p")
      val (downBits, downWidth) = DitDahA1Formal.packMemoryRequest(parameter, io.downstream.request.bits)
      val prevDownStall = RegInit(false.B)
      val prevDownBits = Reg(Bits(downWidth))
      prevDownStall := io.downstream.request.valid & !io.downstream.request.ready
      prevDownBits := downBits
      DitDahA1Formal.assertActive(!prevDownStall | io.downstream.request.valid, "dcache_down_req_valid_stable")
      DitDahA1Formal.assertActive(!prevDownStall | (downBits === prevDownBits), "dcache_down_req_bits_stable")
      wbbValid.foreach { wv =>
        val wa = wbbAddr.get
        val wh = wbbHead.get
        val wc = wbbCount.get
        val wif = wbbInFlight.get
        val wbbN = wv.size
        val wbbBits = Integer.numberOfTrailingZeros(wbbN)
        val wbbCntBits = wbbBits + 1
        val wPop = wv.map(v => (0.B(wbbCntBits - 1) ## v.asBits).asUInt)
          .reduce((a, b) => (a + b).asBits.bits(wbbCntBits - 1, 0).asUInt)
        DitDahA1Formal.assertActive(wc <= wbbN.U(wbbCntBits), "dcache_wbb_count_bounded")
        DitDahA1Formal.assertActive(wPop === wc, "dcache_wbb_valid_matches_count")
        val headV = (0 until wbbN).map(k => (wh === k.U(wbbBits)) & wv(k)).reduce(_ | _)
        DitDahA1Formal.assertActive(!wif | headV, "dcache_wbb_inflight_head_valid")
        val reqLine = activeRequest.address.asBits.bits(parameter.physicalAddressBits - 1, 6).asUInt
        val reqHitWbb = (0 until wbbN).map(k => wv(k) & (wa(k) === reqLine)).reduce(_ | _)
        DitDahA1Formal.assertActive(!((state === 1.U(3)) & reqHitWbb), "dcache_wbb_no_state1_line_alias")
        io.wb.foreach { wbPort =>
          val wbPay = wbPort.request.bits.address.asBits ## wbPort.request.bits.mask.asBits ## wbPort.request.bits.data.asBits
          DitDahA1Formal.assertDecoupledStable(wbPort.request.valid, wbPort.request.ready, wbPay, wbPay.width, "dcache_wbb_req_stable")
        }
      }
      isPrefetch.foreach { pf =>
        val coalTake = coalRespTake.getOrElse(false.B)
        DitDahA1Formal.assertActive(!(pf & io.upstream.response.valid & !coalTake), "dcache_pf_never_emits_up_resp")
      }
      coalValid.foreach { cv =>
        val ct = coalTag.get
        for c <- cv.indices do
          for d <- (c + 1) until cv.size do
            DitDahA1Formal.assertActive(!(cv(c) & cv(d)) | (ct(c) =/= ct(d)), s"dcache_coal_distinct_tag_${c}_$d")
      }
    if parkedValidVec.nonEmpty || parameter.dCacheWriteAllocate || wbbValid.nonEmpty || isPrefetch.nonEmpty || coalValid.nonEmpty then
      DitDahA1Formal.cover(parameter):
        if parkedValidVec.nonEmpty then
          DitDahA1Formal.coverActive(parkedValidVec.foldLeft[Referable[Bool]](false.B)(_ | _) & hitResponse, "dcache_cover_hit_under_miss")
          val activeIdxCov = activeRequest.address.asBits.bits(indexBits + 5, 6).asUInt
          val waitingCov = (state === 3.U(3)) | (if parameter.enableDataBurstRefill then state === 5.U(3) else false.B)
          val probeMissCov = probeMshrInvalidating & !probeMatch.getOrElse(false.B) & waitingCov & (activeIdxCov === invalidateIndex)
          DitDahA1Formal.coverActive(probeMissCov, "dcache_cover_probe_miss_invalidates_mshr")
        if parameter.dCacheWriteAllocate then
          DitDahA1Formal.coverActive(storeCommitEvent, "dcache_cover_write_allocate_commit")
        if parameter.dCacheWays == 1 then
          wbbValid.foreach { _ =>
            wbbCopyFinish.foreach(f => DitDahA1Formal.coverActive(f, "dcache_cover_wbb_push"))
            io.wb.foreach(wp => DitDahA1Formal.coverActive(wp.request.valid & wp.request.ready, "dcache_cover_wbb_req_fire"))
          }
        isPrefetch.foreach { pf =>
          DitDahA1Formal.coverActive(pf & (state === 3.U(3)), "dcache_cover_prefetch_inflight")
        }
        coalRespTake.foreach { ct =>
          DitDahA1Formal.coverActive(ct & io.upstream.response.ready, "dcache_cover_coal_resp_fire")
        }

    io.probe.clean.foreach { clean =>
      val wayWords = words / ways
      DitDahA1Formal.safety(parameter):
        val cleanOk = (dirtyLines.map(_ === 0.B(words / 8)).getOrElse(true.B)) &
          (state === 0.U(3)) &
          (probeState.map(_ === 0.U(3)).getOrElse(true.B)) &
          !io.upstream.request.valid &
          !parkedValid.getOrElse(false.B) &
          !replayValid.getOrElse(false.B) &
          !earlyPending.getOrElse(false.B)
        DitDahA1Formal.assertActive(!clean | cleanOk, "dcache_probe_clean_idle_and_clean")

        io.probe.dropSet.foreach { dropSet =>
          val prevDrop = RegInit(false.B)
          val prevSetIdx = Reg(UInt(indexBits))
          prevDrop := dropSet & clean
          prevSetIdx := io.probe.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt
          val shift = (prevSetIdx.asBits ## 0.B(3)).asUInt
          for w <- 0 until ways do
            val wayBits = valid.bits((w + 1) * wayWords - 1, w * wayWords)
            val lineValid = (wayBits.asUInt >> shift).asBits.bits(7, 0)
            DitDahA1Formal.assertActive(!prevDrop | (lineValid === 0.B(8)), s"dcache_drop_set_clears_way_$w")
          io.earlyLoad.foreach { e =>
            DitDahA1Formal.assertActive(!dropSet | !e.respValid, "dcache_early_load_suppressed_on_drop_set")
          }
        }

      io.probe.dropSet.foreach { dropSet =>
        io.earlyLoad.foreach { e =>
          DitDahA1Formal.cover(parameter):
            DitDahA1Formal.coverActive(earlyPending.get & dropSet, "dcache_cover_early_load_during_drop_set")
            DitDahA1Formal.coverActive(e.respValid, "dcache_cover_early_load_resp_valid")
        }
      }

      DitDahA1Formal.liveness(parameter):
        DitDahA1Formal.assertEventually(state =/= 0.U(3), state === 0.U(3), "dcache_live_returns_idle")
    }

  def coherence(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1CoherenceIO],
    state: Referable[UInt],
    coherent: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    io.probe(0).dropSet.foreach { dropSet =>
      DitDahA1Formal.safety(parameter):
        val clean = io.probe(0).clean.get
        val req = io.upstream.request.bits
        val wide = req.wide.get
        val directCond = clean & wide & !req.atomic & (req.cacheOperation === 0.U(2))
        DitDahA1Formal.assertActive(
          !dropSet | ((state === 0.U(3)) & io.upstream.request.valid & coherent & directCond & req.write &
            (io.probe(0).request.bits.address === req.address)),
          "coh_drop_set_preconditions"
        )
        DitDahA1Formal.assertActive(
          !((state === 0.U(3)) & io.upstream.request.valid & coherent & io.downstream.request.valid) |
            (directCond & (!req.write | dropSet)),
          "coh_direct_wide_bypass_preconditions"
        )
        val prevState0 = RegInit(false.B)
        val prevDirect = RegInit(false.B)
        prevState0 := state === 0.U(3)
        prevDirect := directCond
        DitDahA1Formal.assertActive(
          !(prevState0 & (state === 4.U(3))) | prevDirect,
          "coh_state0_to_state4_requires_direct_wide"
        )

      DitDahA1Formal.cover(parameter):
        val prevState0 = RegInit(false.B)
        prevState0 := state === 0.U(3)
        DitDahA1Formal.coverActive(dropSet & io.downstream.request.ready, "coh_cover_drop_set_fire")
        DitDahA1Formal.coverActive(prevState0 & (state === 4.U(3)), "coh_cover_direct_wide_state4")

      DitDahA1Formal.liveness(parameter):
        DitDahA1Formal.assertEventually(state =/= 0.U(3), state === 0.U(3), "coh_live_returns_idle")
    }

  def fetch(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1FetchIO],
    allowDemand: Referable[Bool],
    demandPbmt: Referable[UInt],
    cacheEmpty: Referable[Bool],
    stateBits: Int,
    state: Referable[UInt],
    enqueued: Referable[Bool],
    popped: Referable[Bool],
    flush: Referable[Bool],
    packet: Referable[FetchPacket],
    second: Option[Referable[Bool]],
    samePageCand: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val fastC = parameter.iCacheBytes != 0 && parameter.enableC && parameter.fetchWords == 1
    val wideC = parameter.fetchWords > 1 && parameter.enableC
    if parameter.enableSvpbmt || parameter.fetchWords == 1 || wideC then
      DitDahA1Formal.safety(parameter):
        if parameter.enableSvpbmt then
          DitDahA1Formal.assertActive(
            !((demandPbmt === 2.U(2)) & (!cacheEmpty | !io.allowNonIdempotent.getOrElse(true.B))) | !allowDemand,
            "fetch_pbmt_io_requires_empty_and_allow_non_idempotent"
          )
        if parameter.fetchWords == 1 then
          val prevNeedEnqueue = RegInit(false.B)
          val prevEnqueued = RegInit(false.B)
          prevNeedEnqueue := (state =/= 2.U(stateBits)) | popped
          prevEnqueued := enqueued
          DitDahA1Formal.assertActive(
            !(prevNeedEnqueue & (state === 2.U(stateBits))) | prevEnqueued,
            "fetch_no_ghost_cache_owned"
          )
        if fastC then
          val sec = second.get
          val prevFlush = RegInit(false.B)
          val prevPoppedSecond = RegInit(false.B)
          prevFlush := flush
          prevPoppedSecond := popped & sec
          val faultResponse = state === 3.U(stateBits)
          val secondTval = (packet.pc + 2.U(64)).asBits.bits(63, 0).asUInt
          val outSecondTval = (io.output.bits.pc + 2.U(64)).asBits.bits(63, 0).asUInt
          DitDahA1Formal.assertActive(
            (!prevFlush | !sec) &
            (!prevPoppedSecond | !sec) &
            (!(state === 0.U(stateBits)) | !sec) &
            (!(faultResponse & packet.fault & sec) | (packet.tval === secondTval)) &
            (!(io.output.valid & io.output.bits.fault & sec) | (io.output.bits.tval === outSecondTval)) &
            (!(packet.pc.asBits.bits(11, 2) === 0x3ff.B(10)) | !samePageCand),
            "fetch_fastc_straddle_invariants"
          )
        if wideC then
          val sec = second.get
          val parcelOnly = io.parcelMode.get & !sec
          DitDahA1Formal.assertActive(
            (!(parcelOnly & (state === 3.U(stateBits)) & packet.fault) | (packet.tval === packet.pc)) &
            (!(parcelOnly & io.output.valid & io.output.bits.fault) | (io.output.bits.tval === io.output.bits.pc)),
            "fetch_widec_parcel_fault_tval"
          )
      if fastC then
        DitDahA1Formal.cover(parameter):
          val sec = second.get
          DitDahA1Formal.coverActive(popped & sec, "fetch_fastc_cover_second_pop")
          DitDahA1Formal.coverActive(io.output.valid & io.output.bits.fault & sec, "fetch_fastc_cover_second_fault")
          DitDahA1Formal.coverActive(flush & sec, "fetch_fastc_cover_flush_with_second")
      if wideC then
        DitDahA1Formal.cover(parameter):
          val parcelOnly = io.parcelMode.get & !second.get
          DitDahA1Formal.coverActive(parcelOnly & io.output.valid & io.output.bits.fault, "fetch_widec_cover_parcel_fault")

  def frontend(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1FrontendIO],
    booted: Referable[Bool],
    returned: Referable[Bool],
    flush: Referable[Bool],
    stop: Referable[Bool],
    fetchedPc: Referable[UInt],
    fetchedFault: Referable[Bool],
    parcelData: Referable[UInt],
    liveCarryValid: Referable[Bool],
    liveCarryHalf: Referable[UInt],
    liveCarryPc: Referable[UInt],
    liveCarryTag: Referable[UInt],
    carryOut: Referable[Bool],
    carryOutHalf: Referable[UInt],
    carryOutPc: Referable[UInt],
    carryOutTag: Referable[UInt],
    fetchedEndPc: Referable[UInt],
    rawUnpackedCount: Referable[UInt],
    returnedCount: Referable[UInt],
    predicted: Referable[Bool],
    headPredTaken: Referable[Bool],
    incoming: Referable[Vec[FetchPacket]],
    accepted: Referable[Bool],
    pc: Referable[UInt],
    fbtbPredTaken: Referable[Bool],
    pipeValid: Referable[Bool],
    pipePacket: Referable[FetchPacket],
    s2Trailing16b: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.enableC && parameter.fetchWords > 1 then
      val words = parameter.frontendMaxPackets
      if parameter.enableTranslation then
        DitDahA1Formal.assume(parameter):
          val t = io.translation.get
          val pendingXlatOff = RegInit(0.U(12))
          val xlatReqFire = t.request.valid & t.request.ready
          when(xlatReqFire) { pendingXlatOff := t.request.bits.address.asBits.bits(11, 0).asUInt }
          val expectedOff = xlatReqFire.?(t.request.bits.address.asBits.bits(11, 0).asUInt, pendingXlatOff)
          DitDahA1Formal.assumeActive(
            !(t.response.valid & !t.response.bits.fault) |
              (t.response.bits.address.asBits.bits(11, 0).asUInt === expectedOff),
            "frontend_assume_trans_preserves_page_offset"
          )
          if parameter.fastFetchLocal then
            DitDahA1Formal.assumeActive(
              flush | (t.request.ready === io.translationLocalReady.get),
              "frontend_assume_trans_local_ready"
            )
            DitDahA1Formal.assumeActive(
              flush | !t.request.valid | (t.response.valid === io.translationLocalResponseValid.get),
              "frontend_assume_trans_local_resp"
            )
      DitDahA1Formal.safety(parameter):
        val prevFlush = RegInit(false.B)
        val prevPredStop = RegInit(false.B)
        val prevPredMatch = RegInit(false.B)
        val prevFaultRet = RegInit(false.B)
        prevFlush := flush
        prevPredStop := returned & !fetchedFault & predicted & stop
        prevPredMatch := returned & !fetchedFault & predicted & !stop
        prevFaultRet := returned & fetchedFault
        DitDahA1Formal.assertActive(!liveCarryValid | (liveCarryHalf.asBits.bits(1, 0) === 3.B(2)), "frontend_rvc_carry_is_32b_low")
        DitDahA1Formal.assertActive(!prevFlush | !liveCarryValid, "frontend_rvc_flush_clears_carry")
        DitDahA1Formal.assertActive(!prevPredStop | !liveCarryValid, "frontend_rvc_predicted_stop_clears_carry")
        DitDahA1Formal.assertActive(!prevPredMatch | !liveCarryValid, "frontend_rvc_predicted_match_clears_next_carry")
        DitDahA1Formal.assertActive(!prevFaultRet | !liveCarryValid, "frontend_rvc_fault_clears_carry")

        val retOk = returned & !fetchedFault
        DitDahA1Formal.assertActive(!returned | (returnedCount <= rawUnpackedCount), "frontend_rvc_returned_le_unpacked")
        DitDahA1Formal.assertActive(!returned | (rawUnpackedCount <= words.U), "frontend_rvc_unpacked_in_bounds")
        DitDahA1Formal.assertActive(
          !(returned & liveCarryValid) | (fetchedPc === (liveCarryPc + 2.U(64)).asBits.bits(63, 0).asUInt),
          "frontend_rvc_carry_pc_contiguous"
        )
        DitDahA1Formal.assertActive(
          !(retOk & liveCarryValid) | (
            (rawUnpackedCount >= 1.U) &
            (incoming(0).pc === liveCarryPc) &
            (incoming(0).length === 4.U(3)) &
            (incoming(0).instruction === (parcelData.asBits.bits(15, 0) ## liveCarryHalf.asBits).asUInt)
          ),
          "frontend_rvc_cross_boundary_assembly"
        )
        DitDahA1Formal.assertActive(
          !(retOk & !liveCarryValid & (rawUnpackedCount >= 1.U)) | (incoming(0).pc === fetchedPc),
          "frontend_rvc_lane0_pc_matches_fetch"
        )
        for i <- 0 until words do
          val laneValid = retOk & (i.U < rawUnpackedCount)
          val isLen2 = incoming(i).length === 2.U(3)
          val isLen4 = incoming(i).length === 4.U(3)
          DitDahA1Formal.assertActive(!laneValid | (isLen2 | isLen4), s"frontend_rvc_lane${i}_legal_length")
          DitDahA1Formal.assertActive(
            !(laneValid & isLen2) | ((incoming(i).instruction.asBits.bits(31, 16) === 0.B(16)) & (incoming(i).instruction.asBits.bits(1, 0) =/= 3.B(2))),
            s"frontend_rvc_lane${i}_16b_encoding"
          )
          DitDahA1Formal.assertActive(
            !(laneValid & isLen4) | (incoming(i).instruction.asBits.bits(1, 0) === 3.B(2)),
            s"frontend_rvc_lane${i}_32b_encoding"
          )
          if i + 1 < words then
            val pairValid = retOk & ((i + 1).U < rawUnpackedCount)
            DitDahA1Formal.assertActive(
              !pairValid | (incoming(i + 1).pc === (incoming(i).pc + incoming(i).length).asBits.bits(63, 0).asUInt),
              s"frontend_rvc_lane${i}_to_${i + 1}_pc_contiguous"
            )
        DitDahA1Formal.assertActive(
          !(retOk & carryOut) | (
            (carryOutHalf.asBits.bits(1, 0) === 3.B(2)) &
            ((carryOutPc + 2.U(64)).asBits.bits(63, 0).asUInt === fetchedEndPc)
          ),
          "frontend_rvc_carry_out_valid"
        )
        val hypervisorMatch: Referable[Bool] = if parameter.enableHypervisorMode then
          (incoming(0).guestValue.get === pipePacket.guestValue.get) &
          (incoming(0).implicitRead.get === pipePacket.implicitRead.get) &
          (incoming(0).gva.get === pipePacket.gva.get)
        else true.B
        DitDahA1Formal.assertActive(
          !(pipeValid & pipePacket.fault) | (pipePacket.tval === pipePacket.pc),
          "frontend_rvc_pipe_fault_tval_eq_pc"
        )
        DitDahA1Formal.assertActive(
          !(pipeValid & fetchedFault) | (
            incoming(0).fault &
            (incoming(0).cause === pipePacket.cause) &
            (incoming(0).tval === pipePacket.tval) &
            (incoming(0).tval === fetchedPc) &
            hypervisorMatch
          ),
          "frontend_rvc_u_fault_metadata_preserved"
        )
        DitDahA1Formal.assertActive(
          !(returned & fetchedFault & liveCarryValid) | (
            incoming(0).fault &
            (incoming(0).pc === liveCarryPc) &
            (incoming(0).cause === pipePacket.cause) &
            (incoming(0).tval === pipePacket.tval) &
            (incoming(0).tval === (liveCarryPc + 2.U(64)).asBits.bits(63, 0).asUInt) &
            hypervisorMatch &
            (returnedCount === 1.U)
          ),
          "frontend_rvc_upper_half_fault_priority"
        )
        val prevP0Fault = RegInit(false.B)
        prevP0Fault := returned & pipePacket.fault & !liveCarryValid
        DitDahA1Formal.assertActive(
          (!(pipePacket.fault & !liveCarryValid) | (
            incoming(0).fault &
            (incoming(0).pc === pipePacket.pc) &
            (incoming(0).tval === pipePacket.tval) &
            (incoming(0).cause === pipePacket.cause) &
            !carryOut
          )) &
          (!prevP0Fault | !liveCarryValid),
          "frontend_rvc_p0_fault_beats_p1"
        )
        val prevTrailing16b = RegInit(false.B)
        prevTrailing16b := returned & !pipePacket.fault & s2Trailing16b
        DitDahA1Formal.assertActive(
          (!(!pipePacket.fault & s2Trailing16b) | !carryOut) &
          (!prevTrailing16b | !liveCarryValid),
          "frontend_rvc_16b_trailing_no_carry"
        )
        if parameter.enableBranchPrediction && parameter.branchPredictorEntries >= 64 then
          val fbtbFalseHit = booted & returned & !flush & !fetchedFault & headPredTaken & !predicted
          val prevFbtbFalseHit = RegInit(false.B)
          val prevUCarryOut = RegInit(false.B)
          val prevUCarryOutHalf = Reg(UInt(16))
          val prevUCarryOutPc = Reg(UInt(64))
          val prevUCarryOutTag = Reg(UInt(8))
          val prevFetchedEndPc = Reg(UInt(64))
          prevFbtbFalseHit := fbtbFalseHit
          prevUCarryOut := carryOut
          prevUCarryOutHalf := carryOutHalf
          prevUCarryOutPc := carryOutPc
          prevUCarryOutTag := carryOutTag
          prevFetchedEndPc := fetchedEndPc
          DitDahA1Formal.assertActive(
            !prevFbtbFalseHit | (
              (liveCarryValid === prevUCarryOut) &
              (!prevUCarryOut | (
                (liveCarryHalf === prevUCarryOutHalf) &
                (liveCarryPc === prevUCarryOutPc) &
                (liveCarryTag === prevUCarryOutTag)
              )) &
              (pc === prevFetchedEndPc)
            ),
            "frontend_rvc_fbtb_false_hit_restores_carry"
          )
        if parameter.enableBranchPrediction then
          val predRet = retOk & predicted
          DitDahA1Formal.assertActive(!predRet | (returnedCount >= 1.U), "frontend_rvc_pred_keeps_branch")
          for i <- 0 until words do
            DitDahA1Formal.assertActive(
              !(predRet & (returnedCount === (i + 1).U)) | incoming(i).predictedTaken,
              s"frontend_rvc_pred_last_lane${i}_taken"
            )
            DitDahA1Formal.assertActive(
              !(predRet & ((i + 1).U < returnedCount)) | !incoming(i).predictedTaken,
              s"frontend_rvc_pred_earlier_lane${i}_not_taken"
            )

      DitDahA1Formal.cover(parameter):
        val retOk = returned & !fetchedFault
        DitDahA1Formal.coverActive(
          retOk & (rawUnpackedCount >= 3.U) & (incoming(0).length =/= incoming(1).length),
          "frontend_rvc_cover_unpack_3_mixed"
        )
        DitDahA1Formal.coverActive(
          retOk & (rawUnpackedCount === 8.U),
          "frontend_rvc_cover_unpack_8_rvc"
        )
        DitDahA1Formal.coverActive(
          retOk & liveCarryValid,
          "frontend_rvc_cover_cross_boundary_assemble"
        )
        DitDahA1Formal.coverActive(
          returned & fetchedFault & liveCarryValid,
          "frontend_rvc_cover_cross_boundary_fault"
        )
        if parameter.enableBranchPrediction then
          DitDahA1Formal.coverActive(
            retOk & predicted & (returnedCount < rawUnpackedCount),
            "frontend_rvc_cover_btb_truncate"
          )
          if parameter.branchPredictorEntries >= 64 then
            DitDahA1Formal.coverActive(
              accepted & fbtbPredTaken & pc.asBits.bit(1),
              "frontend_rvc_cover_fbtb_hit_plus2"
            )

  def csr(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1CsrIO],
    hgatp: Option[Referable[UInt]],
    mipPending: Referable[Bits],
    mipSwSeip: Referable[Bool],
    irqPending: Referable[Bits],
    readAddress: Referable[UInt],
    writeAddress: Referable[UInt],
    stce: Option[Referable[Bool]],
    hstce: Option[Referable[Bool]],
    guestTimerEnabled: Referable[Bool],
    stimeExpired: Referable[Bool],
    stimeExpiredReg: Option[Referable[Bool]],
    virtualTimer: Referable[Bool],
    vstimeExpiredReg: Option[Referable[Bool]],
    hvip: Option[Referable[UInt]],
    status: Referable[UInt],
    mideleg: Option[Referable[UInt]] = None,
    satp: Option[Referable[UInt]] = None,
    vsatp: Option[Referable[UInt]] = None,
    hedeleg: Option[Referable[UInt]] = None,
    hideleg: Option[Referable[UInt]] = None
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.enableSupervisorMode && parameter.enableHypervisorMode then
      mideleg.foreach { mid =>
        DitDahA1Formal.safety(parameter):
          val midBits = mid.asBits
          val justReset = RegInit(true.B)
          justReset := false.B
          val prevWriteZeroSgei = RegInit(false.B)
          prevWriteZeroSgei := io.write & (writeAddress === 0x303.U(12)) & !io.writeData.asBits.bit(12)
          DitDahA1Formal.assertActive(midBits.bit(12), "csr_mideleg_sgei_hardwired")
          DitDahA1Formal.assertActive(
            (midBits.bits(13, 0) & 0x1444.B(14)) === 0x1444.B(14),
            "csr_mideleg_hv_bits_hardwired"
          )
          DitDahA1Formal.assertActive(
            !justReset | (mid === 0x1444.U(64)),
            "csr_mideleg_reset_value"
          )
          DitDahA1Formal.assertActive(
            !prevWriteZeroSgei | midBits.bit(12),
            "csr_mideleg_sgei_survives_write_zero"
          )
          DitDahA1Formal.assertActive(
            !(readAddress === 0x303.U(12)) | ((io.readData.asBits.bits(13, 0) & 0x1444.B(14)) === 0x1444.B(14)),
            "csr_mideleg_read_sgei_one"
          )
          DitDahA1Formal.assertActive(
            (io.privilege === 0.U(2)) | (io.privilege === 1.U(2)) | (io.privilege === 3.U(2)),
            "csr_hv_privilege_legal"
          )
          DitDahA1Formal.assertActive(
            !io.virtualMode.get | (io.privilege =/= 3.U(2)),
            "csr_hv_no_virtual_machine"
          )
          DitDahA1Formal.assertActive(status.asBits.bits(12, 11) =/= 2.B(2), "csr_hv_mpp_legal")
          hedeleg.foreach(reg =>
            DitDahA1Formal.assertActive((reg.asBits & (~0xcb1ff.B(64))) === 0.B(64), "csr_hv_hedeleg_warl")
          )
          hideleg.foreach(reg =>
            DitDahA1Formal.assertActive((reg.asBits & (~0x444.B(64))) === 0.B(64), "csr_hv_hideleg_warl")
          )
          DitDahA1Formal.assertActive(
            !(readAddress === 0x602.U(12)) | ((io.readData.asBits & (~0xcb1ff.B(64))) === 0.B(64)),
            "csr_hv_hedeleg_read_warl"
          )
          DitDahA1Formal.assertActive(
            !(readAddress === 0x603.U(12)) | ((io.readData.asBits & (~0x444.B(64))) === 0.B(64)),
            "csr_hv_hideleg_read_warl"
          )
        DitDahA1Formal.cover(parameter):
          val justReset = RegInit(true.B)
          justReset := false.B
          val prevWriteZeroSgei = RegInit(false.B)
          prevWriteZeroSgei := io.write & (writeAddress === 0x303.U(12)) & !io.writeData.asBits.bit(12)
          DitDahA1Formal.coverActive(
            justReset & (readAddress === 0x303.U(12)) & io.readData.asBits.bit(12),
            "csr_cover_mideleg_sgei_reset_read"
          )
          DitDahA1Formal.coverActive(
            prevWriteZeroSgei & (readAddress === 0x303.U(12)) & io.readData.asBits.bit(12),
            "csr_cover_mideleg_sgei_after_write_zero"
          )
          DitDahA1Formal.coverActive(
            io.write & (writeAddress === 0x303.U(12)) & (io.writeData === 0.U(64)),
            "csr_cover_mideleg_write_all_zero"
          )
          DitDahA1Formal.coverActive(
            io.virtualMode.get & (io.privilege === 1.U(2)),
            "csr_cover_hv_virtual_supervisor"
          )
      }
    if parameter.enableVector then
      DitDahA1Formal.safety(parameter):
        val vport = io.vector.get
        val vMode = io.virtualMode.getOrElse(false.B)
        val isMstatusRead = (io.readAddress === 0x300.U(12)) & (io.privilege === 3.U(2)) & !vMode
        val isVecCsr = (io.readAddress === 0x008.U(12)) | (io.readAddress === 0x009.U(12)) |
          (io.readAddress === 0x00a.U(12)) | (io.readAddress === 0x00f.U(12)) |
          (io.readAddress === 0xc20.U(12)) | (io.readAddress === 0xc21.U(12)) |
          (io.readAddress === 0xc22.U(12))
        val isRoVecWrite = io.write & !(vport.update.valid & vport.update.writeVtypeVl) &
          ((writeAddress === 0xc20.U(12)) | (writeAddress === 0xc21.U(12)) | (writeAddress === 0xc22.U(12)))
        val prevRoVecWrite = RegInit(false.B)
        val prevVl = RegInit(0.U(parameter.vectorVlBits))
        val prevVtype = RegInit((BigInt(1) << 63).U(64))
        prevRoVecWrite := isRoVecWrite
        prevVl := vport.view.vl
        prevVtype := vport.view.vtype
        DitDahA1Formal.assertActive(
          vport.view.vlenb === parameter.vectorVlenBytes.U(16),
          "csr_vec_vlenb_const"
        )
        DitDahA1Formal.assertActive(
          !(isMstatusRead & (io.readData.asBits.bits(10, 9) === 0.B(2))) | !vport.view.vectorEnabled,
          "csr_vec_mstatus_vs_off_disables"
        )
        DitDahA1Formal.assertActive(
          !isMstatusRead | (io.readData.asBits.bit(63) ===
            ((io.readData.asBits.bits(14, 13) === 3.B(2)) | (io.readData.asBits.bits(10, 9) === 3.B(2)))),
          "csr_vec_mstatus_sd_exact"
        )
        if parameter.enableHypervisorMode then
          val isVsstatusRead = (io.readAddress === 0x200.U(12)) & (io.privilege === 3.U(2)) & !vMode
          DitDahA1Formal.assertActive(
            !isVsstatusRead | (io.readData.asBits.bit(63) ===
              ((io.readData.asBits.bits(14, 13) === 3.B(2)) | (io.readData.asBits.bits(10, 9) === 3.B(2)))),
            "csr_vec_vsstatus_sd_exact"
          )
        DitDahA1Formal.assertActive(
          !(isVecCsr & !vport.view.vectorEnabled) | !io.legal,
          "csr_vec_disabled_rejects_vec_csrs"
        )
        DitDahA1Formal.assertActive(
          !prevRoVecWrite | ((vport.view.vl === prevVl) & (vport.view.vtype === prevVtype)),
          "csr_vec_ro_write_preserves_vl_vtype"
        )
      DitDahA1Formal.cover(parameter):
        val vport = io.vector.get
        val vMode = io.virtualMode.getOrElse(false.B)
        val isRoVecWrite = io.write & !(vport.update.valid & vport.update.writeVtypeVl) &
          ((writeAddress === 0xc20.U(12)) | (writeAddress === 0xc21.U(12)) | (writeAddress === 0xc22.U(12)))
        val prevRoVecWrite = RegInit(false.B)
        prevRoVecWrite := isRoVecWrite
        DitDahA1Formal.coverActive(
          (io.readAddress === 0x300.U(12)) & (io.privilege === 3.U(2)) & !vMode &
            io.readData.asBits.bit(63) & (io.readData.asBits.bits(10, 9) === 3.B(2)),
          "csr_cover_vec_mstatus_sd_vs_dirty"
        )
        DitDahA1Formal.coverActive(
          (io.readAddress === 0xc20.U(12)) & !vport.view.vectorEnabled & !io.legal,
          "csr_cover_vec_disabled_illegal"
        )
        DitDahA1Formal.coverActive(
          prevRoVecWrite & vport.view.vectorEnabled,
          "csr_cover_vec_ro_write_ignored"
        )
    if parameter.enableInterrupts && parameter.enableSupervisorMode && parameter.enableSstc then
      val stimeReg = stimeExpiredReg.get
      val stceEn = stce.get
      DitDahA1Formal.safety(parameter):
        val prevStimeNext = RegInit(false.B)
        val prevStimeWr = RegInit(false.B)
        prevStimeNext := stimeExpired & !(io.write & (writeAddress === 0x14d.U(12)))
        prevStimeWr := io.write & (writeAddress === 0x14d.U(12))
        DitDahA1Formal.assertActive(stimeReg === prevStimeNext, "csr_sstc_stime_expired_reg_tracks_cmp")
        DitDahA1Formal.assertActive(!prevStimeWr | !stimeReg, "csr_sstc_stime_expired_reg_clears_on_write")
        DitDahA1Formal.assertActive(!stceEn | (irqPending.bit(5) === stimeReg), "csr_sstc_stip_uses_stime_expired_reg")
        if parameter.enableHypervisorMode then
          val hstceEn = hstce.get
          val vstimeReg = vstimeExpiredReg.get
          val hvipBits = hvip.get.asBits
          DitDahA1Formal.assertActive((hvipBits & 0x3bbb.B(14)) === 0.B(14), "csr_hvip_warl_mask")
          val prevVstimeNext = RegInit(false.B)
          val prevVstimeWr = RegInit(false.B)
          val vstimeClearWr = io.write & ((writeAddress === 0x24d.U(12)) | (writeAddress === 0x605.U(12)))
          prevVstimeNext := virtualTimer & !vstimeClearWr
          prevVstimeWr := vstimeClearWr
          DitDahA1Formal.assertActive(guestTimerEnabled === (hstceEn & stceEn), "csr_henvcfg_stce_masked_by_menvcfg")
          DitDahA1Formal.assertActive(
            !(readAddress === 0x60a.U(12)) | (io.readData.asBits.bit(63) === (hstceEn & stceEn)),
            "csr_henvcfg_read_stce_masked"
          )
          DitDahA1Formal.assertActive(vstimeReg === prevVstimeNext, "csr_sstc_vstime_expired_reg_tracks_cmp")
          DitDahA1Formal.assertActive(!prevVstimeWr | !vstimeReg, "csr_sstc_vstime_expired_reg_clears_on_write")
          DitDahA1Formal.assertActive(
            irqPending.bit(6) === (hvipBits.bit(6) | (guestTimerEnabled & vstimeReg)),
            "csr_sstc_vstip_masked_by_henvcfg_stce"
          )
          DitDahA1Formal.assertActive(
            !(!stceEn & !hvipBits.bit(6)) | !irqPending.bit(6),
            "csr_menvcfg_stce_zero_masks_vstip"
          )
      DitDahA1Formal.cover(parameter):
        DitDahA1Formal.coverActive(stimeReg & stceEn, "csr_cover_stime_expired_reg_active")
        DitDahA1Formal.coverActive(stimeExpired & io.write & (writeAddress === 0x14d.U(12)), "csr_cover_stime_write_clears_expired")
        if parameter.enableHypervisorMode then
          DitDahA1Formal.coverActive(vstimeExpiredReg.get & guestTimerEnabled, "csr_cover_vstime_expired_reg_active")
          DitDahA1Formal.coverActive(hstce.get & !stceEn, "csr_cover_henvcfg_stce_masked_off")
    hgatp.foreach { h =>
      val sv48 = parameter.virtualAddressBits == 48
      DitDahA1Formal.safety(parameter):
        val wMode = io.writeData.asBits.bits(63, 60)
        val wSupported = (wMode === 8.B(4)) | (if sv48 then (wMode === 9.B(4)) else false.B)
        val wUnsupported = (wMode =/= 0.B(4)) & !wSupported
        val mode = h.asBits.bits(63, 60)
        val legalMode = (mode === 0.B(4)) | (mode === 8.B(4)) | (if sv48 then (mode === 9.B(4)) else false.B)
        val prevHgatp = RegInit(0.U(64))
        val prevUnsupportedWr = RegInit(false.B)
        val prevBareWr = RegInit(false.B)
        prevHgatp := h
        prevUnsupportedWr := io.write & (writeAddress === 0x680.U(12)) & wUnsupported
        prevBareWr := io.write & (writeAddress === 0x680.U(12)) & (wMode === 0.B(4))
        DitDahA1Formal.assertActive(legalMode, "csr_hgatp_legal_mode")
        DitDahA1Formal.assertActive((mode =/= 0.B(4)) | (h === 0.U(64)), "csr_hgatp_bare_zero")
        DitDahA1Formal.assertActive(h.asBits.bits(59, 44) === 0.B(16), "csr_hgatp_vmid_zero")
        DitDahA1Formal.assertActive(h.asBits.bits(1, 0) === 0.B(2), "csr_hgatp_16k_aligned")
        DitDahA1Formal.assertActive(!prevUnsupportedWr | (h === prevHgatp), "csr_hgatp_unsupported_mode_no_effect")
        DitDahA1Formal.assertActive(!prevBareWr | (h === 0.U(64)), "csr_hgatp_bare_write_clears")
      DitDahA1Formal.cover(parameter):
        val wMode = io.writeData.asBits.bits(63, 60)
        val wSupported = (wMode === 8.B(4)) | (if sv48 then (wMode === 9.B(4)) else false.B)
        val wUnsupported = (wMode =/= 0.B(4)) & !wSupported
        val prevHgatp = RegInit(0.U(64))
        val prevUnsupportedWr = RegInit(false.B)
        prevHgatp := h
        prevUnsupportedWr := io.write & (writeAddress === 0x680.U(12)) & wUnsupported
        DitDahA1Formal.coverActive(
          prevUnsupportedWr & (prevHgatp === 0.U(64)) & (h === 0.U(64)),
          "csr_cover_hgatp_unsupported_from_bare"
        )
        DitDahA1Formal.coverActive(
          prevUnsupportedWr & (prevHgatp.asBits.bits(63, 60) =/= 0.B(4)) & (h === prevHgatp),
          "csr_cover_hgatp_unsupported_from_paged"
        )
    }
    if parameter.enableTranslation then
      val sv48 = parameter.virtualAddressBits == 48
      satp.foreach { s =>
        DitDahA1Formal.safety(parameter):
          val wMode = io.writeData.asBits.bits(63, 60)
          val wSupported = (wMode === 8.B(4)) | (if sv48 then (wMode === 9.B(4)) else false.B)
          val wUnsupported = (wMode =/= 0.B(4)) & !wSupported
          val sMode = s.asBits.bits(63, 60)
          val legalMode = (sMode === 0.B(4)) | (sMode === 8.B(4)) | (if sv48 then (sMode === 9.B(4)) else false.B)
          val prevSatp = RegInit(0.U(64))
          val prevUnsupportedWr = RegInit(false.B)
          prevSatp := s
          prevUnsupportedWr := io.write & (writeAddress === 0x180.U(12)) & wUnsupported
          DitDahA1Formal.assertActive(legalMode, "csr_satp_legal_mode")
          DitDahA1Formal.assertActive((sMode =/= 0.B(4)) | (s === 0.U(64)), "csr_satp_bare_zero")
          DitDahA1Formal.assertActive(!prevUnsupportedWr | (s === prevSatp), "csr_satp_unsupported_mode_no_effect")
        DitDahA1Formal.cover(parameter):
          val wMode = io.writeData.asBits.bits(63, 60)
          val wSupported = (wMode === 8.B(4)) | (if sv48 then (wMode === 9.B(4)) else false.B)
          val wUnsupported = (wMode =/= 0.B(4)) & !wSupported
          val prevSatp = RegInit(0.U(64))
          val prevUnsupportedWr = RegInit(false.B)
          prevSatp := s
          prevUnsupportedWr := io.write & (writeAddress === 0x180.U(12)) & wUnsupported
          DitDahA1Formal.coverActive(
            prevUnsupportedWr & (prevSatp.asBits.bits(63, 60) =/= 0.B(4)) & (s === prevSatp),
            "csr_cover_satp_unsupported_from_paged"
          )
      }
      vsatp.foreach { vs =>
        DitDahA1Formal.safety(parameter):
          val wMode = io.writeData.asBits.bits(63, 60)
          val wSupported = (wMode === 8.B(4)) | (if sv48 then (wMode === 9.B(4)) else false.B)
          val wUnsupported = (wMode =/= 0.B(4)) & !wSupported
          val vsMode = vs.asBits.bits(63, 60)
          val legalMode = (vsMode === 0.B(4)) | (vsMode === 8.B(4)) | (if sv48 then (vsMode === 9.B(4)) else false.B)
          val prevVsatp = RegInit(0.U(64))
          val prevDirectUnsupportedWr = RegInit(false.B)
          val prevVirtualUnsupportedWr = RegInit(false.B)
          val prevBareWr = RegInit(false.B)
          val vMode = io.virtualMode.get
          prevVsatp := vs
          prevDirectUnsupportedWr := io.write & !vMode & (io.writeAddress === 0x280.U(12)) & wUnsupported
          prevVirtualUnsupportedWr := io.write & vMode & (io.writeAddress === 0x180.U(12)) & wUnsupported
          prevBareWr := io.write & (writeAddress === 0x280.U(12)) & (wMode === 0.B(4))
          DitDahA1Formal.assertActive(legalMode, "csr_vsatp_legal_mode")
          DitDahA1Formal.assertActive((vsMode =/= 0.B(4)) | (vs === 0.U(64)), "csr_vsatp_bare_zero")
          if parameter.asidBits < 16 then
            DitDahA1Formal.assertActive(
              vs.asBits.bits(59, 44 + parameter.asidBits) === 0.B(16 - parameter.asidBits),
              "csr_vsatp_asid_warl"
            )
          DitDahA1Formal.assertActive(
            !prevDirectUnsupportedWr | (vs === prevVsatp),
            "csr_vsatp_direct_unsupported_mode_no_effect"
          )
          DitDahA1Formal.assertActive(
            !prevVirtualUnsupportedWr | (vs === prevVsatp),
            "csr_vsatp_virtual_unsupported_mode_no_effect"
          )
          DitDahA1Formal.assertActive(!prevBareWr | (vs === 0.U(64)), "csr_vsatp_bare_write_clears")
        DitDahA1Formal.cover(parameter):
          val wMode = io.writeData.asBits.bits(63, 60)
          val wSupported = (wMode === 8.B(4)) | (if sv48 then (wMode === 9.B(4)) else false.B)
          val wUnsupported = (wMode =/= 0.B(4)) & !wSupported
          val prevVsatp = RegInit(0.U(64))
          val prevDirectUnsupportedWr = RegInit(false.B)
          val prevVirtualUnsupportedWr = RegInit(false.B)
          val vMode = io.virtualMode.get
          prevVsatp := vs
          prevDirectUnsupportedWr := io.write & !vMode & (io.writeAddress === 0x280.U(12)) & wUnsupported
          prevVirtualUnsupportedWr := io.write & vMode & (io.writeAddress === 0x180.U(12)) & wUnsupported
          DitDahA1Formal.coverActive(
            prevDirectUnsupportedWr & (prevVsatp === 0.U(64)) & (vs === 0.U(64)),
            "csr_cover_vsatp_direct_unsupported_from_bare"
          )
          DitDahA1Formal.coverActive(
            prevDirectUnsupportedWr & (prevVsatp.asBits.bits(63, 60) =/= 0.B(4)) & (vs === prevVsatp),
            "csr_cover_vsatp_direct_unsupported_from_paged"
          )
          DitDahA1Formal.coverActive(
            prevVirtualUnsupportedWr & (prevVsatp === 0.U(64)) & (vs === 0.U(64)),
            "csr_cover_vsatp_virtual_unsupported_from_bare"
          )
          DitDahA1Formal.coverActive(
            prevVirtualUnsupportedWr & (prevVsatp.asBits.bits(63, 60) =/= 0.B(4)) & (vs === prevVsatp),
            "csr_cover_vsatp_virtual_unsupported_from_paged"
          )
      }
    if parameter.enableSupervisorExternalInterrupt || parameter.enableAclintSswi then
      DitDahA1Formal.safety(parameter):
        io.supervisorExternal.foreach { hwSeip =>
          DitDahA1Formal.assertActive(!hwSeip | mipPending.bit(9), "csr_seip_hw_sets_pending")
          DitDahA1Formal.assertActive(
            !((io.readAddress === 0x344.U(12)) & !mipSwSeip & hwSeip) | !io.rmwReadData.get.asBits.bit(9),
            "csr_seip_rmw_hides_hw"
          )
        }
        io.setSupervisorSoftware.foreach { sswi =>
          val prevSswi = RegInit(false.B)
          prevSswi := sswi
          DitDahA1Formal.assertActive(!prevSswi | mipPending.bit(1), "csr_sswi_sets_ssip")
        }
    io.pmp.foreach { pmp =>
      if parameter.pmpEntries > 0 then
        val wb = parameter.physicalAddressBits - 2
        DitDahA1Formal.safety(parameter):
          val prevCfg = RegInit(0.U(parameter.pmpEntries * 8))
          val prevAddr = RegInit(0.U(parameter.pmpEntries * wb))
          val seen = RegInit(false.B)
          seen := true.B
          prevCfg := pmp.config
          prevAddr := pmp.address
          for i <- 0 until parameter.pmpEntries do
            val cfg = pmp.config.asBits.bits(i * 8 + 7, i * 8)
            val pCfg = prevCfg.asBits.bits(i * 8 + 7, i * 8)
            val addr = pmp.address.asBits.bits((i + 1) * wb - 1, i * wb)
            val pAddr = prevAddr.asBits.bits((i + 1) * wb - 1, i * wb)
            DitDahA1Formal.assertActive(
              (cfg.bits(6, 5) === 0.B(2)) & (cfg.bits(1, 0) =/= 2.B(2)),
              s"csr_pmp_warl_$i"
            )
            DitDahA1Formal.assertActive(
              !(seen & pCfg.bit(7)) | ((cfg === pCfg) & (addr === pAddr)),
              s"csr_pmp_lock_sticky_$i"
            )
            if i + 1 < parameter.pmpEntries then
              val nextPCfg = prevCfg.asBits.bits((i + 1) * 8 + 7, (i + 1) * 8)
              val predLocked = nextPCfg.bit(7) & (nextPCfg.bits(4, 3) === 1.B(2))
              DitDahA1Formal.assertActive(
                !(seen & predLocked) | (addr === pAddr),
                s"csr_pmp_tor_pred_lock_$i"
              )
          val expectedNapot = (0 until parameter.pmpEntries).reverse.map { i =>
            val cfgI = pmp.config.asBits.bits(i * 8 + 7, i * 8)
            val addrI = pmp.address.asBits.bits((i + 1) * wb - 1, i * wb)
            DitDahA1Pmp.napotCmpMask(0.B(1) ## addrI, cfgI.bit(3))
          }.reduce(_ ## _).asUInt
          val expectedTorNe = (0 until parameter.pmpEntries).reverse.map { i =>
            val addrI = pmp.address.asBits.bits((i + 1) * wb - 1, i * wb).asUInt
            val ne = if i == 0 then addrI =/= 0.U(wb) else
              pmp.address.asBits.bits(i * wb - 1, (i - 1) * wb).asUInt < addrI
            ne.asBits
          }.reduce(_ ## _).asUInt
          val expectedAnyActive = (0 until parameter.pmpEntries).map { i =>
            val cfgI = pmp.config.asBits.bits(i * 8 + 7, i * 8)
            cfgI.bit(7) | (cfgI.bits(4, 3) =/= 0.B(2))
          }.reduce(_ | _)
          DitDahA1Formal.assertActive(pmp.napotMask === expectedNapot, "csr_pmp_napot_mask_exact")
          DitDahA1Formal.assertActive(pmp.torNonempty === expectedTorNe, "csr_pmp_tor_nonempty_exact")
          DitDahA1Formal.assertActive(pmp.anyActive === expectedAnyActive, "csr_pmp_any_active_exact")
        DitDahA1Formal.cover(parameter):
          val lastIdx = parameter.pmpEntries - 1
          val lastCfg = pmp.config.asBits.bits(lastIdx * 8 + 7, lastIdx * 8)
          DitDahA1Formal.coverActive(lastCfg.bit(7), "csr_cover_pmp_upper_lock")
          DitDahA1Formal.coverActive(
            lastCfg.bit(7) & (lastCfg.bits(4, 3) === 1.B(2)) & io.write & (io.writeAddress === (0x3b0 + lastIdx - 1).U(12)),
            "csr_cover_pmp_upper_tor_pred_lock"
          )
    }

  def assumePmpMetadata(
    parameter: DitDahA1Parameter,
    pmpState: Referable[PmpState],
    prefix: String
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.pmpEntries > 0 then
      val wb = parameter.physicalAddressBits - 2
      DitDahA1Formal.assume(parameter):
        val expectedNapot = (0 until parameter.pmpEntries).reverse.map { i =>
          val cfgI = pmpState.config.asBits.bits(i * 8 + 7, i * 8)
          val addrI = pmpState.address.asBits.bits((i + 1) * wb - 1, i * wb)
          DitDahA1Pmp.napotCmpMask(0.B(1) ## addrI, cfgI.bit(3))
        }.reduce(_ ## _).asUInt
        val expectedTorNe = (0 until parameter.pmpEntries).reverse.map { i =>
          val addrI = pmpState.address.asBits.bits((i + 1) * wb - 1, i * wb).asUInt
          val ne = if i == 0 then addrI =/= 0.U(wb) else
            pmpState.address.asBits.bits(i * wb - 1, (i - 1) * wb).asUInt < addrI
          ne.asBits
        }.reduce(_ ## _).asUInt
        val expectedAnyActive = (0 until parameter.pmpEntries).map { i =>
          val cfgI = pmpState.config.asBits.bits(i * 8 + 7, i * 8)
          cfgI.bit(7) | (cfgI.bits(4, 3) =/= 0.B(2))
        }.reduce(_ | _)
        DitDahA1Formal.assumeActive(pmpState.napotMask === expectedNapot, s"${prefix}_assume_napot_mask")
        DitDahA1Formal.assumeActive(pmpState.torNonempty === expectedTorNe, s"${prefix}_assume_tor_nonempty")
        DitDahA1Formal.assumeActive(pmpState.anyActive === expectedAnyActive, s"${prefix}_assume_any_active")

  def specPmpAllowed(
    parameter: DitDahA1Parameter,
    pmpState: Referable[PmpState],
    address: Referable[UInt],
    size: Referable[UInt],
    isWrite: Referable[Bool],
    privilege: Referable[UInt],
    executeRead: Option[Referable[Bool]] = None
  )(using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[Bool], Referable[UInt], Referable[UInt]) =
    val wb = parameter.physicalAddressBits - 2
    val bytesMinus1 = ((1.U(4) << size.asBits.bits(1, 0).asUInt).asBits.bits(3, 0).asUInt - 1.U(4)).asBits.bits(2, 0)
    val endAddr = ((0.B(1) ## address.asBits).asUInt + (0.B(62) ## bytesMinus1).asUInt).asBits.bits(64, 0).asUInt
    val fits = (size <= 3.U(3)) & (endAddr < (BigInt(1) << parameter.physicalAddressBits).U(65))
    val startW = address.asBits.bits(parameter.physicalAddressBits - 1, 2).asUInt
    val lastW = endAddr.asBits.bits(parameter.physicalAddressBits - 1, 2).asUInt
    val isM = if parameter.enableUserMode then privilege === 3.U(2) else true.B
    val execRd = executeRead.getOrElse(false.B)
    val decisions = (0 until parameter.pmpEntries).map { i =>
      val cfg = pmpState.config.asBits.bits(i * 8 + 7, i * 8)
      val aMode = cfg.bits(4, 3)
      val pt = pmpState.address.asBits.bits((i + 1) * wb - 1, i * wb).asUInt
      val prevPt = if i == 0 then 0.U(wb) else pmpState.address.asBits.bits(i * wb - 1, (i - 1) * wb).asUInt
      val torNe = if i == 0 then pt =/= 0.U(wb) else prevPt < pt
      val torHit = (aMode === 1.B(2)) & torNe & (startW < pt) & (lastW >= prevPt)
      val torFull = (startW >= prevPt) & (lastW < pt)
      val na4Hit = (aMode === 2.B(2)) & (startW <= pt) & (lastW >= pt)
      val na4Full = (startW === pt) & (lastW === pt)
      val m = pmpState.napotMask.asBits.bits((i + 1) * (wb + 1) - 2, i * (wb + 1))
      val napotLo = (pt.asBits & m).asUInt
      val napotHi = (pt.asBits | ~m).asUInt
      val napotHit = (aMode === 3.B(2)) & (startW <= napotHi) & (lastW >= napotLo)
      val napotFull = (startW >= napotLo) & (lastW <= napotHi)
      val hit = torHit | na4Hit | napotHit
      val full = (aMode === 1.B(2)).?(torFull, (aMode === 2.B(2)).?(na4Full, napotFull))
      val perm = execRd.?(cfg.bit(0) & cfg.bit(2), isWrite.?(cfg.bit(1), cfg.bit(0)))
      val grant = full & ((isM & !cfg.bit(7)) | perm)
      (hit, grant)
    }
    val allowed = decisions.foldRight[Referable[Bool]](isM) { case ((hit, grant), fallback) =>
      hit.?(grant, fallback)
    }
    (fits, fits & allowed, startW, lastW)

  def lsuPmp(
    parameter: DitDahA1Parameter,
    pmpState: Referable[PmpState],
    checkedAddress: Referable[UInt],
    checkedSize: Referable[UInt],
    checkedPrivilege: Referable[UInt],
    pmpAllowed: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.pmpEntries > 0 then
      val wb = parameter.physicalAddressBits - 2
      val allOnesWord = ((BigInt(1) << wb) - 1).B(wb)
      val label = s"pmp${parameter.pmpEntries}"
      val cfg0 = pmpState.config.asBits.bits(7, 0)
      val addr0 = pmpState.address.asBits.bits(wb - 1, 0)
      val last = parameter.pmpEntries - 1
      val cfgLast = pmpState.config.asBits.bits(last * 8 + 7, last * 8)
      val addrLast = pmpState.address.asBits.bits((last + 1) * wb - 1, last * wb)
      val lowerOff = (0 until last).foldLeft[Referable[Bool]](true.B) { (off, i) =>
        off & (pmpState.config.asBits.bits(i * 8 + 4, i * 8 + 3) === 0.B(2))
      }
      val accessBytes = (1.U(8) << checkedSize).asBits.bits(7, 0)
      val endExclusive = (0.B(1) ## checkedAddress.asBits).asUInt + (0.B(57) ## accessBytes).asUInt
      val fits = (checkedSize <= 3.U(3)) & (endExclusive <= (BigInt(1) << parameter.physicalAddressBits).U(66))
      val e0NapotAll = (cfg0.bits(4, 3) === 3.B(2)) & (addr0 === allOnesWord)
      val eLastNapotAll = (cfgLast.bits(4, 3) === 3.B(2)) & (addrLast === allOnesWord)
      assumePmpMetadata(parameter, pmpState, label)
      DitDahA1Formal.safety(parameter):
        DitDahA1Formal.assertActive(
          !(e0NapotAll & cfg0.bit(7) & (cfg0.bits(2, 0) === 7.B(3)) & eLastNapotAll & cfgLast.bit(7) & (cfgLast.bits(2, 0) === 0.B(3)) & fits) | pmpAllowed,
          s"${label}_entry0_beats_entry${last}_allow"
        )
        DitDahA1Formal.assertActive(
          !(e0NapotAll & cfg0.bit(7) & (cfg0.bits(2, 0) === 0.B(3)) & eLastNapotAll & cfgLast.bit(7) & (cfgLast.bits(2, 0) === 7.B(3))) | !pmpAllowed,
          s"${label}_entry0_beats_entry${last}_deny"
        )
        DitDahA1Formal.assertActive(
          !(lowerOff & eLastNapotAll & cfgLast.bit(7) & (cfgLast.bits(2, 0) === 0.B(3))) | !pmpAllowed,
          s"${label}_entry${last}_enforces_locked_deny"
        )
        if parameter.enableUserMode then
          DitDahA1Formal.assertActive(
            !(lowerOff & (cfgLast.bits(4, 3) === 0.B(2)) & (checkedPrivilege =/= 3.U(2))) | !pmpAllowed,
            s"${label}_default_deny_non_machine"
          )
      DitDahA1Formal.cover(parameter):
        DitDahA1Formal.coverActive(
          e0NapotAll & cfg0.bit(7) & (cfg0.bits(2, 0) === 7.B(3)) & eLastNapotAll & cfgLast.bit(7) & (cfgLast.bits(2, 0) === 0.B(3)) & fits & pmpAllowed,
          s"${label}_cover_entry0_beats_entry$last"
        )
        DitDahA1Formal.coverActive(
          lowerOff & eLastNapotAll & cfgLast.bit(7) & (cfgLast.bits(2, 0) === 0.B(3)) & !pmpAllowed,
          s"${label}_cover_entry${last}_locked_deny"
        )

  def lsuMisalignedPmp(
    parameter: DitDahA1Parameter,
    pmpState: Referable[PmpState],
    isMisalignedSplit: Referable[Bool],
    pmpCheckActive: Referable[Bool],
    offset: Referable[UInt],
    offsetBits: Int,
    currentSize: Referable[UInt],
    demandAddress: Referable[UInt],
    checkedAddress: Referable[UInt],
    checkedSize: Referable[UInt],
    alignedAccess: Referable[Bool],
    isWrite: Referable[Bool],
    executeRead: Referable[Bool],
    privilege: Referable[UInt],
    pmpAllowed: Referable[Bool],
    crossesPage: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.pmpEntries >= 2 && parameter.enableMisaligned then
      val wb = parameter.physicalAddressBits - 2
      val atStart = offset === 0.U(offsetBits)
      val atNextPage = !atStart & (demandAddress.asBits.bits(11, 0) === 0.B(12))
      val samePageStart = pmpCheckActive & isMisalignedSplit & atStart & !crossesPage & (currentSize <= 3.U(3))
      val crossPage0Span = pmpCheckActive & isMisalignedSplit & atStart & crossesPage &
        (currentSize === 3.U(3)) & (demandAddress.asBits.bits(11, 2) === 0x3fe.B(10))
      val crossPage1Dw = pmpCheckActive & isMisalignedSplit & atNextPage &
        (currentSize === 3.U(3)) & (offset <= 3.U(offsetBits))
      val (fits, specAllowed, startW, lastW) = specPmpAllowed(
        parameter, pmpState, demandAddress, currentSize, isWrite, privilege, Some(executeRead)
      )
      val cfg0 = pmpState.config.asBits.bits(7, 0)
      val cfg1 = pmpState.config.asBits.bits(15, 8)
      val addr0 = pmpState.address.asBits.bits(wb - 1, 0).asUInt
      val addr1 = pmpState.address.asBits.bits(2 * wb - 1, wb).asUInt
      val adjNa4Rw = (cfg0.bits(4, 3) === 2.B(2)) & (cfg0.bits(1, 0) === 3.B(2)) &
        (cfg1.bits(4, 3) === 2.B(2)) & (cfg1.bits(1, 0) === 3.B(2)) &
        (startW =/= lastW) & (addr0 === startW) & (addr1 === lastW)
      DitDahA1Formal.safety(parameter):
        DitDahA1Formal.assertActive(
          !samePageStart | ((checkedAddress === demandAddress) & (checkedSize === currentSize) & !alignedAccess),
          "lsu_pmp_misaligned_same_page_span_exact"
        )
        DitDahA1Formal.assertActive(
          !crossPage0Span | ((checkedAddress === demandAddress) & (checkedSize === 2.U(3)) & !alignedAccess),
          "lsu_pmp_misaligned_cross_page0_span_exact"
        )
        DitDahA1Formal.assertActive(
          !crossPage1Dw | ((checkedAddress === demandAddress) & (checkedSize === 3.U(3)) & !alignedAccess),
          "lsu_pmp_misaligned_cross_page1_span_exact"
        )
        DitDahA1Formal.assertActive(
          !(samePageStart & fits) | (pmpAllowed === specAllowed),
          "lsu_pmp_misaligned_same_page_matches_spec"
        )
        DitDahA1Formal.assertActive(
          !(samePageStart & fits & adjNa4Rw) | !pmpAllowed,
          "lsu_pmp_misaligned_split_na4_denied"
        )
      DitDahA1Formal.cover(parameter):
        DitDahA1Formal.coverActive(
          samePageStart & fits & adjNa4Rw & !isWrite & (currentSize === 3.U(3)) & !pmpAllowed,
          "lsu_cover_pmp_misaligned_na4_split_denied_ld"
        )
        DitDahA1Formal.coverActive(
          samePageStart & fits & adjNa4Rw & isWrite & (currentSize === 3.U(3)) & !pmpAllowed,
          "lsu_cover_pmp_misaligned_na4_split_denied_sd"
        )
        DitDahA1Formal.coverActive(
          samePageStart & fits & (startW =/= lastW) & pmpAllowed,
          "lsu_cover_pmp_misaligned_same_page_allowed"
        )
        DitDahA1Formal.coverActive(
          crossPage1Dw & fits,
          "lsu_cover_pmp_misaligned_cross_page_p1"
        )

  def lsuBareSplitPmp(
    parameter: DitDahA1Parameter,
    pmpState: Referable[PmpState],
    isMisalignedSplit: Referable[Bool],
    m1BareCheck: Referable[Bool],
    state: Referable[UInt],
    stateBits: Int,
    offset: Referable[UInt],
    offsetBits: Int,
    serviceAddress: Referable[UInt],
    activeTransAddress: Referable[UInt],
    demandAddress: Referable[UInt],
    checkedAddress: Referable[UInt],
    checkedSize: Referable[UInt],
    isWrite: Referable[Bool],
    executeRead: Referable[Bool],
    privilege: Referable[UInt],
    pmpAllowed: Referable[Bool],
    denied: Referable[Bool],
    debugBypass: Referable[Bool],
    currentAtomic: Referable[Bool],
    pendingAny: Referable[Bool],
    otherLive: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.pmpEntries >= 2 && parameter.enableMisaligned then
      DitDahA1Formal.safety(parameter):
        val bareSplitCheck = m1BareCheck & isMisalignedSplit
        val (fragFits, fragSpecAllowed, _, _) = specPmpAllowed(
          parameter, pmpState, serviceAddress, checkedSize, isWrite, privilege, Some(executeRead)
        )
        val bareSplitMustDeny = bareSplitCheck & fragFits & !fragSpecAllowed & !debugBypass
        val prevBareSplitDenied = RegInit(false.B)
        prevBareSplitDenied := bareSplitCheck & !pmpAllowed & !debugBypass
        DitDahA1Formal.assertActive(
          !isMisalignedSplit | !currentAtomic,
          "lsu_bare_split_not_atomic"
        )
        DitDahA1Formal.assertActive(
          !isMisalignedSplit | !otherLive,
          "lsu_bare_split_other_slot_idle"
        )
        DitDahA1Formal.assertActive(
          !(isMisalignedSplit & (state =/= 2.U(stateBits))) | !pendingAny,
          "lsu_bare_split_no_pending_outside_wait"
        )
        DitDahA1Formal.assertActive(
          !isMisalignedSplit | (activeTransAddress === serviceAddress),
          "lsu_bare_split_trans_addr_exact"
        )
        DitDahA1Formal.assertActive(
          !bareSplitCheck | ((demandAddress === serviceAddress) & (checkedAddress === serviceAddress)),
          "lsu_pmp_bare_split_addr_exact"
        )
        DitDahA1Formal.assertActive(
          !bareSplitMustDeny | (!pmpAllowed & denied),
          "lsu_pmp_bare_split_denied_blocks"
        )
        DitDahA1Formal.assertActive(
          !prevBareSplitDenied | (state === 3.U(stateBits)),
          "lsu_pmp_bare_split_denied_traps"
        )
      DitDahA1Formal.cover(parameter):
        val bareSplitCheck = m1BareCheck & isMisalignedSplit
        val (fragFits, fragSpecAllowed, _, _) = specPmpAllowed(
          parameter, pmpState, serviceAddress, checkedSize, isWrite, privilege, Some(executeRead)
        )
        val atPage1 = (offset =/= 0.U(offsetBits)) & (serviceAddress.asBits.bits(11, 0) === 0.B(12))
        DitDahA1Formal.coverActive(
          bareSplitCheck & !isWrite & atPage1 & fragFits & !fragSpecAllowed & denied,
          "lsu_cover_pmp_bare_split_load_page1_denied"
        )
        DitDahA1Formal.coverActive(
          bareSplitCheck & isWrite & atPage1 & fragFits & !fragSpecAllowed & denied,
          "lsu_cover_pmp_bare_split_store_page1_denied"
        )
        DitDahA1Formal.coverActive(
          bareSplitCheck & atPage1 & fragFits & fragSpecAllowed & !denied,
          "lsu_cover_pmp_bare_split_page1_allowed"
        )
        DitDahA1Formal.coverActive(
          bareSplitCheck & (privilege === 3.U(2)) & (offset =/= 0.U(offsetBits)) & fragFits & !fragSpecAllowed & denied,
          "lsu_cover_pmp_bare_split_mmode_locked_denied"
        )

  def readQueue(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1ReadQueueIO],
    slotBits: Int,
    portLocks: Seq[Option[(Referable[Bool], Referable[UInt], Referable[UInt])]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(io.r.valid | !io.r.ready, "read_queue_r_ready_requires_valid")
    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.r.valid & io.r.ready, "read_queue_cover_r_handshake")
    for (lockOpt, i) <- portLocks.zipWithIndex do
      val port = io.ports(i)
      DitDahA1Formal.safety(parameter):
        val resp = port.response.bits
        val payload = resp.data.asBits ## resp.tag.asBits ## resp.fault.asBits ## resp.last.asBits
        DitDahA1Formal.assertDecoupledStable(port.response.valid, port.response.ready,
          payload, payload.width, s"read_queue_resp_stable_$i")
        lockOpt.foreach { case (held, saved, selected) =>
          val inFrame = RegInit(false.B)
          val prevSlot = Reg(UInt(slotBits))
          val prevTag = Reg(UInt(8))
          val holdNext = port.response.valid & (!port.response.ready | !port.response.bits.last)
          val doneFrame = port.response.valid & port.response.ready & port.response.bits.last
          when(holdNext) { inFrame := true.B; prevSlot := selected; prevTag := port.response.bits.tag }
          when(doneFrame) { inFrame := false.B }
          DitDahA1Formal.assertActive(!inFrame | (held & (saved === prevSlot) & (selected === prevSlot)), s"read_queue_resp_frame_atomic_slot_$i")
          DitDahA1Formal.assertActive(!(inFrame & port.response.valid) | (port.response.bits.tag === prevTag), s"read_queue_resp_frame_atomic_tag_$i")
        }
      if lockOpt.nonEmpty then
        DitDahA1Formal.cover(parameter):
          val inFrame = RegInit(false.B)
          when(port.response.valid & port.response.ready) { inFrame := !port.response.bits.last }
          DitDahA1Formal.coverActive(port.response.valid & port.response.ready & !port.response.bits.last, s"read_queue_cover_multibeat_beat_$i")
          DitDahA1Formal.coverActive(inFrame & port.response.valid & port.response.ready & port.response.bits.last, s"read_queue_cover_multibeat_finish_$i")

  def translation(
    parameter: DitDahA1Parameter,
    read: Referable[Decoupled[MemoryRequest]],
    response: Referable[Decoupled[MemoryResponse]],
    cancelled: Referable[Bool],
    walkPhase: Option[Referable[UInt]],
    guestMxr: Option[Referable[Bool]],
    fault: Referable[Bool],
    pageFault: Referable[Bool],
    guestFault: Option[Referable[Bool]],
    state: Referable[UInt],
    maintaining: Referable[Bool],
    invalidate: Option[Referable[Bool]],
    maintenance: Option[Referable[TranslationMaintenance]],
    refillAllowed: Option[Referable[Bool]],
    stlbValid: Option[Referable[Bits]],
    stlbEntries: Option[Referable[Vec[TranslationEntry]]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  )(using ports: Interface[DitDahA1TranslationIO] = null): Unit =
    if parameter.enableHypervisorMode || parameter.enableSvpbmt then
      DitDahA1Formal.safety(parameter):
        if parameter.enableSvpbmt then
          DitDahA1Formal.assertActive(
            !(read.valid & (read.bits.pbmt.getOrElse(0.U(2)) === 2.U(2))),
            "translation_ptw_rejects_pbmt_io"
          )
        if parameter.enableHypervisorMode then
          val respOk = response.valid & response.ready & !cancelled & !response.bits.fault & (response.bits.tag === 0.U(8))
          val pte = response.bits.data.asBits
          val active = respOk & (walkPhase.get === 1.U(2)) & guestMxr.get & pte.bit(0) & !pte.bit(1) & !pte.bit(2) & pte.bit(3)
          val prevActive = RegInit(false.B)
          prevActive := active
          DitDahA1Formal.assertActive(!prevActive | (fault & pageFault & guestFault.get), "translation_implicit_guest_ignores_mxr")
      if parameter.enableHypervisorMode then
        DitDahA1Formal.cover(parameter):
          val respOk = response.valid & response.ready & !cancelled & !response.bits.fault & (response.bits.tag === 0.U(8))
          val pte = response.bits.data.asBits
          val active = respOk & (walkPhase.get === 1.U(2)) & guestMxr.get & pte.bit(0) & !pte.bit(1) & !pte.bit(2) & pte.bit(3)
          DitDahA1Formal.coverActive(active, "translation_cover_implicit_guest_exec_only_with_mxr")
    stlbValid.foreach { sValid =>
      val n = parameter.l2TlbEntries
      val entries = stlbEntries.get
      DitDahA1Formal.safety(parameter):
        val prevInv = RegInit(false.B)
        val prevMaint = RegInit(false.B)
        val prevSfenceAll = RegInit(false.B)
        val prevSfenceAsid = RegInit(false.B)
        val prevSatpSwitch = RegInit(false.B)
        val prevSt5Maint = RegInit(false.B)
        val prevSt6Maint = RegInit(false.B)
        val prevValid = RegInit(0.B(n))
        val prevAsidMatchNonGlobal = RegInit(0.B(n))
        val prevGlobal = RegInit(0.B(n))
        val prevAddressHits = RegInit(0.B(n))
        val invNow = invalidate.getOrElse(false.B)
        val mValid = maintenance.map(_.valid).getOrElse(false.B)
        val mFence = maintenance.map(_.fence).getOrElse(false.B)
        val mAddrV = maintenance.map(_.addressValid).getOrElse(false.B)
        val mAsidV = maintenance.map(_.asidValid).getOrElse(false.B)
        val mAsid = maintenance.map(_.asid).getOrElse(0.U(1))
        val address = maintenance.map(_.address.asBits).getOrElse(0.B(64))
        def signExtended(bits: Int): Referable[Bool] =
          val width = 64 - bits
          address.bits(63, bits) === address.bit(bits - 1).?(((BigInt(1) << width) - 1).B(width), 0.B(width))
        val sv39 = signExtended(39)
        val sv48 = signExtended(48)
        val (hostCanonical, guestCanonical) = Option(ports) match
          case Some(io) =>
            val roots = io.state
            val host = if parameter.virtualAddressBits == 48 then roots.satp.asBits.bit(60).?(sv48, sv39) else sv39
            val guest = roots.vsatp.map { vs =>
              val g = roots.hgatp.get.asBits
              val guestPhysical = (g.bits(63, 61) === 4.B(3)) & (g.bits(1, 0) === 0.B(2)) &
                g.bit(60).?(address.bits(63, 50) === 0.B(14), address.bits(63, 41) === 0.B(23))
              (vs.asBits.bits(63, 61) === 4.B(3)).?(vs.asBits.bit(60).?(sv48, sv39), guestPhysical)
            }.getOrElse(false.B)
            (host, guest)
          case None => (sv39, false.B)
        prevAddressHits := (0 until n).reverse.map { i =>
          val entry = entries(i)
          val vpn = entry.vpn.asBits
          def matches(skip: Int): Referable[Bool] =
            vpn.bits(vpn.width - 1, skip) === address.bits(vpn.width + 11, skip + 12)
          val canonical = entry.guest.getOrElse(false.B).?(guestCanonical, hostCanonical)
          val vs = entry.vsPaged.getOrElse(true.B)
          val level = vs.?(entry.level, entry.gLevel.getOrElse(entry.level))
          val pte = vs.?(entry.pte, entry.gPte.getOrElse(entry.pte))
          val napot = parameter.enableSvnapot.B & pte.asBits.bit(63)
          val leaf = (level === 0.U(2)) & napot.?(matches(4), matches(0))
          val superpage = ((level === 1.U(2)) & matches(9)) | ((level === 2.U(2)) & matches(18)) |
            (if parameter.virtualAddressBits == 48 then (level === 3.U(2)) & matches(27) else false.B)
          val matchAsid = !mAsidV | (!entry.pte.asBits.bit(5) & (entry.asid.getOrElse(0.U(1)) === mAsid))
          (mValid & mFence & mAddrV & canonical & sValid.bit(i) & matchAsid & (leaf | superpage)).asBits
        }.reduce(_ ## _)
        prevInv := invNow
        prevMaint := maintaining
        prevSfenceAll := mValid & mFence & !mAddrV & !mAsidV
        prevSfenceAsid := mValid & mFence & !mAddrV & mAsidV & !invNow
        prevSatpSwitch := mValid & !mFence & !invNow
        prevSt5Maint := (state === 5.U(3)) & maintaining & !cancelled
        prevSt6Maint := (state === 6.U(3)) & maintaining & !cancelled
        prevValid := sValid
        prevAsidMatchNonGlobal := (0 until n).reverse.map { i =>
          val matchAsid = entries(i).asid.getOrElse(0.U(1)) === mAsid
          (sValid.bit(i) & !entries(i).pte.asBits.bit(5) & matchAsid).asBits
        }.reduce(_ ## _)
        prevGlobal := (0 until n).reverse.map { i =>
          (sValid.bit(i) & entries(i).pte.asBits.bit(5)).asBits
        }.reduce(_ ## _)
        DitDahA1Formal.assertActive((prevAddressHits & sValid) === 0.B(n), "translation_stlb_sfence_address_clears_matches")
        DitDahA1Formal.assertActive(!prevMaint | ((sValid & ~prevValid) === 0.B(n)), "translation_stlb_no_refill_on_maintenance")
        DitDahA1Formal.assertActive(!prevInv | (sValid === 0.B(n)), "translation_stlb_invalidate_clears_all")
        DitDahA1Formal.assertActive(!prevSfenceAll | (sValid === 0.B(n)), "translation_stlb_sfence_all_clears_all")
        DitDahA1Formal.assertActive(
          !prevSfenceAsid | ((sValid & prevAsidMatchNonGlobal) === 0.B(n)),
          "translation_stlb_sfence_asid_clears_non_global"
        )
        DitDahA1Formal.assertActive(
          !prevSfenceAsid | ((sValid & prevGlobal) === prevGlobal),
          "translation_stlb_sfence_asid_preserves_global"
        )
        DitDahA1Formal.assertActive(
          !prevSatpSwitch | ((sValid & prevValid) === prevValid),
          "translation_stlb_satp_switch_retains_valid"
        )
        DitDahA1Formal.assertActive(!prevSt5Maint | (state =/= 6.U(3)), "translation_stlb_no_hit_on_maint_s5")
        DitDahA1Formal.assertActive(!prevSt6Maint | (state =/= 4.U(3)), "translation_stlb_no_resp_on_maint_s6")
        refillAllowed.foreach { ra =>
          DitDahA1Formal.assertActive(!prevMaint | !ra, "translation_stlb_maint_clears_refill")
        }
      DitDahA1Formal.cover(parameter):
        val mValid = maintenance.map(_.valid).getOrElse(false.B)
        val mFence = maintenance.map(_.fence).getOrElse(false.B)
        val mAddrV = maintenance.map(_.addressValid).getOrElse(false.B)
        val mAsidV = maintenance.map(_.asidValid).getOrElse(false.B)
        DitDahA1Formal.coverActive((state === 6.U(3)) & !maintaining & !cancelled & refillAllowed.getOrElse(false.B), "translation_cover_stlb_hit")
        DitDahA1Formal.coverActive(mValid & mFence & !mAddrV & mAsidV & (sValid =/= 0.B(n)), "translation_cover_stlb_sfence_asid")
        DitDahA1Formal.coverActive(mValid & !mFence & !invalidate.getOrElse(false.B) & (sValid =/= 0.B(n)), "translation_cover_stlb_satp_retain")
    }

  def lsu(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LsuIO],
    sbValid: Seq[Referable[Bool]],
    sbAddr: Seq[Referable[UInt]],
    sbData: Seq[Referable[UInt]],
    sbMask: Seq[Referable[UInt]],
    sbHead: Referable[UInt],
    sbCount: Referable[UInt],
    sbDraining: Referable[Bool],
    sbSnoopDrain: Referable[Bool],
    demandLocked: Referable[Bool],
    demandReqSelected: Referable[Bool],
    demandFire: Referable[Bool],
    stlfFire: Referable[Bool],
    stlfPartialHit: Referable[Bool],
    sbEnqFire: Referable[Bool],
    sbCoalesceFire: Referable[Bool],
    sbDrainFire: Referable[Bool],
    ldDw: Referable[UInt],
    ldReqMask: Referable[UInt],
    fwdMask: Referable[UInt],
    fwdData: Referable[UInt],
    currentAtomic: Referable[Bool],
    block: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val sbN = parameter.storeBufferEntries
    val sbBits = Integer.numberOfTrailingZeros(sbN)
    val sbEmpty = (sbCount === 0.U(sbBits + 1)) & !sbDraining
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(sbCount <= sbN.U(sbBits + 1), "lsu_sb_count_bounded")
      val popCount = sbValid.map(v => (0.B(sbBits) ## v.asBits).asUInt).reduce((a, b) => (a + b).asBits.bits(sbBits, 0).asUInt)
      DitDahA1Formal.assertActive(popCount === sbCount, "lsu_sb_valid_matches_count")
      val headValid = Wire(Bool()); headValid := sbValid(0)
      for i <- 1 until sbN do when(sbHead === i.U(sbBits)) { headValid := sbValid(i) }
      DitDahA1Formal.assertActive(!sbDraining | ((sbCount > 0.U(sbBits + 1)) & headValid), "lsu_sb_draining_head_valid")
      for i <- 0 until sbN do
        DitDahA1Formal.assertActive(!sbValid(i) | (sbMask(i) =/= 0.U(8)), s"lsu_sb_entry_nonzero_mask_$i")

      // STLF byte-mask consistency: full hit covers every requested byte and never leaks to memory.
      DitDahA1Formal.assertActive(!stlfFire | ((fwdMask.asBits & ldReqMask.asBits).asUInt === ldReqMask), "lsu_stlf_mask_covers_load")
      DitDahA1Formal.assertActive(!stlfFire | !demandFire, "lsu_stlf_suppresses_mem_req")
      val ages = sbValid.indices.map(i => (i.U(sbBits) - sbHead).asBits.bits(sbBits - 1, 0).asUInt)
      for b <- 0 until 8 do
        val sources = sbValid.indices.map { i =>
          val hit = sbValid(i) & (sbAddr(i) === ldDw) & sbMask(i).asBits.bit(b)
          (hit, ages(i), sbData(i).asBits.bits(8 * b + 7, 8 * b))
        }
        val (found, _, data) = sources.reduce { (a, c) =>
          val newer = c._1 & (!a._1 | (c._2 > a._2))
          (a._1 | c._1, newer.?(c._2, a._2), newer.?(c._3, a._3))
        }
        val requested = (stlfFire | (demandFire & stlfPartialHit & fwdMask.asBits.bit(b))) & ldReqMask.asBits.bit(b)
        DitDahA1Formal.assertActive(!requested | found, s"lsu_stlf_byte_${b}_has_sb_source")
        DitDahA1Formal.assertActive(!requested | (fwdData.asBits.bits(8 * b + 7, 8 * b) === data),
          s"lsu_stlf_byte_${b}_youngest_data")

      // Drain-before-AMO / LR-SC / cbo / Device / NC and full-vs-partial STLF invariants.
      // A VIPT hit can issue before the held PBMT register is written.
      // Check ordering against the attributes of the actual bus transfer.
      val request = io.memory.request.bits
      val curPbmt = request.pbmt.getOrElse(0.U(2))
      val curDevice = DitDahA1Memory.device(parameter, request.address, curPbmt)
      val orderedDemand = demandFire & (currentAtomic | block | curDevice | (curPbmt =/= 0.U(2)))
      DitDahA1Formal.assertActive(!orderedDemand | sbEmpty, "lsu_sb_drained_before_ordered_op")
      val loadDemand = demandFire & !io.memory.request.bits.write & !io.memory.request.bits.atomic & (io.memory.request.bits.cacheOperation === 0.U(2))
      val lockedLoad = demandLocked & !io.memory.request.bits.write & !io.memory.request.bits.atomic & (io.memory.request.bits.cacheOperation === 0.U(2))
      val fullStlfHit = (fwdMask.asBits & ldReqMask.asBits).asUInt === ldReqMask
      DitDahA1Formal.assertActive(!(lockedLoad & (ldReqMask =/= 0.U(8))) | !fullStlfHit, "lsu_sb_locked_load_no_full_stlf")
      DitDahA1Formal.assertActive(!(loadDemand & (ldReqMask =/= 0.U(8))) | !fullStlfHit, "lsu_sb_no_full_stlf_on_mem_load")
      DitDahA1Formal.assertActive(!(loadDemand & stlfPartialHit) | (!currentAtomic & !block & !curDevice & (curPbmt === 0.U(2))),
        "lsu_sb_partial_stlf_ordinary_only")

      // External snoop address match forces SB drain priority over new unlocked demand requests.
      DitDahA1Formal.assertActive(
        !(sbSnoopDrain & (sbCount > 0.U(sbBits + 1)) & !sbDraining & !demandLocked) | !demandReqSelected,
        "lsu_sb_snoop_prioritizes_drain"
      )

      // Memory request channel handshake stability under stall.
      val (reqBits, reqWidth) = DitDahA1Formal.packMemoryRequest(parameter, io.memory.request.bits)
      val prevStall = RegInit(false.B)
      val prevBits = Reg(Bits(reqWidth))
      prevStall := io.memory.request.valid & !io.memory.request.ready
      prevBits := reqBits
      DitDahA1Formal.assertActive(!prevStall | io.memory.request.valid, "lsu_mem_req_valid_stable")
      DitDahA1Formal.assertActive(!prevStall | (reqBits === prevBits), "lsu_mem_req_bits_stable")
    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(sbEnqFire, "lsu_cover_sb_enq")
      DitDahA1Formal.coverActive(sbCoalesceFire, "lsu_cover_sb_coalesce")
      DitDahA1Formal.coverActive(stlfFire, "lsu_cover_stlf_full_hit")
      DitDahA1Formal.coverActive(stlfPartialHit, "lsu_cover_stlf_partial_overlap")
      DitDahA1Formal.coverActive(demandFire & stlfPartialHit, "lsu_cover_stlf_partial_merge_fire")
      DitDahA1Formal.coverActive(sbSnoopDrain & sbDrainFire, "lsu_cover_sb_snoop_drain")

  def backend(
    parameter: DitDahA1Parameter,
    memoryValid: Referable[Bool],
    memoryCount: Referable[UInt],
    memoryPackets: Referable[Vec[ResultPacket]],
    memoryPending: Referable[Bool],
    memoryClear: Referable[Bool],
    memoryActiveMem: Referable[ResultPacket],
    memoryFaultReg: Referable[Bool],
    completion: Referable[ResultPacket],
    laneMemFault: Referable[Bool],
    enterDebug: Referable[Bool],
    debugBreakPending: Option[Referable[Bool]],
    haltReq: Referable[Bool],
    debugCause: Option[Referable[UInt]],
    issued: Referable[Bool],
    decodedPacket0: Referable[DecodedPacket],
    sbEmpty: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val width = parameter.issueWidth
    if width >= 2 then
      DitDahA1Formal.safety(parameter):
        val l1Fault = memoryValid & (memoryCount > 1.U) & (memoryPackets(1).load | memoryPackets(1).store) & memoryPackets(1).instruction.fault
        val l2Fault = if width >= 3 then memoryValid & (memoryCount > 2.U) & (memoryPackets(2).load | memoryPackets(2).store) & memoryPackets(2).instruction.fault else false.B
        val anyLaneFault = l1Fault | l2Fault
        DitDahA1Formal.assertActive(!anyLaneFault | (memoryFaultReg & memoryActiveMem.instruction.fault), "backend_lane12_mem_fault_not_dropped")
        DitDahA1Formal.assertActive(!(anyLaneFault & !memoryPending) | (completion.instruction.fault & laneMemFault), "backend_lane12_mem_fault_completes")
      DitDahA1Formal.cover(parameter):
        val l1Fault = memoryValid & (memoryCount > 1.U) & (memoryPackets(1).load | memoryPackets(1).store) & memoryPackets(1).instruction.fault
        val l2Fault = if width >= 3 then memoryValid & (memoryCount > 2.U) & (memoryPackets(2).load | memoryPackets(2).store) & memoryPackets(2).instruction.fault else false.B
        val anyLaneFault = l1Fault | l2Fault
        DitDahA1Formal.coverActive(anyLaneFault & !memoryPending, "backend_cover_lane12_mem_fault")
    if parameter.enableZawrs then
      DitDahA1Formal.safety(parameter):
        val enc0 = memoryPackets(0).instruction.instruction
        val isWrs = (enc0 === 0x00d00073.U(32)) | (enc0 === 0x01d00073.U(32))
        DitDahA1Formal.assertActive(!(memoryValid & isWrs) | !memoryClear, "backend_wrs_blocks_memory_clear")
    if parameter.enableJtag then
      DitDahA1Formal.safety(parameter):
        DitDahA1Formal.assertActive(!(enterDebug & debugBreakPending.get & haltReq) | (debugCause.get === 1.U(3)), "backend_debug_ebreak_beats_haltreq")
      DitDahA1Formal.cover(parameter):
        DitDahA1Formal.coverActive(enterDebug & debugBreakPending.get & haltReq, "backend_cover_debug_ebreak_with_haltreq")
    if parameter.storeBufferEntries > 0 then
      DitDahA1Formal.safety(parameter):
        val isFence = (decodedPacket0.operation === DitDahA1Isa.Fence.U(DitDahA1Isa.operationBits)) |
          (decodedPacket0.operation === DitDahA1Isa.FenceI.U(DitDahA1Isa.operationBits))
        DitDahA1Formal.assertActive(!(issued & isFence & !decodedPacket0.instruction.fault) | sbEmpty, "backend_fence_requires_sb_empty")
