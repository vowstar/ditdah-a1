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
    earlyPending: Option[Referable[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    io.probe.clean.foreach { clean =>
      val ways = parameter.dCacheWays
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
    popped: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.enableSvpbmt || parameter.fetchWords == 1 then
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

  def csr(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1CsrIO],
    hgatp: Option[Referable[UInt]],
    mipPending: Referable[Bits],
    mipSwSeip: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    hgatp.foreach { h =>
      val sv48 = parameter.virtualAddressBits == 48
      DitDahA1Formal.safety(parameter):
        val mode = h.asBits.bits(63, 60)
        val legalMode = (mode === 0.B(4)) | (mode === 8.B(4)) | (if sv48 then (mode === 9.B(4)) else false.B)
        DitDahA1Formal.assertActive(legalMode, "csr_hgatp_legal_mode")
        DitDahA1Formal.assertActive((mode =/= 0.B(4)) | (h === 0.U(64)), "csr_hgatp_bare_zero")
        DitDahA1Formal.assertActive(h.asBits.bits(59, 44) === 0.B(16), "csr_hgatp_vmid_zero")
        DitDahA1Formal.assertActive(h.asBits.bits(1, 0) === 0.B(2), "csr_hgatp_16k_aligned")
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

  def readQueue(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1ReadQueueIO],
    slotBits: Int,
    portLocks: Seq[Option[(Referable[Bool], Referable[UInt], Referable[UInt])]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    for (lockOpt, i) <- portLocks.zipWithIndex do
      lockOpt.foreach { case (held, saved, selected) =>
        val port = io.ports(i)
        DitDahA1Formal.safety(parameter):
          val inFrame = RegInit(false.B)
          val prevSlot = Reg(UInt(slotBits))
          val prevTag = Reg(UInt(8))
          val holdNext = port.response.valid & (!port.response.ready | !port.response.bits.last)
          val doneFrame = port.response.valid & port.response.ready & port.response.bits.last
          when(holdNext) { inFrame := true.B; prevSlot := selected; prevTag := port.response.bits.tag }
          when(doneFrame) { inFrame := false.B }
          DitDahA1Formal.assertActive(!inFrame | (held & (saved === prevSlot) & (selected === prevSlot)), s"read_queue_resp_frame_atomic_slot_$i")
          DitDahA1Formal.assertActive(!(inFrame & port.response.valid) | (port.response.bits.tag === prevTag), s"read_queue_resp_frame_atomic_tag_$i")
        DitDahA1Formal.cover(parameter):
          val inFrame = RegInit(false.B)
          when(port.response.valid & (!port.response.ready | !port.response.bits.last)) { inFrame := true.B }
          when(port.response.valid & port.response.ready & port.response.bits.last) { inFrame := false.B }
          DitDahA1Formal.coverActive(port.response.valid & port.response.ready & !port.response.bits.last, s"read_queue_cover_multibeat_beat_$i")
          DitDahA1Formal.coverActive(inFrame & port.response.valid & port.response.ready & port.response.bits.last, s"read_queue_cover_multibeat_finish_$i")
      }

  def translation(
    parameter: DitDahA1Parameter,
    read: Referable[Decoupled[MemoryRequest]],
    response: Referable[Decoupled[MemoryResponse]],
    cancelled: Referable[Bool],
    walkPhase: Option[Referable[UInt]],
    guestMxr: Option[Referable[Bool]],
    fault: Referable[Bool],
    pageFault: Referable[Bool],
    guestFault: Option[Referable[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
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
    debugCause: Option[Referable[UInt]]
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
