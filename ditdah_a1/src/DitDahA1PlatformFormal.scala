// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Whitebox Formal-layer properties for PLIC and ACLINT platform interrupt units. */
object DitDahA1PlatformFormal:
  def plic(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1PlicIO],
    priorities: Seq[Referable[UInt]],
    thresholds: Seq[Referable[UInt]],
    enables: Seq[Seq[Referable[Bool]]],
    pending: Seq[Referable[Bool]],
    inService: Seq[Referable[Bool]],
    bestPrio: Referable[Vec[UInt]],
    bestSrc: Referable[Vec[UInt]],
    notify: Referable[Vec[Bool]],
    claimFired: Referable[Bool],
    claimId: Referable[UInt],
    claimCtx: Referable[UInt],
    completeId: Referable[UInt]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val numSources = parameter.plicSources
    val prioBits = parameter.plicPriorityBits
    val numContexts = if parameter.enableSupervisorMode then 2 * parameter.hartCount else parameter.hartCount
    val srcIdBits = math.max(1, 32 - Integer.numberOfLeadingZeros(numSources))
    val ctxBits = math.max(1, 32 - Integer.numberOfLeadingZeros(numContexts))

    DitDahA1Formal.safety(parameter):
      val respBits = io.memory.response.bits.data.asBits ##
        io.memory.response.bits.fault.asBits ##
        io.memory.response.bits.tag.asBits ##
        io.memory.response.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.memory.response.valid, io.memory.response.ready, respBits, 74, "plic_mem_resp_stable"
      )

      def winner(lo: Int, hi: Int, ctx: Int): (Referable[UInt], Referable[UInt]) =
        if hi - lo == 1 then
          val eligible = pending(lo) & enables(ctx)(lo) & (priorities(lo) =/= 0.U(prioBits))
          (eligible.?(priorities(lo), 0.U(prioBits)), eligible.?((lo + 1).U(srcIdBits), 0.U(srcIdBits)))
        else
          val mid = (lo + hi) / 2
          val (lp, li) = winner(lo, mid, ctx)
          val (rp, ri) = winner(mid, hi, ctx)
          val left = lp >= rp
          (left.?(lp, rp), left.?(li, ri))

      val prevClaim = RegInit(false.B)
      val prevClaimId = RegInit(0.U(srcIdBits))
      val prevCompleteId = RegInit(0.U(srcIdBits))
      val prevInService = Seq.fill(numSources)(RegInit(false.B))
      val prevPending = Seq.fill(numSources)(RegInit(false.B))
      prevClaim := claimFired
      prevClaimId := claimId
      prevCompleteId := completeId
      for s <- 0 until numSources do
        prevInService(s) := inService(s)
        prevPending(s) := pending(s)
        val wasClaimed = prevClaim & (prevClaimId === (s + 1).U(srcIdBits))
        DitDahA1Formal.assertActive(!wasClaimed | (!pending(s) & inService(s)), s"plic_claim_updates_state_s$s")
        val wasCompleted = (prevCompleteId === (s + 1).U(srcIdBits)) & !wasClaimed
        DitDahA1Formal.assertActive(!wasCompleted | !inService(s), s"plic_complete_clears_in_service_s$s")
        // Gateway must not re-pend a source while it remains in-service (level rearm allowed on completion)
        DitDahA1Formal.assertActive(!(prevInService(s) & !prevPending(s) & !wasCompleted) | !pending(s), s"plic_no_repend_in_service_s$s")

      // RISC-V PLIC §7: claim is independent of priority threshold (polling works when notify == 0)
      val req = io.memory.request.bits
      val accepted = io.memory.request.valid & io.memory.request.ready
      val wordAccess = (req.size === 2.U(3)) & (req.address.asBits.bits(1, 0) === 0.B(2)) & !req.fetch & !req.atomic
      val offset = req.address.asBits.bits(25, 0).asUInt
      val resp = io.memory.response
      val prevTag = Reg(UInt(8))
      prevTag := req.tag
      val readOk = resp.valid & !resp.bits.fault & resp.bits.last & (resp.bits.tag === prevTag)
      val prevSrc0Rd = RegInit(false.B)
      prevSrc0Rd := accepted & wordAccess & !req.write & (offset === 0.U(26))
      DitDahA1Formal.assertActive(!prevSrc0Rd | (readOk & (resp.bits.data === 0.U(64))), "plic_src0_prio_zero")

      val wWord = req.data.asBits.bits(31, 0).asUInt
      val events = (0 until numContexts).map { ctx =>
        val hit = accepted & wordAccess & (offset === (0x200004 + 0x1000 * ctx).U(26))
        val claimHit = hit & !req.write
        val (highest, id) = winner(0, numSources, ctx)
        val claim = claimHit & (id =/= 0.U(srcIdBits))
        val enabledId = (0 until numSources).map(s => enables(ctx)(s) & (wWord === (s + 1).U(32))).reduce(_ | _)
        val complete = hit & req.write & (req.mask === 15.U(8)) & enabledId
        DitDahA1Formal.assertActive(notify(ctx) === (highest > thresholds(ctx)), s"plic_notify_exact_ctx_$ctx")
        DitDahA1Formal.assertActive((bestSrc(ctx) === id) & (bestPrio(ctx) === highest), s"plic_best_pending_ctx_$ctx")
        DitDahA1Formal.assertActive(
          !claimHit | ((claimId === id) & (!claim | (claimCtx === ctx.U(ctxBits)))),
          s"plic_claim_ignores_threshold_ctx_$ctx"
        )
        val prevClaimHit = RegInit(false.B)
        val prevWinner = Reg(UInt(srcIdBits))
        prevClaimHit := claimHit
        prevWinner := id
        DitDahA1Formal.assertActive(
          !prevClaimHit | (readOk & (resp.bits.data === (0.B(64 - srcIdBits) ## prevWinner.asBits).asUInt)),
          s"plic_claim_read_data_ctx_$ctx"
        )
        (claim, complete)
      }
      val expectClaim = events.map(_._1).reduce(_ | _)
      val expectComplete = events.map(_._2).reduce(_ | _)
      DitDahA1Formal.assertActive((claimFired === expectClaim) & (expectClaim | (claimId === 0.U(srcIdBits))), "plic_claim_exact")
      DitDahA1Formal.assertActive(
        completeId === expectComplete.?(wWord.asBits.bits(srcIdBits - 1, 0).asUInt, 0.U(srcIdBits)), "plic_complete_exact"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(claimFired, "plic_cover_claim_fire")
      DitDahA1Formal.coverActive(claimFired & !notify(0) & (claimCtx === 0.U(ctxBits)), "plic_cover_poll_claim_below_thresh")
      DitDahA1Formal.coverActive(completeId =/= 0.U(srcIdBits), "plic_cover_complete_fire")
      if parameter.enableSupervisorMode then
        DitDahA1Formal.coverActive(io.seip.get(0), "plic_cover_seip0_asserted")

  def localInterrupts(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1LocalInterruptsIO],
    time: Referable[UInt],
    tickPulse: Referable[Bool],
    timeWrite: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      val respBits = io.memory.response.bits.data.asBits ##
        io.memory.response.bits.fault.asBits ##
        io.memory.response.bits.tag.asBits ##
        io.memory.response.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.memory.response.valid, io.memory.response.ready, respBits, 74, "aclint_mem_resp_stable"
      )
      val prevTickNoWr = RegInit(false.B)
      val prevTick = RegInit(false.B)
      val prevTime = RegInit(0.U(64))
      prevTickNoWr := tickPulse & !timeWrite
      prevTick := tickPulse
      prevTime := time
      if parameter.asyncTimeTick then
        DitDahA1Formal.assertActive(!(prevTick & tickPulse), "aclint_async_tick_single_cycle")
      DitDahA1Formal.assertActive(
        !prevTickNoWr | (time === (prevTime + 1.U(64)).asBits.bits(63, 0).asUInt),
        "aclint_mtime_increments_on_tick"
      )
      if parameter.enableAclintSswi then
        val base = parameter.localInterruptBase.get
        val req = io.memory.request.bits
        val accepted = io.memory.request.valid & io.memory.request.ready
        val prevTag = Reg(UInt(8))
        prevTag := req.tag
        val resp = io.memory.response
        val permitted = !req.fetch & !req.atomic
        val word = (req.size === 2.U(3)) & (!req.write | (req.mask === 15.U(8)))
        for h <- 0 until parameter.hartCount do
          val sswiHit = (req.address === (base + 0xc000 + 4 * h).U(64)) & word
          val prevSswiRd = RegInit(false.B)
          prevSswiRd := accepted & permitted & !req.write & sswiHit
          DitDahA1Formal.assertActive(
            !prevSswiRd | (resp.valid & resp.bits.last & (resp.bits.tag === prevTag) &
              !resp.bits.fault & (resp.bits.data === 0.U(64))),
            s"aclint_sswi_reads_zero_h$h"
          )
          val sswiWr1 = accepted & permitted & req.write & sswiHit & req.data.asBits.bit(0)
          DitDahA1Formal.assertActive(
            io.setSupervisorSoftware.get(h) === sswiWr1,
            s"aclint_sswi_write1_pulses_h$h"
          )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(tickPulse & !timeWrite, "aclint_cover_tick")
      if parameter.enableAclintSswi then
        DitDahA1Formal.coverActive(io.setSupervisorSoftware.get(0), "aclint_cover_sswi0_pulse")
