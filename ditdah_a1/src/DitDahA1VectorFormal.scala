// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Whitebox Formal-layer properties for RVV 1.0 execution and memory units. */
object DitDahA1VectorFormal:
  def vectorTopCtrl(
    parameter: DitDahA1Parameter,
    faultInFlight: Referable[Bool],
    lsuCommitFire: Referable[Bool],
    lsuRespFault: Referable[Bool],
    lsuCanLaunch: Referable[Bool],
    permCanLaunch: Referable[Bool],
    canStreamChain: Referable[Bool],
    lsuActive: Referable[Bool],
    permR2Cnt: Option[Referable[UInt]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      val faultBlocks = faultInFlight | (lsuCommitFire & lsuRespFault)
      DitDahA1Formal.assertActive(!faultBlocks | !lsuCanLaunch, "vtop_fault_blocks_lsu_launch")
      DitDahA1Formal.assertActive(!faultBlocks | !permCanLaunch, "vtop_fault_blocks_perm_launch")
      DitDahA1Formal.assertActive(!faultBlocks | !canStreamChain, "vtop_fault_blocks_stream_chain")
      permR2Cnt.foreach { r2 =>
        DitDahA1Formal.assertActive((r2 === 0.U(2)) | !canStreamChain, "vtop_perm_r2_blocks_stream_chain")
      }

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(faultInFlight, "vtop_cover_fault_in_flight")
      DitDahA1Formal.coverActive(lsuCanLaunch, "vtop_cover_lsu_launch")
      DitDahA1Formal.coverActive(canStreamChain, "vtop_cover_stream_chain")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(lsuActive, !lsuActive, "vtop_live_lsu_completes")

  def vectorTopR1DecPop(
    parameter: DitDahA1Parameter,
    canUseR1Req: Referable[Bool],
    decPopQ: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(!(canUseR1Req & decPopQ), "vtop_no_r1_req_with_dec_pop")

  def vectorTopPermOlderLsu(
    parameter: DitDahA1Parameter,
    numBusy: Int,
    lsuActive: Referable[Bool],
    permOlderLsuReg: Referable[Bool],
    allWrBeatBusy: Referable[Bits],
    sqPreLsuBusyOut: Referable[Bits]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        !(lsuActive & permOlderLsuReg) | ((allWrBeatBusy & ~sqPreLsuBusyOut) === 0.B(numBusy)),
        "vtop_perm_older_lsu_busy_subset"
      )

  def vectorTopStreamPreLsu(
    parameter: DitDahA1Parameter,
    numBusy: Int,
    olderLsuDispIn: Referable[Bool],
    sqPreLsuBusyOut: Referable[Bits],
    sqPreLsuBusy: Referable[Bits]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        !olderLsuDispIn | ((sqPreLsuBusyOut & ~sqPreLsuBusy) === 0.B(numBusy)),
        "vtop_pre_lsu_busy_subset"
      )

  def vectorTopAuxArb(
    parameter: DitDahA1Parameter,
    permDirectFire: Referable[Bool],
    auxReqReady: Referable[Bool],
    sbAuxReqValid: Referable[Bool],
    pPop: Option[Referable[Bool]],
    pEffBusy: Option[Referable[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        !permDirectFire | (auxReqReady & !sbAuxReqValid),
        "vec_perm_direct_ready_respects_vrf_grant"
      )
      pPop.foreach { pop =>
        DitDahA1Formal.assertActive(
          !pop | (auxReqReady & !sbAuxReqValid),
          "vec_perm_red_pop_respects_vrf_grant"
        )
        pEffBusy.foreach { busy =>
          DitDahA1Formal.assertActive(
            !pop | !busy,
            "vec_perm_red_pop_no_eff_busy"
          )
        }
      }

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(permDirectFire, "vec_cover_perm_direct_fire")
      pPop.foreach(pop => DitDahA1Formal.coverActive(pop, "vec_cover_perm_red_pop"))

  def vectorTopStoreSnoop(
    parameter: DitDahA1Parameter,
    sbSnoopHitReqPri: Referable[Bool],
    sbReqInRem: Referable[Bool],
    sbSnoopHitRetryPri: Referable[Bool],
    specRetryInRem: Referable[Bool],
    sbSnoopHitSpec1Pri: Referable[Bool],
    spec1InRem: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        !(sbSnoopHitReqPri & sbReqInRem) &
          !(sbSnoopHitRetryPri & specRetryInRem) &
          !(sbSnoopHitSpec1Pri & spec1InRem),
        "vec_store_snoop_no_stream_rem"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(
        sbSnoopHitReqPri | sbSnoopHitRetryPri | sbSnoopHitSpec1Pri,
        "vec_cover_store_snoop_pri"
      )

  def vectorTopDecodeLegality(
    parameter: DitDahA1Parameter,
    d1Valid: Referable[Bool],
    idxEmulLt1Ov: Referable[Bool],
    lsuIndexedLegal: Referable[Bool],
    lsuLegal: Referable[Bool],
    vlrOnVill: Referable[Bool],
    vmv1rOnVill: Referable[Bool],
    permLegal: Referable[Bool],
    fpOnReservedFrm: Referable[Bool],
    fpLegal: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        !idxEmulLt1Ov | !lsuIndexedLegal,
        "vec_idx_overlap_requires_emul_ge1"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & idxEmulLt1Ov) | !lsuLegal,
        "vec_idx_overlap_lsu_illegal"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & vlrOnVill) | lsuLegal,
        "vec_vlr_legal_on_vill"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & vmv1rOnVill) | !permLegal,
        "vec_vmvr_traps_on_vill"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & fpOnReservedFrm) | !fpLegal,
        "vec_fp_traps_on_reserved_frm"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(d1Valid & idxEmulLt1Ov & !lsuLegal, "vec_cover_idx_overlap_rejected")
      DitDahA1Formal.coverActive(d1Valid & vlrOnVill & lsuLegal, "vec_cover_vlr_on_vill")
      DitDahA1Formal.coverActive(d1Valid & vmv1rOnVill & !permLegal, "vec_cover_vmvr_traps_on_vill")
      DitDahA1Formal.coverActive(d1Valid & fpOnReservedFrm & !fpLegal, "vec_cover_fp_traps_on_reserved_frm")

  def vectorLsu(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1VectorLsuIO],
    fastRespBypass: Referable[Bool],
    vrfDrainCnt: Referable[UInt],
    inWideVrfWr: Referable[Bool],
    inResp: Referable[Bool],
    inWideMemResp: Referable[Bool],
    inGatherIdxRd: Referable[Bool],
    wStreamLastFire: Referable[Bool],
    reqIsStore: Referable[Bool],
    respSetVsDirty: Referable[Bool],
    groupReadActive: Referable[Bool],
    anyFastTlbValid: Referable[Bool],
    splitDraining: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        !fastRespBypass | (io.wideMem.response.valid & io.wideMem.response.ready),
        "vlsu_fast_bypass_requires_wide_resp_fire"
      )
      DitDahA1Formal.assertActive(
        !io.req.ready | (vrfDrainCnt === 0.U(2)),
        "vlsu_req_ready_requires_vrf_drained"
      )
      DitDahA1Formal.assertActive(
        !(io.slowMem.request.valid & io.req.ready),
        "vlsu_no_slow_mem_while_idle_ready"
      )
      val prevWideVrfWr = RegInit(false.B)
      prevWideVrfWr := inWideVrfWr & !io.flush
      DitDahA1Formal.assertActive(
        !(prevWideVrfWr & !reqIsStore & inResp) | respSetVsDirty,
        "vec_gather_last_beat_sets_vs_dirty"
      )
      val prevFlushWStreamLast = RegInit(false.B)
      prevFlushWStreamLast := io.flush & wStreamLastFire
      DitDahA1Formal.assertActive(
        !prevFlushWStreamLast | inWideMemResp,
        "vlsu_flush_wstream_last_advances_resp"
      )
      DitDahA1Formal.assertActive(
        !(inGatherIdxRd & groupReadActive),
        "vlsu_no_stale_group_read_in_gather"
      )
      val prevFlush = RegInit(false.B)
      prevFlush := io.flush
      DitDahA1Formal.assertActive(
        !prevFlush | (!anyFastTlbValid & !splitDraining),
        "vlsu_flush_clears_fast_tlb_and_split"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(fastRespBypass, "vlsu_cover_fast_resp_bypass")
      val prevWideVrfWrCov = RegInit(false.B)
      prevWideVrfWrCov := inWideVrfWr & !io.flush
      DitDahA1Formal.coverActive(
        prevWideVrfWrCov & !reqIsStore & inResp & respSetVsDirty,
        "vec_cover_wide_wr_to_resp_dirty"
      )

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(!io.req.ready, io.req.ready, "vlsu_live_returns_idle")
