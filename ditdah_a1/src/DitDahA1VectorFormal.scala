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

  def vectorTopFastUnit(
    parameter: DitDahA1Parameter,
    valid: Referable[Bool],
    entry: Referable[VectorDecEntry]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      val nf = entry.disp.instruction.asBits.bits(31, 29).asUInt
      DitDahA1Formal.assertActive(
        !(valid & (entry.isFastUnitLoad | entry.isFastUnitStore)) | ((nf === 0.U(3)) & (entry.lsuNf === 0.U(3))),
        "vtop_fast_unit_requires_nf_zero"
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

  def vectorTopFpExtLegality(
    parameter: DitDahA1Parameter,
    d1Valid: Referable[Bool],
    isBf16Cvt: Referable[Bool],
    isBf16Wma: Referable[Bool],
    sewIs16: Referable[Bool],
    lmulIs8: Referable[Bool],
    fpLegal: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        !(d1Valid & isBf16Cvt & (!parameter.enableZvfbfmin.B | !sewIs16 | lmulIs8)) | !fpLegal,
        "vec_zvfbfmin_requires_ext_sew16_lmul_lt8"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & isBf16Wma & (!parameter.enableZvfbfwma.B | !sewIs16 | lmulIs8)) | !fpLegal,
        "vec_zvfbfwma_requires_ext_sew16_lmul_lt8"
      )

    DitDahA1Formal.cover(parameter):
      if parameter.enableZvfbfmin then
        DitDahA1Formal.coverActive(d1Valid & isBf16Cvt & fpLegal, "vec_cover_zvfbfmin_legal")
      if parameter.enableZvfbfwma then
        DitDahA1Formal.coverActive(d1Valid & isBf16Wma & fpLegal, "vec_cover_zvfbfwma_legal")

  def vectorFpTiming(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1VectorFpIO]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      val accept = io.req.valid & io.req.ready & !io.flush
      val op = io.req.bits.op
      val sew = io.req.bits.sew
      val wid = io.req.bits.widening
      val sewOk = (sew === 2.U(2)) | (sew === 3.U(2)) | (parameter.enableZvfh.B & (sew === 1.U(2)))
      val isStream = !wid & sewOk &
        ((op <= VectorFpOp.Mul.U(6)) | ((op >= VectorFpOp.Macc.U(6)) & (op <= VectorFpOp.Nmsub.U(6))))
      val isCvt = ((op >= VectorFpOp.CvtXuF.U(6)) & (op <= VectorFpOp.CvtRodFF.U(6))) |
        (parameter.enableZvfbfmin.B & ((op === VectorFpOp.CvtBf16W.U(6)) | (op === VectorFpOp.CvtBf16N.U(6))))
      val isWidenFmaCore = (op <= VectorFpOp.Mul.U(6)) | ((op >= VectorFpOp.Macc.U(6)) & (op <= VectorFpOp.Nmsac.U(6))) |
        (op === VectorFpOp.AddW.U(6)) | (op === VectorFpOp.SubW.U(6))
      val isWidenFma = wid & (
        ((sew === 2.U(2)) & isWidenFmaCore) |
        (parameter.enableZvfh.B & (sew === 1.U(2)) & isWidenFmaCore) |
        (parameter.enableZvfbfwma.B & (sew === 1.U(2)) & (op === VectorFpOp.WmaccBf16.U(6)))
      )
      val isDiv = !wid & sewOk &
        ((op === VectorFpOp.Div.U(6)) | (op === VectorFpOp.RDiv.U(6)) | (op === VectorFpOp.Sqrt.U(6)))
      val isEstOrCmp = !wid & sewOk &
        ((op === VectorFpOp.Rsqrt7.U(6)) | (op === VectorFpOp.Rec7.U(6)) |
          (op === VectorFpOp.Min.U(6)) | (op === VectorFpOp.Max.U(6)) |
          ((op >= VectorFpOp.CmpEq.U(6)) & (op <= VectorFpOp.CmpGe.U(6))))
      val isFastMiscOrMove = !wid & sewOk &
        ((op === VectorFpOp.Sgnj.U(6)) | (op === VectorFpOp.Sgnjn.U(6)) |
          (op === VectorFpOp.Sgnjx.U(6)) | (op === VectorFpOp.Class.U(6)) |
          (op === VectorFpOp.Merge.U(6)) | (op === VectorFpOp.MoveBits.U(6)))
      val legalNonStream = isCvt | isWidenFma | isDiv | isEstOrCmp | isFastMiscOrMove

      // Track non-streaming single-outstanding request for data-independent completion latency.
      val trackActive = RegInit(false.B)
      val trackCnt = RegInit(0.U(6))
      val trackTarget = RegInit(0.U(6))
      val nonStreamTarget = isCvt.?(6.U(6),
        isWidenFma.?(10.U(6),
          isDiv.?((sew === 1.U(2)).?(13.U(6), (sew === 2.U(2)).?(19.U(6), 34.U(6))),
            isEstOrCmp.?(4.U(6), 3.U(6)))))

      val start = accept & !isStream & legalNonStream
      val retire = io.resp.valid & io.resp.ready
      val due = trackActive & !io.flush & (trackCnt === trackTarget)
      DitDahA1Formal.assertActive(!trackActive | !accept | retire, "vfp_nonstream_single_outstanding")
      DitDahA1Formal.assertActive(!due | io.resp.valid, "vfp_nonstream_target_valid")
      val resp = io.resp.bits
      val payload = resp.tag.asBits ## resp.result.asBits ## resp.resultHi.asBits ##
        resp.maskResult.asBits ## resp.byteMask.asBits ## resp.byteMaskHi.asBits ## resp.fflags.asBits
      val stalled = RegInit(false.B)
      val held = Reg(Bits(payload.width))
      stalled := due & io.resp.valid & !io.resp.ready
      when(due & io.resp.valid & !io.resp.ready) { held := payload }
      DitDahA1Formal.assertActive(!stalled | io.flush | (io.resp.valid & (payload === held)), "vfp_nonstream_resp_stable")

      when(io.flush) {
        trackActive := false.B
        trackCnt := 0.U(6)
      }.otherwise {
        when(start & (!trackActive | retire)) {
          trackActive := true.B
          trackCnt := 1.U(6)
          trackTarget := nonStreamTarget
        }.otherwise {
          when(trackActive) {
            when(io.resp.valid) {
              when(io.resp.ready) { trackActive := false.B }
            }.otherwise {
              trackCnt := (trackCnt + 1.U(6)).asBits.bits(5, 0).asUInt
            }
          }
        }
      }
      DitDahA1Formal.assertActive(
        !trackActive | !io.resp.valid | (trackCnt === trackTarget),
        "vfp_zvkt_nonstream_exact_latency"
      )
      DitDahA1Formal.assertActive(
        !trackActive | (trackCnt <= trackTarget),
        "vfp_zvkt_nonstream_no_late_completion"
      )

    DitDahA1Formal.cover(parameter):
      val accept = io.req.valid & io.req.ready & !io.flush
      val op = io.req.bits.op
      if parameter.enableZvfbfmin then
        DitDahA1Formal.coverActive(accept & (op === VectorFpOp.CvtBf16W.U(6)), "vfp_cover_bf16_widen_cvt")
        DitDahA1Formal.coverActive(accept & (op === VectorFpOp.CvtBf16N.U(6)), "vfp_cover_bf16_narrow_cvt")
      if parameter.enableZvfbfwma then
        DitDahA1Formal.coverActive(accept & (op === VectorFpOp.WmaccBf16.U(6)), "vfp_cover_bf16_wmacc")
      DitDahA1Formal.coverActive(accept & (io.req.bits.sew === 1.U(2)), "vfp_cover_fp16_req")

  def vectorLsu(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1VectorLsuIO],
    fast512Burst: Boolean,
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
    splitDraining: Referable[Bool],
    vtlbFlush: Referable[Bool],
    anyVtlbValid: Referable[Bool],
    vtlbPageHit: Referable[Bool],
    vtlbRoStoreHit: Referable[Bool],
    vtlbCrossPrivHit: Referable[Bool],
    vtlbRefillOk: Referable[Bool],
    fastLaunchGo: Referable[Bool],
    anyFastSplitValid: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      if fast512Burst then
        DitDahA1Formal.assertActive(
          !fastRespBypass | (io.wideMem.response.valid & io.wideMem.response.ready),
          "vlsu_fast_bypass_requires_wide_resp_fire"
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
      if parameter.enableTranslation then
        val prevVtlbFlush = RegInit(false.B)
        prevVtlbFlush := vtlbFlush
        DitDahA1Formal.assertActive(
          !prevVtlbFlush | (!anyVtlbValid & !anyFastTlbValid & !vtlbRefillOk & !anyFastSplitValid),
          "vlsu_vtlb_flush_clears_all"
        )
        if fast512Burst then
          DitDahA1Formal.assertActive(
            !(vtlbFlush & fastLaunchGo),
            "vlsu_vtlb_flush_suppresses_fast_launch"
          )
        DitDahA1Formal.assertActive(!vtlbRoStoreHit, "vlsu_vtlb_no_ro_store_hit")
        DitDahA1Formal.assertActive(!vtlbCrossPrivHit, "vlsu_vtlb_no_cross_priv_hit")

    DitDahA1Formal.cover(parameter):
      if fast512Burst then
        DitDahA1Formal.coverActive(fastRespBypass, "vlsu_cover_fast_resp_bypass")
      if parameter.hasNativeVectorMemory then
        val prevWideVrfWrCov = RegInit(false.B)
        prevWideVrfWrCov := inWideVrfWr & !io.flush
        DitDahA1Formal.coverActive(
          prevWideVrfWrCov & !reqIsStore & inResp & respSetVsDirty,
          "vec_cover_wide_wr_to_resp_dirty"
        )
      if parameter.enableTranslation then
        val prevVtlbFlushCov = RegInit(false.B)
        prevVtlbFlushCov := vtlbFlush
        DitDahA1Formal.coverActive(vtlbPageHit, "vlsu_cover_vtlb_hit")
        DitDahA1Formal.coverActive(prevVtlbFlushCov & !anyVtlbValid, "vlsu_cover_vtlb_flush_clear")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(!io.req.ready, io.req.ready, "vlsu_live_returns_idle")
