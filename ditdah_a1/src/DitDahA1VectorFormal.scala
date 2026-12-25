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

  /** Dispatch-tag contract enforced by core vector ROB (sequential tags, bounded in-flight count). */
  def vectorTopDispatchAssume(
    parameter: DitDahA1Parameter,
    dispatchValid: Referable[Bool],
    dispatchReady: Referable[Bool],
    dispatchTag: Referable[UInt],
    commitValid: Referable[Bool],
    commitReady: Referable[Bool],
    flush: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.assume(parameter):
      val qDepth = parameter.vectorQueueEntries
      val qIdxBits = parameter.vectorQueueIdBits
      val qCntBits = 32 - Integer.numberOfLeadingZeros(qDepth)
      val fTagNext = RegInit(0.U(qIdxBits))
      val fInFlight = RegInit(0.U(qCntBits))
      val dispFire = dispatchValid & dispatchReady
      val commitFire = commitValid & commitReady
      when(flush) {
        fTagNext := 0.U(qIdxBits)
        fInFlight := 0.U(qCntBits)
      }.otherwise {
        when(dispFire) {
          if qDepth > 1 then
            fTagNext := (fTagNext + 1.U(qIdxBits)).asBits.bits(qIdxBits - 1, 0).asUInt
        }
        val nextInFlight = ((fInFlight + dispFire.?(1.U(qCntBits), 0.U(qCntBits))) -
          commitFire.?(1.U(qCntBits), 0.U(qCntBits))).asBits.bits(qCntBits - 1, 0).asUInt
        fInFlight := nextInFlight
      }
      DitDahA1Formal.assumeActive(!(dispatchValid & flush), "vtop_assume_no_dispatch_on_flush")
      DitDahA1Formal.assumeActive(!dispatchValid | (dispatchTag === fTagNext), "vtop_assume_dispatch_tag_seq")
      DitDahA1Formal.assumeActive(!dispatchValid | (fInFlight < qDepth.U(qCntBits)), "vtop_assume_dispatch_not_full")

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
    fpLegal: Referable[Bool],
    intLegal: Referable[Bool],
    intValid: Referable[Bool],
    oldVill: Referable[Bool],
    vstartZero: Referable[Bool],
    wideEmulOk: Referable[Bool],
    intWideVd: Referable[Bool],
    intNeedsVs1: Referable[Bool],
    intNeedsVs2: Referable[Bool],
    vdAlW: Referable[Bool],
    vs2AlL: Referable[Bool],
    vs1AlL: Referable[Bool],
    maskVs1: Referable[Bool],
    maskVs2: Referable[Bool],
    vm: Referable[Bool],
    vd: Referable[UInt],
    vs1: Referable[UInt],
    vs2: Referable[UInt],
    fpHitSew: Referable[Bool],
    fpEnabled: Referable[Bool],
    frm: Referable[UInt],
    oldLmul: Referable[UInt],
    fpWid: Referable[Bool],
    fpRdVd: Referable[Bool],
    fpRdVs1: Referable[Bool],
    vdAlWFp: Referable[Bool],
    lmulGe1: Referable[Bool],
    vd6: Referable[UInt],
    vdEnd6: Referable[UInt],
    vs1_6: Referable[UInt],
    vs2_6: Referable[UInt],
    vs1HighVd: Referable[Bool],
    vs2HighVd: Referable[Bool],
    lsuIsOp: Referable[Bool],
    lsuIsUnitNorm: Referable[Bool],
    lsuFof: Referable[Bool],
    lsuStrideS2: Referable[Bool],
    lsuWhole: Referable[Bool],
    lsuMaskMem: Referable[Bool],
    lsuIsStore: Referable[Bool],
    lsuMew: Referable[Bool],
    lsuEmulEncOk: Referable[Bool],
    lsuTotDataRegs: Referable[UInt],
    lsuEmulLog2: Referable[UInt],
    lsuVdEnd: Referable[UInt]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      val notVill = !oldVill
      val frmLegal = frm <= 4.U(3)
      val lmulNot8 = oldLmul =/= 3.U(3)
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
      val intLowerOv = (intNeedsVs2 & (vs2 === vd)) | (intNeedsVs1 & (vs1 === vd))
      val intUpperOv = lmulGe1 & ((intNeedsVs2 & vs2HighVd) | (intNeedsVs1 & vs1HighVd))
      val intWmacBaseOk = intValid & notVill & vstartZero & wideEmulOk & vdAlW &
        (!intNeedsVs2 | vs2AlL) & (!intNeedsVs1 | vs1AlL) &
        !(intNeedsVs1 & maskVs1) & !(intNeedsVs2 & maskVs2) &
        (vm | (vd =/= 0.U(5))) & !intLowerOv
      DitDahA1Formal.assertActive(
        !(d1Valid & intWideVd & intUpperOv & intWmacBaseOk) | intLegal,
        "vec_int_wmac_upper_overlap_legal"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & intWideVd & intLowerOv) | !intLegal,
        "vec_int_wmac_lower_overlap_illegal"
      )
      val fpWmac = fpWid & fpRdVd
      val fpVs2Low = lmulGe1.?((vs2_6 >= vd6) & (vs2_6 < vdEnd6), vs2 === vd)
      val fpVs1Low = fpRdVs1 & lmulGe1.?((vs1_6 >= vd6) & (vs1_6 < vdEnd6), vs1 === vd)
      val fpLowerOv = fpVs2Low | fpVs1Low
      val fpUpperOv = lmulGe1 & (vs2HighVd | (fpRdVs1 & vs1HighVd))
      val fpWmacBaseOk = fpHitSew & fpEnabled & notVill & frmLegal & vstartZero & lmulNot8 &
        vdAlWFp & vs2AlL & (!fpRdVs1 | vs1AlL) &
        !(fpRdVs1 & maskVs1) & !maskVs2 & (vm | (vd =/= 0.U(5))) & !fpLowerOv
      DitDahA1Formal.assertActive(
        !(d1Valid & fpWmac & fpUpperOv & fpWmacBaseOk) | fpLegal,
        "vec_fp_wmac_upper_overlap_legal"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & fpWmac & fpLowerOv) | !fpLegal,
        "vec_fp_wmac_lower_overlap_illegal"
      )
      // RVV 1.0 Section 5.3: masked vector stores may read vs3=v0; masked loads into vd=v0 must trap.
      val lsuNormalKind = lsuIsUnitNorm | lsuFof | lsuStrideS2
      val lsuStoreV0BaseOk = notVill & !lsuMew & lsuEmulEncOk & (lsuTotDataRegs <= 8.U(7)) & (lsuVdEnd <= 32.U(7))
      DitDahA1Formal.assertActive(
        !(d1Valid & lsuIsOp & lsuNormalKind & lsuIsStore & !vm & (vd === 0.U(5)) & lsuStoreV0BaseOk) | lsuLegal,
        "vec_lsu_masked_store_v0_legal"
      )
      DitDahA1Formal.assertActive(
        !(d1Valid & lsuIsOp & !lsuIsStore & !lsuWhole & !lsuMaskMem & !vm & (vd === 0.U(5))) | !lsuLegal,
        "vec_lsu_masked_load_v0_illegal"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(d1Valid & idxEmulLt1Ov & !lsuLegal, "vec_cover_idx_overlap_rejected")
      DitDahA1Formal.coverActive(d1Valid & vlrOnVill & lsuLegal, "vec_cover_vlr_on_vill")
      DitDahA1Formal.coverActive(d1Valid & vmv1rOnVill & !permLegal, "vec_cover_vmvr_traps_on_vill")
      DitDahA1Formal.coverActive(d1Valid & fpOnReservedFrm & !fpLegal, "vec_cover_fp_traps_on_reserved_frm")
      val intUpperOvCov = lmulGe1 & ((intNeedsVs2 & vs2HighVd) | (intNeedsVs1 & vs1HighVd))
      val intLowerOvCov = (intNeedsVs2 & (vs2 === vd)) | (intNeedsVs1 & (vs1 === vd))
      val fpWmacCov = fpWid & fpRdVd
      val fpUpperOvCov = lmulGe1 & (vs2HighVd | (fpRdVs1 & vs1HighVd))
      val fpLowerOvCov = lmulGe1.?((vs2_6 >= vd6) & (vs2_6 < vdEnd6), vs2 === vd) |
        (fpRdVs1 & lmulGe1.?((vs1_6 >= vd6) & (vs1_6 < vdEnd6), vs1 === vd))
      DitDahA1Formal.coverActive(d1Valid & intWideVd & intUpperOvCov & intLegal, "vec_cover_int_wmac_upper_overlap_legal")
      DitDahA1Formal.coverActive(d1Valid & intWideVd & intLowerOvCov & !intLegal, "vec_cover_int_wmac_lower_overlap_traps")
      DitDahA1Formal.coverActive(d1Valid & fpWmacCov & fpUpperOvCov & fpLegal, "vec_cover_fp_wmac_upper_overlap_legal")
      DitDahA1Formal.coverActive(d1Valid & fpWmacCov & fpLowerOvCov & !fpLegal, "vec_cover_fp_wmac_lower_overlap_traps")
      DitDahA1Formal.coverActive(
        d1Valid & lsuIsOp & lsuIsStore & !vm & (vd === 0.U(5)) & lsuLegal,
        "vec_cover_lsu_masked_store_v0_legal"
      )
      DitDahA1Formal.coverActive(
        d1Valid & lsuIsOp & !lsuIsStore & !lsuWhole & !lsuMaskMem & !vm & (vd === 0.U(5)) & !lsuLegal,
        "vec_cover_lsu_masked_load_v0_traps"
      )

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
    anyFastSplitValid: Referable[Bool],
    state: Referable[UInt],
    reqBuf: Referable[VectorLsuReq],
    elemActive: Referable[Bool],
    flushed: Referable[Bool],
    wideBeatFault: Option[Referable[Bool]],
    wideBasePa: Referable[UInt]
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
      DitDahA1Formal.assertActive(
        !(io.slowMem.request.valid & io.slowMem.request.bits.write) | io.storeAllowed,
        "vlsu_slow_store_requires_allowed"
      )
      DitDahA1Formal.assertActive(
        !(io.wideMem.request.valid & io.wideMem.request.bits.write) | io.storeAllowed,
        "vlsu_wide_store_requires_allowed"
      )
      DitDahA1Formal.assertActive(
        !io.flush | (!io.slowMem.request.valid & !io.wideMem.request.valid & !io.translation.map(_.request.valid).getOrElse(false.B)),
        "vlsu_flush_blocks_ext_reqs"
      )
      val zeroMaskActive = RegInit(false.B)
      val normalReqAccept = io.req.valid & io.req.ready & !io.flush & !io.laMode.getOrElse(false.B)
      when(normalReqAccept) {
        zeroMaskActive := io.req.bits.masked & !io.req.bits.wholeReg & !io.req.bits.maskMem &
          (io.req.bits.v0Mask === 0.U(parameter.vectorVlen))
      }.otherwise {
        when((io.resp.valid & io.resp.ready) | io.flush) { zeroMaskActive := false.B }
      }
      val zeroMaskSafeState = (state === 1.U(6)) | (state === 2.U(6)) | (state === 22.U(6)) |
        (state === 28.U(6)) | (state === 29.U(6))
      val zeroMaskBufOk = reqBuf.masked & !reqBuf.wholeReg & !reqBuf.maskMem &
        (reqBuf.v0Mask === 0.U(parameter.vectorVlen)) & !flushed & !wideBeatFault.getOrElse(false.B) &
        ((state =/= 28.U(6)) | !elemActive)
      DitDahA1Formal.assertActive(
        !zeroMaskActive | (zeroMaskSafeState & zeroMaskBufOk &
          !io.slowMem.request.valid & !io.wideMem.request.valid & !io.translation.map(_.request.valid).getOrElse(false.B)),
        "vlsu_zero_mask_no_bus_or_xlat"
      )
      DitDahA1Formal.assertActive(
        !(io.req.ready & io.resp.valid),
        "vlsu_single_in_flight"
      )
      if parameter.hasNativeVectorMemory then
        val wideBytesShift = Integer.numberOfTrailingZeros(parameter.vectorMemBytes)
        if fast512Burst then
          val afterReset1 = RegInit(false.B)
          afterReset1 := true.B
          DitDahA1Formal.assertActive(
            !afterReset1 | (wideBasePa.asBits.bits(wideBytesShift - 1, 0) === 0.B(wideBytesShift)),
            "vlsu_wide_base_pa_aligned"
          )
        DitDahA1Formal.assertActive(
          !io.wideMem.request.valid | (!io.slowMem.request.valid & (io.wideMem.request.bits.address.asBits.bits(wideBytesShift - 1, 0) === 0.B(wideBytesShift))),
          "vlsu_wide_mutex_and_aligned"
        )
        DitDahA1Formal.assertActive(
          !(io.wideMem.request.valid & io.wideMem.request.bits.write) |
            (io.wideMem.request.bits.readLen.getOrElse(0.U(3)) === 0.U(3)),
          "vlsu_wide_store_single_beat"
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
      val zeroMaskCov = RegInit(false.B)
      val normalReqAcceptCov = io.req.valid & io.req.ready & !io.flush & !io.laMode.getOrElse(false.B)
      when(normalReqAcceptCov) {
        zeroMaskCov := io.req.bits.masked & !io.req.bits.wholeReg & !io.req.bits.maskMem &
          (io.req.bits.v0Mask === 0.U(parameter.vectorVlen))
      }.otherwise {
        when((io.resp.valid & io.resp.ready) | io.flush) { zeroMaskCov := false.B }
      }
      DitDahA1Formal.coverActive(
        io.slowMem.request.valid & io.slowMem.request.bits.write & io.storeAllowed,
        "vlsu_cover_slow_store_allowed"
      )
      DitDahA1Formal.coverActive(zeroMaskCov & io.resp.valid, "vlsu_cover_zero_mask_completes")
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

  def vectorLsuPmp(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1VectorLsuIO],
    pmpAddr: Referable[UInt],
    pmpSize: Referable[UInt],
    pmpAlignedAccess: Referable[Bool],
    pmpAllowed: Referable[Bool],
    pmpOk: Referable[Bool],
    permOk: Referable[Bool],
    state: Referable[UInt],
    sSlowPerm: Referable[UInt],
    sSlowPermResult: Referable[UInt],
    sRecordFault: Referable[UInt],
    isFrag: Referable[Bool],
    fragChecking: Referable[Bool],
    subByte: Referable[UInt],
    effDataEew: Referable[UInt],
    lsuPa: Referable[UInt],
    lsuVa: Referable[UInt],
    maskedBaseVa: Referable[UInt],
    fragCrossesPage: Referable[Bool],
    fragPage0WordSpan: Referable[Bool],
    fragPage1DoubleWord: Referable[Bool],
    isStore: Referable[Bool],
    privilege: Referable[UInt],
    translationCurrent: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.pmpEntries >= 2 && parameter.enableMisaligned then
      val pmpState = io.pmp.get
      val wb = parameter.physicalAddressBits - 2
      val inSlowPerm = state === sSlowPerm
      val inSlowPermRes = state === sSlowPermResult
      val elemSize = (0.B(1) ## effDataEew.asBits).asUInt
      val samePageStart = inSlowPerm & isFrag & (subByte === 0.U(3)) & !fragCrossesPage
      val crossPage0Start = inSlowPerm & isFrag & (subByte === 0.U(3)) & fragCrossesPage
      val crossPage1Start = inSlowPerm & isFrag & (subByte =/= 0.U(3)) & (lsuPa.asBits.bits(11, 0) === 0.B(12))
      val (fits, specAllowed, startW, lastW) = DitDahA1CoreFormal.specPmpAllowed(
        parameter, pmpState, lsuPa, elemSize, isStore, privilege
      )
      val cfg0 = pmpState.config.asBits.bits(7, 0)
      val cfg1 = pmpState.config.asBits.bits(15, 8)
      val addr0 = pmpState.address.asBits.bits(wb - 1, 0).asUInt
      val addr1 = pmpState.address.asBits.bits(2 * wb - 1, wb).asUInt
      val adjNa4Rw = (cfg0.bits(4, 3) === 2.B(2)) & (cfg0.bits(1, 0) === 3.B(2)) &
        (cfg1.bits(4, 3) === 2.B(2)) & (cfg1.bits(1, 0) === 3.B(2)) &
        (startW =/= lastW) & (addr0 === startW) & (addr1 === lastW)

      DitDahA1CoreFormal.assumePmpMetadata(parameter, pmpState, "vlsu_pmp")

      DitDahA1Formal.safety(parameter):
        val prevSamePageSpecDeny = RegInit(false.B)
        val prevSamePageSpecAllow = RegInit(false.B)
        val prevFragDenyToFault = RegInit(false.B)
        prevSamePageSpecDeny := samePageStart & fits & !specAllowed & !io.flush
        prevSamePageSpecAllow := samePageStart & fits & specAllowed & !io.flush
        prevFragDenyToFault := inSlowPermRes & isFrag & fragChecking & !permOk & translationCurrent & !io.flush
        DitDahA1Formal.assertActive(
          !samePageStart | ((pmpAddr === lsuPa) & (pmpSize === elemSize) & !pmpAlignedAccess),
          "vlsu_pmp_frag_same_page_span_exact"
        )
        DitDahA1Formal.assertActive(
          !crossPage0Start | ((pmpAddr === lsuPa) & (pmpSize === fragPage0WordSpan.?(2.U(3), 0.U(3))) & !pmpAlignedAccess),
          "vlsu_pmp_frag_cross_page0_span_exact"
        )
        DitDahA1Formal.assertActive(
          !crossPage1Start | ((pmpAddr === lsuPa) & (pmpSize === fragPage1DoubleWord.?(3.U(3), 0.U(3))) & !pmpAlignedAccess),
          "vlsu_pmp_frag_cross_page1_span_exact"
        )
        DitDahA1Formal.assertActive(
          !(samePageStart & fits) | (pmpAllowed === specAllowed),
          "vlsu_pmp_frag_same_page_matches_spec"
        )
        DitDahA1Formal.assertActive(
          !(prevSamePageSpecDeny & inSlowPermRes) | (!pmpOk & !permOk),
          "vlsu_pmp_frag_spec_deny_latches_pmp_ok_false"
        )
        DitDahA1Formal.assertActive(
          !(prevSamePageSpecAllow & inSlowPermRes) | pmpOk,
          "vlsu_pmp_frag_spec_allow_latches_pmp_ok_true"
        )
        DitDahA1Formal.assertActive(
          !(inSlowPermRes & isFrag & fragChecking & !permOk) | !io.slowMem.request.valid,
          "vlsu_pmp_frag_deny_blocks_slow_mem"
        )
        DitDahA1Formal.assertActive(
          !prevFragDenyToFault | (state === sRecordFault),
          "vlsu_pmp_frag_deny_enters_record_fault"
        )
        DitDahA1Formal.assertActive(
          !(isFrag & fragChecking & (subByte === 0.U(3))) | (lsuVa === maskedBaseVa),
          "vlsu_pmp_frag_same_page_fault_tval_base"
        )

      DitDahA1Formal.cover(parameter):
        val prevAdjNa4E64 = RegInit(false.B)
        val prevAdjNa4E32 = RegInit(false.B)
        val prevAdjNa4E16 = RegInit(false.B)
        val prevSameAllow = RegInit(false.B)
        prevAdjNa4E64 := samePageStart & fits & adjNa4Rw & (effDataEew === 3.U(2)) & !io.flush
        prevAdjNa4E32 := samePageStart & fits & adjNa4Rw & (effDataEew === 2.U(2)) & !io.flush
        prevAdjNa4E16 := samePageStart & fits & adjNa4Rw & (effDataEew === 1.U(2)) & !io.flush
        prevSameAllow := samePageStart & fits & (startW =/= lastW) & specAllowed & !io.flush
        DitDahA1Formal.coverActive(
          prevAdjNa4E64 & inSlowPermRes & !pmpOk,
          "vlsu_cover_pmp_frag_na4_split_denied_e64"
        )
        DitDahA1Formal.coverActive(
          prevAdjNa4E32 & inSlowPermRes & !pmpOk,
          "vlsu_cover_pmp_frag_na4_split_denied_e32"
        )
        DitDahA1Formal.coverActive(
          prevAdjNa4E16 & inSlowPermRes & !pmpOk,
          "vlsu_cover_pmp_frag_na4_split_denied_e16"
        )
        DitDahA1Formal.coverActive(
          prevSameAllow & inSlowPermRes & pmpOk,
          "vlsu_cover_pmp_frag_same_page_allowed"
        )
        DitDahA1Formal.coverActive(
          crossPage1Start & fragPage1DoubleWord & (pmpSize === 3.U(3)),
          "vlsu_cover_pmp_frag_cross_page_p1_checked"
        )

  def vectorVrf(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1VectorVrfIO]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val lanes = parameter.vectorLanes
    val addrBits = parameter.vectorLaneAddrBits
    val wordsPerReg = parameter.vectorWordsPerRegPerLane
    val vlenBytes = parameter.vectorVlenBytes
    def bankAddress(addr: Referable[UInt])(using Block): Referable[UInt] =
      val b4 = (0.B(1) ## addr.asBits.bit(4).asBits).asUInt
      (addr.asBits.bits(1, 0).asUInt + addr.asBits.bits(3, 2).asUInt + b4).asBits.bits(1, 0).asUInt

    DitDahA1Formal.safety(parameter):
      val refV0Bytes = Seq.fill(vlenBytes)(RegInit(0.U(8)))
      for l <- 0 until lanes do
        val lp = io.lanes(l)
        val pri = lp.write.req
        val aux = lp.auxWrite.req
        val priBank = bankAddress(pri.bits.addr)
        val auxBank = bankAddress(aux.bits.addr)
        DitDahA1Formal.assertActive(pri.ready, s"vrf_l${l}_pri_write_ready")
        DitDahA1Formal.assertActive(
          aux.ready === (!pri.valid | (priBank =/= auxBank)),
          s"vrf_l${l}_aux_write_ready_exact"
        )
        for w <- 0 until wordsPerReg do
          for port <- Seq(pri, aux) do
            val hit = port.valid & port.ready & (port.bits.addr === w.U(addrBits))
            for b <- 0 until 8 do
              when(hit & port.bits.byteMask.asBits.bit(b)) {
                refV0Bytes((w * lanes + l) * 8 + b) := port.bits.data.asBits.bits(8 * b + 7, 8 * b).asUInt
              }
      val refV0Full = refV0Bytes.reverse.map(_.asBits).reduce(_ ## _).asUInt
      DitDahA1Formal.assertActive(io.v0Full === refV0Full, "vrf_v0_mirror_exact")

      val lp0 = io.lanes(0)
      val pri0 = lp0.write.req
      val aux0 = lp0.auxWrite.req
      val priFire0 = pri0.valid & pri0.ready
      val auxFire0 = aux0.valid & aux0.ready
      val groups: Seq[(String, Seq[Referable[VectorVrfReadPort]])] =
        if parameter.vectorFmaPipes == 2 then
          val r2 = lp0.read2.get
          Seq(
            ("g0", Seq(lp0.read(0), lp0.read(1), r2(0), r2(1))),
            ("g1", Seq(lp0.read(2), r2(2), lp0.auxRead))
          )
        else
          Seq(("g0", Seq(lp0.read(0), lp0.read(1), lp0.read(2), lp0.auxRead)))
      for (gName, reads) <- groups do
        val fires = reads.map(r => r.req.valid & r.req.ready)
        val banks = reads.map(r => bankAddress(r.req.bits.addr))
        for p <- reads.indices do
          for q <- (p + 1) until reads.size do
            DitDahA1Formal.assertActive(
              !(fires(p) & fires(q) & (banks(p) === banks(q))) | (reads(p).req.bits.addr === reads(q).req.bits.addr),
              s"vrf_${gName}_bank_conflict_p${p}_p${q}"
            )
          val rp = reads(p)
          val prevNextValid = RegInit(false.B)
          val prevStall = RegInit(false.B)
          val prevData = Reg(UInt(64))
          val prevHitPri = RegInit(false.B)
          val prevHitAux = RegInit(false.B)
          val prevPriMask = RegInit(0.U(8))
          val prevPriData = Reg(UInt(64))
          val prevAuxMask = RegInit(0.U(8))
          val prevAuxData = Reg(UInt(64))
          prevNextValid := fires(p) | (rp.resp.valid & !rp.resp.ready)
          prevStall := rp.resp.valid & !rp.resp.ready
          prevData := rp.resp.bits.data
          prevHitPri := fires(p) & priFire0 & (rp.req.bits.addr === pri0.bits.addr)
          prevHitAux := fires(p) & auxFire0 & (rp.req.bits.addr === aux0.bits.addr)
          prevPriMask := pri0.bits.byteMask
          prevPriData := pri0.bits.data
          prevAuxMask := aux0.bits.byteMask
          prevAuxData := aux0.bits.data
          DitDahA1Formal.assertActive(rp.resp.valid === prevNextValid, s"vrf_${gName}_p${p}_resp_valid_exact")
          DitDahA1Formal.assertActive(!prevStall | (rp.resp.bits.data === prevData), s"vrf_${gName}_p${p}_resp_data_stable")
          val priFwdOk = (0 until 8).map { b =>
            !prevPriMask.asBits.bit(b) | (rp.resp.bits.data.asBits.bits(8 * b + 7, 8 * b) === prevPriData.asBits.bits(8 * b + 7, 8 * b))
          }.reduce(_ & _)
          val auxFwdOk = (0 until 8).map { b =>
            !prevAuxMask.asBits.bit(b) | (rp.resp.bits.data.asBits.bits(8 * b + 7, 8 * b) === prevAuxData.asBits.bits(8 * b + 7, 8 * b))
          }.reduce(_ & _)
          DitDahA1Formal.assertActive(!prevHitPri | priFwdOk, s"vrf_${gName}_p${p}_write_fwd_pri")
          DitDahA1Formal.assertActive(!prevHitAux | auxFwdOk, s"vrf_${gName}_p${p}_write_fwd_aux")

    DitDahA1Formal.cover(parameter):
      val lp0 = io.lanes(0)
      val pri0 = lp0.write.req
      val aux0 = lp0.auxWrite.req
      val priFire0 = pri0.valid & pri0.ready
      val auxFire0 = aux0.valid & aux0.ready
      val r0Fire = lp0.read(0).req.valid & lp0.read(0).req.ready
      val r1Fire = lp0.read(1).req.valid & lp0.read(1).req.ready
      val r2Fire = lp0.read(2).req.valid & lp0.read(2).req.ready
      val arFire = lp0.auxRead.req.valid & lp0.auxRead.req.ready
      DitDahA1Formal.coverActive(
        priFire0 & (pri0.bits.addr === 0.U(addrBits)) & (pri0.bits.byteMask === 0x05.U(8)),
        "vrf_cover_v0_pri_write"
      )
      DitDahA1Formal.coverActive(
        auxFire0 & (aux0.bits.addr === (if wordsPerReg > 1 then 1.U(addrBits) else 0.U(addrBits))) & (aux0.bits.byteMask === 0x80.U(8)),
        "vrf_cover_v0_aux_write"
      )
      DitDahA1Formal.coverActive(
        r0Fire & r1Fire & r2Fire & arFire & priFire0 & auxFire0,
        "vrf_cover_all_reads_and_writes_fire"
      )
      DitDahA1Formal.coverActive(
        r0Fire & priFire0 & (lp0.read(0).req.bits.addr === pri0.bits.addr) & (pri0.bits.byteMask =/= 0.U(8)),
        "vrf_cover_same_cycle_pri_fwd"
      )
