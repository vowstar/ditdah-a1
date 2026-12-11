// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Whitebox Formal-layer properties for SECDED ECC, RERI, Q-Channel power control, and Smrnmi. */
object DitDahA1RasFormal:
  private def weightFlags(bits: Seq[Referable[Bool]])(using
    Arena, Context, Block, InstanceContext
  ): (Referable[Bool], Referable[Bool], Referable[Bool]) =
    if bits.isEmpty then (false.B, false.B, false.B)
    else if bits.size == 1 then (bits.head, false.B, false.B)
    else
      val (left, right) = bits.splitAt(bits.size / 2)
      val (a1, a2, a3) = weightFlags(left)
      val (b1, b2, b3) = weightFlags(right)
      val c1 = a1 | b1
      val c2 = a2 | b2 | (a1 & b1)
      val c3 = a3 | b3 | (a2 & b1) | (a1 & b2)
      (c1, c2, c3)

  def ecc(
    parameter: DitDahA1Parameter,
    dataBits: Int,
    checkBits: Int,
    encData: Referable[UInt],
    encCheck: Referable[UInt],
    decDataIn: Referable[UInt],
    decCheckIn: Referable[UInt],
    decDataOut: Referable[UInt],
    decCheckOut: Referable[UInt],
    syndrome: Referable[UInt],
    sec: Referable[Bool],
    ded: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      val errData = (decDataIn.asBits ^ encData.asBits).asUInt
      val errCheck = (decCheckIn.asBits ^ encCheck.asBits).asUInt
      val errBits = (0 until dataBits).map(errData.asBits.bit) ++ (0 until checkBits).map(errCheck.asBits.bit)
      val (ge1, ge2, ge3) = weightFlags(errBits)
      val weight0 = !ge1
      val weight1 = ge1 & !ge2
      val weight2 = ge2 & !ge3
      val zeroData = encData === 0.U(dataBits)

      // GF(2) linearity across all 2^dataBits codewords: syndrome/flags/correction depend only on error vector.
      val (eDOut, eCOut, eSyn, eSec, eDed) = DitDahA1Ecc.decode(dataBits, errData, errCheck)
      val linearOk = (syndrome === eSyn) & (sec === eSec) & (ded === eDed) &
        ((decDataOut.asBits ^ encData.asBits).asUInt === eDOut) &
        ((decCheckOut.asBits ^ encCheck.asBits).asUInt === eCOut)

      DitDahA1Formal.assertActive(!(sec & ded), s"ecc${dataBits}_sec_ded_mutex")
      DitDahA1Formal.assertActive(linearOk, s"ecc${dataBits}_gf2_linearity_all_data")
      DitDahA1Formal.assertActive(
        !weight0 | (!sec & !ded & (syndrome === 0.U(checkBits)) &
          (decDataOut === encData) & (decCheckOut === encCheck)),
        s"ecc${dataBits}_zero_error_clean"
      )
      DitDahA1Formal.assertActive(
        !(zeroData & weight1) | (sec & !ded & (syndrome =/= 0.U(checkBits)) &
          (decDataOut === encData) & (decCheckOut === encCheck)),
        s"ecc${dataBits}_all_single_bit_corrected"
      )
      DitDahA1Formal.assertActive(
        !(zeroData & weight2) | (!sec & ded & (syndrome =/= 0.U(checkBits))),
        s"ecc${dataBits}_all_double_bit_detected"
      )

    DitDahA1Formal.cover(parameter):
      val errData = decDataIn.asBits ^ encData.asBits
      val errCheck = decCheckIn.asBits ^ encCheck.asBits
      val errBits = (0 until dataBits).map(errData.bit) ++ (0 until checkBits).map(errCheck.bit)
      val (ge1, ge2, ge3) = weightFlags(errBits)
      val weight1 = ge1 & !ge2
      val weight2 = ge2 & !ge3
      DitDahA1Formal.coverActive(weight1 & (errData =/= 0.B(dataBits)), s"ecc${dataBits}_cover_data_sec")
      DitDahA1Formal.coverActive(weight1 & (errCheck =/= 0.B(checkBits)), s"ecc${dataBits}_cover_check_sec")
      DitDahA1Formal.coverActive(weight2, s"ecc${dataBits}_cover_ded")

  def powerCtrl(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1PowerCtrlIO],
    state: Referable[UInt],
    canStop: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    DitDahA1Formal.safety(parameter):
      val q = io.qchannel
      val prevValid = RegInit(false.B)
      val prevAcceptn = RegInit(true.B)
      val prevDeny = RegInit(false.B)
      val prevReqn = RegInit(true.B)
      val prevCanStop = RegInit(false.B)
      val prevNeedFlush = RegInit(false.B)
      val prevFlushDone = RegInit(false.B)
      val prevState = RegInit(DitDahA1PowerCtrl.QRun.U(3))

      prevValid := true.B
      prevAcceptn := q.qacceptn
      prevDeny := q.qdeny
      prevReqn := q.qreqn
      prevCanStop := canStop
      prevNeedFlush := io.needL2Flush
      prevFlushDone := q.l2FlushDone
      prevState := state

      // Legal state range and mutual exclusion of Q_STOPPED (qacceptn=0) and Q_DENIED (qdeny=1).
      DitDahA1Formal.assertActive(state <= DitDahA1PowerCtrl.QDenied.U(3), "qch_state_legal")
      DitDahA1Formal.assertActive(!(!q.qacceptn & q.qdeny), "qch_no_accept_and_deny")
      DitDahA1Formal.assertActive(!(q.clockGateEn & io.dftClockBypass), "qch_dft_clock_bypass_blocks_gate")
      DitDahA1Formal.assertActive(!(q.clockGateEn & q.qacceptn), "qch_clock_gate_only_when_stopped")

      // Four-phase Q-Channel edge transition rules.
      val acceptFall = prevValid & prevAcceptn & !q.qacceptn
      val acceptRise = prevValid & !prevAcceptn & q.qacceptn
      val denyRise = prevValid & !prevDeny & q.qdeny
      val denyFall = prevValid & prevDeny & !q.qdeny

      DitDahA1Formal.assertActive(!(acceptFall & (denyRise | denyFall)), "qch_no_simultaneous_edges_fall")
      DitDahA1Formal.assertActive(!(acceptRise & (denyRise | denyFall)), "qch_no_simultaneous_edges_rise")
      DitDahA1Formal.assertActive(!acceptFall | (!prevReqn & !prevDeny & prevCanStop), "qch_accept_fall_requires_req_and_idle")
      DitDahA1Formal.assertActive(
        !acceptFall | ((prevState === DitDahA1PowerCtrl.QRequest.U(3)) & !prevNeedFlush) |
          ((prevState === DitDahA1PowerCtrl.QFlush.U(3)) & prevFlushDone),
        "qch_accept_fall_requires_flush_complete"
      )
      DitDahA1Formal.assertActive(!acceptRise | (prevReqn & !prevDeny), "qch_accept_rise_requires_req_high")
      DitDahA1Formal.assertActive(!denyRise | (!prevReqn & prevAcceptn & !prevCanStop), "qch_deny_rise_requires_req_and_active")
      DitDahA1Formal.assertActive(!denyFall | (prevReqn & prevAcceptn), "qch_deny_fall_requires_req_high")

    DitDahA1Formal.cover(parameter):
      val q = io.qchannel
      DitDahA1Formal.coverActive(!q.qacceptn & q.clockGateEn, "qch_cover_stopped_clock_gated")
      DitDahA1Formal.coverActive(q.qdeny, "qch_cover_denied")
      DitDahA1Formal.coverActive(q.l2FlushReq, "qch_cover_l2_flush")

  def hartResetFence(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1HartResetFenceIO],
    state: Referable[UInt],
    instInflight: Referable[UInt],
    dataInflight: Referable[UInt],
    instStalled: Referable[Bool],
    dataStalled: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    def packReq(req: Referable[MemoryRequest])(using Arena, Context, Block, InstanceContext): Referable[Bits] =
      req.address.asBits ## req.data.asBits ## req.mask.asBits ## req.size.asBits ##
        req.tag.asBits ## req.write.asBits ## req.fetch.asBits ## req.privileged.asBits ## req.atomic.asBits

    DitDahA1Formal.assume(parameter):
      val instReqBits = packReq(io.upInst.request.bits)
      val dataReqBits = packReq(io.upData.request.bits)
      val prevUpInstWait = RegInit(false.B)
      val prevUpInstBits = RegInit(0.B(151))
      val prevUpDataWait = RegInit(false.B)
      val prevUpDataBits = RegInit(0.B(151))
      prevUpInstWait := !io.coreResetOut & io.upInst.request.valid & !io.upInst.request.ready
      prevUpInstBits := instReqBits
      prevUpDataWait := !io.coreResetOut & io.upData.request.valid & !io.upData.request.ready
      prevUpDataBits := dataReqBits

      DitDahA1Formal.assumeActive(!prevUpInstWait | (io.upInst.request.valid & (instReqBits === prevUpInstBits)), "reset_fence_assume_up_inst_stable")
      DitDahA1Formal.assumeActive(!prevUpDataWait | (io.upData.request.valid & (dataReqBits === prevUpDataBits)), "reset_fence_assume_up_data_stable")
      DitDahA1Formal.assumeActive(
        !((instInflight === 0.U(4)) & !(io.downInst.request.valid & io.downInst.request.ready)) | !io.downInst.response.valid,
        "reset_fence_assume_no_unsolicited_inst_resp"
      )
      DitDahA1Formal.assumeActive(
        !((dataInflight === 0.U(4)) & !(io.downData.request.valid & io.downData.request.ready)) | !io.downData.response.valid,
        "reset_fence_assume_no_unsolicited_data_resp"
      )
      DitDahA1Formal.assumeActive(instInflight < 15.U(4), "reset_fence_assume_inst_inf_bound")
      DitDahA1Formal.assumeActive(dataInflight < 15.U(4), "reset_fence_assume_data_inf_bound")

    DitDahA1Formal.safety(parameter):
      val downInstReqBits = packReq(io.downInst.request.bits)
      val downDataReqBits = packReq(io.downData.request.bits)

      // Safety 1: Downstream request channels never violate Decoupled stability even under arbitrary hartResetReq.
      DitDahA1Formal.assertDecoupledStable(
        io.downInst.request.valid, io.downInst.request.ready, downInstReqBits, 151, "reset_fence_down_inst_req_stable"
      )
      DitDahA1Formal.assertDecoupledStable(
        io.downData.request.valid, io.downData.request.ready, downDataReqBits, 151, "reset_fence_down_data_req_stable"
      )

      // Safety 2: While coreResetOut is asserted, no downstream request launches, no stale response reaches core,
      // and downstream response.ready is forced high to sink pre-reset responses without deadlocking cluster/L2.
      DitDahA1Formal.assertActive(!io.coreResetOut | !io.downInst.request.valid, "reset_fence_no_down_inst_req_in_reset")
      DitDahA1Formal.assertActive(!io.coreResetOut | !io.downData.request.valid, "reset_fence_no_down_data_req_in_reset")
      DitDahA1Formal.assertActive(!io.coreResetOut | !io.upInst.response.valid, "reset_fence_no_up_inst_resp_in_reset")
      DitDahA1Formal.assertActive(!io.coreResetOut | !io.upData.response.valid, "reset_fence_no_up_data_resp_in_reset")
      DitDahA1Formal.assertActive(!io.coreResetOut | io.downInst.response.ready, "reset_fence_sink_inst_resp_in_reset")
      DitDahA1Formal.assertActive(!io.coreResetOut | io.downData.response.ready, "reset_fence_sink_data_resp_in_reset")

      // Safety 3: Legal state encoding and never release coreResetOut while hartResetReq is asserted or inflight != 0.
      DitDahA1Formal.assertActive(state <= DitDahA1HartResetFence.FDrain.U(2), "reset_fence_state_legal")
      val prevReq = RegInit(false.B)
      val prevInstInf = RegInit(0.U(4))
      val prevDataInf = RegInit(0.U(4))
      val prevState = RegInit(DitDahA1HartResetFence.FRun.U(2))
      prevReq := io.hartResetReq
      prevInstInf := instInflight
      prevDataInf := dataInflight
      prevState := state
      val resetReleased = (prevState === DitDahA1HartResetFence.FDrain.U(2)) & !io.coreResetOut
      DitDahA1Formal.assertActive(!resetReleased | (!prevReq & (prevInstInf === 0.U(4)) & (prevDataInf === 0.U(4))), "reset_fence_release_only_when_drained")

    DitDahA1Formal.cover(parameter):
      val prevState = RegInit(DitDahA1HartResetFence.FRun.U(2))
      prevState := state
      DitDahA1Formal.coverActive(state === DitDahA1HartResetFence.FWaitStall.U(2), "reset_fence_cover_wait_stall")
      DitDahA1Formal.coverActive(io.coreResetOut & (dataInflight =/= 0.U(4)) & io.downData.response.valid, "reset_fence_cover_drain_inflight")
      DitDahA1Formal.coverActive((prevState === DitDahA1HartResetFence.FDrain.U(2)) & !io.coreResetOut, "reset_fence_cover_clean_release")

  def reri(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1ReriIO],
    stV: Seq[Referable[Bool]],
    stCe: Seq[Referable[Bool]],
    stUe: Seq[Referable[Bool]],
    stMo: Seq[Referable[Bool]],
    stAv: Seq[Referable[Bool]],
    stIv: Seq[Referable[Bool]],
    stSyn: Seq[Referable[UInt]],
    stAddr: Seq[Referable[UInt]],
    ctrlCes: Seq[Referable[UInt]],
    ctrlUes: Seq[Referable[UInt]],
    w1cV: Referable[Vec[Bool]],
    hwLogged: Referable[Vec[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val nRecords = math.max(1, parameter.reriRecords)
    DitDahA1Formal.safety(parameter):
      val respBits = io.memory.response.bits.data.asBits ##
        io.memory.response.bits.fault.asBits ##
        io.memory.response.bits.tag.asBits ##
        io.memory.response.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.memory.response.valid, io.memory.response.ready, respBits, 74, "reri_mem_resp_stable"
      )

      val anyCeIrq = (0 until nRecords).map(i => stV(i) & ((stCe(i) & (ctrlCes(i) === 1.U(2))) | (stUe(i) & (ctrlUes(i) === 1.U(2))))).reduce(_ | _)
      val anyUeRnmi = (0 until nRecords).map(i => stV(i) & ((stUe(i) & (ctrlUes(i) === 2.U(2))) | (stCe(i) & (ctrlCes(i) === 2.U(2))))).reduce(_ | _)
      DitDahA1Formal.assertActive(io.ceIrq === anyCeIrq, "reri_ce_irq_exact")
      DitDahA1Formal.assertActive(io.ueRnmi === anyUeRnmi, "reri_ue_rnmi_exact")

      for i <- 0 until nRecords do
        DitDahA1Formal.assertActive(io.validSummary.asBits.bit(i) === stV(i), s"reri_valid_summary_parity_$i")
        val prevV = RegInit(false.B)
        val prevW1cV = RegInit(false.B)
        val prevHwLog = RegInit(false.B)
        val prevEvAv = RegInit(false.B)
        val prevEvSyn = RegInit(0.U(8))
        val prevEvAddr = RegInit(0.U(64))
        prevV := stV(i)
        prevW1cV := w1cV(i)
        prevHwLog := hwLogged(i)
        prevEvAv := io.errorIn(i).addrValid
        prevEvSyn := io.errorIn(i).syndrome
        prevEvAddr := io.errorIn(i).addr
        // Sticky W1C: write-0 never clears v; write-1 without simultaneous HW error clears v and all sticky bits;
        // simultaneous W1C v=1 + HW event captures the new payload cleanly without setting mo.
        DitDahA1Formal.assertActive(!(prevV & !prevW1cV) | stV(i), s"reri_sticky_v_holds_without_w1c_$i")
        DitDahA1Formal.assertActive(
          !(prevW1cV & !prevHwLog) | (!stV(i) & !stCe(i) & !stUe(i) & !stMo(i) & !stAv(i) & !stIv(i)),
          s"reri_w1c_v_clears_all_sticky_$i"
        )
        DitDahA1Formal.assertActive(
          !(prevW1cV & prevHwLog) | (stV(i) & !stMo(i) & stIv(i) & (stAv(i) === prevEvAv) &
            (stSyn(i) === prevEvSyn) & (stAddr(i) === prevEvAv.?(prevEvAddr, 0.U(64)))),
          s"reri_simultaneous_w1c_and_hw_captures_cleanly_$i"
        )
        DitDahA1Formal.assertActive(!(!prevV & !prevHwLog) | !stV(i), s"reri_v_never_spurious_$i")

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.ceIrq, "reri_cover_ce_irq")
      DitDahA1Formal.coverActive(io.ueRnmi, "reri_cover_ue_rnmi")
      DitDahA1Formal.coverActive(w1cV(0) & stV(0), "reri_cover_w1c_clear")
      DitDahA1Formal.coverActive(w1cV(0) & hwLogged(0), "reri_cover_simultaneous_w1c_hw")

  def smrnmiCsr(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1CsrIO],
    nmie: Referable[Bool],
    mnpp: Referable[UInt],
    mnpv: Referable[Bool],
    rnmiTrap: Referable[Bool],
    mnret: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.enableSmrnmi then
      DitDahA1Formal.safety(parameter):
        val prevNmie = RegInit(false.B)
        val prevRnmiTrap = RegInit(false.B)
        val prevMnret = RegInit(false.B)
        val prevSwSetNmie = RegInit(false.B)
        prevNmie := nmie
        prevRnmiTrap := rnmiTrap
        prevMnret := mnret
        prevSwSetNmie := io.write & (io.writeAddress === 0x744.U(12)) & io.writeData.asBits.bit(3)

        // NMIE one-way software invariant: NMIE 1 -> 0 ONLY on rnmiTrap (never by CSR write).
        DitDahA1Formal.assertActive(!(prevNmie & !nmie) | prevRnmiTrap, "smrnmi_nmie_cleared_only_by_rnmi")
        // Taking an RNMI trap always clears NMIE to 0.
        DitDahA1Formal.assertActive(!prevRnmiTrap | !nmie, "smrnmi_rnmi_trap_clears_nmie")
        // Executing mnret (without simultaneous rnmiTrap) sets NMIE=1 and resets MNPP/MNPV per Smrnmi 1.0.
        val expectedResetMnpp = if parameter.enableUserMode then 0.U(2) else 3.U(2)
        DitDahA1Formal.assertActive(!(prevMnret & !prevRnmiTrap) | nmie, "smrnmi_mnret_sets_nmie")
        DitDahA1Formal.assertActive(!(prevMnret & !prevRnmiTrap) | (mnpp === expectedResetMnpp), "smrnmi_mnret_resets_mnpp")
        DitDahA1Formal.assertActive(!(prevMnret & !prevRnmiTrap) | !mnpv, "smrnmi_mnret_resets_mnpv")
        // Software write of 1 to mnstatus.NMIE (without simultaneous rnmiTrap) sets NMIE to 1.
        DitDahA1Formal.assertActive(!(prevSwSetNmie & !prevRnmiTrap) | nmie, "smrnmi_sw_sets_nmie")
        // RNMI pending output is gated by NMIE (deferred when NMIE == 0).
        DitDahA1Formal.assertActive(!(!nmie) | !io.rnmiPending.get, "smrnmi_defers_rnmi_when_nmie_zero")
        // Regular interrupts are masked when NMIE == 0.
        io.interruptPending.foreach { ip =>
          DitDahA1Formal.assertActive(!(!nmie) | !ip, "smrnmi_masks_regular_irq_when_nmie_zero")
        }

      DitDahA1Formal.cover(parameter):
        val prevNmie = RegInit(false.B)
        val prevMnret = RegInit(false.B)
        prevNmie := nmie
        prevMnret := mnret
        DitDahA1Formal.coverActive(prevNmie & !nmie, "smrnmi_cover_nmie_cleared_by_rnmi")
        DitDahA1Formal.coverActive(!prevNmie & nmie & prevMnret, "smrnmi_cover_mnret_re_enables_nmie")
