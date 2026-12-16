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
    if parameter.enableChiSysco then
      DitDahA1Formal.assume(parameter):
        val q = io.qchannel
        val prevValidA = RegInit(false.B)
        val prevSyscoReqA = RegInit(true.B)
        val prevSyscoAckA = RegInit(false.B)
        val prevReqnA = RegInit(true.B)
        val prevAcceptnA = RegInit(true.B)
        val prevDenyA = RegInit(false.B)
        prevValidA := true.B
        prevSyscoReqA := io.syscoReq.get
        prevSyscoAckA := io.syscoAck.get
        prevReqnA := q.qreqn
        prevAcceptnA := q.qacceptn
        prevDenyA := q.qdeny
        // CHI-E peer 4-phase SYSCOACK contract: ACK rises only when REQ=1, falls only when REQ=0.
        DitDahA1Formal.assumeActive(
          !prevValidA | !(prevSyscoAckA === false.B & io.syscoAck.get) | prevSyscoReqA,
          "qch_assume_sysco_ack_rise_requires_req"
        )
        DitDahA1Formal.assumeActive(
          !prevValidA | !(prevSyscoAckA & !io.syscoAck.get) | !prevSyscoReqA,
          "qch_assume_sysco_ack_fall_requires_no_req"
        )
        // Standard Q-Channel controller contract: qreqn stays stable while awaiting QACCEPTn/QDENY response.
        DitDahA1Formal.assumeActive(
          !prevValidA | !(!prevReqnA & prevAcceptnA & !prevDenyA) | !q.qreqn,
          "qch_assume_qreqn_hold_low_until_resp"
        )
        DitDahA1Formal.assumeActive(
          !prevValidA | !(prevReqnA & !prevAcceptnA) | q.qreqn,
          "qch_assume_qreqn_hold_high_until_accept"
        )

    DitDahA1Formal.safety(parameter):
      val q = io.qchannel
      val prevValid = RegInit(false.B)
      val prevAcceptn = RegInit(true.B)
      val prevDeny = RegInit(false.B)
      val prevReqn = RegInit(true.B)
      val prevCanStop = RegInit(false.B)
      val prevNeedFlush = RegInit(false.B)
      val prevFlushDone = RegInit(false.B)
      val prevState = RegInit((if parameter.enableChiSysco then DitDahA1PowerCtrl.QSyscoConn else DitDahA1PowerCtrl.QRun).U(3))

      prevValid := true.B
      prevAcceptn := q.qacceptn
      prevDeny := q.qdeny
      prevReqn := q.qreqn
      prevCanStop := canStop
      prevNeedFlush := io.needL2Flush
      prevFlushDone := q.l2FlushDone
      prevState := state

      // Legal state range and mutual exclusion of Q_STOPPED (qacceptn=0) and Q_DENIED (qdeny=1).
      val maxState = if parameter.enableChiSysco then DitDahA1PowerCtrl.QSyscoConn else DitDahA1PowerCtrl.QDenied
      DitDahA1Formal.assertActive(state <= maxState.U(3), "qch_state_legal")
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
      if !parameter.enableChiSysco then
        DitDahA1Formal.assertActive(
          !acceptFall | ((prevState === DitDahA1PowerCtrl.QRequest.U(3)) & !prevNeedFlush) |
            ((prevState === DitDahA1PowerCtrl.QFlush.U(3)) & prevFlushDone),
          "qch_accept_fall_requires_flush_complete"
        )
      else
        val prevSyscoReq = RegInit(true.B)
        val prevSyscoAck = RegInit(false.B)
        prevSyscoReq := io.syscoReq.get
        prevSyscoAck := io.syscoAck.get
        val syscoReqRise = prevValid & !prevSyscoReq & io.syscoReq.get
        val syscoReqFall = prevValid & prevSyscoReq & !io.syscoReq.get
        // Strict CHI-E 4-phase SYSCOREQ/SYSCOACK ordering.
        val inConnectedStates = (state === DitDahA1PowerCtrl.QRun.U(3)) |
          (state === DitDahA1PowerCtrl.QRequest.U(3)) |
          (state === DitDahA1PowerCtrl.QFlush.U(3)) |
          (state === DitDahA1PowerCtrl.QDenied.U(3))
        DitDahA1Formal.assertActive(!inConnectedStates | io.syscoAck.get, "qch_connected_states_have_sysco_ack")
        DitDahA1Formal.assertActive(!(state === DitDahA1PowerCtrl.QStopped.U(3)) | !io.syscoAck.get, "qch_stopped_has_sysco_ack_low")
        DitDahA1Formal.assertActive(!((state === DitDahA1PowerCtrl.QSyscoConn.U(3)) & !q.qacceptn) | q.qreqn, "qch_reconn_from_stop_has_qreqn_high")
        DitDahA1Formal.assertActive(!syscoReqFall | prevSyscoAck, "qch_sysco_req_fall_requires_ack_high")
        DitDahA1Formal.assertActive(!syscoReqRise | !prevSyscoAck, "qch_sysco_req_rise_requires_ack_low")
        // QACCEPTn falls only after SYSCOREQ=0 & SYSCOACK=0; rises only after SYSCOREQ=1 & SYSCOACK=1.
        DitDahA1Formal.assertActive(
          !acceptFall | ((prevState === DitDahA1PowerCtrl.QSyscoDisconn.U(3)) & !prevSyscoReq & !prevSyscoAck),
          "qch_accept_fall_requires_sysco_disconnected"
        )
        DitDahA1Formal.assertActive(
          !acceptRise | ((prevState === DitDahA1PowerCtrl.QSyscoConn.U(3)) & prevSyscoReq & prevSyscoAck),
          "qch_accept_rise_requires_sysco_connected"
        )
        // L2 flush must complete before SYSCOREQ drops when needL2Flush is set.
        DitDahA1Formal.assertActive(
          !syscoReqFall | ((prevState === DitDahA1PowerCtrl.QRequest.U(3)) & !prevNeedFlush & prevCanStop) |
            ((prevState === DitDahA1PowerCtrl.QFlush.U(3)) & prevFlushDone & prevCanStop),
          "qch_sysco_disconn_requires_flush_complete"
        )
        // Never gate clock while SYSCOREQ or SYSCOACK is asserted.
        DitDahA1Formal.assertActive(!(q.clockGateEn & (io.syscoReq.get | io.syscoAck.get)), "qch_clock_gate_requires_sysco_idle")
      DitDahA1Formal.assertActive(!acceptRise | (prevReqn & !prevDeny), "qch_accept_rise_requires_req_high")
      DitDahA1Formal.assertActive(!denyRise | (!prevReqn & prevAcceptn & !prevCanStop), "qch_deny_rise_requires_req_and_active")
      DitDahA1Formal.assertActive(!denyFall | (prevReqn & prevAcceptn), "qch_deny_fall_requires_req_high")

    DitDahA1Formal.cover(parameter):
      val q = io.qchannel
      DitDahA1Formal.coverActive(!q.qacceptn & q.clockGateEn, "qch_cover_stopped_clock_gated")
      DitDahA1Formal.coverActive(q.qdeny, "qch_cover_denied")
      DitDahA1Formal.coverActive(q.l2FlushReq, "qch_cover_l2_flush")
      if parameter.enableChiSysco then
        DitDahA1Formal.coverActive(state === DitDahA1PowerCtrl.QSyscoDisconn.U(3), "qch_cover_sysco_disconn")
        DitDahA1Formal.coverActive((state === DitDahA1PowerCtrl.QSyscoConn.U(3)) & !q.qacceptn, "qch_cover_sysco_reconn")
        DitDahA1Formal.coverActive((state === DitDahA1PowerCtrl.QRun.U(3)) & io.syscoReq.get & io.syscoAck.get, "qch_cover_sysco_run")

  def hartResetFence(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1HartResetFenceIO],
    state: Referable[UInt],
    instInflight: Referable[UInt],
    dataInflight: Referable[UInt],
    wideInflight: Option[Referable[UInt]],
    wideWriteBeatsLeft: Option[Referable[UInt]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    def packWide(req: Referable[VectorWideMemRequest])(using Arena, Context, Block, InstanceContext): Referable[Bits] =
      var bits: Referable[Bits] = req.address.asBits ## req.data.asBits ## req.mask.asBits ##
        req.write.asBits ## req.tag.asBits ## req.privileged.asBits
      req.readLen.foreach(v => bits = v.asBits ## bits)
      req.writeLen.foreach(v => bits = v.asBits ## bits)
      req.pbmt.foreach(v => bits = v.asBits ## bits)
      req.debug.foreach(v => bits = v.asBits ## bits)
      bits

    if parameter.enableFormalLayers then
      def checkOutstanding(
        name: String, dut: Referable[UInt], issued: Referable[Bool],
        valid: Referable[Bool], ready: Referable[Bool], last: Referable[Bool]
      ): Unit =
        val count = RegInit(0.U(5))
        val done = valid & ready & last
        when(issued & !done) { count := (count + 1.U(5)).asBits.bits(4, 0).asUInt }
        when(!issued & done) { count := (count - 1.U(5)).asBits.bits(4, 0).asUInt }
        DitDahA1Formal.assume(parameter):
          DitDahA1Formal.assumeActive(!valid | issued | (count =/= 0.U(5)), s"reset_fence_assume_no_unsolicited_${name}_resp")
        DitDahA1Formal.safety(parameter):
          DitDahA1Formal.assertActive(count === (0.B(1) ## dut.asBits).asUInt, s"reset_fence_${name}_accounting")
          DitDahA1Formal.assertActive(!issued | done | (dut =/= 15.U(4)), s"reset_fence_${name}_no_overflow")
          DitDahA1Formal.assertActive(!done | issued | (dut =/= 0.U(4)), s"reset_fence_${name}_no_underflow")
      for (name, port, count) <- Seq(("inst", io.downInst, instInflight), ("data", io.downData, dataInflight)) do
        checkOutstanding(name, count, port.request.valid & port.request.ready,
          port.response.valid, port.response.ready, port.response.bits.last)
      io.downWide.foreach { w =>
        checkOutstanding("wide", wideInflight.get, w.request.valid & w.request.ready,
          w.response.valid, w.response.ready, w.response.bits.last.getOrElse(true.B))
      }

    DitDahA1Formal.assume(parameter):
      for (name, port) <- Seq(("inst", io.upInst), ("data", io.upData)) do
        val req = port.request
        val (bits, width) = DitDahA1Formal.packMemoryRequest(parameter, req.bits)
        DitDahA1Formal.assumeDecoupledStable(req.valid, req.ready | io.coreResetOut,
          bits, width, s"reset_fence_assume_up_${name}_stable")
      io.upWide.foreach { w =>
        val req = w.request
        val header = packWide(req.bits)
        DitDahA1Formal.assumeDecoupledStable(req.valid, req.ready | io.coreResetOut, header, header.width, "reset_fence_assume_wide_header_stable")
        w.writeBeat.foreach { beat =>
          DitDahA1Formal.assumeDecoupledStable(beat.valid, beat.ready | io.coreResetOut,
            beat.bits.asBits, parameter.vectorMemBits, "reset_fence_assume_wide_beat_stable")
        }
      }

    DitDahA1Formal.safety(parameter):
      for (name, port) <- Seq(("inst", io.downInst), ("data", io.downData)) do
        val req = port.request
        val (bits, width) = DitDahA1Formal.packMemoryRequest(parameter, req.bits)
        DitDahA1Formal.assertDecoupledStable(req.valid, req.ready, bits, width, s"reset_fence_down_${name}_req_stable")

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
      io.downWide.foreach { w =>
        val up = io.upWide.get
        val req = w.request
        val stalled = RegInit(false.B)
        stalled := req.valid & !req.ready
        val fencing = io.hartResetReq | (state =/= DitDahA1HartResetFence.FRun.U(2))
        DitDahA1Formal.assertActive(!fencing | stalled | !req.valid, "reset_fence_no_new_wide_header")
        val header = packWide(req.bits)
        DitDahA1Formal.assertDecoupledStable(req.valid, req.ready, header, header.width, "reset_fence_wide_header_stable")
        DitDahA1Formal.assertActive(!io.coreResetOut | (!req.valid & !up.response.valid & w.response.ready), "reset_fence_wide_drain")
        DitDahA1Formal.assertActive(!resetReleased | (wideInflight.get === 0.U(4)), "reset_fence_release_wide_drained")
        w.writeBeat.foreach { beat =>
          val src = up.writeBeat.get
          val owed = RegInit(0.U(3))
          val pending = owed =/= 0.U(3)
          when(req.valid & req.ready & req.bits.write) { owed := req.bits.writeLen.get }
          when(beat.valid & beat.ready) { owed := (owed - 1.U(3)).asBits.bits(2, 0).asUInt }
          DitDahA1Formal.assertActive(owed === wideWriteBeatsLeft.get, "reset_fence_wide_beat_accounting")
          DitDahA1Formal.assertActive(!pending | (!io.coreResetOut & !req.valid), "reset_fence_keep_write_producer")
          DitDahA1Formal.assertActive(!pending | ((src.ready === beat.ready) & (src.valid === beat.valid) &
            (!src.valid | (src.bits === beat.bits))), "reset_fence_forward_owed_beats")
          DitDahA1Formal.assertActive(!beat.valid | pending, "reset_fence_no_extra_beats")
          DitDahA1Formal.assertDecoupledStable(beat.valid, beat.ready, beat.bits.asBits,
            parameter.vectorMemBits, "reset_fence_wide_beat_stable")
        }
      }

    DitDahA1Formal.cover(parameter):
      val prevState = RegInit(DitDahA1HartResetFence.FRun.U(2))
      prevState := state
      DitDahA1Formal.coverActive(state === DitDahA1HartResetFence.FWaitStall.U(2), "reset_fence_cover_wait_stall")
      io.downWide.foreach { w =>
        w.writeBeat.foreach { beat =>
          val waiting = state === DitDahA1HartResetFence.FWaitStall.U(2)
          DitDahA1Formal.coverActive(waiting & w.request.valid & w.request.ready & w.request.bits.write &
            (w.request.bits.writeLen.get =/= 0.U(3)), "reset_fence_cover_wait_write_header")
          DitDahA1Formal.coverActive(waiting & beat.valid & beat.ready, "reset_fence_cover_wait_write_beat")
        }
      }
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
    ctrlCeCntEn: Seq[Referable[Bool]],
    ceCount: Seq[Referable[UInt]],
    stCeco: Seq[Referable[Bool]],
    stRdip: Seq[Referable[Bool]],
    invalidate: Referable[Vec[Bool]],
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

      val ce = (0 until nRecords).map(i => (ctrlCeCntEn(i) & stCeco(i)) | (!ctrlCeCntEn(i) & stV(i) & stCe(i)))
      val anyCeIrq = (0 until nRecords).map(i => (ce(i) & (ctrlCes(i) === 1.U(2))) | (stV(i) & stUe(i) & (ctrlUes(i) === 1.U(2)))).reduce(_ | _)
      val anyUeRnmi = (0 until nRecords).map(i => (ce(i) & (ctrlCes(i) === 2.U(2))) | (stV(i) & stUe(i) & (ctrlUes(i) === 2.U(2)))).reduce(_ | _)
      DitDahA1Formal.assertActive(io.ceIrq === anyCeIrq, "reri_ce_irq_exact")
      DitDahA1Formal.assertActive(io.ueRnmi === anyUeRnmi, "reri_ue_rnmi_exact")

      for i <- 0 until nRecords do
        DitDahA1Formal.assertActive(io.validSummary.asBits.bit(i) === stV(i), s"reri_valid_summary_parity_$i")
        val prevV = RegInit(false.B)
        val prevInvalidate = RegInit(false.B)
        val prevCe = RegInit(false.B)
        val prevUe = RegInit(false.B)
        val prevEvUe = RegInit(false.B)
        val prevCount = RegInit(0.U(16))
        val prevCeco = RegInit(false.B)
        val prevIncrement = RegInit(false.B)
        val prevHwLog = RegInit(false.B)
        val prevEvAv = RegInit(false.B)
        val prevEvSyn = RegInit(0.U(8))
        val prevEvAddr = RegInit(0.U(64))
        prevV := stV(i)
        prevInvalidate := invalidate(i)
        prevCe := stCe(i)
        prevUe := stUe(i)
        prevEvUe := io.errorIn(i).uncorrected
        prevCount := ceCount(i)
        prevCeco := stCeco(i)
        prevIncrement := hwLogged(i) & !io.errorIn(i).uncorrected & ctrlCeCntEn(i)
        prevHwLog := hwLogged(i)
        prevEvAv := io.errorIn(i).addrValid
        prevEvSyn := io.errorIn(i).syndrome
        prevEvAddr := io.errorIn(i).addr
        val retained = prevV & !prevInvalidate
        val capture = prevHwLog & (!retained | (prevEvUe & !prevUe))
        // A UE replaces a CE payload but both status bits persist until invalidation.
        val expectedCe = (retained & prevCe) | (prevHwLog & !prevEvUe)
        val expectedUe = (retained & prevUe) | (prevHwLog & prevEvUe)
        DitDahA1Formal.assertActive((stCe(i) === expectedCe) & (stUe(i) === expectedUe), s"reri_capture_severity_$i")
        DitDahA1Formal.assertActive(stV(i) === (retained | prevHwLog), s"reri_valid_transition_$i")
        DitDahA1Formal.assertActive(!prevHwLog | (stRdip(i) === !retained), s"reri_rdip_on_log_$i")
        DitDahA1Formal.assertActive(!(retained & prevHwLog & (prevEvUe === prevUe)) | stMo(i), s"reri_repeat_sets_mo_$i")
        DitDahA1Formal.assertActive(
          !(prevInvalidate & !prevHwLog) | (!stV(i) & !stCe(i) & !stUe(i) & !stMo(i) & !stAv(i) & !stIv(i)),
          s"reri_invalidate_clears_record_$i"
        )
        DitDahA1Formal.assertActive(
          !capture | (stV(i) & !stMo(i) & stIv(i) & (stAv(i) === prevEvAv) &
            (stSyn(i) === prevEvSyn) & (stAddr(i) === prevEvAv.?(prevEvAddr, 0.U(64)))),
          s"reri_capture_payload_$i"
        )
        DitDahA1Formal.assertActive(
          !prevIncrement | ((ceCount(i) === (prevCount + 1.U(16)).asBits.bits(15, 0).asUInt) &
            (stCeco(i) === (prevCeco | (prevCount === 0xffff.U(16))))), s"reri_cec_wrap_$i"
        )
        DitDahA1Formal.assertActive(
          !((prevV | prevInvalidate) & !prevIncrement) | ((ceCount(i) === prevCount) & (stCeco(i) === prevCeco)),
          s"reri_preserve_cec_$i"
        )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.ceIrq, "reri_cover_ce_irq")
      DitDahA1Formal.coverActive(io.ueRnmi, "reri_cover_ue_rnmi")
      DitDahA1Formal.coverActive(invalidate(0) & stV(0), "reri_cover_invalidate")
      DitDahA1Formal.coverActive(invalidate(0) & hwLogged(0), "reri_cover_simultaneous_invalidate_hw")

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
