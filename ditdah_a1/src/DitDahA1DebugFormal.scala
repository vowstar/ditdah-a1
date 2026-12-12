// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Whitebox Formal-layer SVA properties for hardware triggers and Debug Module. */
object DitDahA1DebugFormal:
  def triggers(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1TriggersIO],
    tselect: Referable[UInt],
    tType: Seq[Referable[UInt]],
    tDmode: Seq[Referable[Bool]],
    tAction: Seq[Referable[Bool]],
    tChain: Seq[Referable[Bool]],
    tMatch: Seq[Referable[UInt]],
    tPriv: Seq[Referable[UInt]],
    tAccess: Seq[Referable[UInt]],
    tPending: Seq[Referable[Bool]],
    tdata2: Seq[Referable[UInt]],
    tMselect: Seq[Referable[Bool]],
    tMvalue: Seq[Referable[UInt]],
    tSselect: Seq[Referable[Bool]],
    tSvalue: Seq[Referable[UInt]],
    mcontext: Referable[UInt],
    scontext: Referable[UInt],
    regCtxMatch: Seq[Referable[Bool]],
    mte: Referable[Bool],
    rawChain: Seq[Referable[Bool]],
    isChain: Seq[Referable[Bool]],
    rawMatch: Seq[Referable[Bool]],
    mcFires: Seq[Referable[Bool]],
    icountFireNow: Seq[Referable[Bool]],
    etriggerFireNow: Seq[Referable[Bool]],
    trapDestM: Referable[Bool],
    nextSlotPending: Seq[Referable[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val n = parameter.triggerCount
    val idxBits = 32 - Integer.numberOfLeadingZeros(n - 1)
    DitDahA1Formal.safety(parameter):
      val seen = RegInit(false.B)
      seen := true.B
      val prevTselect = RegInit(0.U(idxBits))
      val prevOobWrite = RegInit(false.B)
      prevTselect := tselect
      prevOobWrite := io.csr.write & (io.csr.writeAddress === 0x7a0.U(12)) & (io.csr.writeData >= n.U(64))

      // tselect always stays within [0, triggerCount) and ignores out-of-range writes.
      DitDahA1Formal.assertActive((0.B(1) ## tselect.asBits).asUInt < n.U(idxBits + 1), "triggers_tselect_in_bounds")
      DitDahA1Formal.assertActive(!(seen & prevOobWrite) | (tselect === prevTselect), "triggers_tselect_oob_write_ignored")

      // Last trigger never chains; debug mode suppresses all trigger firing.
      DitDahA1Formal.assertActive(!tChain(n - 1), "triggers_last_chain_zero")
      DitDahA1Formal.assertActive(!io.csr.debugMode | (!io.matchFire & !io.postTriggerDebug), "triggers_suppressed_in_debug_mode")

      // In M-mode with tcontrol.mte == 0, action=0 cannot fire (only action=1 debug entry may fire).
      val mMode = !io.csr.debugMode & (io.priv === 3.U(2)) & !io.virt
      DitDahA1Formal.assertActive(!(mMode & !mte & io.matchFire) | io.matchDebug, "triggers_mte_gates_m_action0")

      val prevDebug = RegInit(false.B)
      prevDebug := io.csr.debugMode
      for i <- 0 until n do
        val prevDmode = RegInit(false.B)
        val prevType = RegInit(15.U(4))
        val prevAct = RegInit(false.B)
        val prevCh = RegInit(false.B)
        val prevMt = RegInit(0.U(2))
        val prevPv = RegInit(0.U(5))
        val prevAcc = RegInit(0.U(3))
        val prevData2 = RegInit(0.U(64))
        val prevMsel = RegInit(false.B)
        val prevMvalue = RegInit(0.U(13))
        val prevSsel = RegInit(false.B)
        val prevSvalue = RegInit(0.U(32))
        prevDmode := tDmode(i)
        prevType := tType(i)
        prevAct := tAction(i)
        prevCh := tChain(i)
        prevMt := tMatch(i)
        prevPv := tPriv(i)
        prevAcc := tAccess(i)
        prevData2 := tdata2(i)
        prevMsel := tMselect(i)
        prevMvalue := tMvalue(i)
        prevSsel := tSselect(i)
        prevSvalue := tSvalue(i)

        // Pre-registered context match equals live combinational context match on every cycle.
        val expectedCtx = (!tMselect(i) | (mcontext === tMvalue(i))) &
          (if parameter.enableSupervisorMode then (!tSselect(i) | (scontext === tSvalue(i))) else true.B)
        DitDahA1Formal.assertActive(regCtxMatch(i) === expectedCtx, s"triggers_ctxmatch_exact_$i")

        // dmode write protection: non-debug mode cannot modify a dmode=1 trigger or set dmode=1.
        val nonDebugOnDmode = seen & !prevDebug & prevDmode
        val stateStable = (tDmode(i) === prevDmode) & (tType(i) === prevType) & (tAction(i) === prevAct) &
          (tChain(i) === prevCh) & (tMatch(i) === prevMt) & (tPriv(i) === prevPv) & (tAccess(i) === prevAcc) &
          (tdata2(i) === prevData2) & (tMselect(i) === prevMsel) & (tMvalue(i) === prevMvalue) &
          (tSselect(i) === prevSsel) & (tSvalue(i) === prevSvalue)
        DitDahA1Formal.assertActive(!nonDebugOnDmode | stateStable, s"triggers_dmode_protects_slot_$i")
        DitDahA1Formal.assertActive(!(seen & !prevDebug & !prevDmode) | !tDmode(i), s"triggers_nondebug_cannot_set_dmode_$i")
        DitDahA1Formal.assertActive(!tAction(i) | tDmode(i), s"triggers_action1_requires_dmode_$i")

        // etrigger never self-loops on a trigger trap and never latches action=0 ghost pending into M-mode.
        DitDahA1Formal.assertActive(!(io.commitTriggerFire & etriggerFireNow(i)), s"triggers_etrigger_no_self_loop_$i")
        DitDahA1Formal.assertActive(
          !(etriggerFireNow(i) & !tAction(i) & trapDestM & !tPending(i) & !io.csr.write & !icountFireNow(i)) | !nextSlotPending(i),
          s"triggers_etrigger_no_m_ghost_pending_$i"
        )

        // Chain semantics: chained triggers never fire alone; non-debug never chains into a dmode=1 trigger.
        DitDahA1Formal.assertActive(!rawChain(i) | !mcFires(i), s"triggers_chain_nonterminal_no_fire_$i")
        if i > 0 then
          DitDahA1Formal.assertActive(!(tChain(i - 1) & (tDmode(i - 1) =/= tDmode(i))), s"triggers_no_nondebug_chain_into_dmode_$i")
          DitDahA1Formal.assertActive(!(tDmode(i - 1) =/= tDmode(i)) | !isChain(i - 1), s"triggers_chain_dmode_boundary_$i")
          DitDahA1Formal.assertActive(
            !(isChain(i - 1) & mcFires(i)) | (rawMatch(i - 1) & (tDmode(i - 1) === tDmode(i))),
            s"triggers_chain_requires_pred_$i"
          )

    DitDahA1Formal.cover(parameter):
      val curDmode = (0 until n).map(i => (tselect === i.U(idxBits)) & tDmode(i)).reduce(_ | _)
      DitDahA1Formal.coverActive(!io.csr.debugMode & io.csr.write & (io.csr.writeAddress === 0x7a1.U(12)) & curDmode,
        "triggers_cover_dmode_write_blocked")
      if n >= 2 then
        DitDahA1Formal.coverActive(isChain(0) & mcFires(1), "triggers_cover_chain_fire")
        DitDahA1Formal.coverActive(
          !io.csr.debugMode & io.csr.write & (io.csr.writeAddress === 0x7a1.U(12)) & (tselect === 0.U(idxBits)) &
            io.csr.writeData.asBits.bit(11) & tDmode(1),
          "triggers_cover_dmode_chain_blocked"
        )
      DitDahA1Formal.coverActive(mcFires(0) & (tMatch(0) === 1.U(2)), "triggers_cover_napot_match")
      DitDahA1Formal.coverActive(icountFireNow.reduce(_ | _), "triggers_cover_icount_fire")

  def debugModule(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1DebugModuleIO],
    active: Referable[Bool],
    controlClear: Referable[Bool],
    busy: Referable[Bool],
    completing: Referable[Bool],
    error: Referable[UInt],
    command: Referable[UInt],
    blockedAccess: Referable[Bool],
    commandWrite: Referable[Bool],
    dmiAccess: Referable[Bool],
    dmiAddress: Referable[UInt],
    dmiReadData: Referable[UInt],
    resetHaltReq: Seq[Referable[Bool]],
    resetHaltPending: Seq[Referable[Bool]],
    clrResetHaltMask: Seq[Referable[Bool]],
    sbaStateOpt: Option[(Referable[Bool], Referable[Bool], Referable[UInt], Referable[Bool])]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val harts = parameter.hartCount
    DitDahA1Formal.safety(parameter):
      val seen = RegInit(false.B)
      seen := true.B
      val prevActive = RegInit(false.B)
      val prevControlClear = RegInit(false.B)
      val prevHartsReset = RegInit(false.B)
      val prevBusy = RegInit(false.B)
      val prevCompleting = RegInit(false.B)
      val prevError = RegInit(0.U(3))
      val prevCommand = RegInit(0.U(32))
      val prevBlocked = RegInit(false.B)
      val prevCmdWrite = RegInit(false.B)
      prevActive := active
      prevControlClear := controlClear
      prevHartsReset := io.hartsReset
      prevBusy := busy
      prevCompleting := completing
      prevError := error
      prevCommand := command
      prevBlocked := blockedAccess
      prevCmdWrite := commandWrite

      val stayActive = seen & prevActive & !prevControlClear
      // Inactive debug module resets busy and error cleanly.
      DitDahA1Formal.assertActive(!(seen & (!prevActive | prevControlClear)) | (!busy & (error === 0.U(3))),
        "dm_inactive_clears_busy_and_error")

      // Abstract command busy/cmderr contract.
      DitDahA1Formal.assertActive(
        !(stayActive & !prevHartsReset & prevBusy & prevBlocked & (prevError === 0.U(3))) | (error === 1.U(3)),
        "dm_busy_blocks_state_sets_cmderr1"
      )
      DitDahA1Formal.assertActive(
        !(stayActive & !prevHartsReset & prevBusy & !prevCompleting) | (command === prevCommand),
        "dm_busy_preserves_command"
      )
      DitDahA1Formal.assertActive(
        !(stayActive & !prevHartsReset & !prevBusy & (prevError =/= 0.U(3)) & prevCmdWrite) | (!busy & (error === prevError)),
        "dm_cmderr_nonzero_blocks_new_command"
      )

      // haltsum0 (0x40) reflects exact hart halted bitmask with zero-padded upper bits.
      val expectedHaltsum = ((if harts < 32 then 0.B(32 - harts) ## (0 until harts).reverse.map(n => io.harts(n).mode.asBits).reduce(_ ## _)
        else (0 until harts).reverse.map(n => io.harts(n).mode.asBits).reduce(_ ## _))).asUInt
      DitDahA1Formal.assertActive(
        !(dmiAccess & (dmiAddress === 0x40.U(7))) | (dmiReadData === expectedHaltsum),
        "dm_haltsum0_matches_hart_modes"
      )

      // resethaltreq persistence across hartsReset and haltReq assertion.
      for n <- 0 until harts do
        val prevRhr = RegInit(false.B)
        val prevClr = RegInit(false.B)
        prevRhr := resetHaltReq(n)
        prevClr := clrResetHaltMask(n)
        DitDahA1Formal.assertActive(
          !(stayActive & prevHartsReset & prevRhr & !prevClr) | (resetHaltReq(n) & resetHaltPending(n)),
          s"dm_resethaltreq_persists_hart_$n"
        )
        DitDahA1Formal.assertActive(
          !(active & resetHaltPending(n)) | io.harts(n).haltReq,
          s"dm_resethaltreq_asserts_haltreq_$n"
        )

      // SBA AXI4 VALID/payload stability and error/NOP contracts.
      for (axi, (sbBusy, sbBusyError, sbError, sbBusErr)) <- io.sba.zip(sbaStateOpt) do
        val prevArValid = RegInit(false.B)
        val prevArReady = RegInit(false.B)
        val prevArAddr = RegInit(0.U(parameter.physicalAddressBits))
        val prevArSize = RegInit(0.U(3))
        val prevAwValid = RegInit(false.B)
        val prevAwReady = RegInit(false.B)
        val prevAwAddr = RegInit(0.U(parameter.physicalAddressBits))
        val prevAwSize = RegInit(0.U(3))
        val prevWValid = RegInit(false.B)
        val prevWReady = RegInit(false.B)
        val prevWData = RegInit(0.U(64))
        val prevWStrb = RegInit(0.U(8))
        val prevDmiAccess = RegInit(false.B)
        val prevDmiOp = RegInit(0.U(2))
        val prevSbBusyError = RegInit(false.B)
        val prevSbBusErr = RegInit(false.B)

        prevArValid := axi.ar.valid; prevArReady := axi.ar.ready
        prevArAddr := axi.ar.bits.addr; prevArSize := axi.ar.bits.size
        prevAwValid := axi.aw.valid; prevAwReady := axi.aw.ready
        prevAwAddr := axi.aw.bits.addr; prevAwSize := axi.aw.bits.size
        prevWValid := axi.w.valid; prevWReady := axi.w.ready
        prevWData := axi.w.bits.data; prevWStrb := axi.w.bits.strb
        prevDmiAccess := dmiAccess; prevDmiOp := io.dmi.request.bits.op
        prevSbBusyError := sbBusyError; prevSbBusErr := sbBusErr

        DitDahA1Formal.assertActive(
          !(seen & prevArValid & !prevArReady) | (axi.ar.valid & (axi.ar.bits.addr === prevArAddr) & (axi.ar.bits.size === prevArSize)),
          "dm_sba_ar_valid_stable"
        )
        DitDahA1Formal.assertActive(
          !(seen & prevAwValid & !prevAwReady) | (axi.aw.valid & (axi.aw.bits.addr === prevAwAddr) & (axi.aw.bits.size === prevAwSize)),
          "dm_sba_aw_valid_stable"
        )
        DitDahA1Formal.assertActive(
          !(seen & prevWValid & !prevWReady) | (axi.w.valid & (axi.w.bits.data === prevWData) & (axi.w.bits.strb === prevWStrb) & axi.w.bits.last),
          "dm_sba_w_valid_stable"
        )
        DitDahA1Formal.assertActive(
          !(stayActive & prevDmiAccess & (prevDmiOp === 0.U(2)) & !prevSbBusyError) | !sbBusyError,
          "dm_sba_nop_no_busyerror"
        )
        DitDahA1Formal.assertActive(
          !(stayActive & prevSbBusErr) | (sbError === 2.U(3)),
          "dm_sba_bus_err_not_dropped"
        )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(active & resetHaltPending(0) & !io.hartsReset, "dm_cover_resethaltreq_asserts_halt")
      DitDahA1Formal.coverActive(dmiAccess & (dmiAddress === 0x40.U(7)) & (dmiReadData =/= 0.U(32)), "dm_cover_haltsum0_nonzero")
      DitDahA1Formal.coverActive(blockedAccess & (error === 0.U(3)), "dm_cover_busy_cmderr1")
      io.sba.foreach { axi =>
        DitDahA1Formal.coverActive(!active & (axi.ar.valid | axi.aw.valid), "dm_cover_sba_abort_drains")
      }
