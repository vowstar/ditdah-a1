// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1JtagDtmIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val tck = Flipped(Clock())
  val reset = Flipped(Reset())
  val trstN = Flipped(Bool())
  val tms = Flipped(Bool())
  val tdi = Flipped(Bool())
  val tdo = Aligned(Bool())
  val tdoEnable = Aligned(Bool())
  val dmi = Aligned(new DmiPort)
  val testMode = Option.when(parameter.enableDft)(Flipped(Bool()))
  val scanClock = Option.when(parameter.enableDft)(Flipped(Clock()))
  val jtagIdcode = Option.when(parameter.enableBootStraps)(Flipped(UInt(32)))

@generator
object DitDahA1JtagDtm extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1JtagDtmIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1JtagDtm"
  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.jtagIdcode.nonEmpty, "JTAG transport requires an explicit IDCODE")
    val io = summon[Interface[DitDahA1JtagDtmIO]]
    val testModeBool = io.testMode.getOrElse(false.B)
    val tckPos: Ref[Clock] =
      if parameter.enableDft then
        val m = DitDahA1ClockMux.instantiate(DitDahA1ClockMuxParameter(invertClk0 = false))
        m.io.clk0 := io.tck
        m.io.clk1 := io.scanClock.get
        m.io.sel := io.testMode.get
        m.io.clkOut
      else io.tck
    val tckNegOpt: Option[Ref[Clock]] = Option.when(parameter.enableDft) {
      val m = DitDahA1ClockMux.instantiate(DitDahA1ClockMuxParameter(invertClk0 = true))
      m.io.clk0 := io.tck
      m.io.clk1 := io.scanClock.get
      m.io.sel := io.testMode.get
      m.io.clkOut
    }
    val effectiveTrstReset = !io.trstN & !testModeBool
    val reset = Wire(new DebugReset.Signal)
    reset.value := (io.reset.asBool | effectiveTrstReset).asReset
    val tapReset = DebugReset.release(tckPos, reset.value, io.testMode)
    given ClockScope = ClockScope.posedge(tckPos)
    given ResetScope = ResetScope.asyncActiveHigh(tapReset)
    val state = RegInit(0.U(4))
    val irShift = RegInit(1.B(5))
    val drShift = RegInit(0.B(41))
    val irScope = tckNegOpt.map(ClockScope.posedge).getOrElse(ClockScope.negedge(io.tck))
    val ir = irScope {
      val value = RegInit(1.U(5))
      when(state === 0.U(4)) { value := 1.U(5) }
      when(state === 15.U(4)) { value := irShift.asUInt }
      value
    }
    val transitions = Seq((1, 0), (1, 2), (3, 9), (4, 5), (4, 5), (6, 8), (6, 7), (4, 8),
      (1, 2), (10, 0), (11, 12), (11, 12), (13, 15), (13, 14), (11, 15), (1, 2))
    for ((low, high), index) <- transitions.zipWithIndex do
      when(state === index.U(4)) { state := io.tms.?(high.U(4), low.U(4)) }
    when(state === 10.U(4)) { irShift := 1.B(5) }
    when(state === 11.U(4)) { irShift := io.tdi.asBits ## irShift.bits(4, 1) }
    val sticky = RegInit(0.U(2))
    val waiting = RegInit(false.B)
    val responseData = RegInit(0.U(32))
    val address = RegInit(0.U(7))
    val dtmcs = 0.B(17) ## 1.B(3) ## sticky.asBits ## 7.B(6) ## 1.B(4)
    io.dmi.response.ready := true.B
    val completing = io.dmi.response.valid & waiting
    val completionStatus = (io.dmi.response.bits.status === 1.U(2)).?(2.U(2), io.dmi.response.bits.status)
    val captureStatus = (sticky =/= 0.U(2)).?(sticky, (waiting & !completing).?(3.U(2),
      completing.?(completionStatus, 0.U(2))))
    when(completing) {
      waiting := false.B
      responseData := io.dmi.response.bits.data
      when((sticky === 0.U(2)) & (completionStatus =/= 0.U(2))) { sticky := completionStatus }
    }
    val effectiveIdcode = io.jtagIdcode.map(v => 0.B(9) ## v.asBits.bits(31, 1) ## 1.B(1)).getOrElse(parameter.jtagIdcode.get.B(41))
    when(state === 3.U(4)) {
      drShift := 0.B(41)
      when(ir === 1.U(5)) { drShift := effectiveIdcode }
      when(ir === 16.U(5)) { drShift := 0.B(9) ## dtmcs }
      when(ir === 17.U(5)) {
        drShift := address.asBits ## completing.?(io.dmi.response.bits.data, responseData).asBits ## captureStatus.asBits
        when(captureStatus =/= 0.U(2)) { sticky := captureStatus.asBits.bit(1).?(captureStatus, 2.U(2)) }
      }
    }
    when(state === 4.U(4)) {
      drShift := 0.B(40) ## io.tdi.asBits
      when((ir === 1.U(5)) | (ir === 16.U(5))) { drShift := 0.B(9) ## io.tdi.asBits ## drShift.bits(31, 1) }
      when(ir === 17.U(5)) { drShift := io.tdi.asBits ## drShift.bits(40, 1) }
    }
    val operation = drShift.bits(1, 0).asUInt
    val attempt = (state === 8.U(4)) & (ir === 17.U(5)) & (sticky === 0.U(2)) &
      ((operation === 1.U(2)) | (operation === 2.U(2)))
    io.dmi.request.valid := attempt & !waiting & io.dmi.request.ready
    io.dmi.request.bits.address := drShift.bits(40, 34).asUInt
    io.dmi.request.bits.data := drShift.bits(33, 2).asUInt
    io.dmi.request.bits.op := operation
    when(attempt) {
      when(waiting | !io.dmi.request.ready) { sticky := 3.U(2) }
      when(io.dmi.request.valid) {
        waiting := true.B
        address := drShift.bits(40, 34).asUInt
      }
    }
    when((state === 8.U(4)) & (ir === 16.U(5)) & drShift.bit(16)) { sticky := 0.U(2) }
    when((state === 0.U(4)) | ((state === 8.U(4)) & (ir === 16.U(5)) & drShift.bit(17))) {
      waiting := false.B
      sticky := 0.U(2)
      responseData := 0.U(32)
      address := 0.U(7)
    }
    val (tdo, tdoEnable) = irScope {
      val value = RegInit(false.B)
      val enable = RegInit(false.B)
      value := (state === 11.U(4)).?(irShift.bit(0), (state === 4.U(4)) & drShift.bit(0))
      enable := (state === 4.U(4)) | (state === 11.U(4))
      (value, enable)
    }
    io.tdo := tdo
    io.tdoEnable := tdoEnable

    DitDahA1Formal.assume(parameter):
      DitDahA1Formal.assumeActive(
        !io.dmi.response.valid | (io.dmi.response.bits.status =/= 1.U(2)),
        "jtag_dtm_assume_resp_status_legal"
      )
    DitDahA1Formal.safety(parameter):
      val rawReset = io.reset.asBool | effectiveTrstReset
      DitDahA1Formal.assertActive(rawReset | io.dmi.response.ready, "jtag_dtm_resp_always_ready")
      DitDahA1Formal.assertActive(rawReset | (sticky =/= 1.U(2)), "jtag_dtm_sticky_never_reserved")
      DitDahA1Formal.assertActive(
        rawReset | !io.dmi.request.valid |
          ((state === 8.U(4)) & (ir === 17.U(5)) & (sticky === 0.U(2)) & !waiting & io.dmi.request.ready &
            ((io.dmi.request.bits.op === 1.U(2)) | (io.dmi.request.bits.op === 2.U(2)))),
        "jtag_dtm_req_valid_preconditions"
      )
      DitDahA1Formal.assertActive(
        rawReset | !(attempt & (waiting | !io.dmi.request.ready)) | !io.dmi.request.valid,
        "jtag_dtm_busy_or_stall_blocks_req"
      )
      val prevTlr = RegInit(false.B)
      val prevHardReset = RegInit(false.B)
      val prevDmiReset = RegInit(false.B)
      val prevBusyOverrun = RegInit(false.B)
      val prevReqFire = RegInit(false.B)
      val prevReqAddr = RegInit(0.U(7))
      val hardReset = (state === 8.U(4)) & (ir === 16.U(5)) & drShift.bit(17)
      val dmiReset = (state === 8.U(4)) & (ir === 16.U(5)) & drShift.bit(16)
      prevTlr := state === 0.U(4)
      prevHardReset := hardReset
      prevDmiReset := dmiReset & !hardReset & (state =/= 0.U(4))
      prevBusyOverrun := attempt & (waiting | !io.dmi.request.ready)
      prevReqFire := io.dmi.request.valid
      prevReqAddr := io.dmi.request.bits.address
      DitDahA1Formal.assertActive(
        rawReset | !(prevTlr | prevHardReset) | (!waiting & (sticky === 0.U(2)) & (responseData === 0.U(32)) & (address === 0.U(7))),
        "jtag_dtm_reset_clears_state"
      )
      DitDahA1Formal.assertActive(rawReset | !prevDmiReset | (sticky === 0.U(2)), "jtag_dtm_dmireset_clears_sticky")
      DitDahA1Formal.assertActive(rawReset | !prevBusyOverrun | (sticky === 3.U(2)), "jtag_dtm_overrun_sets_busy_sticky")
      DitDahA1Formal.assertActive(rawReset | !prevReqFire | (waiting & (address === prevReqAddr)), "jtag_dtm_req_sets_waiting_and_addr")
    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.dmi.request.valid & (io.dmi.request.bits.op === 1.U(2)), "jtag_dtm_cover_dmi_read")
      DitDahA1Formal.coverActive(io.dmi.request.valid & (io.dmi.request.bits.op === 2.U(2)), "jtag_dtm_cover_dmi_write")
      DitDahA1Formal.coverActive(completing, "jtag_dtm_cover_dmi_complete")
      DitDahA1Formal.coverActive(sticky === 3.U(2), "jtag_dtm_cover_sticky_busy")
      DitDahA1Formal.coverActive((state === 8.U(4)) & (ir === 16.U(5)) & drShift.bit(16), "jtag_dtm_cover_dmireset")
