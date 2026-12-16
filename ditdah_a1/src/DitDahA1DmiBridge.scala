// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1DmiBridgeIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val tck = Flipped(Clock())
  val reset = Flipped(Reset())
  val upstream = Flipped(new DmiPort)
  val downstream = Aligned(new DmiPort)
  val testMode = Option.when(parameter.enableDft)(Flipped(Bool()))
  val wake = Option.when(parameter.enableAlwaysOnClock)(Aligned(Bool()))

@generator
object DitDahA1DmiBridge extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1DmiBridgeIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1DmiBridge"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1DmiBridgeIO]]
    val tckEff: Ref[Clock] =
      if parameter.enableDft then
        val m = DitDahA1ClockMux.instantiate(DitDahA1ClockMuxParameter(invertClk0 = false))
        m.io.clk0 := io.tck
        m.io.clk1 := io.clock
        m.io.sel := io.testMode.get
        m.io.clkOut
      else io.tck
    val tapReset = DebugReset.release(tckEff, io.reset, io.testMode)
    val systemReset = DebugReset.release(io.clock, io.reset, io.testMode)
    val acknowledged = Wire(Bool())
    val responsePayload = Wire(Bits(34))
    val (requestToggle, requestPayload) = ClockScope.posedge(tckEff) {
      ResetScope.asyncActiveHigh(tapReset) {
        val toggle = RegInit(false.B)
        val payload = RegInit(0.B(41))
        val busy = RegInit(false.B)
        val ackMeta = RegInit(false.B)
        val ackSync = RegInit(false.B)
        ackMeta := acknowledged
        ackSync := ackMeta
        io.upstream.request.ready := !busy & !tapReset.asBool
        io.upstream.response.valid := busy & (ackSync === toggle)
        io.upstream.response.bits.data := responsePayload.bits(33, 2).asUInt
        io.upstream.response.bits.status := responsePayload.bits(1, 0).asUInt
        when(io.upstream.request.valid & io.upstream.request.ready) {
          payload := io.upstream.request.bits.address.asBits ## io.upstream.request.bits.data.asBits ## io.upstream.request.bits.op.asBits
          toggle := !toggle
          busy := true.B
        }
        when(io.upstream.response.valid & io.upstream.response.ready) { busy := false.B }
        DitDahA1Formal.assume(parameter):
          val prevUpStall = RegInit(false.B)
          prevUpStall := io.upstream.request.valid & !io.upstream.request.ready
          DitDahA1Formal.assumeActive(!prevUpStall | io.upstream.request.valid, "dmi_bridge_assume_up_req_stable")
        DitDahA1Formal.safety(parameter):
          DitDahA1Formal.assertActive(io.upstream.request.ready === (!busy & !tapReset.asBool), "dmi_bridge_up_ready_exact")
          DitDahA1Formal.assertActive(io.upstream.response.valid === (busy & (ackSync === toggle)), "dmi_bridge_up_resp_valid_exact")
          DitDahA1Formal.assertActive(!(busy & io.upstream.request.ready), "dmi_bridge_no_req_while_busy")
          DitDahA1Formal.assertActive(!(!busy & io.upstream.response.valid), "dmi_bridge_no_resp_when_idle")
          val prevBusyHold = RegInit(false.B)
          val prevPayload = RegInit(0.B(41))
          val prevToggle = RegInit(false.B)
          prevBusyHold := busy & !(io.upstream.response.valid & io.upstream.response.ready)
          prevPayload := payload
          prevToggle := toggle
          DitDahA1Formal.assertActive(
            !prevBusyHold | (busy & (payload === prevPayload) & (toggle === prevToggle)),
            "dmi_bridge_cdc_payload_stable_while_busy"
          )
        DitDahA1Formal.cover(parameter):
          DitDahA1Formal.coverActive(io.upstream.request.valid & io.upstream.request.ready, "dmi_bridge_cover_up_req_fire")
          DitDahA1Formal.coverActive(io.upstream.response.valid & io.upstream.response.ready, "dmi_bridge_cover_up_resp_fire")
        (toggle, payload)
      }
    }
    ClockScope.posedge(io.clock) {
      ResetScope.asyncActiveHigh(systemReset) {
        val requestMeta = RegInit(false.B)
        val requestSync = RegInit(false.B)
        val ack = RegInit(false.B)
        val response = RegInit(0.B(34))
        val waiting = RegInit(false.B)
        requestMeta := requestToggle
        requestSync := requestMeta
        acknowledged := ack
        responsePayload := response
        io.downstream.request.valid := (requestSync =/= ack) & !waiting
        io.wake.foreach(_ := (requestSync =/= ack) | waiting)
        io.downstream.request.bits.address := requestPayload.bits(40, 34).asUInt
        io.downstream.request.bits.data := requestPayload.bits(33, 2).asUInt
        io.downstream.request.bits.op := requestPayload.bits(1, 0).asUInt
        val accepted = io.downstream.request.valid & io.downstream.request.ready
        io.downstream.response.ready := waiting | accepted
        when(accepted) { waiting := true.B }
        when(io.downstream.response.valid & io.downstream.response.ready) {
          response := io.downstream.response.bits.data.asBits ## io.downstream.response.bits.status.asBits
          ack := requestSync
          waiting := false.B
        }
        DitDahA1Formal.assume(parameter):
          DitDahA1Formal.assumeActive(
            !io.downstream.response.valid | waiting | accepted,
            "dmi_bridge_assume_down_resp_only_when_active"
          )
        DitDahA1Formal.safety(parameter):
          DitDahA1Formal.assertActive(
            io.downstream.request.valid === ((requestSync =/= ack) & !waiting),
            "dmi_bridge_down_req_valid_exact"
          )
          DitDahA1Formal.assertActive(
            io.downstream.response.ready === (waiting | accepted),
            "dmi_bridge_down_resp_ready_exact"
          )
          DitDahA1Formal.assertActive(
            !(waiting & io.downstream.request.valid),
            "dmi_bridge_no_down_req_while_waiting"
          )
        DitDahA1Formal.cover(parameter):
          DitDahA1Formal.coverActive(io.downstream.request.valid & io.downstream.request.ready, "dmi_bridge_cover_down_req_fire")
          DitDahA1Formal.coverActive(io.downstream.response.valid & io.downstream.response.ready, "dmi_bridge_cover_down_resp_fire")
      }
    }
