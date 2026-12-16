// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DmiRequest extends Bundle:
  val address = Aligned(UInt(7))
  val data = Aligned(UInt(32))
  val op = Aligned(UInt(2))
class DmiResponse extends Bundle:
  val data = Aligned(UInt(32))
  val status = Aligned(UInt(2))
class DmiPort extends Bundle:
  val request = Aligned(new Decoupled(new DmiRequest))
  val response = Flipped(new Decoupled(new DmiResponse))
class JtagPort extends Bundle:
  val tck = Flipped(Clock())
  val trstN = Flipped(Bool())
  val tms = Flipped(Bool())
  val tdi = Flipped(Bool())
  val tdo = Aligned(Bool())
  val tdoEnable = Aligned(Bool())

case class DitDahA1ClockMuxParameter(invertClk0: Boolean = false) extends Parameter
object DitDahA1ClockMuxParameter:
  given upickle.default.ReadWriter[DitDahA1ClockMuxParameter] = upickle.default.macroRW

class DitDahA1ClockMuxLayers(parameter: DitDahA1ClockMuxParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1ClockMuxProbe(parameter: DitDahA1ClockMuxParameter)
    extends DVBundle[DitDahA1ClockMuxParameter, DitDahA1ClockMuxLayers](parameter)

class DitDahA1ClockMuxIO(parameter: DitDahA1ClockMuxParameter) extends HWBundle(parameter):
  val clk0 = Flipped(Clock())
  val clk1 = Flipped(Clock())
  val sel = Flipped(Bool())
  val clkOut = Aligned(Clock())

case class DitDahA1ClockMuxVerilogParameter(INVERT_CLK0: Int) extends VerilogParameter

@generator
object DitDahA1ClockMux
    extends VerilogWrapper[
      DitDahA1ClockMuxParameter,
      DitDahA1ClockMuxLayers,
      DitDahA1ClockMuxIO,
      DitDahA1ClockMuxProbe,
      DitDahA1ClockMuxVerilogParameter
    ]:
  def verilogModuleName(parameter: DitDahA1ClockMuxParameter) = "DitDahA1ClockMux"
  def verilogParameter(parameter: DitDahA1ClockMuxParameter) =
    DitDahA1ClockMuxVerilogParameter(if parameter.invertClk0 then 1 else 0)

private[a1] object DebugReset:
  class Signal extends Bundle:
    val value = Aligned(Reset())
  def release(
    clock: Ref[Clock],
    reset: Ref[Reset],
    testMode: Option[Referable[Bool]] = None
  )(using Arena, Context, Block, InstanceContext) =
    given ClockScope = ClockScope.posedge(clock)
    given ResetScope = ResetScope.asyncActiveHigh(reset)
    val meta = RegInit(true.B)
    val held = RegInit(true.B)
    meta := false.B
    held := meta
    val released = Wire(new Signal)
    released.value := testMode.map(tm => tm.?(reset.asBool, held)).getOrElse(held).asReset
    released.value
