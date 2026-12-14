// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.{ClockBundle, PulseBundle, ResetBundle}
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import upickle.default.ReadWriter

case class DitDahA1SynthekeClkDistParameter(
  frequencyHz: Long = 40000000L,
  enableStress: Boolean = false
) extends Parameter derives ReadWriter:
  require(frequencyHz > 0L)

class DitDahA1SynthekeClkDistLayers(parameter: DitDahA1SynthekeClkDistParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1SynthekeClkDistProbe(parameter: DitDahA1SynthekeClkDistParameter)
    extends DVBundle[DitDahA1SynthekeClkDistParameter, DitDahA1SynthekeClkDistLayers](parameter)

class DitDahA1SynthekeClkDistIO(parameter: DitDahA1SynthekeClkDistParameter) extends HWBundle(parameter):
  val in = Flipped(new ClockBundle)
  val cpu = Aligned(new ClockBundle)
  val router = Aligned(new ClockBundle)
  val uart = Aligned(new ClockBundle)
  val plic = Aligned(new ClockBundle)
  val timebase = Aligned(new ClockBundle)
  val stress = Option.when(parameter.enableStress)(Aligned(new ClockBundle))

@generator
object DitDahA1SynthekeClkDist
    extends Generator[
      DitDahA1SynthekeClkDistParameter,
      DitDahA1SynthekeClkDistLayers,
      DitDahA1SynthekeClkDistIO,
      DitDahA1SynthekeClkDistProbe
    ]:
  override def moduleName(parameter: DitDahA1SynthekeClkDistParameter): String = "DitDahA1SynthekeClkDist"

  def architecture(parameter: DitDahA1SynthekeClkDistParameter) =
    val io = summon[Interface[DitDahA1SynthekeClkDistIO]]
    io.cpu :<= io.in
    io.router :<= io.in
    io.uart :<= io.in
    io.plic :<= io.in
    io.timebase :<= io.in
    io.stress.foreach(_ :<= io.in)

case class DitDahA1SynthekeRstDistParameter(
  activeHigh: Boolean = true,
  synchronous: Boolean = true,
  enableStress: Boolean = false
) extends Parameter derives ReadWriter

class DitDahA1SynthekeRstDistLayers(parameter: DitDahA1SynthekeRstDistParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1SynthekeRstDistProbe(parameter: DitDahA1SynthekeRstDistParameter)
    extends DVBundle[DitDahA1SynthekeRstDistParameter, DitDahA1SynthekeRstDistLayers](parameter)

class DitDahA1SynthekeRstDistIO(parameter: DitDahA1SynthekeRstDistParameter) extends HWBundle(parameter):
  val in = Flipped(new ResetBundle)
  val cpu = Aligned(new ResetBundle)
  val router = Aligned(new ResetBundle)
  val uart = Aligned(new ResetBundle)
  val plic = Aligned(new ResetBundle)
  val timebase = Aligned(new ResetBundle)
  val stress = Option.when(parameter.enableStress)(Aligned(new ResetBundle))

@generator
object DitDahA1SynthekeRstDist
    extends Generator[
      DitDahA1SynthekeRstDistParameter,
      DitDahA1SynthekeRstDistLayers,
      DitDahA1SynthekeRstDistIO,
      DitDahA1SynthekeRstDistProbe
    ]:
  override def moduleName(parameter: DitDahA1SynthekeRstDistParameter): String = "DitDahA1SynthekeRstDist"

  def architecture(parameter: DitDahA1SynthekeRstDistParameter) =
    val io = summon[Interface[DitDahA1SynthekeRstDistIO]]
    io.cpu :<= io.in
    io.router :<= io.in
    io.uart :<= io.in
    io.plic :<= io.in
    io.timebase :<= io.in
    io.stress.foreach(_ :<= io.in)

case class DitDahA1TimebaseDividerParameter(
  clockHz: Long = 40000000L,
  targetHz: Long = 1000000L
) extends Parameter derives ReadWriter:
  require(clockHz > 0L && targetHz > 0L && clockHz >= targetHz)
  require(clockHz / targetHz <= Int.MaxValue.toLong, s"timebase divider overflow: $clockHz / $targetHz")
  def divisor: Int = math.max(1L, clockHz / targetHz).toInt

class DitDahA1TimebaseDividerLayers(parameter: DitDahA1TimebaseDividerParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1TimebaseDividerProbe(parameter: DitDahA1TimebaseDividerParameter)
    extends DVBundle[DitDahA1TimebaseDividerParameter, DitDahA1TimebaseDividerLayers](parameter)

class DitDahA1TimebaseDividerIO(parameter: DitDahA1TimebaseDividerParameter) extends HWBundle(parameter):
  val clock = Flipped(new ClockBundle)
  val reset = Flipped(new ResetBundle)
  val pulse = Aligned(new PulseBundle)

@generator
object DitDahA1TimebaseDivider
    extends Generator[
      DitDahA1TimebaseDividerParameter,
      DitDahA1TimebaseDividerLayers,
      DitDahA1TimebaseDividerIO,
      DitDahA1TimebaseDividerProbe
    ]:
  override def moduleName(parameter: DitDahA1TimebaseDividerParameter): String = "DitDahA1TimebaseDivider"

  def architecture(parameter: DitDahA1TimebaseDividerParameter) =
    val io = summon[Interface[DitDahA1TimebaseDividerIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val div = parameter.divisor
    if div <= 1 then
      io.pulse.tick := true.B
    else
      val divW = math.max(1, 32 - Integer.numberOfLeadingZeros(div - 1))
      val cnt = RegInit(0.U(divW))
      val tick = RegInit(false.B)
      when(cnt === (div - 1).U(divW)) {
        cnt := 0.U(divW)
        tick := true.B
      }.otherwise {
        cnt := (cnt + 1.U(divW)).asBits.bits(divW - 1, 0).asUInt
        tick := false.B
      }
      io.pulse.tick := tick
