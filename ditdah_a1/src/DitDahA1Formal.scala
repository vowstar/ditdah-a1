// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.ltltpe.*
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Dual-engine formal SVA helpers emitted into the top-level Formal layer. */
object DitDahA1Formal:
  def safety(parameter: DitDahA1Parameter)(
    body: (Arena, Context, Block, LayerTree, Seq[LayerTree], sourcecode.File, sourcecode.Line) ?=> Unit
  )(using Arena, Context, Block, Seq[LayerTree], sourcecode.File, sourcecode.Line): Unit =
    if parameter.enableFormalLayers then
      layer("Formal"):
        layer("Safety"):
          body

  def assume(parameter: DitDahA1Parameter)(
    body: (Arena, Context, Block, LayerTree, Seq[LayerTree], sourcecode.File, sourcecode.Line) ?=> Unit
  )(using Arena, Context, Block, Seq[LayerTree], sourcecode.File, sourcecode.Line): Unit =
    if parameter.enableFormalLayers then
      layer("Formal"):
        layer("Assume"):
          body

  def liveness(parameter: DitDahA1Parameter)(
    body: (Arena, Context, Block, LayerTree, Seq[LayerTree], sourcecode.File, sourcecode.Line) ?=> Unit
  )(using Arena, Context, Block, Seq[LayerTree], sourcecode.File, sourcecode.Line): Unit =
    if parameter.enableFormalLayers then
      layer("Formal"):
        layer("Liveness"):
          body

  def cover(parameter: DitDahA1Parameter)(
    body: (Arena, Context, Block, LayerTree, Seq[LayerTree], sourcecode.File, sourcecode.Line) ?=> Unit
  )(using Arena, Context, Block, Seq[LayerTree], sourcecode.File, sourcecode.Line): Unit =
    if parameter.enableFormalLayers then
      layer("Formal"):
        layer("Cover"):
          body

  def assertActive(pred: Referable[Bool], label: String)(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    given ClockEvent = posedge(summon[ClockScope].clock)
    Assert((summon[ResetScope].reset.asBool | pred).S, label)

  def assumeActive(pred: Referable[Bool], label: String)(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    given ClockEvent = posedge(summon[ClockScope].clock)
    Assume((summon[ResetScope].reset.asBool | pred).S, label)

  def coverActive(pred: Referable[Bool], label: String)(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    given ClockEvent = posedge(summon[ClockScope].clock)
    Cover((!summon[ResetScope].reset.asBool & pred).S, label)

  def assertEventually(trigger: Referable[Bool], response: Referable[Bool], label: String)(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    given ClockEvent = posedge(summon[ClockScope].clock)
    Assert((trigger.S |-> eventually(response.S)), !summon[ResetScope].reset.asBool, label)

  def assertDecoupledStable(
    valid: Referable[Bool],
    ready: Referable[Bool],
    payload: Referable[Bits],
    width: Int,
    label: String
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val stalled = RegInit(false.B)
    val heldPayload = Reg(Bits(width))
    stalled := valid & !ready
    when(valid & !ready) { heldPayload := payload }
    assertActive(!stalled | (valid & (payload === heldPayload)), label)

  def assumeDecoupledStable(
    valid: Referable[Bool],
    ready: Referable[Bool],
    payload: Referable[Bits],
    width: Int,
    label: String
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val stalled = RegInit(false.B)
    val heldPayload = Reg(Bits(width))
    stalled := valid & !ready
    when(valid & !ready) { heldPayload := payload }
    assumeActive(!stalled | (valid & (payload === heldPayload)), label)

  def assumeConst(
    signal: Referable[Bits],
    width: Int,
    label: String
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val seen = RegInit(false.B)
    val prev = Reg(Bits(width))
    seen := true.B
    prev := signal
    assumeActive(!seen | (signal === prev), label)
