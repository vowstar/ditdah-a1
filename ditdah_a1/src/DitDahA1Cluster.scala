// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1ClusterIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  private val localHarts = math.min(4, parameter.hartCount)
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val clusterId = Flipped(UInt(2))
  val timeTick = Option.when(parameter.localInterruptBase.nonEmpty)(Flipped(Bool()))
  val timeSync = Option.when(parameter.enableCounters && parameter.localInterruptBase.nonEmpty)(Flipped(new TimeSyncBundle))
  val timeValue = Option.when(parameter.enableCounters && parameter.localInterruptBase.isEmpty)(Flipped(UInt(64)))
  val interrupts = Option.when(parameter.enableInterrupts)(Flipped(Vec(localHarts, new InterruptBundle)))
  val debug = Option.when(parameter.enableJtag)(Aligned(Vec(localHarts, new DebugHartPort)))
  val link = Aligned(new CoherentLinkPort(parameter.coherentLinkParameter))
  val status = Aligned(new StatusBundle)
  val activeMshrs = Aligned(UInt(5))

/** Self-contained 4-core Cluster tile: up to 4 cores + private L1 D-caches +
  * 4x4 banked crossbar + 4-bank non-blocking writeback L2 + boundary CoherentLinkSlice.
  */
@generator
object DitDahA1Cluster extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1ClusterIO, DitDahA1SystemProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String =
    val n = math.min(4, parameter.hartCount)
    if n == 4 then "DitDahA1Cluster" else s"DitDahA1Cluster_${n}h"

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect, "DitDahA1Cluster requires clusterInterconnect")
    require(parameter.dCacheBytes != 0 && parameter.dCacheWriteback, "DitDahA1Cluster requires writeback private L1 D-caches")
    val io = summon[Interface[DitDahA1ClusterIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val localHarts = math.min(4, parameter.hartCount)

    // Cluster-local 64-bit mtime shadow counter driven by 1-bit timeTick + rare timeSync
    val clusterTime = Option.when(parameter.enableCounters && parameter.localInterruptBase.nonEmpty) {
      val t = RegInit(0.U(64))
      val sync = io.timeSync.get
      val tick = io.timeTick.get
      val base = sync.writeValid.?(sync.writeData, t)
      when(sync.writeValid | tick) { t := (base + tick.?(1.U(64), 0.U(64))).asBits.bits(63, 0).asUInt }
      t
    }

    val xbar = DitDahA1ClusterCrossbar.instantiate(parameter)
    xbar.io.clock := io.clock
    xbar.io.reset := io.reset
    xbar.io.clusterId := io.clusterId

    val banks = Seq.tabulate(4) { b =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"l2_bank_$b")
      val bank = DitDahA1ClusterL2Bank.instantiate(parameter)
      bank.io.clock := io.clock
      bank.io.reset := io.reset
      bank.io.bankId := b.U(2)
      bank.io.clusterId := io.clusterId
      bank.io.upReq :<>= xbar.io.bankReq(b)
      xbar.io.bankResp(b) :<>= bank.io.upResp
      for h <- 0 until localHarts do xbar.io.bankProbe(b)(h) :<>= bank.io.probe(h)
      xbar.io.bankLink(b) :<>= bank.io.link
      bank
    }

    val slice = DitDahA1CoherentLinkSlice.instantiate(parameter)
    slice.io.clock := io.clock
    slice.io.reset := io.reset
    slice.io.upstream :<>= xbar.io.link
    io.link :<>= slice.io.downstream

    val cores = Seq.tabulate(localHarts) { h =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"core_$h")
      val core = DitDahA1Core.instantiate(parameter)
      val cache =
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"data_cache_$h")
        DitDahA1DataCache.instantiate(parameter)
      core.io.clock := io.clock
      core.io.reset := io.reset
      core.io.hartId := (io.clusterId.asBits ## h.U(2).asBits).asUInt
      core.io.timeValue.foreach(_ := clusterTime.getOrElse(io.timeValue.get))
      io.interrupts.foreach(ints => core.io.interrupts.get :<= ints(h))
      io.debug.foreach { dbg =>
        core.io.debug.get.haltReq := dbg(h).haltReq
        core.io.debug.get.entryPc := dbg(h).entryPc
        core.io.debug.get.exceptionPc := dbg(h).exceptionPc
        dbg(h).mode := core.io.debug.get.mode
      }
      xbar.io.instruction(h) :<>= core.io.instruction
      core.io.fetchLine.foreach(_ := 0.U(512))
      xbar.io.wideMem.foreach(_(h) :<>= core.io.wideMem.get)

      cache.io.clock := io.clock
      cache.io.reset := io.reset
      cache.io.upstream :<>= core.io.data
      cache.io.earlyLoad.foreach(_ :<>= core.io.earlyLoad.get)
      xbar.io.data(h) :<>= cache.io.downstream
      cache.io.probe :<>= xbar.io.probe(h)

      // Zero global MemoryWriteEvent wires: local coherence-driven reservation invalidation!
      core.io.reservation.foreach { res =>
        val watch = cache.io.reservationWatch.get
        watch.address := res.address
        watch.mask := res.mask
        res.begin := xbar.io.reservationBegin.get(h)
        val bankResInv = banks.map[Referable[Bool]](_.io.reservationInvalidate.get(h)).reduce(_ | _)
        val invReg = RegInit(false.B)
        invReg := watch.invalidate | bankResInv
        res.invalidate := invReg
      }
      core
    }

    io.status.trap := cores.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
    io.status.busy := cores.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
    io.status.sleep := cores.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)
    io.activeMshrs := banks.map(b => (0.B(2) ## b.io.activeMshrs.asBits).asUInt).reduce((a, b) => (a + b).asBits.bits(4, 0).asUInt)
