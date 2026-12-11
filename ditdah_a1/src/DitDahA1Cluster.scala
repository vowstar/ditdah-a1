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
  val supervisorExternal = Option.when(parameter.enableSupervisorExternalInterrupt)(Flipped(Vec(localHarts, Bool())))
  val setSupervisorSoftware = Option.when(parameter.enableAclintSswi)(Flipped(Vec(localHarts, Bool())))
  val resetVector = Option.when(parameter.enableExternalResetVector)(Flipped(Vec(localHarts, UInt(64))))
  val debug = Option.when(parameter.enableJtag)(Aligned(Vec(localHarts, new DebugHartPort)))
  val hwTrace = Option.when(parameter.enableHwTrace)(Aligned(Vec(localHarts, new HwTracePort)))
  val link = Option.when(!(parameter.clusterCount == 1 && parameter.axiMemPorts > 1))(
    Aligned(new CoherentLinkPort(parameter.coherentLinkParameter)))
  val memLinks = Option.when(parameter.clusterCount == 1 && parameter.axiMemPorts > 1)(
    Aligned(Vec(parameter.axiMemPorts, new CoherentLinkPort(parameter.coherentLinkParameter))))
  val status = Aligned(new StatusBundle)
  val hartSleep = Option.when(parameter.enableHartStatusPins)(Aligned(Vec(localHarts, Bool())))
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

    if parameter.clusterCount == 1 && parameter.axiMemPorts > 1 then
      val lp = parameter.coherentLinkParameter
      xbar.io.link.req.ready := false.B
      xbar.io.link.snp.valid := false.B
      xbar.io.link.snp.bits.opcode := 0.U(3); xbar.io.link.snp.bits.addr := 0.U(64)
      xbar.io.link.snp.bits.txnId := 0.U(lp.txnIdBits); xbar.io.link.snp.bits.srcId := 0.U(lp.nodeIdBits)
      xbar.io.link.snp.bits.dstId := 0.U(lp.nodeIdBits); xbar.io.link.snp.bits.fwdId := 0.U(lp.nodeIdBits)
      xbar.io.link.snp.bits.retToSrc := false.B; xbar.io.link.snp.bits.invalidate := false.B
      xbar.io.link.rspOut.ready := true.B
      xbar.io.link.rspIn.valid := false.B
      xbar.io.link.rspIn.bits.opcode := 0.U(3); xbar.io.link.rspIn.bits.txnId := 0.U(lp.txnIdBits)
      xbar.io.link.rspIn.bits.srcId := 0.U(lp.nodeIdBits); xbar.io.link.rspIn.bits.dstId := 0.U(lp.nodeIdBits)
      xbar.io.link.rspIn.bits.fault := false.B; xbar.io.link.rspIn.bits.exclusiveOk := false.B; xbar.io.link.rspIn.bits.dirty := false.B
      xbar.io.link.datOut.ready := true.B
      xbar.io.link.datIn.valid := false.B
      xbar.io.link.datIn.bits.opcode := 0.U(3); xbar.io.link.datIn.bits.txnId := 0.U(lp.txnIdBits)
      xbar.io.link.datIn.bits.srcId := 0.U(lp.nodeIdBits); xbar.io.link.datIn.bits.dstId := 0.U(lp.nodeIdBits)
      xbar.io.link.datIn.bits.beat := 0.U(lp.beatBits); xbar.io.link.datIn.bits.last := true.B
      xbar.io.link.datIn.bits.data := 0.U(lp.dataBits); xbar.io.link.datIn.bits.mask := 0.U(lp.dataBytes)
      xbar.io.link.datIn.bits.dirty := false.B; xbar.io.link.datIn.bits.fault := false.B; xbar.io.link.datIn.bits.exclusiveOk := false.B
      for p <- 0 until parameter.axiMemPorts do
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"link_slice_$p")
        val sl = DitDahA1CoherentLinkSlice.instantiate(parameter)
        sl.io.clock := io.clock
        sl.io.reset := io.reset
        sl.io.upstream :<>= xbar.io.memLinks.get(p)
        io.memLinks.get(p) :<>= sl.io.downstream
    else
      val slice = DitDahA1CoherentLinkSlice.instantiate(parameter)
      slice.io.clock := io.clock
      slice.io.reset := io.reset
      slice.io.upstream :<>= xbar.io.link
      io.link.get :<>= slice.io.downstream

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
      io.supervisorExternal.foreach(seip => core.io.supervisorExternal.get := seip(h))
      io.setSupervisorSoftware.foreach(sswi => core.io.setSupervisorSoftware.get := sswi(h))
      io.resetVector.foreach(rv => core.io.resetVector.get := rv(h))
      io.hartSleep.foreach(hs => hs(h) := core.io.status.sleep)
      io.debug.foreach { dbg =>
        core.io.debug.get.haltReq := dbg(h).haltReq
        core.io.debug.get.entryPc := dbg(h).entryPc
        core.io.debug.get.exceptionPc := dbg(h).exceptionPc
        dbg(h).mode := core.io.debug.get.mode
      }
      io.hwTrace.foreach(_(h) :<>= core.io.hwTrace.get)
      xbar.io.instruction(h) :<>= core.io.instruction
      core.io.fetchLine.foreach(_ := 0.U(512))
      xbar.io.wideMem.foreach(_(h) :<>= core.io.wideMem.get)

      cache.io.clock := io.clock
      cache.io.reset := io.reset
      cache.io.upstream :<>= core.io.data
      cache.io.earlyLoad.foreach(_ :<>= core.io.earlyLoad.get)
      core.io.snoopAlert.foreach(_ :<= cache.io.snoopAlert.get)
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
