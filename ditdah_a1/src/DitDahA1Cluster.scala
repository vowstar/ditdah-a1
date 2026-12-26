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
  val clkAlwaysOn = Option.when(parameter.enableAlwaysOnClock)(Flipped(Clock()))
  val reset = Flipped(Reset())
  val clusterId = Flipped(UInt(2))
  val clusterIdStrap = Option.when(parameter.enableBootStraps)(Flipped(UInt(8)))
  val hartIdBase = Option.when(parameter.enableBootStraps)(Flipped(UInt(10)))
  val rnmiVector = Option.when(parameter.enableBootStraps && parameter.enableSmrnmi)(Flipped(UInt(64)))
  val mimpid = Option.when(parameter.enableBootStraps)(Flipped(UInt(32)))
  val timeTick = Option.when(parameter.localInterruptBase.nonEmpty)(Flipped(Bool()))
  val timeSync = Option.when(parameter.enableCounters && parameter.localInterruptBase.nonEmpty)(Flipped(new TimeSyncBundle))
  val timeValue = Option.when(parameter.enableCounters && parameter.localInterruptBase.isEmpty)(Flipped(UInt(64)))
  val interrupts = Option.when(parameter.enableInterrupts)(Flipped(Vec(localHarts, new InterruptBundle)))
  val supervisorExternal = Option.when(parameter.enableSupervisorExternalInterrupt)(Flipped(Vec(localHarts, Bool())))
  val setSupervisorSoftware = Option.when(parameter.enableAclintSswi)(Flipped(Vec(localHarts, Bool())))
  val resetVector = Option.when(parameter.enableExternalResetVector)(Flipped(Vec(localHarts, UInt(64))))
  val rnmi = Option.when(parameter.enableSmrnmi)(Flipped(Vec(localHarts, new RnmiPort)))
  val hartReset = Option.when(parameter.enablePerHartReset)(Flipped(Vec(localHarts, Bool())))
  val hartResetActive = Option.when(parameter.enablePerHartReset)(Aligned(Vec(localHarts, Bool())))
  val debug = Option.when(parameter.enableJtag)(Aligned(Vec(localHarts, new DebugHartPort(parameter.enableBootStraps))))
  val hwTrace = Option.when(parameter.enableHwTrace)(Aligned(Vec(localHarts, new HwTracePort)))
  val link = Option.when(!(parameter.clusterCount == 1 && parameter.axiMemPorts > 1))(
    Aligned(new CoherentLinkPort(parameter.coherentLinkParameter)))
  val memLinks = Option.when(parameter.clusterCount == 1 && parameter.axiMemPorts > 1)(
    Aligned(Vec(parameter.axiMemPorts, new CoherentLinkPort(parameter.coherentLinkParameter))))
  val status = Aligned(new StatusBundle)
  val hartSleep = Option.when(parameter.enableHartStatusPins)(Aligned(Vec(localHarts, Bool())))
  val sstcWake = Option.when(parameter.enableSstc && parameter.enablePowerControl)(Aligned(Bool()))
  val criticalErr = Option.when(parameter.enableCoreStatus)(Aligned(Bool()))
  val activeMshrs = Aligned(UInt(5))
  val fabricIdle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))
  val l2FlushReq = Option.when(parameter.enablePowerControl)(Flipped(Bool()))
  val l2FlushDone = Option.when(parameter.enablePowerControl)(Aligned(Bool()))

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
      ClockScope.posedge(io.clkAlwaysOn.getOrElse(io.clock)) {
        val t = RegInit(0.U(64))
        val sync = io.timeSync.get
        val tick = io.timeTick.get
        val base = sync.writeValid.?(sync.writeData, t)
        when(sync.writeValid | tick) { t := (base + tick.?(1.U(64), 0.U(64))).asBits.bits(63, 0).asUInt }
        t
      }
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
      bank.io.flushReq.foreach(_ := io.l2FlushReq.get)
      bank.io.upReq :<>= xbar.io.bankReq(b)
      xbar.io.bankResp(b) :<>= bank.io.upResp
      for h <- 0 until localHarts do xbar.io.bankProbe(b)(h) :<>= bank.io.probe(h)
      xbar.io.bankLink(b) :<>= bank.io.link
      bank
    }

    val slices = if parameter.clusterCount == 1 && parameter.axiMemPorts > 1 then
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
      Seq.tabulate(parameter.axiMemPorts) { p =>
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"link_slice_$p")
        val sl = DitDahA1CoherentLinkSlice.instantiate(parameter)
        sl.io.clock := io.clock
        sl.io.reset := io.reset
        sl.io.upstream :<>= xbar.io.memLinks.get(p)
        io.memLinks.get(p) :<>= sl.io.downstream
        sl
      }
    else
      val slice = DitDahA1CoherentLinkSlice.instantiate(parameter)
      slice.io.clock := io.clock
      slice.io.reset := io.reset
      slice.io.upstream :<>= xbar.io.link
      io.link.get :<>= slice.io.downstream
      Seq(slice)

    val corePairs = Seq.tabulate(localHarts) { h =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"core_$h")
      val core = DitDahA1Core.instantiate(parameter)
      val cache =
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"data_cache_$h")
        DitDahA1DataCache.instantiate(parameter)
      val fence = Option.when(parameter.enablePerHartReset) {
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"reset_fence_$h")
        val f = DitDahA1HartResetFence.instantiate(parameter)
        f.io.clock := io.clock
        f.io.reset := io.reset
        f.io.hartResetReq := io.hartReset.get(h)
        f
      }
      core.io.clock := io.clock
      if parameter.enablePerHartReset then
        val hartRst = Wire(new DebugReset.Signal)
        hartRst.value := (io.reset.asBool | fence.get.io.coreResetOut).asReset
        core.io.reset := hartRst.value
        io.hartResetActive.foreach(_(h) := fence.get.io.coreResetOut)
      else core.io.reset := io.reset
      if parameter.enableBootStraps then
        val localOffset = (0.B(6) ## io.clusterId.asBits ## h.U(2).asBits).asUInt
        val sumHart = (io.hartIdBase.get + localOffset).asBits.bits(9, 0)
        core.io.hartId := (io.clusterIdStrap.get.asBits ## sumHart).asUInt
      else
        core.io.hartId := (io.clusterId.asBits ## h.U(2).asBits).asUInt
      core.io.timeValue.foreach(_ := clusterTime.getOrElse(io.timeValue.get))
      io.interrupts.foreach(ints => core.io.interrupts.get :<= ints(h))
      io.rnmi.foreach(r => core.io.rnmi.get :<= r(h))
      core.io.rnmiVector.foreach(_ := io.rnmiVector.get)
      core.io.mimpid.foreach(_ := io.mimpid.get)
      io.supervisorExternal.foreach(seip => core.io.supervisorExternal.get := seip(h))
      io.setSupervisorSoftware.foreach(sswi => core.io.setSupervisorSoftware.get := sswi(h))
      io.resetVector.foreach(rv => core.io.resetVector.get := rv(h))
      io.hartSleep.foreach(hs => hs(h) := core.io.status.sleep)
      io.debug.foreach { dbg =>
        core.io.debug.get.haltReq := dbg(h).haltReq
        core.io.debug.get.resetHaltCause.foreach(_ := dbg(h).resetHaltCause.get)
        core.io.debug.get.entryPc := dbg(h).entryPc
        core.io.debug.get.exceptionPc := dbg(h).exceptionPc
        dbg(h).mode := core.io.debug.get.mode
        dbg(h).haltedByReq := core.io.debug.get.haltedByReq
      }
      io.hwTrace.foreach(_(h) :<>= core.io.hwTrace.get)
      core.io.fetchLine.foreach(_ := 0.U(512))

      cache.io.clock := io.clock
      cache.io.reset := io.reset
      fence match
        case Some(f) =>
          f.io.upInst :<>= core.io.instruction
          xbar.io.instruction(h) :<>= f.io.downInst
          f.io.upData :<>= core.io.data
          cache.io.upstream :<>= f.io.downData
          f.io.upWide.foreach(_ :<>= core.io.wideMem.get)
          xbar.io.wideMem.foreach(_(h) :<>= f.io.downWide.get)
          cache.io.earlyLoad.foreach { ce =>
            val ue = core.io.earlyLoad.get
            ce.reqValid := !f.io.coreResetOut & ue.reqValid
            ce.reqAddr := ue.reqAddr
            ue.reqReady := !f.io.coreResetOut & ce.reqReady
            ue.respValid := !f.io.coreResetOut & ce.respValid
            ue.respWordValid := ce.respWordValid
            ue.respTag := ce.respTag
            ue.respData := ce.respData
          }
          cache.io.viptHint.foreach { vh =>
            val uh = core.io.viptHint.get
            vh.valid := !f.io.coreResetOut & uh.valid
            vh.word := uh.word
          }
        case None =>
          xbar.io.instruction(h) :<>= core.io.instruction
          xbar.io.wideMem.foreach(_(h) :<>= core.io.wideMem.get)
          cache.io.upstream :<>= core.io.data
          cache.io.earlyLoad.foreach(_ :<>= core.io.earlyLoad.get)
          cache.io.viptHint.foreach(_ :<= core.io.viptHint.get)
      core.io.dCacheMiss.foreach(_ := cache.io.miss.get)
      core.io.snoopAlert.foreach(_ :<= cache.io.snoopAlert.get)
      core.io.viptMiss.foreach(_ := cache.io.viptMiss.get)
      xbar.io.data(h) :<>= cache.io.downstream
      cache.io.probe :<>= xbar.io.probe(h)

      core.io.reservation.foreach { res =>
        val watch = cache.io.reservationWatch.get
        watch.address := res.address
        watch.mask := res.mask
        val begin = xbar.io.reservationBegin.get(h)
        res.begin := begin
        val reservedBank = RegInit(0.B(4))
        val lrBanks = banks.reverse.map { bank =>
          val rsp = bank.io.upResp
          (rsp.valid & rsp.ready & rsp.bits.reservationBegin.get & (rsp.bits.hartId === h.U(2))).asBits
        }.reduce(_ ## _)
        val invalidations = banks.reverse.map(_.io.reservationInvalidate.get(h).asBits).reduce(_ ## _)
        val bankInvalidate = (reservedBank & invalidations) =/= 0.B(4)
        when(begin) { reservedBank := lrBanks }
          .otherwise { when(watch.invalidate | bankInvalidate) { reservedBank := 0.B(4) } }
        val watchInvReg = RegInit(false.B)
        val bankInvReg = RegInit(false.B)
        watchInvReg := watch.invalidate & !begin
        bankInvReg := bankInvalidate & !begin
        res.invalidate := (watchInvReg | bankInvReg) & !begin
        fence.foreach { f =>
          when(f.io.coreResetOut) { reservedBank := 0.B(4); watchInvReg := false.B; bankInvReg := false.B }
        }
      }
      (core, cache)
    }
    val cores = corePairs.map(_._1)
    val caches = corePairs.map(_._2)

    val counts = banks.map(b => (0.B(2) ## b.io.activeMshrs.asBits).asUInt)
    io.status.trap := cores.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
    io.status.busy := cores.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
    io.status.sleep := cores.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)
    io.sstcWake.foreach(_ := cores.map[Referable[Bool]](_.io.sstcWake.get).reduce(_ | _))
    io.criticalErr.foreach(_ := cores.map[Referable[Bool]](_.io.criticalErr.get).reduce(_ | _))
    io.activeMshrs := balancedReduce(counts)((a, b) => (a + b).asBits.bits(4, 0).asUInt)
    io.fabricIdle.foreach { fi =>
      val cachesIdle = balancedReduce(caches.map[Referable[Bool]](_.io.idle.get))(_ & _)
      val banksIdle = balancedReduce(banks.map[Referable[Bool]](_.io.idle.get))(_ & _)
      val slicesIdle = balancedReduce(slices.map[Referable[Bool]](_.io.idle.get))(_ & _)
      fi := (xbar.io.idle.get & cachesIdle) & (banksIdle & slicesIdle)
    }
    io.l2FlushDone.foreach { fd =>
      fd := balancedReduce(banks.map[Referable[Bool]](_.io.flushDone.get))(_ & _)
    }
