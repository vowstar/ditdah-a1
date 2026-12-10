// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1ClusterRingIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val timeTick = Option.when(parameter.localInterruptBase.nonEmpty)(Flipped(Bool()))
  val timeSync = Option.when(parameter.enableCounters && parameter.localInterruptBase.nonEmpty)(Flipped(new TimeSyncBundle))
  val timeValue = Option.when(parameter.enableCounters && parameter.localInterruptBase.isEmpty)(Flipped(UInt(64)))
  val interrupts = Option.when(parameter.enableInterrupts)(Flipped(Vec(parameter.hartCount, new InterruptBundle)))
  val debug = Option.when(parameter.enableJtag)(Aligned(Vec(parameter.hartCount, new DebugHartPort)))
  val mem = Aligned(new CoherentLinkPort(parameter.coherentLinkParameter))
  val status = Aligned(new StatusBundle)
  val activeMshrs = Aligned(UInt(7))

/** Multi-cluster hierarchical interconnect:
  * - 5..8 harts (clusterCount == 2): 2 clusters + 2 Home Nodes connected via 1-hop registered CoherentLinkSlice.
  * - 9..16 harts (clusterCount == 3..4): up to 4 clusters + 4 Home Nodes on a 2x2 planar C4 XY ring (max 2 hops).
  */
@generator
object DitDahA1ClusterRing extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1ClusterRingIO, DitDahA1SystemProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1ClusterRing"

  private def tieOffHop(out: Referable[RingHopBundle], in: Referable[RingHopBundle], lp: CoherentLinkParameter)
    (using Arena, Context, Block, InstanceContext): Unit =
    out.req.ready := false.B
    out.snp.ready := false.B
    out.rsp.ready := false.B
    out.dat.ready := false.B
    in.req.valid := false.B
    in.req.bits.opcode := 0.U(4); in.req.bits.addr := 0.U(64); in.req.bits.txnId := 0.U(lp.txnIdBits)
    in.req.bits.srcId := 0.U(lp.nodeIdBits); in.req.bits.dstId := 0.U(lp.nodeIdBits); in.req.bits.size := 0.U(3)
    in.req.bits.mask := 0.U(8); in.req.bits.data := 0.U(64); in.req.bits.atomicOp := 0.U(5)
    in.req.bits.pbmt := 0.U(2); in.req.bits.fetch := false.B; in.req.bits.privileged := false.B
    in.req.bits.scEligible := false.B; in.req.bits.write := false.B; in.req.bits.cacheOp := 0.U(2)
    in.snp.valid := false.B
    in.snp.bits.opcode := 0.U(3); in.snp.bits.addr := 0.U(64); in.snp.bits.txnId := 0.U(lp.txnIdBits)
    in.snp.bits.srcId := 0.U(lp.nodeIdBits); in.snp.bits.dstId := 0.U(lp.nodeIdBits); in.snp.bits.fwdId := 0.U(lp.nodeIdBits)
    in.snp.bits.retToSrc := false.B; in.snp.bits.invalidate := false.B
    in.rsp.valid := false.B
    in.rsp.bits.opcode := 0.U(3); in.rsp.bits.txnId := 0.U(lp.txnIdBits); in.rsp.bits.srcId := 0.U(lp.nodeIdBits)
    in.rsp.bits.dstId := 0.U(lp.nodeIdBits); in.rsp.bits.fault := false.B; in.rsp.bits.exclusiveOk := false.B
    in.rsp.bits.dirty := false.B
    in.dat.valid := false.B
    in.dat.bits.opcode := 0.U(3); in.dat.bits.txnId := 0.U(lp.txnIdBits); in.dat.bits.srcId := 0.U(lp.nodeIdBits)
    in.dat.bits.dstId := 0.U(lp.nodeIdBits); in.dat.bits.beat := 0.U(lp.beatBits); in.dat.bits.last := true.B
    in.dat.bits.data := 0.U(lp.dataBits); in.dat.bits.mask := 0.U(lp.dataBytes)
    in.dat.bits.dirty := false.B; in.dat.bits.fault := false.B; in.dat.bits.exclusiveOk := false.B

  private def tieOffRn(rn: Referable[CoherentLinkPort], lp: CoherentLinkParameter)
    (using Arena, Context, Block, InstanceContext): Unit =
    rn.req.valid := false.B
    rn.req.bits.opcode := 0.U(4); rn.req.bits.addr := 0.U(64); rn.req.bits.txnId := 0.U(lp.txnIdBits)
    rn.req.bits.srcId := 0.U(lp.nodeIdBits); rn.req.bits.dstId := 0.U(lp.nodeIdBits); rn.req.bits.size := 0.U(3)
    rn.req.bits.mask := 0.U(8); rn.req.bits.data := 0.U(64); rn.req.bits.atomicOp := 0.U(5)
    rn.req.bits.pbmt := 0.U(2); rn.req.bits.fetch := false.B; rn.req.bits.privileged := false.B
    rn.req.bits.scEligible := false.B; rn.req.bits.write := false.B; rn.req.bits.cacheOp := 0.U(2)
    rn.snp.ready := false.B
    rn.rspOut.valid := false.B
    rn.rspOut.bits.opcode := 0.U(3); rn.rspOut.bits.txnId := 0.U(lp.txnIdBits)
    rn.rspOut.bits.srcId := 0.U(lp.nodeIdBits); rn.rspOut.bits.dstId := 0.U(lp.nodeIdBits)
    rn.rspOut.bits.fault := false.B; rn.rspOut.bits.exclusiveOk := false.B; rn.rspOut.bits.dirty := false.B
    rn.rspIn.ready := true.B
    rn.datOut.valid := false.B
    rn.datOut.bits.opcode := 0.U(3); rn.datOut.bits.txnId := 0.U(lp.txnIdBits)
    rn.datOut.bits.srcId := 0.U(lp.nodeIdBits); rn.datOut.bits.dstId := 0.U(lp.nodeIdBits)
    rn.datOut.bits.beat := 0.U(lp.beatBits); rn.datOut.bits.last := true.B
    rn.datOut.bits.data := 0.U(lp.dataBits); rn.datOut.bits.mask := 0.U(lp.dataBytes)
    rn.datOut.bits.dirty := false.B; rn.datOut.bits.fault := false.B; rn.datOut.bits.exclusiveOk := false.B
    rn.datIn.ready := true.B

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect && parameter.clusterCount >= 2,
      "DitDahA1ClusterRing requires clusterInterconnect and >= 2 clusters")
    val io = summon[Interface[DitDahA1ClusterRingIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lp = parameter.coherentLinkParameter
    val nClusters = parameter.clusterCount
    val nStations = if nClusters == 2 then 2 else 4

    // Instantiate 2 (for 5..8 harts) or 4 (for 9..16 harts) ring stations + distributed Home Nodes
    val routers = Seq.tabulate(nStations) { s =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"router_$s")
      val r = DitDahA1ClusterRouter.instantiate(parameter)
      r.io.clock := io.clock
      r.io.reset := io.reset
      r.io.nodeId := s.U(2)
      r
    }
    val homeNodes = Seq.tabulate(nStations) { s =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"hn_$s")
      val hn = DitDahA1HomeNode.instantiate(parameter)
      hn.io.clock := io.clock
      hn.io.reset := io.reset
      hn.io.hnId := s.U(2)
      hn.io.rn :<>= routers(s).io.hn
      hn
    }

    // Wire planar 2x2 C4 XY links (or 2-station 1-hop X link when nStations == 2)
    routers(0).io.xIn :<>= routers(1).io.xOut
    routers(1).io.xIn :<>= routers(0).io.xOut
    if nStations == 2 then
      tieOffHop(routers(0).io.yOut, routers(0).io.yIn, lp)
      tieOffHop(routers(1).io.yOut, routers(1).io.yIn, lp)
    else
      routers(2).io.xIn :<>= routers(3).io.xOut
      routers(3).io.xIn :<>= routers(2).io.xOut
      routers(0).io.yIn :<>= routers(3).io.yOut
      routers(3).io.yIn :<>= routers(0).io.yOut
      routers(1).io.yIn :<>= routers(2).io.yOut
      routers(2).io.yIn :<>= routers(1).io.yOut

    // Instantiate active clusters (1..4 cores per cluster; identical 4-core macro reused across full clusters!)
    val clusters = Seq.tabulate(nClusters) { c =>
      val localHarts = math.min(4, parameter.hartCount - c * 4)
      val cParam = if localHarts == parameter.hartCount then parameter else parameter.copy(hartCount = localHarts)
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"cluster_$c")
      val cl = DitDahA1Cluster.instantiate(cParam)
      cl.io.clock := io.clock
      cl.io.reset := io.reset
      cl.io.clusterId := c.U(2)
      // Pipelined 1-bit timeTick + registered timeSync per cluster (zero global 64b broadcast!)
      cl.io.timeTick.foreach { tt =>
        val tickReg = RegInit(false.B)
        tickReg := io.timeTick.get
        tt := tickReg
      }
      cl.io.timeSync.foreach { ts =>
        val syncReg = Reg(new TimeSyncBundle)
        val syncValidReg = RegInit(false.B)
        syncValidReg := io.timeSync.get.writeValid
        syncReg.writeValid := syncValidReg
        when(io.timeSync.get.writeValid) { syncReg.writeData := io.timeSync.get.writeData }
        ts.writeValid := syncValidReg
        ts.writeData := syncReg.writeData
      }
      cl.io.timeValue.foreach(_ := io.timeValue.get)
      io.interrupts.foreach { ints =>
        for h <- 0 until localHarts do cl.io.interrupts.get(h) :<= ints(c * 4 + h)
      }
      io.debug.foreach { dbg =>
        for h <- 0 until localHarts do
          cl.io.debug.get(h).haltReq := dbg(c * 4 + h).haltReq
          cl.io.debug.get(h).entryPc := dbg(c * 4 + h).entryPc
          cl.io.debug.get(h).exceptionPc := dbg(c * 4 + h).exceptionPc
          dbg(c * 4 + h).mode := cl.io.debug.get(h).mode
      }
      routers(c).io.rn :<>= cl.io.link
      if nStations == 2 then
        // Map HN target PA[9:8] -> PA[8] (HN 0..1) cleanly while reusing the identical 4-core Cluster macro
        routers(c).io.rn.req.bits.dstId := (cl.io.link.req.bits.dstId.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## cl.io.link.req.bits.dstId.asBits.bit(0).asBits).asUInt
        when(cl.io.link.datOut.bits.dstId.asBits.bit(2)) {
          routers(c).io.rn.datOut.bits.dstId := (cl.io.link.datOut.bits.dstId.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## cl.io.link.datOut.bits.dstId.asBits.bit(0).asBits).asUInt
        }
        when(cl.io.link.rspOut.bits.dstId.asBits.bit(2)) {
          routers(c).io.rn.rspOut.bits.dstId := (cl.io.link.rspOut.bits.dstId.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## cl.io.link.rspOut.bits.dstId.asBits.bit(0).asBits).asUInt
        }
      cl
    }

    // Tie off unused RN port if 9..12 harts (3 active clusters on 4-station ring)
    for s <- nClusters until nStations do tieOffRn(routers(s).io.rn, lp)

    // -----------------------------------------------------------------------
    // Home Node -> Memory Bridge Aggregator (REQ / DAT_OUT mux, DAT_IN / RSP_IN demux by txnId[3:2])
    // -----------------------------------------------------------------------
    val reqLock = RegInit(false.B)
    val reqLockSrc = RegInit(0.U(2))
    val reqRr = RegInit(0.U(2))
    val reqCands = (0 until nStations).map[Referable[Bool]](s => homeNodes(s).io.mem.req.valid)
    val reqSel = reqLock.?(reqLockSrc, DitDahA1MemoryArbiter.select(reqCands, reqRr))
    val reqAny = reqLock.?(
      (0 until nStations).map(s => (reqLockSrc === s.U(2)) & reqCands(s)).reduce(_ | _),
      reqCands.reduce(_ | _))
    io.mem.req.valid := reqAny
    io.mem.req.bits :<= homeNodes(0).io.mem.req.bits
    for s <- 1 until nStations do when(reqSel === s.U(2)) { io.mem.req.bits :<= homeNodes(s).io.mem.req.bits }
    for s <- 0 until nStations do homeNodes(s).io.mem.req.ready := reqAny & (reqSel === s.U(2)) & io.mem.req.ready
    when(reqAny) {
      when(io.mem.req.ready) {
        reqLock := false.B
        reqRr := (reqSel === (nStations - 1).U(2)).?(0.U(2), (reqSel + 1.U(2)).asBits.bits(1, 0).asUInt)
      }.otherwise {
        reqLock := true.B
        reqLockSrc := reqSel
      }
    }

    // Frame-locked DAT_OUT mux across Home Nodes
    val datLock = RegInit(false.B)
    val datLockSrc = RegInit(0.U(2))
    val datRr = RegInit(0.U(2))
    val datCands = (0 until nStations).map[Referable[Bool]](s => homeNodes(s).io.mem.datOut.valid)
    val datSel = datLock.?(datLockSrc, DitDahA1MemoryArbiter.select(datCands, datRr))
    val datAny = datLock.?(
      (0 until nStations).map(s => (datLockSrc === s.U(2)) & datCands(s)).reduce(_ | _),
      datCands.reduce(_ | _))
    io.mem.datOut.valid := datAny
    io.mem.datOut.bits :<= homeNodes(0).io.mem.datOut.bits
    for s <- 1 until nStations do when(datSel === s.U(2)) { io.mem.datOut.bits :<= homeNodes(s).io.mem.datOut.bits }
    for s <- 0 until nStations do homeNodes(s).io.mem.datOut.ready := (datSel === s.U(2)) & io.mem.datOut.ready
    when(datAny) {
      when(io.mem.datOut.ready) {
        when(io.mem.datOut.bits.last) {
          datLock := false.B
          datRr := (datSel === (nStations - 1).U(2)).?(0.U(2), (datSel + 1.U(2)).asBits.bits(1, 0).asUInt)
        }.otherwise {
          datLock := true.B
          datLockSrc := datSel
        }
      }.otherwise {
        datLock := true.B
        datLockSrc := datSel
      }
    }

    // Memory DAT_IN & RSP_IN demux by txnId[3:2] -> HN[0..nStations-1] (always ready!)
    val datInHn = io.mem.datIn.bits.txnId.asBits.bits(3, 2).asUInt
    val rspInHn = io.mem.rspIn.bits.txnId.asBits.bits(3, 2).asUInt
    io.mem.datIn.ready := true.B
    io.mem.rspIn.ready := true.B
    io.mem.snp.ready := false.B
    io.mem.rspOut.valid := false.B
    io.mem.rspOut.bits.opcode := 0.U(3); io.mem.rspOut.bits.txnId := 0.U(lp.txnIdBits)
    io.mem.rspOut.bits.srcId := 0.U(lp.nodeIdBits); io.mem.rspOut.bits.dstId := 0.U(lp.nodeIdBits)
    io.mem.rspOut.bits.fault := false.B; io.mem.rspOut.bits.exclusiveOk := false.B; io.mem.rspOut.bits.dirty := false.B
    for s <- 0 until nStations do
      homeNodes(s).io.mem.datIn.valid := io.mem.datIn.valid & (datInHn === s.U(2))
      homeNodes(s).io.mem.datIn.bits :<= io.mem.datIn.bits
      homeNodes(s).io.mem.rspIn.valid := io.mem.rspIn.valid & (rspInHn === s.U(2))
      homeNodes(s).io.mem.rspIn.bits :<= io.mem.rspIn.bits
      homeNodes(s).io.mem.snp.valid := false.B
      homeNodes(s).io.mem.snp.bits.opcode := 0.U(3); homeNodes(s).io.mem.snp.bits.addr := 0.U(64)
      homeNodes(s).io.mem.snp.bits.txnId := 0.U(lp.txnIdBits); homeNodes(s).io.mem.snp.bits.srcId := 0.U(lp.nodeIdBits)
      homeNodes(s).io.mem.snp.bits.dstId := 0.U(lp.nodeIdBits); homeNodes(s).io.mem.snp.bits.fwdId := 0.U(lp.nodeIdBits)
      homeNodes(s).io.mem.snp.bits.retToSrc := false.B; homeNodes(s).io.mem.snp.bits.invalidate := false.B
      homeNodes(s).io.mem.rspOut.ready := true.B

    // Aggregate status & global cluster MSHR activity (up to 4 x 16 = 64!)
    io.status.trap := clusters.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
    io.status.busy := clusters.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
    io.status.sleep := clusters.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)
    io.activeMshrs := clusters.map(c => (0.B(2) ## c.io.activeMshrs.asBits).asUInt).reduce((a, b) => (a + b).asBits.bits(6, 0).asUInt)
