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
  val clkAlwaysOn = Option.when(parameter.enableAlwaysOnClock)(Flipped(Clock()))
  val reset = Flipped(Reset())
  val clusterIdStrap = Option.when(parameter.enableBootStraps)(Flipped(UInt(8)))
  val hartIdBase = Option.when(parameter.enableBootStraps)(Flipped(UInt(10)))
  val rnmiVector = Option.when(parameter.enableBootStraps && parameter.enableSmrnmi)(Flipped(UInt(64)))
  val mimpid = Option.when(parameter.enableBootStraps)(Flipped(UInt(32)))
  val timeTick = Option.when(parameter.localInterruptBase.nonEmpty)(Flipped(Bool()))
  val timeSync = Option.when(parameter.enableCounters && parameter.localInterruptBase.nonEmpty)(Flipped(new TimeSyncBundle))
  val timeValue = Option.when(parameter.enableCounters && parameter.localInterruptBase.isEmpty)(Flipped(UInt(64)))
  val interrupts = Option.when(parameter.enableInterrupts)(Flipped(Vec(parameter.hartCount, new InterruptBundle)))
  val supervisorExternal = Option.when(parameter.enableSupervisorExternalInterrupt)(Flipped(Vec(parameter.hartCount, Bool())))
  val setSupervisorSoftware = Option.when(parameter.enableAclintSswi)(Flipped(Vec(parameter.hartCount, Bool())))
  val resetVector = Option.when(parameter.enableExternalResetVector)(Flipped(Vec(parameter.hartCount, UInt(64))))
  val rnmi = Option.when(parameter.enableSmrnmi)(Flipped(Vec(parameter.hartCount, new RnmiPort)))
  val hartReset = Option.when(parameter.enablePerHartReset)(Flipped(Vec(parameter.hartCount, Bool())))
  val hartResetActive = Option.when(parameter.enablePerHartReset)(Aligned(Vec(parameter.hartCount, Bool())))
  val debug = Option.when(parameter.enableJtag)(Aligned(Vec(parameter.hartCount, new DebugHartPort(parameter.enableBootStraps))))
  val hwTrace = Option.when(parameter.enableHwTrace)(Aligned(Vec(parameter.hartCount, new HwTracePort)))
  val mem = Option.when(parameter.axiMemPorts == 1)(Aligned(new CoherentLinkPort(parameter.coherentLinkParameter)))
  val memPorts = Option.when(parameter.axiMemPorts > 1)(Aligned(Vec(parameter.axiMemPorts, new CoherentLinkPort(parameter.coherentLinkParameter))))
  val dmaLink = Option.when(parameter.enableCoherentDmaPort)(Flipped(new CoherentLinkPort(parameter.coherentLinkParameter)))
  val status = Aligned(new StatusBundle)
  val hartSleep = Option.when(parameter.enableHartStatusPins)(Aligned(Vec(parameter.hartCount, Bool())))
  val sstcWake = Option.when(parameter.enableSstc && parameter.enablePowerControl)(Aligned(Bool()))
  val criticalErr = Option.when(parameter.enableCoreStatus)(Aligned(Bool()))
  val activeMshrs = Aligned(UInt(7))
  val fabricIdle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))
  val l2FlushReq = Option.when(parameter.enablePowerControl)(Flipped(Bool()))
  val l2FlushDone = Option.when(parameter.enablePowerControl)(Aligned(Bool()))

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
    require(lp.txnIdBits >= 4, "Ring transaction IDs need two station and two MSHR bits")
    require(lp.nodeIdBits >= 3 && (!parameter.enableCoherentDmaPort || lp.nodeIdBits >= 4),
      "Ring node IDs need three bits, or four with coherent DMA")
    require(parameter.axiMemPorts <= nStations, "Each memory port needs a home node")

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
      val cParam = parameter.copy(
        hartCount = localHarts,
        axiMemPorts = 1,
        enableCoherentDmaPort = false,
        enableSplitMmioAxi = false
      )
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"cluster_$c")
      val cl = DitDahA1Cluster.instantiate(cParam)
      cl.io.clock := io.clock
      cl.io.clkAlwaysOn.foreach(_ := io.clkAlwaysOn.get)
      cl.io.reset := io.reset
      cl.io.clusterId := c.U(2)
      cl.io.clusterIdStrap.foreach(_ := io.clusterIdStrap.get)
      cl.io.hartIdBase.foreach(_ := io.hartIdBase.get)
      cl.io.rnmiVector.foreach(_ := io.rnmiVector.get)
      cl.io.mimpid.foreach(_ := io.mimpid.get)
      cl.io.l2FlushReq.foreach(_ := io.l2FlushReq.get)
      // Pipelined 1-bit timeTick + registered timeSync per cluster (zero global 64b broadcast!)
      ClockScope.posedge(io.clkAlwaysOn.getOrElse(io.clock)) {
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
      }
      cl.io.timeValue.foreach(_ := io.timeValue.get)
      io.interrupts.foreach { ints =>
        for h <- 0 until localHarts do cl.io.interrupts.get(h) :<= ints(c * 4 + h)
      }
      io.supervisorExternal.foreach { seip =>
        for h <- 0 until localHarts do cl.io.supervisorExternal.get(h) := seip(c * 4 + h)
      }
      io.setSupervisorSoftware.foreach { sswi =>
        for h <- 0 until localHarts do cl.io.setSupervisorSoftware.get(h) := sswi(c * 4 + h)
      }
      io.resetVector.foreach { rv =>
        for h <- 0 until localHarts do cl.io.resetVector.get(h) := rv(c * 4 + h)
      }
      io.rnmi.foreach { rn =>
        for h <- 0 until localHarts do cl.io.rnmi.get(h) :<= rn(c * 4 + h)
      }
      io.hartReset.foreach { hr =>
        for h <- 0 until localHarts do cl.io.hartReset.get(h) := hr(c * 4 + h)
      }
      io.hartResetActive.foreach { hra =>
        for h <- 0 until localHarts do hra(c * 4 + h) := cl.io.hartResetActive.get(h)
      }
      io.hartSleep.foreach { hs =>
        for h <- 0 until localHarts do hs(c * 4 + h) := cl.io.hartSleep.get(h)
      }
      io.debug.foreach { dbg =>
        for h <- 0 until localHarts do
          cl.io.debug.get(h).haltReq := dbg(c * 4 + h).haltReq
          cl.io.debug.get(h).resetHaltCause.foreach(_ := dbg(c * 4 + h).resetHaltCause.get)
          cl.io.debug.get(h).entryPc := dbg(c * 4 + h).entryPc
          cl.io.debug.get(h).exceptionPc := dbg(c * 4 + h).exceptionPc
          dbg(c * 4 + h).mode := cl.io.debug.get(h).mode
          dbg(c * 4 + h).haltedByReq := cl.io.debug.get(h).haltedByReq
      }
      io.hwTrace.foreach { tr =>
        for h <- 0 until localHarts do tr(c * 4 + h) :<>= cl.io.hwTrace.get(h)
      }
      val clLink = cl.io.link.get
      if c == 0 && parameter.enableCoherentDmaPort then
        // Station 0 shares its RN port between cluster_0 (srcId=0) and IO-coherent DMA (srcId=8, dstId[3]=1)
        val dma = io.dmaLink.get
        val rn = routers(0).io.rn
        val cReq = clLink.req
        val dReq = dma.req
        val rLock = RegInit(false.B)
        val rLockDma = RegInit(false.B)
        val rRr = RegInit(false.B)
        val rSelDma = rLock.?(rLockDma, (cReq.valid & dReq.valid).?(rRr, dReq.valid))
        val rAny = rLock.?(rLockDma.?(dReq.valid, cReq.valid), cReq.valid | dReq.valid)
        rn.req.valid := rAny
        rn.req.bits :<= cReq.bits
        when(rSelDma) { rn.req.bits :<= dReq.bits }
        cReq.ready := rAny & !rSelDma & rn.req.ready
        dReq.ready := rAny & rSelDma & rn.req.ready
        when(rAny) {
          when(rn.req.ready) { rLock := false.B; rRr := !rSelDma }
            .otherwise { rLock := true.B; rLockDma := rSelDma }
        }

        val cDat = clLink.datOut
        val dDat = dma.datOut
        val dLock = RegInit(false.B)
        val dLockDma = RegInit(false.B)
        val dRr = RegInit(false.B)
        val dSelDma = dLock.?(dLockDma, (cDat.valid & dDat.valid).?(dRr, dDat.valid))
        val dAny = dLock.?(dLockDma.?(dDat.valid, cDat.valid), cDat.valid | dDat.valid)
        rn.datOut.valid := dAny
        rn.datOut.bits :<= cDat.bits
        when(dSelDma) { rn.datOut.bits :<= dDat.bits }
        cDat.ready := dAny & !dSelDma & rn.datOut.ready
        dDat.ready := dAny & dSelDma & rn.datOut.ready
        when(dAny) {
          when(rn.datOut.ready) {
            when(rn.datOut.bits.last) { dLock := false.B; dRr := !dSelDma }
              .otherwise { dLock := true.B; dLockDma := dSelDma }
          }.otherwise {
            dLock := true.B
            dLockDma := dSelDma
          }
        }

        // Snoops & rspOut belong exclusively to caching cluster_0
        clLink.snp :<>= rn.snp
        rn.rspOut :<>= clLink.rspOut
        dma.snp.valid := false.B
        dma.snp.bits.opcode := 0.U(3); dma.snp.bits.addr := 0.U(64)
        dma.snp.bits.txnId := 0.U(lp.txnIdBits); dma.snp.bits.srcId := 0.U(lp.nodeIdBits)
        dma.snp.bits.dstId := 0.U(lp.nodeIdBits); dma.snp.bits.fwdId := 0.U(lp.nodeIdBits)
        dma.snp.bits.retToSrc := false.B; dma.snp.bits.invalidate := false.B
        dma.rspOut.ready := true.B

        // Demux returning DAT_IN and RSP_IN by dstId[3] (1 -> DMA, 0 -> cluster_0)
        val datToDma = rn.datIn.bits.dstId.asBits.bit(3)
        clLink.datIn.valid := rn.datIn.valid & !datToDma
        clLink.datIn.bits :<= rn.datIn.bits
        dma.datIn.valid := rn.datIn.valid & datToDma
        dma.datIn.bits :<= rn.datIn.bits
        rn.datIn.ready := datToDma.?(dma.datIn.ready, clLink.datIn.ready)

        val rspToDma = rn.rspIn.bits.dstId.asBits.bit(3)
        clLink.rspIn.valid := rn.rspIn.valid & !rspToDma
        clLink.rspIn.bits :<= rn.rspIn.bits
        dma.rspIn.valid := rn.rspIn.valid & rspToDma
        dma.rspIn.bits :<= rn.rspIn.bits
        rn.rspIn.ready := rspToDma.?(dma.rspIn.ready, clLink.rspIn.ready)

        if nStations == 2 then
          val rawReqDst = rSelDma.?(dReq.bits.dstId, cReq.bits.dstId)
          val rawDatDst = dSelDma.?(dDat.bits.dstId, cDat.bits.dstId)
          rn.req.bits.dstId := (rawReqDst.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## rawReqDst.asBits.bit(0).asBits).asUInt
          when(rawDatDst.asBits.bit(2)) {
            rn.datOut.bits.dstId := (rawDatDst.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## rawDatDst.asBits.bit(0).asBits).asUInt
          }
          when(clLink.rspOut.bits.dstId.asBits.bit(2)) {
            rn.rspOut.bits.dstId := (clLink.rspOut.bits.dstId.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## clLink.rspOut.bits.dstId.asBits.bit(0).asBits).asUInt
          }
      else
        routers(c).io.rn :<>= clLink
        if nStations == 2 then
          // Map HN target PA[9:8] -> PA[8] (HN 0..1) cleanly while reusing the identical 4-core Cluster macro
          routers(c).io.rn.req.bits.dstId := (clLink.req.bits.dstId.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## clLink.req.bits.dstId.asBits.bit(0).asBits).asUInt
          when(clLink.datOut.bits.dstId.asBits.bit(2)) {
            routers(c).io.rn.datOut.bits.dstId := (clLink.datOut.bits.dstId.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## clLink.datOut.bits.dstId.asBits.bit(0).asBits).asUInt
          }
          when(clLink.rspOut.bits.dstId.asBits.bit(2)) {
            routers(c).io.rn.rspOut.bits.dstId := (clLink.rspOut.bits.dstId.asBits.bits(lp.nodeIdBits - 1, 2) ## 0.B(1) ## clLink.rspOut.bits.dstId.asBits.bit(0).asBits).asUInt
          }
      cl
    }

    // Tie off unused RN port if 9..12 harts (3 active clusters on 4-station ring)
    for s <- nClusters until nStations do tieOffRn(routers(s).io.rn, lp)

    // -----------------------------------------------------------------------
    // Home Node -> Memory Bridge Port(s)
    //   axiMemPorts == 1: single aggregated io.mem
    //   axiMemPorts == 2 or 4: address-interleaved memPorts(0..N-1) (1:1 when N == nStations!)
    // -----------------------------------------------------------------------
    def aggregateHomeNodes(hnIndices: Seq[Int], outPort: Ref[CoherentLinkPort]): Unit =
      if hnIndices.size == 1 then
        outPort :<>= homeNodes(hnIndices.head).io.mem
      else
        val n = hnIndices.size
        val idxBits = math.max(1, 32 - Integer.numberOfLeadingZeros(n - 1))
        val reqLock = RegInit(false.B)
        val reqLockSrc = RegInit(0.U(idxBits))
        val reqRr = RegInit(0.U(idxBits))
        val reqCands = hnIndices.map[Referable[Bool]](s => homeNodes(s).io.mem.req.valid)
        val reqSel = reqLock.?(reqLockSrc, DitDahA1MemoryArbiter.select(reqCands, reqRr))
        val reqAny = reqLock.?(
          (0 until n).map(i => (reqLockSrc === i.U(idxBits)) & reqCands(i)).reduce(_ | _),
          reqCands.reduce(_ | _))
        outPort.req.valid := reqAny
        outPort.req.bits :<= homeNodes(hnIndices.head).io.mem.req.bits
        for (s, i) <- hnIndices.zipWithIndex.drop(1) do
          when(reqSel === i.U(idxBits)) { outPort.req.bits :<= homeNodes(s).io.mem.req.bits }
        for (s, i) <- hnIndices.zipWithIndex do
          homeNodes(s).io.mem.req.ready := reqAny & (reqSel === i.U(idxBits)) & outPort.req.ready
        when(reqAny) {
          when(outPort.req.ready) {
            reqLock := false.B
            reqRr := (reqSel === (n - 1).U(idxBits)).?(0.U(idxBits), (reqSel + 1.U(idxBits)).asBits.bits(idxBits - 1, 0).asUInt)
          }.otherwise {
            reqLock := true.B
            reqLockSrc := reqSel
          }
        }

        val datLock = RegInit(false.B)
        val datLockSrc = RegInit(0.U(idxBits))
        val datRr = RegInit(0.U(idxBits))
        val datCands = hnIndices.map[Referable[Bool]](s => homeNodes(s).io.mem.datOut.valid)
        val datSel = datLock.?(datLockSrc, DitDahA1MemoryArbiter.select(datCands, datRr))
        val datAny = datLock.?(
          (0 until n).map(i => (datLockSrc === i.U(idxBits)) & datCands(i)).reduce(_ | _),
          datCands.reduce(_ | _))
        outPort.datOut.valid := datAny
        outPort.datOut.bits :<= homeNodes(hnIndices.head).io.mem.datOut.bits
        for (s, i) <- hnIndices.zipWithIndex.drop(1) do
          when(datSel === i.U(idxBits)) { outPort.datOut.bits :<= homeNodes(s).io.mem.datOut.bits }
        for (s, i) <- hnIndices.zipWithIndex do
          homeNodes(s).io.mem.datOut.ready := datAny & (datSel === i.U(idxBits)) & outPort.datOut.ready
        when(datAny) {
          when(outPort.datOut.ready) {
            when(outPort.datOut.bits.last) {
              datLock := false.B
              datRr := (datSel === (n - 1).U(idxBits)).?(0.U(idxBits), (datSel + 1.U(idxBits)).asBits.bits(idxBits - 1, 0).asUInt)
            }.otherwise {
              datLock := true.B
              datLockSrc := datSel
            }
          }.otherwise {
            datLock := true.B
            datLockSrc := datSel
          }
        }

        val datInHn = outPort.datIn.bits.txnId.asBits.bits(3, 2).asUInt
        val rspInHn = outPort.rspIn.bits.txnId.asBits.bits(3, 2).asUInt
        outPort.datIn.ready := true.B
        outPort.rspIn.ready := true.B
        outPort.snp.ready := false.B
        outPort.rspOut.valid := false.B
        outPort.rspOut.bits.opcode := 0.U(3); outPort.rspOut.bits.txnId := 0.U(lp.txnIdBits)
        outPort.rspOut.bits.srcId := 0.U(lp.nodeIdBits); outPort.rspOut.bits.dstId := 0.U(lp.nodeIdBits)
        outPort.rspOut.bits.fault := false.B; outPort.rspOut.bits.exclusiveOk := false.B; outPort.rspOut.bits.dirty := false.B
        for s <- hnIndices do
          homeNodes(s).io.mem.datIn.valid := outPort.datIn.valid & (datInHn === s.U(2))
          homeNodes(s).io.mem.datIn.bits :<= outPort.datIn.bits
          homeNodes(s).io.mem.rspIn.valid := outPort.rspIn.valid & (rspInHn === s.U(2))
          homeNodes(s).io.mem.rspIn.bits :<= outPort.rspIn.bits
          homeNodes(s).io.mem.snp.valid := false.B
          homeNodes(s).io.mem.snp.bits.opcode := 0.U(3); homeNodes(s).io.mem.snp.bits.addr := 0.U(64)
          homeNodes(s).io.mem.snp.bits.txnId := 0.U(lp.txnIdBits); homeNodes(s).io.mem.snp.bits.srcId := 0.U(lp.nodeIdBits)
          homeNodes(s).io.mem.snp.bits.dstId := 0.U(lp.nodeIdBits); homeNodes(s).io.mem.snp.bits.fwdId := 0.U(lp.nodeIdBits)
          homeNodes(s).io.mem.snp.bits.retToSrc := false.B; homeNodes(s).io.mem.snp.bits.invalidate := false.B
          homeNodes(s).io.mem.rspOut.ready := true.B

    if parameter.axiMemPorts == 1 then
      aggregateHomeNodes(0 until nStations, io.mem.get)
    else
      for p <- 0 until parameter.axiMemPorts do
        val hnGroup = (0 until nStations).filter(s => (s % parameter.axiMemPorts) == p)
        aggregateHomeNodes(hnGroup, io.memPorts.get(p))

    io.status.trap := clusters.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
    io.status.busy := clusters.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
    io.status.sleep := clusters.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)
    io.sstcWake.foreach(_ := clusters.map[Referable[Bool]](_.io.sstcWake.get).reduce(_ | _))
    io.criticalErr.foreach(_ := clusters.map[Referable[Bool]](_.io.criticalErr.get).reduce(_ | _))
    val clusterActive = clusters.map(c => (0.B(2) ## c.io.activeMshrs.asBits).asUInt)
    val homeActive = homeNodes.map(h => (0.B(4) ## h.io.activeMshrs.asBits).asUInt)
    io.activeMshrs := balancedReduce(clusterActive ++ homeActive)((a, b) => (a + b).asBits.bits(6, 0).asUInt)
    io.fabricIdle.foreach { fi =>
      val clIdle = clusters.map[Referable[Bool]](_.io.fabricIdle.get).reduce(_ & _)
      val hnIdle = homeNodes.map[Referable[Bool]](_.io.activeMshrs === 0.U(3)).reduce(_ & _)
      fi := clIdle & hnIdle
    }
    io.l2FlushDone.foreach { fd =>
      fd := clusters.map[Referable[Bool]](_.io.l2FlushDone.get).reduce(_ & _)
    }
