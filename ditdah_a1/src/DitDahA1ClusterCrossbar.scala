// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1ClusterCrossbarIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  private val localHarts = math.min(4, parameter.hartCount)
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val clusterId = Flipped(UInt(2))
  val instruction = Flipped(Vec(localHarts, new MemoryPort(parameter)))
  val data = Flipped(Vec(localHarts, new MemoryPort(parameter)))
  val wideMem = Option.when(parameter.hasNativeVectorMemory)(Flipped(Vec(localHarts, new VectorWideMemPort(parameter))))
  val probe = Aligned(Vec(localHarts, new CacheProbePort(parameter)))
  val reservationBegin = Option.when(parameter.enableA)(Aligned(Vec(localHarts, Bool())))
  val bankReq = Aligned(Vec(4, new Decoupled(new ClusterBankReq(parameter))))
  val bankResp = Flipped(Vec(4, new Decoupled(new ClusterBankResp(parameter))))
  val bankProbe = Flipped(Vec(4, Vec(localHarts, new CacheProbePort(parameter))))
  val bankLink = Flipped(Vec(4, new CoherentLinkPort(parameter.coherentLinkParameter)))
  val link = Aligned(new CoherentLinkPort(parameter.coherentLinkParameter))
  val memLinks = Option.when(parameter.clusterCount == 1 && parameter.axiMemPorts > 1)(
    Aligned(Vec(parameter.axiMemPorts, new CoherentLinkPort(parameter.coherentLinkParameter))))
  val idle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))

/** 4-core x 4-bank non-blocking cluster crossbar with per-core probe arbitration,
  * uncached/MMIO bypass lane, and 4-bank CoherentLink mux/demux.
  */
@generator
object DitDahA1ClusterCrossbar extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1ClusterCrossbarIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String =
    val n = math.min(4, parameter.hartCount)
    if n == 4 then "DitDahA1ClusterCrossbar" else s"DitDahA1ClusterCrossbar_${n}h"

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect, "DitDahA1ClusterCrossbar requires clusterInterconnect")
    val io = summon[Interface[DitDahA1ClusterCrossbarIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val localHarts = math.min(4, parameter.hartCount)
    val link = parameter.coherentLinkParameter
    val dataBits = link.dataBits
    val dataBytes = link.dataBytes

    // -----------------------------------------------------------------------
    // 1. Per-core client merge (I$, D$, optional WideMem -> 1 ClusterBankReq)
    // -----------------------------------------------------------------------
    val coreReqValid = Seq.fill(localHarts)(Wire(Bool()))
    val coreReqReady = Seq.fill(localHarts)(Wire(Bool()))
    val coreReqBits = Seq.fill(localHarts)(Wire(new ClusterBankReq(parameter)))
    val coreIsCacheable = Seq.fill(localHarts)(Wire(Bool()))
    val bypassAllowed = Seq.fill(localHarts)(Wire(Bool()))
    val coreBankSel = Seq.fill(localHarts)(Wire(UInt(2)))

    for h <- 0 until localHarts do
      val rr = RegInit(0.U(2))
      val lock = RegInit(false.B)
      val lockSrc = RegInit(0.U(2))
      val iPort = io.instruction(h)
      val dPort = io.data(h)
      val wValid = io.wideMem.map(_(h).request.valid).getOrElse(false.B)
      val valids = Seq(iPort.request.valid, dPort.request.valid, wValid)
      val rawSel = DitDahA1MemoryArbiter.select(valids, rr)
      val sel = lock.?(lockSrc, rawSel)
      val anyV = lock.?(
        (0 until 3).map(k => (lockSrc === k.U(2)) & valids(k)).reduce(_ | _),
        valids.reduce(_ | _))

      coreReqValid(h) := anyV
      coreReqBits(h).hartId := h.U(2)
      coreReqBits(h).clientKind := sel
      coreReqBits(h).mem :<= dPort.request.bits
      coreReqBits(h).wideData.foreach(_ := 0.U(parameter.vectorMemBits))
      coreReqBits(h).wideMask.foreach(_ := 0.U(parameter.vectorMemBytes))
      when(sel === 0.U(2)) { coreReqBits(h).mem :<= iPort.request.bits }
      io.wideMem.foreach { wp =>
        when(sel === 2.U(2)) {
          val wr = wp(h).request.bits
          coreReqBits(h).wideData.get := wr.data
          coreReqBits(h).wideMask.get := wr.mask
          val b = coreReqBits(h).mem
          b.address := wr.address
          b.data := wr.data.asBits.bits(63, 0).asUInt
          b.mask := (wr.mask =/= 0.U(parameter.vectorMemBytes)).?(255.U(8), 0.U(8))
          b.write := wr.write
          b.wide.foreach(_ := true.B)
          b.size := Integer.numberOfTrailingZeros(parameter.vectorMemBytes).U(3)
          b.tag := wr.tag
          b.privileged := wr.privileged
          b.fetch := false.B
          b.atomic := false.B
          b.scEligible := false.B
          b.atomicOperation := 0.U(5)
          b.cacheOperation := 0.U(2)
          b.refillSize := 0.U(3)
          b.pbmt.foreach(_ := wr.pbmt.get)
          b.debug.foreach(_ := wr.debug.get)
        }
      }
      iPort.request.ready := anyV & (sel === 0.U(2)) & coreReqReady(h)
      dPort.request.ready := anyV & (sel === 1.U(2)) & coreReqReady(h)
      io.wideMem.foreach { wp =>
        wp(h).request.ready := anyV & (sel === 2.U(2)) & coreReqReady(h)
        wp(h).writeBeat.foreach(_.ready := false.B)
      }
      when(anyV) {
        when(coreReqReady(h)) {
          lock := false.B
          rr := (sel === 2.U(2)).?(0.U(2), (sel + 1.U(2)).asBits.bits(1, 0).asUInt)
        }.otherwise {
          lock := true.B
          lockSrc := sel
        }
      }.otherwise {
        lock := false.B
      }

      val mr = coreReqBits(h).mem
      val pbmt = mr.pbmt.getOrElse(0.U(2))
      val isDev = DitDahA1Memory.device(parameter, mr.address, pbmt)
      val isDbg = DitDahA1Memory.debugWindow(parameter, mr.address, 0.U(3))
      val isLoc = DitDahA1Memory.localInterruptWindow(parameter, mr.address)
      val isCacheRam = DitDahA1Memory.dataCacheable(parameter, mr.address, 1)
      val isExecFetch = mr.fetch & !mr.write & !mr.atomic & (mr.cacheOperation === 0.U(2)) &
        DitDahA1Memory.readOnlyExecLine(parameter, mr.address)
      val isCacheableRegion = isCacheRam | isExecFetch
      val addrLow = mr.address.asBits.bits(5, 0)
      val fastAligned = (mr.size === 0.U(3)) |
        ((mr.size === 1.U(3)) & !addrLow.bit(0)) |
        ((mr.size === 2.U(3)) & (addrLow.bits(1, 0) === 0.B(2))) |
        ((mr.size === 3.U(3)) & (addrLow.bits(2, 0) === 0.B(3))) |
        ((mr.size === 6.U(3)) & (addrLow === 0.B(6))) |
        mr.wide.getOrElse(false.B)
      val fastPerm = (mr.cacheOperation =/= 0.U(2)) | fastAligned
      val permitted = DitDahA1Memory.permitted(parameter, mr)
      val pmaOk = (mr.cacheOperation === 2.U(2)) | permitted
      val dbgAllowed = DitDahA1Memory.debugWindow(parameter, mr.address, mr.size) &
        (mr.cacheOperation === 0.U(2)) & (pbmt =/= 3.U(2))
      bypassAllowed(h) := (permitted | dbgAllowed) & !mr.atomic & (mr.size <= 3.U(3))
      val isCmoRam = (mr.cacheOperation === 3.U(2)) & isCacheRam
      val cacheAccess = isCacheableRegion & (pbmt === 0.U(2)) & !isDev & fastPerm
      coreIsCacheable(h) := ((cacheAccess | isCmoRam) & !isDbg & !isLoc) & pmaOk
      coreBankSel(h) := mr.address.asBits.bits(7, 6).asUInt

    // -----------------------------------------------------------------------
    // 2. Uncached / MMIO / PMA-Fault Bypass Lane (4-entry non-blocking queue)
    // -----------------------------------------------------------------------
    // States: 0=Idle, 1=SendReq, 2=SendWrDat, 3=WaitResp, 4=RespondUp
    val bypState = RegInit(0.U(3))
    val bypReq = Reg(new ClusterBankReq(parameter))
    val bypFault = RegInit(false.B)
    val bypData = RegInit(0.U(64))
    val bypReqFire = Wire(Bool()); bypReqFire := false.B
    val bypDatFire = Wire(Bool()); bypDatFire := false.B

    val bypReqValids = (0 until localHarts).map(h => coreReqValid(h) & !coreIsCacheable(h))
    val bypRr = RegInit(0.U(2))
    val bypSel = if localHarts == 1 then 0.U(2) else DitDahA1MemoryArbiter.select(bypReqValids, bypRr)
    val bypAny = bypReqValids.reduce(_ | _)
    val bypAccept = (bypState === 0.U(3)) & bypAny

    // -----------------------------------------------------------------------
    // 3. 4x4 Non-Blocking Bank Request Arbitration (PA[7:6] interleaved!)
    // -----------------------------------------------------------------------
    val bankGrant = Seq.tabulate(4) { b =>
      val rr = RegInit(0.U(2))
      val lock = RegInit(false.B)
      val lockSrc = RegInit(0.U(2))
      val valids = (0 until localHarts).map(h => coreReqValid(h) & coreIsCacheable(h) & (coreBankSel(h) === b.U(2)))
      val rawSel = if localHarts == 1 then 0.U(2) else DitDahA1MemoryArbiter.select(valids, rr)
      val sel = lock.?(lockSrc, rawSel)
      val anyV = lock.?(
        (0 until localHarts).map(h => (lockSrc === h.U(2)) & valids(h)).reduce(_ | _),
        valids.reduce(_ | _))
      io.bankReq(b).valid := anyV
      io.bankReq(b).bits :<= coreReqBits(0)
      for h <- 1 until localHarts do when(sel === h.U(2)) { io.bankReq(b).bits :<= coreReqBits(h) }
      when(anyV) {
        when(io.bankReq(b).ready) {
          lock := false.B
          if localHarts > 1 then
            rr := (sel === (localHarts - 1).U(2)).?(0.U(2), (sel + 1.U(2)).asBits.bits(1, 0).asUInt)
        }.otherwise {
          lock := true.B
          lockSrc := sel
        }
      }.otherwise {
        lock := false.B
      }
      (sel, anyV & io.bankReq(b).ready)
    }

    for h <- 0 until localHarts do
      val bankReady = balancedReduce((0 until 4).map { b =>
        ((coreBankSel(h) === b.U(2)) & io.bankReq(b).ready) & (bankGrant(b)._1 === h.U(2))
      })(_ | _)
      val bypReady = (bypState === 0.U(3)) & (bypSel === h.U(2))
      coreReqReady(h) := coreIsCacheable(h).?(bankReady, bypReady)

    // -----------------------------------------------------------------------
    // 4. Per-Core Response Routing (4 Banks + Bypass -> I$/D$/WideMem)
    // -----------------------------------------------------------------------
    val bankRespReady = Seq.fill(4)(Wire(Bool()))
    for b <- 0 until 4 do bankRespReady(b) := false.B
    val bypRespReady = Wire(Bool())
    bypRespReady := false.B

    for h <- 0 until localHarts do
      io.reservationBegin.foreach(_(h) := false.B)
      val iPort = io.instruction(h)
      val dPort = io.data(h)
      iPort.response.valid := false.B
      iPort.response.bits.data := 0.U(64)
      iPort.response.bits.fault := false.B
      iPort.response.bits.tag := 0.U(8)
      iPort.response.bits.last := true.B
      dPort.response.valid := false.B
      dPort.response.bits.data := 0.U(64)
      dPort.response.bits.fault := false.B
      dPort.response.bits.tag := 0.U(8)
      dPort.response.bits.last := true.B
      io.wideMem.foreach { wp =>
        wp(h).response.valid := false.B
        wp(h).response.bits.data := 0.U(parameter.vectorMemBits)
        wp(h).response.bits.fault := false.B
        wp(h).response.bits.tag := 0.U(8)
        wp(h).response.bits.last.foreach(_ := true.B)
      }

      // Hold multi-beat line response lock per (hart, clientKind) so 8-beat refills stay contiguous!
      for kind <- 0 until (if parameter.hasNativeVectorMemory then 3 else 2) do
        val lockValid = RegInit(false.B)
        val lockSrc = RegInit(0.U(3)) // 0..3 = bank, 4 = bypass
        val respRr = RegInit(0.U(3))
        val cands = (0 until 4).map(b =>
          io.bankResp(b).valid & (io.bankResp(b).bits.hartId === h.U(2)) & (io.bankResp(b).bits.clientKind === kind.U(2))
        ) :+ ((bypState === 4.U(3)) & (bypReq.hartId === h.U(2)) & (bypReq.clientKind === kind.U(2)))
        val chosen = lockValid.?(lockSrc, DitDahA1MemoryArbiter.select(cands, respRr))
        val anyC = lockValid.?(
          (0 until 5).map(s => (lockSrc === s.U(3)) & cands(s)).reduce(_ | _),
          cands.reduce(_ | _))

        val respData = Wire(UInt(64)); respData := bypData
        val respFault = Wire(Bool()); respFault := bypFault
        val respTag = Wire(UInt(8)); respTag := bypReq.mem.tag
        val respLast = Wire(Bool()); respLast := true.B
        val respWide = Option.when(parameter.hasNativeVectorMemory)(Wire(UInt(parameter.vectorMemBits)))
        respWide.foreach(_ := bypData)
        val respResBegin = Option.when(parameter.enableA)(Wire(Bool()))
        respResBegin.foreach(_ := false.B)

        for b <- 0 until 4 do
          when(chosen === b.U(3)) {
            respData := io.bankResp(b).bits.mem.data
            respFault := io.bankResp(b).bits.mem.fault
            respTag := io.bankResp(b).bits.mem.tag
            respLast := io.bankResp(b).bits.mem.last
            respWide.foreach(_ := io.bankResp(b).bits.wideData.get)
            respResBegin.foreach(_ := io.bankResp(b).bits.reservationBegin.get)
          }

        val sinkReady = Wire(Bool())
        if kind == 0 then
          iPort.response.valid := anyC
          iPort.response.bits.data := respData
          iPort.response.bits.fault := respFault
          iPort.response.bits.tag := respTag
          iPort.response.bits.last := respLast
          sinkReady := iPort.response.ready
        else if kind == 1 then
          dPort.response.valid := anyC
          dPort.response.bits.data := respData
          dPort.response.bits.fault := respFault
          dPort.response.bits.tag := respTag
          dPort.response.bits.last := respLast
          respResBegin.foreach(rb => when(anyC & rb & sinkReady) { io.reservationBegin.get(h) := true.B })
          sinkReady := dPort.response.ready
        else
          val wp = io.wideMem.get(h)
          wp.response.valid := anyC
          wp.response.bits.data := respWide.get
          wp.response.bits.fault := respFault
          wp.response.bits.tag := respTag
          wp.response.bits.last.foreach(_ := respLast)
          sinkReady := wp.response.ready

        for b <- 0 until 4 do
          when(anyC & (chosen === b.U(3)) & sinkReady) { bankRespReady(b) := true.B }
        when(anyC & (chosen === 4.U(3)) & sinkReady) { bypRespReady := true.B }

        when(anyC) {
          when(sinkReady & respLast) {
            lockValid := false.B
            respRr := (chosen === 4.U(3)).?(0.U(3), (chosen + 1.U(3)).asBits.bits(2, 0).asUInt)
          }.otherwise { lockValid := true.B; lockSrc := chosen }
        }

    for b <- 0 until 4 do io.bankResp(b).ready := bankRespReady(b)
    when((bypState === 4.U(3)) & bypRespReady) { bypState := 0.U(3) }

    // -----------------------------------------------------------------------
    // 5. Per-Core Independent 4-to-1 Probe Arbiter (Bank 0..3 -> DataCache h)
    // -----------------------------------------------------------------------
    for h <- 0 until localHarts do
      val pBusy = RegInit(false.B)
      val pOwner = RegInit(0.U(2))
      val pRr = RegInit(0.U(2))
      val pLock = RegInit(false.B)
      val pLockSrc = RegInit(0.U(2))
      val pValids = (0 until 4).map[Referable[Bool]](b => io.bankProbe(b)(h).request.valid)
      val pRawSel = DitDahA1MemoryArbiter.select(pValids, pRr)
      val pSel = pLock.?(pLockSrc, pRawSel)
      val pAny = pLock.?(
        (0 until 4).map(b => (pLockSrc === b.U(2)) & pValids(b)).reduce(_ | _),
        pValids.reduce(_ | _))

      val cp = io.probe(h)
      cp.clean.foreach(_ => ())
      cp.dropSet.foreach(_ := false.B)
      cp.dropLen.foreach(_ := 0.U(3))
      cp.request.valid := !pBusy & pAny
      cp.request.bits :<= io.bankProbe(0)(h).request.bits
      for b <- 1 until 4 do when(pSel === b.U(2)) { cp.request.bits :<= io.bankProbe(b)(h).request.bits }

      val ownerRespReady = Wire(Bool())
      ownerRespReady := false.B
      for b <- 0 until 4 do
        val bp = io.bankProbe(b)(h)
        bp.clean.foreach(_ := false.B)
        bp.request.ready := !pBusy & pAny & (pSel === b.U(2)) & cp.request.ready
        bp.response.valid := pBusy & (pOwner === b.U(2)) & cp.response.valid
        bp.response.bits :<= cp.response.bits
        when(pBusy & (pOwner === b.U(2))) { ownerRespReady := bp.response.ready }
      cp.response.ready := pBusy & ownerRespReady

      when(!pBusy & pAny) {
        when(cp.request.ready) {
          pLock := false.B
          pBusy := true.B
          pOwner := pSel
          pRr := (pSel === 3.U(2)).?(0.U(2), (pSel + 1.U(2)).asBits.bits(1, 0).asUInt)
        }.otherwise {
          pLock := true.B
          pLockSrc := pSel
        }
      }.otherwise {
        when(!pBusy) { pLock := false.B }
      }
      when(pBusy & cp.response.valid & cp.response.ready & cp.response.bits.last) {
        pBusy := false.B
      }

    // -----------------------------------------------------------------------
    // 6. Cluster External CoherentLink Bank + Bypass Mux / Demux
    //    Single port (axiMemPorts==1 or ring): 4 banks + bypass -> io.link.
    //    Multi-port single cluster (axiMemPorts in {2,4}): static bank-interleaved
    //    memLinks(0..N-1) with bypass on port 0 for 2x/4x external AXI bandwidth!
    // -----------------------------------------------------------------------
    if parameter.clusterCount == 1 && parameter.axiMemPorts > 1 then
      // Tie off unused single io.link when multi-port memLinks is active
      io.link.req.valid := false.B
      io.link.req.bits.opcode := 0.U(4); io.link.req.bits.addr := 0.U(64); io.link.req.bits.txnId := 0.U(link.txnIdBits)
      io.link.req.bits.srcId := 0.U(link.nodeIdBits); io.link.req.bits.dstId := 0.U(link.nodeIdBits); io.link.req.bits.size := 0.U(3)
      io.link.req.bits.mask := 0.U(8); io.link.req.bits.data := 0.U(64); io.link.req.bits.atomicOp := 0.U(5)
      io.link.req.bits.pbmt := 0.U(2); io.link.req.bits.fetch := false.B; io.link.req.bits.privileged := false.B
      io.link.req.bits.scEligible := false.B; io.link.req.bits.write := false.B; io.link.req.bits.cacheOp := 0.U(2)
      io.link.snp.ready := false.B
      io.link.rspOut.valid := false.B
      io.link.rspOut.bits.opcode := 0.U(3); io.link.rspOut.bits.txnId := 0.U(link.txnIdBits)
      io.link.rspOut.bits.srcId := 0.U(link.nodeIdBits); io.link.rspOut.bits.dstId := 0.U(link.nodeIdBits)
      io.link.rspOut.bits.fault := false.B; io.link.rspOut.bits.exclusiveOk := false.B; io.link.rspOut.bits.dirty := false.B
      io.link.rspIn.ready := true.B
      io.link.datOut.valid := false.B
      io.link.datOut.bits.opcode := 0.U(3); io.link.datOut.bits.txnId := 0.U(link.txnIdBits)
      io.link.datOut.bits.srcId := 0.U(link.nodeIdBits); io.link.datOut.bits.dstId := 0.U(link.nodeIdBits)
      io.link.datOut.bits.beat := 0.U(link.beatBits); io.link.datOut.bits.last := true.B
      io.link.datOut.bits.data := 0.U(dataBits); io.link.datOut.bits.mask := 0.U(dataBytes)
      io.link.datOut.bits.dirty := false.B; io.link.datOut.bits.fault := false.B; io.link.datOut.bits.exclusiveOk := false.B
      io.link.datIn.ready := true.B

      val nPorts = parameter.axiMemPorts
      val ports = io.memLinks.get
      for p <- 0 until nPorts do
        val banksHere = (0 until 4).filter(b => (b % nPorts) == p)
        val hasByp = p == 0
        val outPort = ports(p)
        val nReqSrc = banksHere.size + (if hasByp then 1 else 0)
        val srcBits = math.max(1, 32 - Integer.numberOfLeadingZeros(math.max(1, nReqSrc - 1)))

        // REQ mux for port p
        if nReqSrc == 1 then
          val b0 = banksHere.head
          outPort.req :<>= io.bankLink(b0).req
        else
          val pReqLock = RegInit(false.B)
          val pReqLockSrc = RegInit(0.U(srcBits))
          val pReqRr = RegInit(0.U(srcBits))
          val pReqCands = banksHere.map[Referable[Bool]](b => io.bankLink(b).req.valid) ++
            (if hasByp then Seq(bypState === 1.U(3)) else Seq.empty)
          val pReqSel = pReqLock.?(pReqLockSrc, DitDahA1MemoryArbiter.select(pReqCands, pReqRr))
          val pReqAny = pReqLock.?(
            (0 until nReqSrc).map(i => (pReqLockSrc === i.U(srcBits)) & pReqCands(i)).reduce(_ | _),
            pReqCands.reduce(_ | _))
          outPort.req.valid := pReqAny
          outPort.req.bits :<= io.bankLink(banksHere.head).req.bits
          for (b, idx) <- banksHere.zipWithIndex.drop(1) do
            when(pReqSel === idx.U(srcBits)) { outPort.req.bits :<= io.bankLink(b).req.bits }
          if hasByp then
            val bypIdx = banksHere.size
            when(pReqSel === bypIdx.U(srcBits)) {
              outPort.req.bits.opcode := bypReq.mem.write.?(CoherentReqOp.WriteNoSnp.U(4), CoherentReqOp.ReadNoSnp.U(4))
              outPort.req.bits.addr := bypReq.mem.address
              outPort.req.bits.txnId := (1.B(1) ## 0.B(link.txnIdBits - 1)).asUInt
              outPort.req.bits.srcId := (0.B(link.nodeIdBits - 2) ## io.clusterId.asBits).asUInt
              outPort.req.bits.dstId := 4.U(link.nodeIdBits)
              outPort.req.bits.size := bypReq.mem.size
              outPort.req.bits.mask := bypReq.mem.mask
              outPort.req.bits.data := bypReq.mem.data
              outPort.req.bits.atomicOp := (0.B(2) ## bypReq.mem.debug.getOrElse(false.B).asBits ## bypReq.hartId.asBits).asUInt
              outPort.req.bits.pbmt := bypReq.mem.pbmt.getOrElse(0.U(2))
              outPort.req.bits.fetch := bypReq.mem.fetch
              outPort.req.bits.privileged := bypReq.mem.privileged
              outPort.req.bits.scEligible := bypReq.mem.scEligible
              outPort.req.bits.write := bypReq.mem.write
              outPort.req.bits.cacheOp := bypReq.mem.cacheOperation
            }
          for (b, idx) <- banksHere.zipWithIndex do
            io.bankLink(b).req.ready := pReqAny & (pReqSel === idx.U(srcBits)) & outPort.req.ready
          when(pReqAny) {
            when(outPort.req.ready) {
              pReqLock := false.B
              pReqRr := (pReqSel === (nReqSrc - 1).U(srcBits)).?(0.U(srcBits), (pReqSel + 1.U(srcBits)).asBits.bits(srcBits - 1, 0).asUInt)
              if hasByp then
                when(pReqSel === banksHere.size.U(srcBits)) { bypReqFire := true.B }
            }.otherwise {
              pReqLock := true.B
              pReqLockSrc := pReqSel
            }
          }

        // SNP demux by addr[7:6] to banks owned by port p
        if banksHere.size == 1 then
          io.bankLink(banksHere.head).snp :<>= outPort.snp
        else
          val pSnpBank = outPort.snp.bits.addr.asBits.bits(7, 6).asUInt
          val pSnpReady = Wire(Bool()); pSnpReady := false.B
          for b <- banksHere do
            io.bankLink(b).snp.valid := outPort.snp.valid & (pSnpBank === b.U(2))
            io.bankLink(b).snp.bits :<= outPort.snp.bits
            when(pSnpBank === b.U(2)) { pSnpReady := io.bankLink(b).snp.ready }
          outPort.snp.ready := pSnpReady

        // RSP_OUT mux for banks owned by port p
        if banksHere.size == 1 then
          outPort.rspOut :<>= io.bankLink(banksHere.head).rspOut
        else
          val pRspLock = RegInit(false.B)
          val pRspLockSrc = RegInit(false.B)
          val pRspRr = RegInit(false.B)
          val c0 = io.bankLink(banksHere(0)).rspOut.valid
          val c1 = io.bankLink(banksHere(1)).rspOut.valid
          val pRspSel = pRspLock.?(pRspLockSrc, (c0 & c1).?(pRspRr, c1))
          val pRspAny = pRspLock.?(pRspLockSrc.?(c1, c0), c0 | c1)
          outPort.rspOut.valid := pRspAny
          outPort.rspOut.bits :<= io.bankLink(banksHere(0)).rspOut.bits
          when(pRspSel) { outPort.rspOut.bits :<= io.bankLink(banksHere(1)).rspOut.bits }
          io.bankLink(banksHere(0)).rspOut.ready := pRspAny & !pRspSel & outPort.rspOut.ready
          io.bankLink(banksHere(1)).rspOut.ready := pRspAny & pRspSel & outPort.rspOut.ready
          when(pRspAny) {
            when(outPort.rspOut.ready) { pRspLock := false.B; pRspRr := !pRspSel }
              .otherwise { pRspLock := true.B; pRspLockSrc := pRspSel }
          }

        // DAT_OUT frame-locked mux for port p
        if nReqSrc == 1 then
          outPort.datOut :<>= io.bankLink(banksHere.head).datOut
        else
          val pDatLock = RegInit(false.B)
          val pDatLockSrc = RegInit(0.U(srcBits))
          val pDatRr = RegInit(0.U(srcBits))
          val pDatCands = banksHere.map[Referable[Bool]](b => io.bankLink(b).datOut.valid) ++
            (if hasByp then Seq(bypState === 2.U(3)) else Seq.empty)
          val pDatSel = pDatLock.?(pDatLockSrc, DitDahA1MemoryArbiter.select(pDatCands, pDatRr))
          val pDatAny = pDatLock.?(
            (0 until nReqSrc).map(i => (pDatLockSrc === i.U(srcBits)) & pDatCands(i)).reduce(_ | _),
            pDatCands.reduce(_ | _))
          outPort.datOut.valid := pDatAny
          outPort.datOut.bits :<= io.bankLink(banksHere.head).datOut.bits
          for (b, idx) <- banksHere.zipWithIndex.drop(1) do
            when(pDatSel === idx.U(srcBits)) { outPort.datOut.bits :<= io.bankLink(b).datOut.bits }
          if hasByp then
            val bypIdx = banksHere.size
            when(pDatSel === bypIdx.U(srcBits)) {
              outPort.datOut.bits.opcode := CoherentDatOp.NonCopyBackWrData.U(3)
              outPort.datOut.bits.txnId := (1.B(1) ## 0.B(link.txnIdBits - 1)).asUInt
              outPort.datOut.bits.srcId := (0.B(link.nodeIdBits - 2) ## io.clusterId.asBits).asUInt
              outPort.datOut.bits.dstId := 4.U(link.nodeIdBits)
              outPort.datOut.bits.beat := 0.U(link.beatBits)
              outPort.datOut.bits.last := true.B
              outPort.datOut.bits.data := bypReq.mem.data
              outPort.datOut.bits.mask := bypReq.mem.mask
              outPort.datOut.bits.dirty := false.B
              outPort.datOut.bits.fault := false.B
              outPort.datOut.bits.exclusiveOk := false.B
            }
          for (b, idx) <- banksHere.zipWithIndex do
            io.bankLink(b).datOut.ready := pDatAny & (pDatSel === idx.U(srcBits)) & outPort.datOut.ready
          when(pDatAny) {
            when(outPort.datOut.ready) {
              if hasByp then when(pDatSel === banksHere.size.U(srcBits)) { bypDatFire := true.B }
              when(outPort.datOut.bits.last) {
                pDatLock := false.B
                pDatRr := (pDatSel === (nReqSrc - 1).U(srcBits)).?(0.U(srcBits), (pDatSel + 1.U(srcBits)).asBits.bits(srcBits - 1, 0).asUInt)
              }.otherwise {
                pDatLock := true.B
                pDatLockSrc := pDatSel
              }
            }.otherwise {
              pDatLock := true.B
              pDatLockSrc := pDatSel
            }
          }

        // RSP_IN & DAT_IN demux for port p
        val pRspIsByp = if hasByp then outPort.rspIn.bits.txnId.asBits.bit(link.txnIdBits - 1) else false.B
        val pRspBank = outPort.rspIn.bits.txnId.asBits.bits(3, 2).asUInt
        outPort.rspIn.ready := true.B
        for b <- banksHere do
          io.bankLink(b).rspIn.valid := outPort.rspIn.valid & !pRspIsByp & (if banksHere.size == 1 then true.B else pRspBank === b.U(2))
          io.bankLink(b).rspIn.bits :<= outPort.rspIn.bits

        val pDatIsByp = if hasByp then outPort.datIn.bits.txnId.asBits.bit(link.txnIdBits - 1) else false.B
        val pDatBank = outPort.datIn.bits.txnId.asBits.bits(3, 2).asUInt
        outPort.datIn.ready := true.B
        for b <- banksHere do
          io.bankLink(b).datIn.valid := outPort.datIn.valid & !pDatIsByp & (if banksHere.size == 1 then true.B else pDatBank === b.U(2))
          io.bankLink(b).datIn.bits :<= outPort.datIn.bits
    else
      // REQ (5-to-1 stall-locked RR: banks 0..3 + bypass=4; bypass uses txnId[5]=1)
      val reqLock = RegInit(false.B)
      val reqLockSrc = RegInit(0.U(3))
      val reqRr = RegInit(0.U(3))
      val reqCands = (0 until 4).map(b => io.bankLink(b).req.valid) :+ (bypState === 1.U(3))
      val reqSel = reqLock.?(reqLockSrc, DitDahA1MemoryArbiter.select(reqCands, reqRr))
      val reqAny = reqLock.?(
        (0 until 5).map(s => (reqLockSrc === s.U(3)) & reqCands(s)).reduce(_ | _),
        reqCands.reduce(_ | _))
      io.link.req.valid := reqAny
      io.link.req.bits :<= io.bankLink(0).req.bits
      for b <- 1 until 4 do when(reqSel === b.U(3)) { io.link.req.bits :<= io.bankLink(b).req.bits }
      when(reqSel === 4.U(3)) {
        io.link.req.bits.opcode := bypReq.mem.write.?(CoherentReqOp.WriteNoSnp.U(4), CoherentReqOp.ReadNoSnp.U(4))
        io.link.req.bits.addr := bypReq.mem.address
        io.link.req.bits.txnId := (1.B(1) ## 0.B(link.txnIdBits - 1)).asUInt
        io.link.req.bits.srcId := (0.B(link.nodeIdBits - 2) ## io.clusterId.asBits).asUInt
        io.link.req.bits.dstId := 4.U(link.nodeIdBits)
        io.link.req.bits.size := bypReq.mem.size
        io.link.req.bits.mask := bypReq.mem.mask
        io.link.req.bits.data := bypReq.mem.data
        io.link.req.bits.atomicOp := (0.B(2) ## bypReq.mem.debug.getOrElse(false.B).asBits ## bypReq.hartId.asBits).asUInt
        io.link.req.bits.pbmt := bypReq.mem.pbmt.getOrElse(0.U(2))
        io.link.req.bits.fetch := bypReq.mem.fetch
        io.link.req.bits.privileged := bypReq.mem.privileged
        io.link.req.bits.scEligible := bypReq.mem.scEligible
        io.link.req.bits.write := bypReq.mem.write
        io.link.req.bits.cacheOp := bypReq.mem.cacheOperation
      }
      for b <- 0 until 4 do io.bankLink(b).req.ready := reqAny & (reqSel === b.U(3)) & io.link.req.ready
      when(reqAny) {
        when(io.link.req.ready) {
          reqLock := false.B
          reqRr := (reqSel === 4.U(3)).?(0.U(3), (reqSel + 1.U(3)).asBits.bits(2, 0).asUInt)
          when(reqSel === 4.U(3)) { bypReqFire := true.B }
        }.otherwise {
          reqLock := true.B
          reqLockSrc := reqSel
        }
      }

      // SNP demux by addr[7:6] directly to target bank
      val snpBank = io.link.snp.bits.addr.asBits.bits(7, 6).asUInt
      val snpReady = Wire(Bool()); snpReady := false.B
      for b <- 0 until 4 do
        io.bankLink(b).snp.valid := io.link.snp.valid & (snpBank === b.U(2))
        io.bankLink(b).snp.bits :<= io.link.snp.bits
        when(snpBank === b.U(2)) { snpReady := io.bankLink(b).snp.ready }
      io.link.snp.ready := snpReady

      // RSP_OUT (4-to-1 stall-locked RR from banks 0..3)
      val rspLock = RegInit(false.B)
      val rspLockSrc = RegInit(0.U(2))
      val rspRr = RegInit(0.U(2))
      val rspCands = (0 until 4).map[Referable[Bool]](b => io.bankLink(b).rspOut.valid)
      val rspSel = rspLock.?(rspLockSrc, DitDahA1MemoryArbiter.select(rspCands, rspRr))
      val rspAny = rspLock.?(
        (0 until 4).map(b => (rspLockSrc === b.U(2)) & rspCands(b)).reduce(_ | _),
        rspCands.reduce(_ | _))
      io.link.rspOut.valid := rspAny
      io.link.rspOut.bits :<= io.bankLink(0).rspOut.bits
      for b <- 1 until 4 do when(rspSel === b.U(2)) { io.link.rspOut.bits :<= io.bankLink(b).rspOut.bits }
      for b <- 0 until 4 do io.bankLink(b).rspOut.ready := rspAny & (rspSel === b.U(2)) & io.link.rspOut.ready
      when(rspAny) {
        when(io.link.rspOut.ready) {
          rspLock := false.B
          rspRr := (rspSel + 1.U(2)).asBits.bits(1, 0).asUInt
        }.otherwise {
          rspLock := true.B
          rspLockSrc := rspSel
        }
      }

      // DAT_OUT (5-to-1 with frame lock until last: banks 0..3 + bypass write=4)
      val datLock = RegInit(false.B)
      val datLockSrc = RegInit(0.U(3))
      val datRr = RegInit(0.U(3))
      val datCands = (0 until 4).map(b => io.bankLink(b).datOut.valid) :+ (bypState === 2.U(3))
      val datSel = datLock.?(datLockSrc, DitDahA1MemoryArbiter.select(datCands, datRr))
      val datAny = datLock.?(
        (0 until 5).map(s => (datLockSrc === s.U(3)) & datCands(s)).reduce(_ | _),
        datCands.reduce(_ | _))
      io.link.datOut.valid := datAny
      io.link.datOut.bits :<= io.bankLink(0).datOut.bits
      for b <- 1 until 4 do when(datSel === b.U(3)) { io.link.datOut.bits :<= io.bankLink(b).datOut.bits }
      when(datSel === 4.U(3)) {
        io.link.datOut.bits.opcode := CoherentDatOp.NonCopyBackWrData.U(3)
        io.link.datOut.bits.txnId := (1.B(1) ## 0.B(link.txnIdBits - 1)).asUInt
        io.link.datOut.bits.srcId := (0.B(link.nodeIdBits - 2) ## io.clusterId.asBits).asUInt
        io.link.datOut.bits.dstId := 4.U(link.nodeIdBits)
        io.link.datOut.bits.beat := 0.U(link.beatBits)
        io.link.datOut.bits.last := true.B
        io.link.datOut.bits.data := bypReq.mem.data
        io.link.datOut.bits.mask := bypReq.mem.mask
        io.link.datOut.bits.dirty := false.B
        io.link.datOut.bits.fault := false.B
        io.link.datOut.bits.exclusiveOk := false.B
      }
      for b <- 0 until 4 do io.bankLink(b).datOut.ready := (datSel === b.U(3)) & io.link.datOut.ready
      when(datAny) {
        when(io.link.datOut.ready) {
          when(datSel === 4.U(3)) { bypDatFire := true.B }
          when(io.link.datOut.bits.last) {
            datLock := false.B
            datRr := (datSel === 4.U(3)).?(0.U(3), (datSel + 1.U(3)).asBits.bits(2, 0).asUInt)
          }.otherwise {
            datLock := true.B
            datLockSrc := datSel
          }
        }.otherwise {
          datLock := true.B
          datLockSrc := datSel
        }
      }

      // RSP_IN & DAT_IN demux by txnId (txnId[5]=1 -> bypass, else txnId[3:2] -> bankId)
      val rspInIsByp = io.link.rspIn.bits.txnId.asBits.bit(link.txnIdBits - 1)
      val rspInBank = io.link.rspIn.bits.txnId.asBits.bits(3, 2).asUInt
      io.link.rspIn.ready := true.B
      for b <- 0 until 4 do
        io.bankLink(b).rspIn.valid := io.link.rspIn.valid & !rspInIsByp & (rspInBank === b.U(2))
        io.bankLink(b).rspIn.bits :<= io.link.rspIn.bits

      val datInIsByp = io.link.datIn.bits.txnId.asBits.bit(link.txnIdBits - 1)
      val datInBank = io.link.datIn.bits.txnId.asBits.bits(3, 2).asUInt
      io.link.datIn.ready := true.B
      for b <- 0 until 4 do
        io.bankLink(b).datIn.valid := io.link.datIn.valid & !datInIsByp & (datInBank === b.U(2))
        io.bankLink(b).datIn.bits :<= io.link.datIn.bits

    val bypLink = io.memLinks.map(_(0)).getOrElse(io.link)
    val bypRsp = bypLink.rspIn
    val bypDat = bypLink.datIn
    val gotRsp = bypRsp.valid & bypRsp.bits.txnId.asBits.bit(link.txnIdBits - 1)
    val gotDat = bypDat.valid & bypDat.bits.txnId.asBits.bit(link.txnIdBits - 1)
    val bypDone = RegInit(false.B)
    val bypCompletion = (gotRsp | gotDat) & (bypReqFire | (bypState === 2.U(3)) | (bypState === 3.U(3)))
    when(bypReqFire) { bypState := bypReq.mem.write.?(2.U(3), 3.U(3)) }
    when(bypDatFire) { bypState := 3.U(3) }
    when(bypCompletion) {
      bypDone := true.B
      bypFault := (gotRsp & bypRsp.bits.fault) | (gotDat & bypDat.bits.fault)
      when(gotDat) { bypData := bypDat.bits.data.asBits.bits(63, 0).asUInt }
    }
    when((bypDone | bypCompletion) & (bypDatFire | (bypReqFire & !bypReq.mem.write) | (bypState === 3.U(3)))) {
      bypDone := false.B
      bypState := 4.U(3)
    }
    when(bypAccept) {
      bypReq :<= coreReqBits(0)
      for h <- 1 until localHarts do when(bypSel === h.U(2)) { bypReq :<= coreReqBits(h) }
      val chosen = (0 until localHarts).map(h => bypSel === h.U(2))
      val issue = chosen.indices.map(h => bypassAllowed(h) & (coreReqBits(h).mem.cacheOperation =/= 3.U(2)))
      bypFault := !balancedReduce(chosen.indices.map(h => chosen(h) & bypassAllowed(h)))(_ | _)
      bypData := 0.U(64)
      bypState := balancedReduce(chosen.indices.map(h => chosen(h) & issue(h)))(_ | _).?(1.U(3), 4.U(3))
      if localHarts > 1 then
        bypRr := (bypSel === (localHarts - 1).U(2)).?(0.U(2), (bypSel + 1.U(2)).asBits.bits(1, 0).asUInt)
    }

    io.idle.foreach { xbarIdle =>
      val noCoreReq = !balancedReduce(coreReqValid.map[Referable[Bool]](identity))(_ | _)
      val noBankResp = !balancedReduce((0 until 4).map[Referable[Bool]](b => io.bankResp(b).valid))(_ | _)
      val noProbe = !balancedReduce((0 until localHarts).map(h => io.probe(h).request.valid | io.probe(h).response.valid))(_ | _)
      def linkQuiet(lp: Referable[CoherentLinkPort]): Referable[Bool] =
        !((lp.req.valid | lp.snp.valid) | (lp.rspOut.valid | lp.rspIn.valid) | (lp.datOut.valid | lp.datIn.valid))
      val noLinks = if parameter.clusterCount == 1 && parameter.axiMemPorts > 1 then
        balancedReduce((0 until parameter.axiMemPorts).map(p => linkQuiet(io.memLinks.get(p))))(_ & _)
      else linkQuiet(io.link)
      xbarIdle := ((bypState === 0.U(3)) & noCoreReq & noBankResp) & (noProbe & noLinks)
    }

    DitDahA1InterconnectFormal.clusterCrossbar(parameter, io, bypAccept, bypState, bypReq, bypFault)
