// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1DmaCoherenceBridgeIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val dmaAxi = Flipped(new AxiBundle(parameter.axiParameter))
  val link = Aligned(new CoherentLinkPort(parameter.coherentLinkParameter))

/** Standard AXI4 Slave to CoherentLink Requester bridge for IO-coherent DMA.
  *
  * Uses non-caching requester nodeId=8 (srcId[3]=1) so Home Nodes / Cluster L2
  * banks snoop all CPU caches (never excluding cluster 0) without polluting
  * directory sharer bits. Supports single-beat and multi-beat INCR reads/writes
  * with arbitrary partial byte strobes and PMA range checking.
  */
@generator
object DitDahA1DmaCoherenceBridge extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1DmaCoherenceBridgeIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1DmaCoherenceBridge"

  private def mergeWord(oldWord: Referable[UInt], newWord: Referable[UInt], strb: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until 8).reverse.map { b =>
      val nb = newWord.asBits.bits(b * 8 + 7, b * 8)
      val ob = oldWord.asBits.bits(b * 8 + 7, b * 8)
      strb.asBits.bit(b).?(nb, ob)
    }.reduce(_ ## _).asUInt

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1DmaCoherenceBridgeIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lp = parameter.coherentLinkParameter
    val axi = io.dmaAxi
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiWords = axiBits / 64
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val linkBits = lp.dataBits
    val linkBytes = lp.dataBytes
    val linkWords = linkBits / 64
    val lineBeats = lp.lineBeats
    val beatBits = lp.beatBits
    val nStations = if parameter.clusterCount <= 2 then 2 else 4

    // Non-caching DMA requester ignores incoming snoops & never emits rspOut
    io.link.snp.ready := true.B
    io.link.rspOut.valid := false.B
    io.link.rspOut.bits.opcode := 0.U(3)
    io.link.rspOut.bits.txnId := 0.U(lp.txnIdBits)
    io.link.rspOut.bits.srcId := 8.U(lp.nodeIdBits)
    io.link.rspOut.bits.dstId := 0.U(lp.nodeIdBits)
    io.link.rspOut.bits.fault := false.B
    io.link.rspOut.bits.exclusiveOk := false.B
    io.link.rspOut.bits.dirty := false.B
    // Class-2 sinks always drain cleanly
    io.link.datIn.ready := true.B
    io.link.rspIn.ready := true.B

    def targetHnDst(addr: Referable[UInt])(using Block): Referable[UInt] =
      if parameter.clusterCount <= 1 then 4.U(lp.nodeIdBits)
      else if nStations == 2 then (0.B(lp.nodeIdBits - 3) ## 1.B(1) ## 0.B(1) ## addr.asBits.bit(8).asBits).asUInt
      else (0.B(lp.nodeIdBits - 3) ## 1.B(1) ## addr.asBits.bits(9, 8)).asUInt

    def pmaAllowed(addr64: Referable[UInt], isWrite: Boolean)(using Block): Referable[Bool] =
      val regions = parameter.memoryRegions.filter(r => !r.device && r.dataCacheable && (if isWrite then r.writable else r.readable) && r.size >= 64)
      if regions.isEmpty then false.B
      else regions.map { r =>
        val lineBase = (addr64.asBits.bits(63, 6) ## 0.B(6)).asUInt
        (lineBase >= r.base.U(64)) & (lineBase <= (r.base + r.size - 64).U(64))
      }.reduce(_ | _)

    def beatStep(sz: Referable[UInt])(using Block): Referable[UInt] =
      val step = Wire(UInt(64))
      step := 1.U(64)
      for s <- 1 to axiSizeLog do
        when(sz === s.U(3)) { step := (1 << s).U(64) }
      step

    def alignToSize(addr: Referable[UInt], sz: Referable[UInt])(using Block): Referable[UInt] =
      val aligned = Wire(UInt(64))
      aligned := addr
      for s <- 1 to axiSizeLog do
        when(sz === s.U(3)) { aligned := (addr.asBits.bits(63, s) ## 0.B(s)).asUInt }
      aligned

    // States:
    //  0 = IDLE
    //  1 = RD_SEND_REQ  (issue CoherentReqOp.ReadShared for current 64B line)
    //  2 = RD_WAIT_DAT  (collect CoherentDatOp.CompData beats into lineBuf)
    //  3 = RD_SEND_R    (stream AXI R beats within current 64B line)
    //  4 = WR_COLLECT_W (accept AXI W beats into lineBuf / maskBuf)
    //  5 = WR_SEND_REQ  (issue CoherentReqOp.WriteUnique for current 64B line)
    //  6 = WR_SEND_DAT  (stream lineBeats of DMA data + byte masks on datOut)
    //  7 = WR_WAIT_RSP  (wait WriteResp on rspIn)
    //  8 = WR_SEND_B    (return AXI B)
    val state = RegInit(0.U(4))
    val curAddr = RegInit(0.U(64))
    val curLineAddr = RegInit(0.U(64))
    val curId = RegInit(0.U(parameter.axiIdBits))
    val curLen = RegInit(0.U(8))
    val curSize = RegInit(0.U(3))
    val curBeat = RegInit(0.U(8))
    val curBurstOk = RegInit(true.B)
    val curFault = RegInit(false.B)
    val curWrDone = RegInit(false.B)
    val linkBeat = RegInit(0.U(beatBits))
    val lineBuf = Seq.fill(8)(RegInit(0.U(64)))
    val maskBuf = Seq.fill(8)(RegInit(0.U(8)))

    val padBits = 64 - parameter.physicalAddressBits
    val arAddr64 = (if padBits > 0 then (0.B(padBits) ## axi.ar.bits.addr.asBits).asUInt else axi.ar.bits.addr)
    val awAddr64 = (if padBits > 0 then (0.B(padBits) ## axi.aw.bits.addr.asBits).asUInt else axi.aw.bits.addr)

    // Round-robin priority between AR and AW in IDLE
    val prefWr = RegInit(false.B)
    val acceptAr = (state === 0.U(4)) & axi.ar.valid & (!axi.aw.valid | !prefWr)
    val acceptAw = (state === 0.U(4)) & axi.aw.valid & (!axi.ar.valid | prefWr)
    axi.ar.ready := (state === 0.U(4)) & (!axi.aw.valid | !prefWr)
    axi.aw.ready := (state === 0.U(4)) & (!axi.ar.valid | prefWr)

    when(acceptAr) {
      prefWr := true.B
      curAddr := arAddr64
      curLineAddr := (arAddr64.asBits.bits(63, 6) ## 0.B(6)).asUInt
      curId := axi.ar.bits.id
      curLen := axi.ar.bits.len
      curSize := axi.ar.bits.size
      curBeat := 0.U(8)
      val ok = (axi.ar.bits.burst === 1.U(2)) & (axi.ar.bits.size <= axiSizeLog.U(3)) & pmaAllowed(arAddr64, false)
      curBurstOk := (axi.ar.bits.burst === 1.U(2)) & (axi.ar.bits.size <= axiSizeLog.U(3))
      curFault := !ok
      for s <- 0 until 8 do lineBuf(s) := 0.U(64)
      state := ok.?(1.U(4), 3.U(4))
    }

    when(acceptAw) {
      prefWr := false.B
      curAddr := awAddr64
      curLineAddr := (awAddr64.asBits.bits(63, 6) ## 0.B(6)).asUInt
      curId := axi.aw.bits.id
      curLen := axi.aw.bits.len
      curSize := axi.aw.bits.size
      curBeat := 0.U(8)
      val bOk = (axi.aw.bits.burst === 1.U(2)) & (axi.aw.bits.size <= axiSizeLog.U(3))
      curBurstOk := bOk
      curFault := !bOk
      curWrDone := false.B
      for s <- 0 until 8 do { lineBuf(s) := 0.U(64); maskBuf(s) := 0.U(8) }
      state := 4.U(4)
    }

    // CoherentLink REQ (RD_SEND_REQ = 1, WR_SEND_REQ = 5; reserved txnIds 62/63 avoid cluster Bank 0 collisions)
    val dmaRdTxn = ((1 << lp.txnIdBits) - 2).U(lp.txnIdBits)
    val dmaWrTxn = ((1 << lp.txnIdBits) - 1).U(lp.txnIdBits)
    val reqIsRd = state === 1.U(4)
    val reqIsWr = state === 5.U(4)
    io.link.req.valid := reqIsRd | reqIsWr
    io.link.req.bits.opcode := reqIsWr.?(CoherentReqOp.WriteUnique.U(4), CoherentReqOp.ReadShared.U(4))
    io.link.req.bits.addr := curLineAddr
    io.link.req.bits.txnId := reqIsWr.?(dmaWrTxn, dmaRdTxn)
    io.link.req.bits.srcId := 8.U(lp.nodeIdBits)
    io.link.req.bits.dstId := targetHnDst(curLineAddr)
    io.link.req.bits.size := 6.U(3)
    io.link.req.bits.mask := 255.U(8)
    io.link.req.bits.data := 0.U(64)
    io.link.req.bits.atomicOp := 0.U(5)
    io.link.req.bits.pbmt := 0.U(2)
    io.link.req.bits.fetch := false.B
    io.link.req.bits.privileged := true.B
    io.link.req.bits.scEligible := false.B
    io.link.req.bits.write := reqIsWr
    io.link.req.bits.cacheOp := 0.U(2)

    when(reqIsRd & io.link.req.ready) {
      state := 2.U(4)
    }
    when(reqIsWr & io.link.req.ready) {
      linkBeat := 0.U(beatBits)
      state := 6.U(4)
    }

    // RD_WAIT_DAT (state 2): collect coherent 64B line from Home Node / Cluster
    when((state === 2.U(4)) & io.link.datIn.valid) {
      val d = io.link.datIn.bits
      for b <- 0 until lineBeats do
        when(d.beat === b.U(beatBits)) {
          for w <- 0 until linkWords do
            lineBuf(b * linkWords + w) := d.data.asBits.bits(w * 64 + 63, w * 64).asUInt
        }
      curFault := curFault | d.fault
      when(d.last) { state := 3.U(4) }
    }

    // RD_SEND_R (state 3): stream AXI R beats from lineBuf (crossing 64B line fetches next line!)
    val rdSliceIdx = if (64 / axiBytes) == 1 then 0.U(1) else curAddr.asBits.bits(5, axiSizeLog).asUInt
    val rdBeatData = Wire(UInt(axiBits))
    rdBeatData := (0 until axiWords).reverse.map(w => lineBuf(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until (64 / axiBytes) do
      when(rdSliceIdx === b.U(6 - axiSizeLog)) {
        rdBeatData := (0 until axiWords).reverse.map(w => lineBuf(b * axiWords + w).asBits).reduce(_ ## _).asUInt
      }

    axi.r.valid := state === 3.U(4)
    axi.r.bits.data := curFault.?(0.U(axiBits), rdBeatData)
    axi.r.bits.resp := curFault.?(2.U(2), 0.U(2))
    axi.r.bits.id := curId
    axi.r.bits.last := curBeat === curLen

    when((state === 3.U(4)) & axi.r.ready) {
      when(curBeat === curLen) {
        state := 0.U(4)
      }.otherwise {
        val nextAddr = (alignToSize(curAddr, curSize) + beatStep(curSize)).asBits.bits(63, 0).asUInt
        val nextLine = (nextAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
        val crossedLine = nextLine =/= curLineAddr
        curAddr := nextAddr
        curBeat := (curBeat + 1.U(8)).asBits.bits(7, 0).asUInt
        when(crossedLine) {
          curLineAddr := nextLine
          val okNext = curBurstOk & pmaAllowed(nextAddr, false)
          curFault := !okNext
          for s <- 0 until 8 do lineBuf(s) := 0.U(64)
          state := okNext.?(1.U(4), 3.U(4))
        }
      }
    }

    // WR_COLLECT_W (state 4): accept AXI W beats into 64B staging buffer, flushing each 64B line atomically
    axi.w.ready := state === 4.U(4)
    when((state === 4.U(4)) & axi.w.valid) {
      val wrSliceIdx = if (64 / axiBytes) == 1 then 0.U(1) else curAddr.asBits.bits(5, axiSizeLog).asUInt
      for b <- 0 until (64 / axiBytes) do
        val hitSlice = if (64 / axiBytes) == 1 then true.B else wrSliceIdx === b.U(6 - axiSizeLog)
        when(hitSlice) {
          for w <- 0 until axiWords do
            val slot = b * axiWords + w
            val wd = axi.w.bits.data.asBits.bits(w * 64 + 63, w * 64).asUInt
            val ws = axi.w.bits.strb.asBits.bits(w * 8 + 7, w * 8).asUInt
            lineBuf(slot) := mergeWord(lineBuf(slot), wd, ws)
            maskBuf(slot) := (maskBuf(slot).asBits | ws.asBits).asUInt
        }
      val isLastW = axi.w.bits.last | (curBeat === curLen)
      val nextAddr = (alignToSize(curAddr, curSize) + beatStep(curSize)).asBits.bits(63, 0).asUInt
      val nextLine = (nextAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
      val crossedLine = !isLastW & (nextLine =/= curLineAddr)
      val linePmaOk = curBurstOk & pmaAllowed(curLineAddr, true)
      curAddr := nextAddr
      curBeat := (curBeat + 1.U(8)).asBits.bits(7, 0).asUInt
      when(isLastW) {
        curWrDone := true.B
        when(linePmaOk) {
          state := 5.U(4)
        }.otherwise {
          curFault := true.B
          state := 8.U(4)
        }
      }.otherwise {
        when(crossedLine) {
          when(linePmaOk) {
            state := 5.U(4)
          }.otherwise {
            curFault := true.B
            curLineAddr := nextLine
            for s <- 0 until 8 do { lineBuf(s) := 0.U(64); maskBuf(s) := 0.U(8) }
          }
        }
      }
    }

    // WR_SEND_DAT (state 6): emit lineBeats of DMA data + per-beat byte strobes on datOut
    val datPayload = Wire(UInt(linkBits))
    val datMask = Wire(UInt(linkBytes))
    datPayload := (0 until linkWords).reverse.map(w => lineBuf(w).asBits).reduce(_ ## _).asUInt
    datMask := (0 until linkWords).reverse.map(w => maskBuf(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until lineBeats do
      when(linkBeat === b.U(beatBits)) {
        datPayload := (0 until linkWords).reverse.map(w => lineBuf(b * linkWords + w).asBits).reduce(_ ## _).asUInt
        datMask := (0 until linkWords).reverse.map(w => maskBuf(b * linkWords + w).asBits).reduce(_ ## _).asUInt
      }

    io.link.datOut.valid := state === 6.U(4)
    io.link.datOut.bits.opcode := CoherentDatOp.NonCopyBackWrData.U(3)
    io.link.datOut.bits.txnId := dmaWrTxn
    io.link.datOut.bits.srcId := 8.U(lp.nodeIdBits)
    io.link.datOut.bits.dstId := targetHnDst(curLineAddr)
    io.link.datOut.bits.beat := linkBeat
    io.link.datOut.bits.last := linkBeat === (lineBeats - 1).U(beatBits)
    io.link.datOut.bits.data := datPayload
    io.link.datOut.bits.mask := datMask
    io.link.datOut.bits.dirty := false.B
    io.link.datOut.bits.fault := false.B
    io.link.datOut.bits.exclusiveOk := false.B

    when((state === 6.U(4)) & io.link.datOut.ready) {
      when(linkBeat === (lineBeats - 1).U(beatBits)) {
        linkBeat := 0.U(beatBits)
        state := 7.U(4)
      }.otherwise {
        linkBeat := (linkBeat + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt
      }
    }

    // WR_WAIT_RSP (state 7)
    when((state === 7.U(4)) & io.link.rspIn.valid) {
      curFault := curFault | io.link.rspIn.bits.fault
      when(curWrDone) {
        state := 8.U(4)
      }.otherwise {
        curLineAddr := (curAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
        for s <- 0 until 8 do { lineBuf(s) := 0.U(64); maskBuf(s) := 0.U(8) }
        state := 4.U(4)
      }
    }

    // WR_SEND_B (state 8)
    axi.b.valid := state === 8.U(4)
    axi.b.bits.id := curId
    axi.b.bits.resp := curFault.?(2.U(2), 0.U(2))
    when((state === 8.U(4)) & axi.b.ready) { state := 0.U(4) }

    DitDahA1InterconnectFormal.dmaBridge(parameter, io, state, curAddr, curLineAddr, curId, curSize, curBeat, curBurstOk)

class DitDahA1SingleClusterDmaCoordIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  private val lp = parameter.coherentLinkParameter
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val clusterLinks = Flipped(Vec(parameter.axiMemPorts, new CoherentLinkPort(lp)))
  val dmaLink = Flipped(new CoherentLinkPort(lp))
  val memLinks = Aligned(Vec(parameter.axiMemPorts, new CoherentLinkPort(lp)))

/** Single-cluster coherent DMA coordinator bridging a 1..4-hart DitDahA1Cluster
  * (with 1, 2, or 4 interleaved memory channels) and DitDahA1DmaCoherenceBridge.
  *
  * Holds a line-level lock blocking cluster memory requests to the active DMA
  * cache line while snooping cluster L2/L1 via SnpShared / SnpCleanInvalid,
  * merging partial byte masks, and writing back dirty/merged lines to DRAM.
  */
@generator
object DitDahA1SingleClusterDmaCoord extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1SingleClusterDmaCoordIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1SingleClusterDmaCoord"

  private def mergeBeat(oldBeat: Referable[UInt], newBeat: Referable[UInt], byteMask: Referable[UInt], bytes: Int)
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until bytes).reverse.map { b =>
      val nb = newBeat.asBits.bits(b * 8 + 7, b * 8)
      val ob = oldBeat.asBits.bits(b * 8 + 7, b * 8)
      byteMask.asBits.bit(b).?(nb, ob)
    }.reduce(_ ## _).asUInt

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1SingleClusterDmaCoordIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lp = parameter.coherentLinkParameter
    val nPorts = parameter.axiMemPorts
    val portBits = math.max(1, Integer.numberOfTrailingZeros(nPorts))
    val dataBits = lp.dataBits
    val dataBytes = lp.dataBytes
    val lineBeats = lp.lineBeats
    val beatBits = lp.beatBits
    val allMask = ((BigInt(1) << dataBytes) - 1).U(dataBytes)

    // DMA transactions use reserved txnId = 63 (0x3F, distinct from cluster bank txnIds 0..15 & bypass 32!)
    val dmaMemTxn = ((1 << lp.txnIdBits) - 1).U(lp.txnIdBits)
    val dmaSnpTxn = ((1 << lp.txnIdBits) - 2).U(lp.txnIdBits)

    // States:
    //  0 = IDLE
    //  1 = RECV_DMA_DAT  (collect WriteUnique DAT_OUT beats from dmaLink)
    //  2 = SEND_SNP      (issue SnpShared / SnpCleanInvalid to cluster port p)
    //  3 = WAIT_SNP      (wait SnpResp and optional SnpRespData from cluster)
    //  4 = MEM_RD_REQ    (fetch base 64B line from memLinks(p))
    //  5 = MEM_RD_WAIT   (collect base 64B line from memLinks(p).datIn)
    //  6 = MEM_WB_REQ    (issue WriteBackFull to memLinks(p))
    //  7 = MEM_WB_DAT    (stream 64B merged/dirty line to memLinks(p).datOut)
    //  8 = MEM_WB_WAIT   (wait WriteResp from memLinks(p).rspIn)
    //  9 = DMA_SEND_DAT  (return CompData to dmaLink.datIn)
    // 10 = DMA_SEND_RSP  (return WriteResp to dmaLink.rspIn)
    val state = RegInit(0.U(4))
    val dmaReq = Reg(new CoherentReq(lp))
    val dmaIsWr = RegInit(false.B)
    val dmaPort = RegInit(0.U(portBits))
    val dmaData = Seq.fill(lineBeats)(RegInit(0.U(dataBits)))
    val dmaMask = Seq.fill(lineBeats)(RegInit(0.U(dataBytes)))
    val baseLine = Seq.fill(lineBeats)(RegInit(0.U(dataBits)))
    val beat = RegInit(0.U(beatBits))
    val gotSnpRsp = RegInit(false.B)
    val expectSnpDat = RegInit(false.B)
    val gotSnpDat = RegInit(false.B)
    val snpWasDirty = RegInit(false.B)
    val fault = RegInit(false.B)
    val wbThenSendDat = RegInit(false.B)
    val waitStaleWb = RegInit(false.B)
    val sawStaleWb = RegInit(false.B)

    def portOfAddr(addr: Referable[UInt])(using Block): Referable[UInt] =
      if nPorts == 1 then 0.U(1)
      else if nPorts == 2 then addr.asBits.bits(6, 6).asUInt
      else addr.asBits.bits(7, 6).asUInt

    def sameLine(a: Referable[UInt], b: Referable[UInt])(using Block): Referable[Bool] =
      a.asBits.bits(parameter.physicalAddressBits - 1, 6) === b.asBits.bits(parameter.physicalAddressBits - 1, 6)

    val fullMask = dmaMask.map(_ === allMask).reduce(_ & _)
    val dmaActive = state =/= 0.U(4)
    val portReqLock = Seq.fill(nPorts)(RegInit(false.B))
    val portReqLockDma = Seq.fill(nPorts)(RegInit(false.B))
    val portClInflight = Seq.fill(nPorts)(RegInit(0.U(5)))
    val snpLock = RegInit(false.B)
    val anyClReqLocked = (0 until nPorts).map(p => portReqLock(p) & !portReqLockDma(p)).reduce(_ | _)
    val dmaAcceptNow = (state === 0.U(4)) & io.dmaLink.req.valid & !anyClReqLocked

    io.dmaLink.req.ready := (state === 0.U(4)) & !anyClReqLocked
    io.dmaLink.datOut.ready := state === 1.U(4)
    io.dmaLink.snp.valid := false.B
    io.dmaLink.snp.bits.opcode := 0.U(3); io.dmaLink.snp.bits.addr := 0.U(64)
    io.dmaLink.snp.bits.txnId := 0.U(lp.txnIdBits); io.dmaLink.snp.bits.srcId := 0.U(lp.nodeIdBits)
    io.dmaLink.snp.bits.dstId := 0.U(lp.nodeIdBits); io.dmaLink.snp.bits.fwdId := 0.U(lp.nodeIdBits)
    io.dmaLink.snp.bits.retToSrc := false.B; io.dmaLink.snp.bits.invalidate := false.B
    io.dmaLink.rspOut.ready := true.B

    when(dmaAcceptNow) {
      dmaReq :<= io.dmaLink.req.bits
      val isWr = io.dmaLink.req.bits.opcode === CoherentReqOp.WriteUnique.U(4)
      dmaIsWr := isWr
      dmaPort := portOfAddr(io.dmaLink.req.bits.addr)
      beat := 0.U(beatBits)
      gotSnpRsp := false.B
      expectSnpDat := false.B
      gotSnpDat := false.B
      snpWasDirty := false.B
      fault := false.B
      wbThenSendDat := false.B
      waitStaleWb := false.B
      sawStaleWb := false.B
      state := isWr.?(1.U(4), 2.U(4))
    }

    when((state === 1.U(4)) & io.dmaLink.datOut.valid) {
      val d = io.dmaLink.datOut.bits
      for b <- 0 until lineBeats do
        when(d.beat === b.U(beatBits)) {
          dmaData(b) := d.data
          dmaMask(b) := d.mask
        }
      when(d.last) { state := 2.U(4) }
    }

    val setWaitStaleWbPorts = Seq.fill(nPorts)(Wire(Bool()))
    // Per-port wiring between clusterLinks(p), memLinks(p), and the DMA coordinator
    for p <- 0 until nPorts do
      val cl = io.clusterLinks(p)
      val mm = io.memLinks(p)
      val isTarget = if nPorts == 1 then true.B else dmaPort === p.U(portBits)
      val inflightZero = portClInflight(p) === 0.U(5)
      val clIsWb = cl.req.valid & (cl.req.bits.opcode === CoherentReqOp.WriteBackFull.U(4))
      val reqLock = portReqLock(p)
      val reqLockDma = portReqLockDma(p)
      val clReqLocked = reqLock & !reqLockDma

      // 1. Snoop channel -> clusterLinks(p).snp (wait until in-flight CPU reads/WBs & locked cl.req drain; stall-locked once asserted!)
      val snpDrive = (state === 2.U(4)) & isTarget & (snpLock | (inflightZero & !clReqLocked))
      cl.snp.valid := snpDrive
      cl.snp.bits.opcode := dmaIsWr.?(CoherentSnpOp.SnpCleanInvalid.U(3), CoherentSnpOp.SnpShared.U(3))
      cl.snp.bits.addr := (dmaReq.addr.asBits.bits(63, 6) ## 0.B(6)).asUInt
      cl.snp.bits.txnId := dmaSnpTxn
      cl.snp.bits.srcId := 4.U(lp.nodeIdBits)
      cl.snp.bits.dstId := 0.U(lp.nodeIdBits)
      cl.snp.bits.fwdId := 8.U(lp.nodeIdBits)
      cl.snp.bits.retToSrc := false.B
      cl.snp.bits.invalidate := dmaIsWr
      when(snpDrive) {
        when(cl.snp.ready) { snpLock := false.B; state := 3.U(4) }
          .otherwise { snpLock := true.B }
      }

      // 2. Intercept SnpResp on cl.rspOut (always drain!)
      cl.rspOut.ready := true.B
      when(cl.rspOut.valid & isTarget & ((state === 2.U(4)) | (state === 3.U(4))) & (cl.rspOut.bits.txnId === dmaSnpTxn)) {
        gotSnpRsp := true.B
        when(cl.rspOut.bits.dirty) {
          snpWasDirty := true.B
          expectSnpDat := true.B
        }
      }

      // 3. REQ channel -> memLinks(p).req (stall-locked 2-to-1 mux; block non-WB in states 2/4/6 for bounded drain,
      //    and unblock cl.req while waitStaleWb drains an uncancelled in-flight WriteBackFull ahead of DMA DRAM access)
      val blockAddr = dmaActive.?(dmaReq.addr, io.dmaLink.req.bits.addr)
      val blockPortHit = dmaActive.?(isTarget, portOfAddr(io.dmaLink.req.bits.addr) === p.U(portBits))
      val drainBlock = ((state === 2.U(4)) | (state === 4.U(4)) | (state === 6.U(4))) & !waitStaleWb & isTarget & !clIsWb
      val sameLineBlock = (dmaActive | dmaAcceptNow) & !waitStaleWb & blockPortHit & sameLine(cl.req.bits.addr, blockAddr) & !clIsWb
      val clLineBlocked = !clReqLocked & (sameLineBlock | drainBlock | snpDrive)
      val dmaMemReady = !waitStaleWb & inflightZero & !clIsWb
      val dmaMemReqV = isTarget & ((state === 4.U(4)) | (state === 6.U(4))) & ((reqLock & reqLockDma) | dmaMemReady)
      val clReqV = cl.req.valid & !clLineBlocked
      val preferClWb = clIsWb & !reqLock & !snpDrive
      val useDmaReq = reqLock.?(reqLockDma & dmaMemReqV, dmaMemReqV & !preferClWb)
      val useClReq = reqLock.?(!reqLockDma & cl.req.valid, (!dmaMemReqV | preferClWb) & clReqV)
      val staleWbFireNow = dmaActive & isTarget & useClReq & mm.req.ready & clIsWb & sameLine(cl.req.bits.addr, dmaReq.addr)
      when(staleWbFireNow) {
        sawStaleWb := true.B
        waitStaleWb := false.B
      }
      val setWaitStaleWb = cl.rspOut.valid & isTarget & ((state === 2.U(4)) | (state === 3.U(4))) &
        (cl.rspOut.bits.txnId === dmaSnpTxn) & cl.rspOut.bits.exclusiveOk & !sawStaleWb & !staleWbFireNow
      setWaitStaleWbPorts(p) := setWaitStaleWb
      when(setWaitStaleWb) { waitStaleWb := true.B }

      mm.req.valid := useDmaReq | useClReq
      mm.req.bits :<= cl.req.bits
      when(useDmaReq) {
        val isWb = state === 6.U(4)
        mm.req.bits.opcode := isWb.?(CoherentReqOp.WriteBackFull.U(4), CoherentReqOp.ReadShared.U(4))
        mm.req.bits.addr := (dmaReq.addr.asBits.bits(63, 6) ## 0.B(6)).asUInt
        mm.req.bits.txnId := dmaMemTxn
        mm.req.bits.srcId := 8.U(lp.nodeIdBits)
        mm.req.bits.dstId := 4.U(lp.nodeIdBits)
        mm.req.bits.size := 6.U(3)
        mm.req.bits.mask := 255.U(8)
        mm.req.bits.data := 0.U(64)
        mm.req.bits.atomicOp := 0.U(5)
        mm.req.bits.pbmt := 0.U(2)
        mm.req.bits.fetch := false.B
        mm.req.bits.privileged := true.B
        mm.req.bits.scEligible := false.B
        mm.req.bits.write := isWb
        mm.req.bits.cacheOp := 0.U(2)
      }
      cl.req.ready := useClReq & mm.req.ready
      when(useDmaReq | useClReq) {
        when(mm.req.ready) {
          reqLock := false.B
          when(useDmaReq) {
            beat := 0.U(beatBits)
            state := (state === 6.U(4)).?(7.U(4), 5.U(4))
          }
        }.otherwise {
          reqLock := true.B
          reqLockDma := useDmaReq
        }
      }

      // 4. DAT_OUT channel -> intercept SnpRespData for DMA, else frame-locked 2-to-1 mux to memLinks(p).datOut
      val isSnpDat = cl.datOut.bits.opcode === CoherentDatOp.SnpRespData.U(3)
      val clMemDatV = cl.datOut.valid & !isSnpDat
      val dmaMemDatV = isTarget & (state === 7.U(4))
      val datLock = RegInit(false.B)
      val datLockDma = RegInit(false.B)
      val useDmaDat = datLock.?(datLockDma & dmaMemDatV, dmaMemDatV)
      val useClDat = datLock.?(!datLockDma & clMemDatV, !dmaMemDatV & clMemDatV)

      val dmaWbBeatVal = Wire(UInt(dataBits))
      dmaWbBeatVal := baseLine(0)
      for b <- 1 until lineBeats do when(beat === b.U(beatBits)) { dmaWbBeatVal := baseLine(b) }

      mm.datOut.valid := useDmaDat | useClDat
      mm.datOut.bits :<= cl.datOut.bits
      when(useDmaDat) {
        mm.datOut.bits.opcode := CoherentDatOp.CopyBackWrData.U(3)
        mm.datOut.bits.txnId := dmaMemTxn
        mm.datOut.bits.srcId := 8.U(lp.nodeIdBits)
        mm.datOut.bits.dstId := 0.U(lp.nodeIdBits)
        mm.datOut.bits.beat := beat
        mm.datOut.bits.last := beat === (lineBeats - 1).U(beatBits)
        mm.datOut.bits.data := dmaWbBeatVal
        mm.datOut.bits.mask := allMask
        mm.datOut.bits.dirty := true.B
        mm.datOut.bits.fault := false.B
        mm.datOut.bits.exclusiveOk := false.B
      }
      cl.datOut.ready := isSnpDat | (useClDat & mm.datOut.ready)

      when(cl.datOut.valid & isSnpDat & isTarget & ((state === 2.U(4)) | (state === 3.U(4))) & (cl.datOut.bits.txnId === dmaSnpTxn)) {
        for b <- 0 until lineBeats do
          when(cl.datOut.bits.beat === b.U(beatBits)) { baseLine(b) := cl.datOut.bits.data }
        when(cl.datOut.bits.dirty) { snpWasDirty := true.B }
        when(cl.datOut.bits.last) { gotSnpDat := true.B }
      }

      when(useDmaDat | useClDat) {
        when(mm.datOut.ready) {
          when(mm.datOut.bits.last) { datLock := false.B }
            .otherwise { datLock := true.B; datLockDma := useDmaDat }
          when(useDmaDat) {
            when(beat === (lineBeats - 1).U(beatBits)) {
              beat := 0.U(beatBits)
              state := 8.U(4)
            }.otherwise {
              beat := (beat + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt
            }
          }
        }.otherwise {
          datLock := true.B
          datLockDma := useDmaDat
        }
      }

      // 5. Return memLinks(p).datIn & rspIn: route dmaMemTxn -> coordinator, else -> clusterLinks(p)
      val datInIsDma = mm.datIn.bits.txnId === dmaMemTxn
      val rspInIsDma = mm.rspIn.bits.txnId === dmaMemTxn
      cl.datIn.valid := mm.datIn.valid & !datInIsDma
      cl.datIn.bits :<= mm.datIn.bits
      mm.datIn.ready := datInIsDma | cl.datIn.ready
      cl.rspIn.valid := mm.rspIn.valid & !rspInIsDma
      cl.rspIn.bits :<= mm.rspIn.bits
      mm.rspIn.ready := rspInIsDma | cl.rspIn.ready

      mm.snp.ready := true.B
      mm.rspOut.valid := false.B
      mm.rspOut.bits.opcode := 0.U(3); mm.rspOut.bits.txnId := 0.U(lp.txnIdBits)
      mm.rspOut.bits.srcId := 0.U(lp.nodeIdBits); mm.rspOut.bits.dstId := 0.U(lp.nodeIdBits)
      mm.rspOut.bits.fault := false.B; mm.rspOut.bits.exclusiveOk := false.B; mm.rspOut.bits.dirty := false.B

      // Track per-port in-flight cluster memory transactions (underflow-saturated for race-free DMA snoop/writeback ordering)
      val clReqAccepted = useClReq & mm.req.ready
      val clDatDone = mm.datIn.valid & !datInIsDma & cl.datIn.ready & mm.datIn.bits.last
      val clRspDone = mm.rspIn.valid & !rspInIsDma & cl.rspIn.ready
      val clDoneCount = (clDatDone & clRspDone).?(2.U(5), (clDatDone | clRspDone).?(1.U(5), 0.U(5)))
      val incInflight = (portClInflight(p) + clReqAccepted.?(1.U(5), 0.U(5))).asBits.bits(4, 0).asUInt
      val nextInflight = (incInflight >= clDoneCount).?((incInflight - clDoneCount).asBits.bits(4, 0).asUInt, 0.U(5))
      when(clReqAccepted | clDatDone | clRspDone) { portClInflight(p) := nextInflight }

      when(mm.datIn.valid & datInIsDma & isTarget & (state === 5.U(4))) {
        for b <- 0 until lineBeats do
          when(mm.datIn.bits.beat === b.U(beatBits)) { baseLine(b) := mm.datIn.bits.data }
        val nextFault = fault | mm.datIn.bits.fault
        fault := nextFault
        when(mm.datIn.bits.last) {
          beat := 0.U(beatBits)
          when(dmaIsWr) {
            when(nextFault) {
              state := 10.U(4) // Abort merge/writeback on base-line read fault!
            }.otherwise {
              for b <- 0 until lineBeats do
                val curBase = (mm.datIn.bits.beat === b.U(beatBits)).?(mm.datIn.bits.data, baseLine(b))
                baseLine(b) := mergeBeat(curBase, dmaData(b), dmaMask(b), dataBytes)
              state := 6.U(4)
            }
          }.otherwise {
            state := 9.U(4)
          }
        }
      }

      when(mm.rspIn.valid & rspInIsDma & isTarget & (state === 8.U(4))) {
        fault := fault | mm.rspIn.bits.fault
        beat := 0.U(beatBits)
        state := wbThenSendDat.?(9.U(4), 10.U(4))
      }

    // Complete WAIT_SNP (state 3): wait until SnpResp (and any dirty SnpRespData) arrived and any stale WB drained
    val setWaitStaleWbNow = setWaitStaleWbPorts.foldLeft[Referable[Bool]](false.B)(_ | _)
    val snpDataDone = gotSnpRsp & (!expectSnpDat | gotSnpDat) & !waitStaleWb & !setWaitStaleWbNow
    when((state === 3.U(4)) & snpDataDone) {
      beat := 0.U(beatBits)
      when(dmaIsWr) {
        when(fullMask) {
          for b <- 0 until lineBeats do baseLine(b) := dmaData(b)
          state := 6.U(4)
        }.otherwise {
          when(gotSnpDat) {
            for b <- 0 until lineBeats do baseLine(b) := mergeBeat(baseLine(b), dmaData(b), dmaMask(b), dataBytes)
            state := 6.U(4)
          }.otherwise {
            state := 4.U(4) // Fetch clean base line from DRAM, then merge & writeback!
          }
        }
      }.otherwise {
        when(gotSnpDat) {
          when(snpWasDirty) {
            // L2Bank cleared its dirty bit on SnpShared -> persist dirty line to DRAM before returning!
            wbThenSendDat := true.B
            state := 6.U(4)
          }.otherwise {
            state := 9.U(4)
          }
        }.otherwise {
          state := 4.U(4)
        }
      }
    }

    // DMA_SEND_DAT (state 9) & DMA_SEND_RSP (state 10)
    val dmaRetBeat = Wire(UInt(dataBits))
    dmaRetBeat := baseLine(0)
    for b <- 1 until lineBeats do when(beat === b.U(beatBits)) { dmaRetBeat := baseLine(b) }

    io.dmaLink.datIn.valid := state === 9.U(4)
    io.dmaLink.datIn.bits.opcode := CoherentDatOp.CompData.U(3)
    io.dmaLink.datIn.bits.txnId := dmaReq.txnId
    io.dmaLink.datIn.bits.srcId := 4.U(lp.nodeIdBits)
    io.dmaLink.datIn.bits.dstId := dmaReq.srcId
    io.dmaLink.datIn.bits.beat := beat
    io.dmaLink.datIn.bits.last := beat === (lineBeats - 1).U(beatBits)
    io.dmaLink.datIn.bits.data := dmaRetBeat
    io.dmaLink.datIn.bits.mask := allMask
    io.dmaLink.datIn.bits.dirty := false.B
    io.dmaLink.datIn.bits.fault := fault
    io.dmaLink.datIn.bits.exclusiveOk := false.B

    when((state === 9.U(4)) & io.dmaLink.datIn.ready) {
      when(beat === (lineBeats - 1).U(beatBits)) {
        beat := 0.U(beatBits)
        waitStaleWb := false.B
        sawStaleWb := false.B
        state := 0.U(4)
      }.otherwise {
        beat := (beat + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt
      }
    }

    io.dmaLink.rspIn.valid := state === 10.U(4)
    io.dmaLink.rspIn.bits.opcode := CoherentRspOp.WriteResp.U(3)
    io.dmaLink.rspIn.bits.txnId := dmaReq.txnId
    io.dmaLink.rspIn.bits.srcId := 4.U(lp.nodeIdBits)
    io.dmaLink.rspIn.bits.dstId := dmaReq.srcId
    io.dmaLink.rspIn.bits.fault := fault
    io.dmaLink.rspIn.bits.exclusiveOk := false.B
    io.dmaLink.rspIn.bits.dirty := false.B
    when((state === 10.U(4)) & io.dmaLink.rspIn.ready) { waitStaleWb := false.B; sawStaleWb := false.B; state := 0.U(4) }

    DitDahA1InterconnectFormal.singleClusterDmaCoord(parameter, io, state, dmaReq, dmaPort, portReqLock, portReqLockDma, snpLock, waitStaleWb)
