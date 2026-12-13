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
  * directory sharer bits. Supports configurable 1..4 concurrent transactions
  * with out-of-order cross-ID completion, strict same-ID ordering, same-line
  * serialization, INCR/WRAP/FIXED bursts, partial strobes, and PMA checks.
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

  def wrapMask10(sz: Referable[UInt], len: Referable[UInt], axiSizeLog: Int)
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val lenLog = (len === 1.U(8)).?(1.U(4), (len === 3.U(8)).?(2.U(4), (len === 7.U(8)).?(3.U(4), 4.U(4))))
    val wrapBits = ((0.B(1) ## sz.asBits).asUInt + lenLog).asBits.bits(3, 0).asUInt
    val m = Wire(UInt(10))
    m := 1.U(10)
    for k <- 2 to (axiSizeLog + 4) do
      when(wrapBits === k.U(4)) { m := ((1 << k) - 1).U(10) }
    m

  def beatStep7(sz: Referable[UInt], axiSizeLog: Int)
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val step = Wire(UInt(7))
    step := 1.U(7)
    for s <- 1 to axiSizeLog do
      when(sz === s.U(3)) { step := (1 << s).U(7) }
    step

  def alignMask6(sz: Referable[UInt], axiSizeLog: Int)
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val m = Wire(UInt(6))
    m := 63.U(6)
    for s <- 1 to axiSizeLog do
      when(sz === s.U(3)) { m := (63 & ~((1 << s) - 1)).U(6) }
    m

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
    val maxOut = parameter.dmaMaxOutstanding
    val slotBits = math.max(1, Integer.numberOfTrailingZeros(maxOut))
    val paHi = parameter.physicalAddressBits - 1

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
      val regions = parameter.memoryRegions.filter(r =>
        !r.device && r.dataCacheable && r.readable && (!isWrite || r.writable) && r.size >= 64)
      if regions.isEmpty then false.B
      else regions.map { r =>
        val isPow2 = (r.size > 0) && ((r.size & (r.size - 1)) == 0)
        val aligned = isPow2 && ((r.base & (r.size - 1)) == 0)
        if aligned then
          val lowBits = java.lang.Long.numberOfTrailingZeros(r.size.toLong)
          if lowBits >= 64 then true.B
          else addr64.asBits.bits(63, lowBits).asUInt === (r.base >> lowBits).U(64 - lowBits)
        else
          val lineHi = addr64.asBits.bits(63, 6).asUInt
          val minLine = (r.base + 63) >> 6
          val maxLine = (r.base + r.size - 64) >> 6
          if minLine > maxLine then false.B
          else (lineHi >= minLine.U(58)) & (lineHi <= maxLine.U(58))
      }.reduce(_ | _)

    def advanceBurst(
      addr: Referable[UInt],
      burst: Referable[UInt],
      step7: Referable[UInt],
      aMask6: Referable[UInt],
      wm10: Referable[UInt]
    )(using Block): (Referable[UInt], Referable[UInt], Referable[Bool]) =
      val offset = addr.asBits.bits(11, 0)
      val lo6 = offset.bits(5, 0) & aMask6.asBits
      val incrSum7 = ((0.B(1) ## lo6).asUInt + step7).asBits.bits(6, 0)
      val incrCarry = incrSum7.bit(6)
      val hi6 = offset.bits(11, 6)
      val nextHi6 = incrCarry.?((hi6.asUInt + 1.U(6)).asBits.bits(5, 0), hi6)
      val incremented = nextHi6 ## incrSum7.bits(5, 0)
      val wrapMask = 0.B(2) ## wm10.asBits
      val wrapped = (incremented & wrapMask) | (offset & ~wrapMask)
      val isFixed = burst === 0.U(2)
      val isWrap = burst === 2.U(2)
      val nextOffset = isFixed.?(offset, isWrap.?(wrapped, incremented))
      val nextAddr = (addr.asBits.bits(63, 12) ## nextOffset).asUInt
      val nextLine = (nextAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
      val crossedLine = isFixed.?(false.B, isWrap.?(wrapped.bits(9, 6) =/= offset.bits(9, 6), incrCarry))
      (nextAddr, nextLine, crossedLine)

    def isLegalBurst(addr: Referable[UInt], burst: Referable[UInt], sz: Referable[UInt], len: Referable[UInt])
      (using Block): Referable[Bool] =
      val isFixed = burst === 0.U(2)
      val isIncr = burst === 1.U(2)
      val isWrap = burst === 2.U(2)
      val wrapLenOk = (len === 1.U(8)) | (len === 3.U(8)) | (len === 7.U(8)) | (len === 15.U(8))
      val addrAligned = (addr.asBits.bits(5, 0) & ~alignMask6(sz, axiSizeLog).asBits) === 0.B(6)
      // (len << s) <= ~addr[11:0] holds iff len <= (~addr[11:0]) >> s, avoiding dynamic shifters.
      val invOff12 = ~addr.asBits.bits(11, 0)
      val incrFits = (0 to axiSizeLog).map { s =>
        val limitW = 12 - s
        val fits =
          if limitW > 9 then
            (invOff12.bits(11, s + 8) =/= 0.B(limitW - 8)) | (len <= invOff12.bits(s + 7, s).asUInt)
          else if limitW == 9 then
            invOff12.bit(11) | (len <= invOff12.bits(10, s).asUInt)
          else if limitW == 8 then
            len <= invOff12.bits(11, s).asUInt
          else if limitW == 7 then
            !len.asBits.bit(7) & (len.asBits.bits(6, 0).asUInt <= invOff12.bits(11, s).asUInt)
          else
            (len.asBits.bits(7, limitW) === 0.B(8 - limitW)) &
              (len.asBits.bits(limitW - 1, 0).asUInt <= invOff12.bits(11, s).asUInt)
        (sz === s.U(3)) & fits
      }.reduce(_ | _)
      (sz <= axiSizeLog.U(3)) & ((isIncr & incrFits) | (isFixed & (len <= 15.U(8))) |
        (isWrap & wrapLenOk & addrAligned))

    def isMultiLineBurst(addr: Referable[UInt], burst: Referable[UInt], sz: Referable[UInt], len: Referable[UInt])
      (using Block): Referable[Bool] =
      val wm10 = wrapMask10(sz, len, axiSizeLog)
      // (len << s) > ~addr[5:0] holds iff len > (~addr[5:0]) >> s.
      val invOff6 = ~addr.asBits.bits(5, 0)
      val incrMulti = (0 to axiSizeLog).map { s =>
        val limitW = 6 - s
        val multi =
          if limitW == 0 then
            len =/= 0.U(8)
          else if limitW == 1 then
            (len.asBits.bits(7, 1) =/= 0.B(7)) | (len.asBits.bit(0) & !invOff6.bit(5))
          else
            (len.asBits.bits(7, limitW) =/= 0.B(8 - limitW)) |
              (len.asBits.bits(limitW - 1, 0).asUInt > invOff6.bits(5, s).asUInt)
        (sz === s.U(3)) & multi
      }.reduce(_ | _)
      val wrapMulti = wm10.asBits.bits(9, 6) =/= 0.B(4)
      (burst === 0.U(2)).?(false.B, (burst === 2.U(2)).?(wrapMulti, incrMulti))

    // Per-slot states:
    //  0 = IDLE
    //  1 = RD_SEND_REQ  (issue CoherentReqOp.ReadShared for current 64B line)
    //  2 = RD_WAIT_DAT  (collect CoherentDatOp.CompData beats into lineBuf)
    //  3 = RD_SEND_R    (stream AXI R beats within current 64B line)
    //  4 = WR_COLLECT_W (accept AXI W beats into lineBuf / maskBuf)
    //  5 = WR_SEND_REQ  (issue CoherentReqOp.WriteUnique for current 64B line)
    //  6 = WR_SEND_DAT  (stream lineBeats of DMA data + byte masks on datOut)
    //  7 = WR_WAIT_RSP  (wait WriteResp on rspIn)
    //  8 = WR_SEND_B    (return AXI B)
    val sState = Seq.tabulate(maxOut)(i => { given sourcecode.Name.Machine = sourcecode.Name.Machine(if maxOut == 1 then "state" else s"sState_$i"); RegInit(0.U(4)) })
    val sIsWr = Seq.fill(maxOut)(RegInit(false.B))
    val sAddr = Seq.tabulate(maxOut)(i => { given sourcecode.Name.Machine = sourcecode.Name.Machine(if maxOut == 1 then "curAddr" else s"sAddr_$i"); RegInit(0.U(64)) })
    val sStartAddr = Seq.fill(maxOut)(RegInit(0.U(64)))
    val sLineAddr = Seq.tabulate(maxOut)(i => { given sourcecode.Name.Machine = sourcecode.Name.Machine(if maxOut == 1 then "curLineAddr" else s"sLineAddr_$i"); RegInit(0.U(64)) })
    val sId = Seq.tabulate(maxOut)(i => { given sourcecode.Name.Machine = sourcecode.Name.Machine(if maxOut == 1 then "curId" else s"sId_$i"); RegInit(0.U(parameter.axiIdBits)) })
    val sLen = Seq.fill(maxOut)(RegInit(0.U(8)))
    val sSize = Seq.fill(maxOut)(RegInit(0.U(3)))
    val sBurst = Seq.fill(maxOut)(RegInit(1.U(2)))
    val sNonMod = Seq.fill(maxOut)(RegInit(false.B))
    val sPrivileged = Seq.fill(maxOut)(RegInit(false.B))
    val sStep = Seq.fill(maxOut)(RegInit(1.U(7)))
    val sAlignMask = Seq.fill(maxOut)(RegInit(63.U(6)))
    val sWrapMask = Seq.fill(maxOut)(RegInit(1.U(10)))
    val sMultiLine = Seq.fill(maxOut)(RegInit(false.B))
    val sBeat = Seq.fill(maxOut)(RegInit(0.U(8)))
    val sBurstOk = Seq.fill(maxOut)(RegInit(true.B))
    val sFault = Seq.fill(maxOut)(RegInit(false.B))
    val sWrDone = Seq.fill(maxOut)(RegInit(false.B))
    val sLinkBeat = Seq.fill(maxOut)(RegInit(0.U(beatBits)))
    val sLineBuf = Seq.fill(maxOut)(Seq.fill(8)(RegInit(0.U(64))))
    val sMaskBuf = Seq.fill(maxOut)(Seq.fill(8)(RegInit(0.U(8))))
    val sOlderAll = Seq.fill(maxOut)(RegInit(0.B(maxOut)))
    val sOlderSameId = Seq.fill(maxOut)(RegInit(0.B(maxOut)))

    // Reserved CoherentLink txnIds 60..63 (distinct from cluster bank txnIds 0..15 & bypass 32)
    def slotTxnId(s: Int)(using Block): Referable[UInt] = ((1 << lp.txnIdBits) - maxOut + s).U(lp.txnIdBits)

    // Strict AXI4 AW-to-W FIFO (tracks write slot order for W channel beats)
    val wFifo = Seq.fill(maxOut)(RegInit(0.U(slotBits)))
    val wHead = RegInit(0.U(slotBits))
    val wTail = RegInit(0.U(slotBits))
    val wCnt = RegInit(0.U(slotBits + 1))

    val padBits = 64 - parameter.physicalAddressBits
    val arAddr64 = (if padBits > 0 then (0.B(padBits) ## axi.ar.bits.addr.asBits).asUInt else axi.ar.bits.addr)
    val awAddr64 = (if padBits > 0 then (0.B(padBits) ## axi.aw.bits.addr.asBits).asUInt else axi.aw.bits.addr)

    // Slot allocation with round-robin priority between AR and AW
    val slotFree = sState.map(_ === 0.U(4))
    val anyFree = slotFree.reduce(_ | _)
    val freeSlot = if maxOut == 1 then 0.U(1) else
      slotFree.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(slotBits)) {
        case (p, (f, i)) => f.?(i.U(slotBits), p)
      }
    val prefWr = RegInit(false.B)
    val wCanPush = if maxOut == 1 then true.B else wCnt < maxOut.U(slotBits + 1)
    val acceptAr = anyFree & axi.ar.valid & (!axi.aw.valid | !wCanPush | !prefWr)
    val acceptAw = anyFree & wCanPush & axi.aw.valid & (!axi.ar.valid | prefWr)
    axi.ar.ready := anyFree & (!axi.aw.valid | !wCanPush | !prefWr)
    axi.aw.ready := anyFree & wCanPush & (!axi.ar.valid | prefWr)

    // Pre-declare retirement masks for race-free older-mask updates
    val rRetire = Seq.fill(maxOut)(Wire(Bool()))
    val bRetire = Seq.fill(maxOut)(Wire(Bool()))
    for s <- 0 until maxOut do { rRetire(s) := false.B; bRetire(s) := false.B }
    val activeMask = (0 until maxOut).reverse.map(s => (sState(s) =/= 0.U(4)).asBits).reduce(_ ## _)
    val retireMask = (0 until maxOut).reverse.map(s => (rRetire(s) | bRetire(s)).asBits).reduce(_ ## _)
    val arSameIdMask = (0 until maxOut).reverse.map(s =>
      ((sState(s) =/= 0.U(4)) & !sIsWr(s) & (sId(s) === axi.ar.bits.id)).asBits).reduce(_ ## _)
    val awSameIdMask = (0 until maxOut).reverse.map(s =>
      ((sState(s) =/= 0.U(4)) & sIsWr(s) & (sId(s) === axi.aw.bits.id)).asBits).reduce(_ ## _)

    for s <- 0 until maxOut do
      sOlderAll(s) := sOlderAll(s) & ~retireMask
      sOlderSameId(s) := sOlderSameId(s) & ~retireMask

    when(acceptAr) {
      prefWr := true.B
      val bOk = isLegalBurst(arAddr64, axi.ar.bits.burst, axi.ar.bits.size, axi.ar.bits.len)
      val ok = bOk & pmaAllowed(arAddr64, false)
      for s <- 0 until maxOut do
        when(freeSlot === s.U(slotBits)) {
          sIsWr(s) := false.B
          sAddr(s) := arAddr64
          sStartAddr(s) := arAddr64
          sLineAddr(s) := (arAddr64.asBits.bits(63, 6) ## 0.B(6)).asUInt
          sId(s) := axi.ar.bits.id
          sLen(s) := axi.ar.bits.len
          sSize(s) := axi.ar.bits.size
          sBurst(s) := axi.ar.bits.burst
          sNonMod(s) := !axi.ar.bits.cache.asBits.bit(1)
          sPrivileged(s) := axi.ar.bits.prot.asBits.bit(0)
          sStep(s) := beatStep7(axi.ar.bits.size, axiSizeLog)
          sAlignMask(s) := alignMask6(axi.ar.bits.size, axiSizeLog)
          sWrapMask(s) := wrapMask10(axi.ar.bits.size, axi.ar.bits.len, axiSizeLog)
          sMultiLine(s) := isMultiLineBurst(arAddr64, axi.ar.bits.burst, axi.ar.bits.size, axi.ar.bits.len)
          sBeat(s) := 0.U(8)
          sBurstOk(s) := bOk
          sFault(s) := !ok
          sWrDone(s) := false.B
          sLinkBeat(s) := 0.U(beatBits)
          sOlderAll(s) := activeMask & ~retireMask
          sOlderSameId(s) := arSameIdMask & ~retireMask
          for k <- 0 until 8 do sLineBuf(s)(k) := 0.U(64)
          sState(s) := ok.?(1.U(4), 3.U(4))
        }
    }

    when(acceptAw) {
      prefWr := false.B
      val bOk = isLegalBurst(awAddr64, axi.aw.bits.burst, axi.aw.bits.size, axi.aw.bits.len)
      for s <- 0 until maxOut do
        when(freeSlot === s.U(slotBits)) {
          sIsWr(s) := true.B
          sAddr(s) := awAddr64
          sStartAddr(s) := awAddr64
          sLineAddr(s) := (awAddr64.asBits.bits(63, 6) ## 0.B(6)).asUInt
          sId(s) := axi.aw.bits.id
          sLen(s) := axi.aw.bits.len
          sSize(s) := axi.aw.bits.size
          sBurst(s) := axi.aw.bits.burst
          sNonMod(s) := !axi.aw.bits.cache.asBits.bit(1)
          sPrivileged(s) := axi.aw.bits.prot.asBits.bit(0)
          sStep(s) := beatStep7(axi.aw.bits.size, axiSizeLog)
          sAlignMask(s) := alignMask6(axi.aw.bits.size, axiSizeLog)
          sWrapMask(s) := wrapMask10(axi.aw.bits.size, axi.aw.bits.len, axiSizeLog)
          sMultiLine(s) := isMultiLineBurst(awAddr64, axi.aw.bits.burst, axi.aw.bits.size, axi.aw.bits.len)
          sBeat(s) := 0.U(8)
          sBurstOk(s) := bOk
          sFault(s) := !bOk
          sWrDone(s) := false.B
          sLinkBeat(s) := 0.U(beatBits)
          sOlderAll(s) := activeMask & ~retireMask
          sOlderSameId(s) := awSameIdMask & ~retireMask
          for k <- 0 until 8 do { sLineBuf(s)(k) := 0.U(64); sMaskBuf(s)(k) := 0.U(8) }
          sState(s) := 4.U(4)
        }
    }

    // -----------------------------------------------------------------------
    // CoherentLink REQ (RD_SEND_REQ = 1, WR_SEND_REQ = 5)
    // Stall-locked arbitration with strict same-line hazard serialization!
    // -----------------------------------------------------------------------
    val reqLock = RegInit(false.B)
    val reqLockSlot = RegInit(0.U(slotBits))
    val reqRr = RegInit(0.U(slotBits))
    val rdLinePmaOk = (0 until maxOut).map(s => pmaAllowed(sLineAddr(s), false))
    val rawReqCands = (0 until maxOut).map { s =>
      val wantReq = ((sState(s) === 1.U(4)) & rdLinePmaOk(s)) | (sState(s) === 5.U(4))
      val blocked = if maxOut == 1 then false.B else
        (0 until maxOut).filter(_ != s).map { k =>
          val samePage = sLineAddr(k).asBits.bits(paHi, 12) === sLineAddr(s).asBits.bits(paHi, 12)
          val sameLine = samePage & (sLineAddr(k).asBits.bits(11, 6) === sLineAddr(s).asBits.bits(11, 6))
          val kInFlight = (sState(k) === 2.U(4)) | (sState(k) === 6.U(4)) | (sState(k) === 7.U(4))
          val pendingFixed = (sState(k) === 3.U(4)) & sNonMod(k) & (sBurst(k) === 0.U(2)) & (sBeat(k) =/= sLen(k))
          val kOlderActive = sOlderAll(s).bit(k) &
            ((sState(k) === 1.U(4)) | kInFlight | pendingFixed | (sState(k) === 4.U(4)) | (sState(k) === 5.U(4)))
          val kOlderMulti = sOlderAll(s).bit(k) & sMultiLine(k) &
            (sState(k) =/= 0.U(4)) & (sState(k) =/= 8.U(4)) &
            !((sState(k) === 3.U(4)) & (sBeat(k) === sLen(k)))
          (sameLine & (kInFlight | kOlderActive)) | (samePage & kOlderMulti)
        }.reduce(_ | _)
      wantReq & !blocked
    }
    // Crossed-line PMA fault detected on registered sLineAddr (breaks nextAddr -> PMA combinational path)
    for s <- 0 until maxOut do
      val isLockedS = if maxOut == 1 then false.B else reqLock & (reqLockSlot === s.U(slotBits))
      when((sState(s) === 1.U(4)) & !rdLinePmaOk(s) & !isLockedS) {
        sFault(s) := true.B
        sState(s) := 3.U(4)
      }
    val reqSlot = if maxOut == 1 then 0.U(1) else
      reqLock.?(reqLockSlot, DitDahA1MemoryArbiter.select(rawReqCands, reqRr))
    val reqValid = if maxOut == 1 then rawReqCands.head else
      reqLock.?(true.B, rawReqCands.reduce(_ | _))

    val reqIsWr = Wire(Bool()); reqIsWr := sState(0) === 5.U(4)
    val reqPrivileged = Wire(Bool())
    reqPrivileged := sPrivileged.head
    val reqLineAddr = Wire(UInt(64)); reqLineAddr := sLineAddr(0)
    val reqTxn = Wire(UInt(lp.txnIdBits)); reqTxn := slotTxnId(0)
    for s <- 1 until maxOut do
      when(reqSlot === s.U(slotBits)) {
        reqIsWr := sState(s) === 5.U(4)
        reqPrivileged := sPrivileged(s)
        reqLineAddr := sLineAddr(s)
        reqTxn := slotTxnId(s)
      }

    io.link.req.valid := reqValid
    io.link.req.bits.opcode := reqIsWr.?(CoherentReqOp.WriteUnique.U(4), CoherentReqOp.ReadShared.U(4))
    io.link.req.bits.addr := (if maxOut == 1 then sLineAddr.head else reqLineAddr)
    io.link.req.bits.txnId := reqTxn
    io.link.req.bits.srcId := 8.U(lp.nodeIdBits)
    io.link.req.bits.dstId := targetHnDst(if maxOut == 1 then sLineAddr.head else reqLineAddr)
    io.link.req.bits.size := 6.U(3)
    io.link.req.bits.mask := 255.U(8)
    io.link.req.bits.data := 0.U(64)
    io.link.req.bits.atomicOp := 0.U(5)
    io.link.req.bits.pbmt := 0.U(2)
    io.link.req.bits.fetch := false.B
    io.link.req.bits.privileged := reqPrivileged
    io.link.req.bits.scEligible := false.B
    io.link.req.bits.write := reqIsWr
    io.link.req.bits.cacheOp := 0.U(2)

    when(reqValid) {
      when(io.link.req.ready) {
        reqLock := false.B
        if maxOut > 1 then
          reqRr := (reqSlot + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt
      }.otherwise {
        reqLock := true.B
        reqLockSlot := reqSlot
      }
    }

    // -----------------------------------------------------------------------
    // RD_WAIT_DAT (state 2): demux returning CompData beats by slot txnId
    // -----------------------------------------------------------------------
    when(io.link.datIn.valid) {
      val d = io.link.datIn.bits
      for s <- 0 until maxOut do
        val txnHit = if maxOut == 1 then true.B else d.txnId === slotTxnId(s)
        when((sState(s) === 2.U(4)) & txnHit) {
          for b <- 0 until lineBeats do
            when(d.beat === b.U(beatBits)) {
              for w <- 0 until linkWords do
                sLineBuf(s)(b * linkWords + w) := d.data.asBits.bits(w * 64 + 63, w * 64).asUInt
            }
          sFault(s) := sFault(s) | d.fault
          when(d.last) { sState(s) := 3.U(4) }
        }
    }

    // Single shared per-slot burst advancement (reused by both RD_SEND_R and WR_COLLECT_W)
    val slotAdv = (0 until maxOut).map { s =>
      val (nextAddr, nextLine, crossedLine) = advanceBurst(sAddr(s), sBurst(s), sStep(s), sAlignMask(s), sWrapMask(s))
      val fixedNonMod = sNonMod(s) & (sBurst(s) === 0.U(2))
      (nextAddr, nextLine, crossedLine | fixedNonMod)
    }

    // -----------------------------------------------------------------------
    // RD_SEND_R (state 3): stream AXI R beats (OOO across different ARIDs,
    // strict FIFO within same ARID, stall-locked on !axi.r.ready)
    // -----------------------------------------------------------------------
    val rLock = RegInit(false.B)
    val rLockSlot = RegInit(0.U(slotBits))
    val rRr = RegInit(0.U(slotBits))
    val rawRCands = (0 until maxOut).map(s => (sState(s) === 3.U(4)) & (sOlderSameId(s) === 0.B(maxOut)))
    val rSlot = if maxOut == 1 then 0.U(1) else
      rLock.?(rLockSlot, DitDahA1MemoryArbiter.select(rawRCands, rRr))
    val rValid = if maxOut == 1 then rawRCands.head else
      rLock.?(true.B, rawRCands.reduce(_ | _))

    val rCurAddr = Wire(UInt(64)); rCurAddr := sAddr(0)
    val rCurId = Wire(UInt(parameter.axiIdBits)); rCurId := sId(0)
    val rCurBeat = Wire(UInt(8)); rCurBeat := sBeat(0)
    val rCurLen = Wire(UInt(8)); rCurLen := sLen(0)
    val rCurFault = Wire(Bool()); rCurFault := sFault(0)
    val rCurLine = Seq.tabulate(8) { k =>
      val w = Wire(UInt(64)); w := sLineBuf(0)(k)
      for s <- 1 until maxOut do when(rSlot === s.U(slotBits)) { w := sLineBuf(s)(k) }
      w
    }
    for s <- 1 until maxOut do
      when(rSlot === s.U(slotBits)) {
        rCurAddr := sAddr(s); rCurId := sId(s); rCurBeat := sBeat(s); rCurLen := sLen(s); rCurFault := sFault(s)
      }

    val rdSliceIdx = if (64 / axiBytes) == 1 then 0.U(1) else rCurAddr.asBits.bits(5, axiSizeLog).asUInt
    val rdBeatData = Wire(UInt(axiBits))
    rdBeatData := (0 until axiWords).reverse.map(w => rCurLine(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until (64 / axiBytes) do
      when(rdSliceIdx === b.U(6 - axiSizeLog)) {
        rdBeatData := (0 until axiWords).reverse.map(w => rCurLine(b * axiWords + w).asBits).reduce(_ ## _).asUInt
      }

    axi.r.valid := rValid
    axi.r.bits.data := rCurFault.?(0.U(axiBits), rdBeatData)
    axi.r.bits.resp := rCurFault.?(2.U(2), 0.U(2))
    axi.r.bits.id := rCurId
    axi.r.bits.last := rCurBeat === rCurLen

    when(rValid) {
      when(axi.r.ready) {
        rLock := false.B
        if maxOut > 1 then
          when(rCurBeat === rCurLen) { rRr := (rSlot + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt }
        for s <- 0 until maxOut do
          when(rSlot === s.U(slotBits)) {
            when(sBeat(s) === sLen(s)) {
              rRetire(s) := true.B
              sState(s) := 0.U(4)
            }.otherwise {
              val (nextAddr, nextLine, crossedLine) = slotAdv(s)
              sAddr(s) := nextAddr
              sBeat(s) := (sBeat(s) + 1.U(8)).asBits.bits(7, 0).asUInt
              when(crossedLine) {
                sLineAddr(s) := nextLine
                sFault(s) := !sBurstOk(s)
                for k <- 0 until 8 do sLineBuf(s)(k) := 0.U(64)
                sState(s) := sBurstOk(s).?(1.U(4), 3.U(4))
              }
            }
          }
      }.otherwise {
        rLock := true.B
        rLockSlot := rSlot
      }
    }

    // -----------------------------------------------------------------------
    // WR_COLLECT_W (state 4): accept AXI W beats in strict AW FIFO order
    // -----------------------------------------------------------------------
    val wCurSlot = Wire(UInt(slotBits)); wCurSlot := wFifo(0)
    for i <- 1 until maxOut do when(wHead === i.U(slotBits)) { wCurSlot := wFifo(i) }
    val wSlotInCollect = if maxOut == 1 then sState.head === 4.U(4) else
      (wCnt =/= 0.U(slotBits + 1)) &
        (0 until maxOut).map(s => (wCurSlot === s.U(slotBits)) & (sState(s) === 4.U(4))).reduce(_ | _)
    axi.w.ready := wSlotInCollect

    val wFire = axi.w.valid & wSlotInCollect
    val wPush = acceptAw
    val wPop = wFire & axi.w.bits.last
    when(wPush) {
      for i <- 0 until maxOut do when(wTail === i.U(slotBits)) { wFifo(i) := freeSlot }
      if maxOut > 1 then wTail := (wTail + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt
    }
    when(wPop) {
      if maxOut > 1 then wHead := (wHead + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt
    }
    when(wPush & !wPop) { wCnt := (wCnt + 1.U(slotBits + 1)).asBits.bits(slotBits, 0).asUInt }
    when(!wPush & wPop) { wCnt := (wCnt - 1.U(slotBits + 1)).asBits.bits(slotBits, 0).asUInt }

    when(wFire) {
      for s <- 0 until maxOut do
        when(wCurSlot === s.U(slotBits)) {
          val expectedLast = sBeat(s) === sLen(s)
          val mismatch = axi.w.bits.last ^ expectedLast
          // A missing WLAST holds the FIFO head and discards data until the next WLAST.
          when(mismatch) {
            sFault(s) := true.B
          }
          val wrSliceIdx = if (64 / axiBytes) == 1 then 0.U(1) else sAddr(s).asBits.bits(5, axiSizeLog).asUInt
          for b <- 0 until (64 / axiBytes) do
            val hitSlice = if (64 / axiBytes) == 1 then true.B else wrSliceIdx === b.U(6 - axiSizeLog)
            when(hitSlice & sBurstOk(s) & !sFault(s) & !mismatch) {
              for w <- 0 until axiWords do
                val slot = b * axiWords + w
                val wd = axi.w.bits.data.asBits.bits(w * 64 + 63, w * 64).asUInt
                val ws = axi.w.bits.strb.asBits.bits(w * 8 + 7, w * 8).asUInt
                sLineBuf(s)(slot) := mergeWord(sLineBuf(s)(slot), wd, ws)
                sMaskBuf(s)(slot) := (sMaskBuf(s)(slot).asBits | ws.asBits).asUInt
            }
          val (nextAddr, nextLine, crossedLine) = slotAdv(s)
          val linePmaOk = sBurstOk(s) & !sFault(s) & !mismatch & pmaAllowed(sLineAddr(s), true)
          when(axi.w.bits.last) {
            sWrDone(s) := true.B
            when(linePmaOk) {
              sState(s) := 5.U(4)
            }.otherwise {
              sFault(s) := true.B
              sState(s) := 8.U(4)
            }
          }
          when(!axi.w.bits.last & !expectedLast) {
            sAddr(s) := nextAddr
            sBeat(s) := (sBeat(s) + 1.U(8)).asBits.bits(7, 0).asUInt
            when(crossedLine) {
              when(linePmaOk) {
                sState(s) := 5.U(4)
              }.otherwise {
                sFault(s) := true.B
                sLineAddr(s) := nextLine
                for k <- 0 until 8 do { sLineBuf(s)(k) := 0.U(64); sMaskBuf(s)(k) := 0.U(8) }
              }
            }
          }
        }
    }

    // -----------------------------------------------------------------------
    // WR_SEND_DAT (state 6): frame-locked multi-beat DMA data + byte masks
    // -----------------------------------------------------------------------
    val datOutLock = RegInit(false.B)
    val datOutLockSlot = RegInit(0.U(slotBits))
    val datOutRr = RegInit(0.U(slotBits))
    val datOutCands = (0 until maxOut).map(s => sState(s) === 6.U(4))
    val datOutSlot = if maxOut == 1 then 0.U(1) else
      datOutLock.?(datOutLockSlot, DitDahA1MemoryArbiter.select(datOutCands, datOutRr))
    val datOutValid = if maxOut == 1 then datOutCands.head else
      datOutLock.?(true.B, datOutCands.reduce(_ | _))

    val dCurBeat = Wire(UInt(beatBits)); dCurBeat := sLinkBeat(0)
    val dCurLineAddr = Wire(UInt(64)); dCurLineAddr := sLineAddr(0)
    val dCurTxn = Wire(UInt(lp.txnIdBits)); dCurTxn := slotTxnId(0)
    val dCurLine = Seq.tabulate(8) { k =>
      val w = Wire(UInt(64)); w := sLineBuf(0)(k)
      for s <- 1 until maxOut do when(datOutSlot === s.U(slotBits)) { w := sLineBuf(s)(k) }
      w
    }
    val dCurMask = Seq.tabulate(8) { k =>
      val w = Wire(UInt(8)); w := sMaskBuf(0)(k)
      for s <- 1 until maxOut do when(datOutSlot === s.U(slotBits)) { w := sMaskBuf(s)(k) }
      w
    }
    for s <- 1 until maxOut do
      when(datOutSlot === s.U(slotBits)) {
        dCurBeat := sLinkBeat(s); dCurLineAddr := sLineAddr(s); dCurTxn := slotTxnId(s)
      }

    val datPayload = Wire(UInt(linkBits))
    val datMask = Wire(UInt(linkBytes))
    datPayload := (0 until linkWords).reverse.map(w => dCurLine(w).asBits).reduce(_ ## _).asUInt
    datMask := (0 until linkWords).reverse.map(w => dCurMask(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until lineBeats do
      when(dCurBeat === b.U(beatBits)) {
        datPayload := (0 until linkWords).reverse.map(w => dCurLine(b * linkWords + w).asBits).reduce(_ ## _).asUInt
        datMask := (0 until linkWords).reverse.map(w => dCurMask(b * linkWords + w).asBits).reduce(_ ## _).asUInt
      }

    io.link.datOut.valid := datOutValid
    io.link.datOut.bits.opcode := CoherentDatOp.NonCopyBackWrData.U(3)
    io.link.datOut.bits.txnId := dCurTxn
    io.link.datOut.bits.srcId := 8.U(lp.nodeIdBits)
    io.link.datOut.bits.dstId := targetHnDst(dCurLineAddr)
    io.link.datOut.bits.beat := dCurBeat
    io.link.datOut.bits.last := dCurBeat === (lineBeats - 1).U(beatBits)
    io.link.datOut.bits.data := datPayload
    io.link.datOut.bits.mask := datMask
    io.link.datOut.bits.dirty := false.B
    io.link.datOut.bits.fault := false.B
    io.link.datOut.bits.exclusiveOk := false.B

    when(datOutValid) {
      when(io.link.datOut.ready) {
        when(dCurBeat === (lineBeats - 1).U(beatBits)) {
          datOutLock := false.B
          if maxOut > 1 then datOutRr := (datOutSlot + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt
          for s <- 0 until maxOut do
            when(datOutSlot === s.U(slotBits)) {
              sLinkBeat(s) := 0.U(beatBits)
              sState(s) := 7.U(4)
            }
        }.otherwise {
          datOutLock := true.B
          datOutLockSlot := datOutSlot
          for s <- 0 until maxOut do
            when(datOutSlot === s.U(slotBits)) {
              sLinkBeat(s) := (sLinkBeat(s) + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt
            }
        }
      }.otherwise {
        datOutLock := true.B
        datOutLockSlot := datOutSlot
      }
    }

    // -----------------------------------------------------------------------
    // WR_WAIT_RSP (state 7): demux WriteResp by slot txnId
    // -----------------------------------------------------------------------
    when(io.link.rspIn.valid) {
      for s <- 0 until maxOut do
        val txnHit = if maxOut == 1 then true.B else io.link.rspIn.bits.txnId === slotTxnId(s)
        when((sState(s) === 7.U(4)) & txnHit) {
          sFault(s) := sFault(s) | io.link.rspIn.bits.fault
          when(sWrDone(s)) {
            sState(s) := 8.U(4)
          }.otherwise {
            sLineAddr(s) := (sAddr(s).asBits.bits(63, 6) ## 0.B(6)).asUInt
            for k <- 0 until 8 do { sLineBuf(s)(k) := 0.U(64); sMaskBuf(s)(k) := 0.U(8) }
            sState(s) := 4.U(4)
          }
        }
    }

    // -----------------------------------------------------------------------
    // WR_SEND_B (state 8): return AXI B (OOO across different AWIDs,
    // strict FIFO within same AWID, stall-locked on !axi.b.ready)
    // -----------------------------------------------------------------------
    val bLock = RegInit(false.B)
    val bLockSlot = RegInit(0.U(slotBits))
    val bRr = RegInit(0.U(slotBits))
    val rawBCands = (0 until maxOut).map(s => (sState(s) === 8.U(4)) & (sOlderSameId(s) === 0.B(maxOut)))
    val bSlot = if maxOut == 1 then 0.U(1) else
      bLock.?(bLockSlot, DitDahA1MemoryArbiter.select(rawBCands, bRr))
    val bValid = if maxOut == 1 then rawBCands.head else
      bLock.?(true.B, rawBCands.reduce(_ | _))

    val bCurId = Wire(UInt(parameter.axiIdBits)); bCurId := sId(0)
    val bCurFault = Wire(Bool()); bCurFault := sFault(0)
    for s <- 1 until maxOut do
      when(bSlot === s.U(slotBits)) { bCurId := sId(s); bCurFault := sFault(s) }

    axi.b.valid := bValid
    axi.b.bits.id := bCurId
    axi.b.bits.resp := bCurFault.?(2.U(2), 0.U(2))
    when(bValid) {
      when(axi.b.ready) {
        bLock := false.B
        if maxOut > 1 then bRr := (bSlot + 1.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt
        for s <- 0 until maxOut do
          when(bSlot === s.U(slotBits)) {
            bRetire(s) := true.B
            sState(s) := 0.U(4)
          }
      }.otherwise {
        bLock := true.B
        bLockSlot := bSlot
      }
    }

    // Keep the arbitrated grant out of the per-slot response and collection mux chains.
    when(reqValid & io.link.req.ready) {
      for s <- 0 until maxOut do
        when(reqSlot === s.U(slotBits)) {
          sState(s) := sIsWr(s).?(6.U(4), 2.U(4))
          when(sIsWr(s)) { sLinkBeat(s) := 0.U(beatBits) }
        }
    }

    DitDahA1InterconnectFormal.dmaBridge(
      parameter, io, sState, sIsWr, sWrDone, sAddr, sStartAddr, sLineAddr, sId, sLen, sSize, sBurst,
      sStep, sAlignMask, sWrapMask, sBeat, sBurstOk,
      sOlderAll, sOlderSameId, reqLock, reqLockSlot, datOutLock, datOutLockSlot, rLock, rLockSlot, rSlot, bLock, bLockSlot, bSlot,
      wCnt, wFifo, wHead, wTail
    )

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

    val snpTransfers = Seq.fill(nPorts)(Wire(Bool()))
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
      val snooping = isTarget & ((state === 2.U(4)) | (state === 3.U(4)))
      val snpRspFire = snooping & cl.rspOut.valid & cl.rspOut.ready & (cl.rspOut.bits.txnId === dmaSnpTxn)
      when(snpRspFire) {
        gotSnpRsp := true.B
        when(cl.rspOut.bits.dirty) {
          snpWasDirty := true.B
          expectSnpDat := true.B
        }
      }

      // Stale writebacks may drain without reopening the DMA line to other requests.
      val blockAddr = dmaActive.?(dmaReq.addr, io.dmaLink.req.bits.addr)
      val blockPortHit = dmaActive.?(isTarget, portOfAddr(io.dmaLink.req.bits.addr) === p.U(portBits))
      val drainBlock = ((state === 2.U(4)) | (state === 4.U(4)) | (state === 6.U(4))) & !waitStaleWb & isTarget & !clIsWb
      val sameLineBlock = (dmaActive | dmaAcceptNow) & blockPortHit & sameLine(cl.req.bits.addr, blockAddr) & !clIsWb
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
      val setWaitStaleWb = snpRspFire & cl.rspOut.bits.exclusiveOk & !sawStaleWb & !staleWbFireNow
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
        mm.req.bits.privileged := dmaReq.privileged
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

      val snpDatFire = snooping & cl.datOut.valid & cl.datOut.ready & isSnpDat & (cl.datOut.bits.txnId === dmaSnpTxn)
      snpTransfers(p) := snpRspFire | snpDatFire
      when((snpRspFire & cl.rspOut.bits.fault) | (snpDatFire & cl.datOut.bits.fault)) { fault := true.B }
      when(snpDatFire) {
        expectSnpDat := true.B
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
    val snpTransferNow = snpTransfers.foldLeft[Referable[Bool]](false.B)(_ | _)
    val snpDataDone = gotSnpRsp & (!expectSnpDat | gotSnpDat) & !waitStaleWb & !snpTransferNow
    val snpDone = (state === 3.U(4)) & snpDataDone
    when(snpDone & fault) {
      beat := 0.U(beatBits)
      state := dmaIsWr.?(10.U(4), 9.U(4))
    }
    when(snpDone & !fault) {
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
    io.dmaLink.datIn.bits.data := fault.?(0.U(dataBits), dmaRetBeat)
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
