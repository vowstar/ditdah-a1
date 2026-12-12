// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1HomeNodeIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  private val lp = parameter.coherentLinkParameter
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val hnId = Flipped(UInt(2))
  // Ring-facing coherence port (receives REQ/SnpResp/WrData, emits SNP/Comp/CompData)
  val rn = Flipped(new CoherentLinkPort(lp))
  // Memory-facing port toward AXI4/CLINT/Debug bridge
  val mem = Aligned(new CoherentLinkPort(lp))
  val activeMshrs = Aligned(UInt(3))
  val snoopPulse = Aligned(Bool())
  val l3HitPulse = Aligned(Bool())

/** Distributed Home Node with 4-way Snoop Filter (4-bit cluster sharer directory),
  * direct cross-cluster dirty C2C forwarding, back-invalidation on directory eviction,
  * and optional 4-way inclusive writeback L3 data slice when l3CacheBytes > 0.
  */
@generator
object DitDahA1HomeNode extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1HomeNodeIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1HomeNode"

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect, "DitDahA1HomeNode requires clusterInterconnect")
    val io = summon[Interface[DitDahA1HomeNodeIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lp = parameter.coherentLinkParameter
    val dataBits = lp.dataBits
    val dataBytes = lp.dataBytes
    val lineBeats = lp.lineBeats
    val beatBits = lp.beatBits
    val wordsPerBeat = dataBits / 64

    val hnCount = if parameter.clusterCount <= 2 then 2 else 4
    val hnBits = if hnCount == 2 then 1 else 2
    val hnShift = 8 + hnBits
    val hasL3 = parameter.l3CacheBytes > 0
    val ways = 4
    val mshrCount = 4
    val sets = if hasL3 then (parameter.l3CacheBytes / hnCount) / (ways * 64) else 256
    val setBits = Integer.numberOfTrailingZeros(sets)
    val keyBits = parameter.physicalAddressBits - 6 - hnBits
    val tagBits = keyBits - setBits
    // Directory metadata: [8]=valid (SRAM mode when hasL3), [7]=l3Dirty, [6]=hasOwner, [5:4]=ownerCluster, [3:0]=sharers
    val metaBits = 9

    // Bijective line key excluding the HN-select bits PA[hnShift-1:8] while preserving L2-bank bits PA[7:6]
    def lineKey(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bits] =
      addr.asBits.bits(parameter.physicalAddressBits - 1, hnShift) ## addr.asBits.bits(7, 6)
    def lineSet(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      lineKey(addr).bits(setBits - 1, 0).asUInt
    def lineTag(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      lineKey(addr).bits(keyBits - 1, setBits).asUInt
    def lineBase(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      (addr.asBits.bits(63, 6) ## 0.B(6)).asUInt
    def lineMatches(a: Referable[UInt], b: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      a.asBits.bits(parameter.physicalAddressBits - 1, 6) === b.asBits.bits(parameter.physicalAddressBits - 1, 6)

    // Instant-reset valid bitmap for compact snoop filter (sets<=256); SRAM valid + reset sweep for large L3!
    val validBits = Option.when(!hasL3)(Seq.fill(ways)(RegInit(0.B(sets))))
    val rdValidWays = Option.when(!hasL3)(RegInit(0.B(ways)))
    val initDone = RegInit((!hasL3).B)
    val initCnt = RegInit(0.U(setBits))
    val victimPtr = RegInit(0.U(2))

    val tagRdAddr = Wire(UInt(setBits))
    val tagRdEn = Wire(Bool())
    val tagWrAddr = Wire(UInt(setBits))
    val tagWrData = Wire(UInt(tagBits))
    val tagWrWay = Wire(UInt(2))
    val tagWrEn = Wire(Bool())

    val metaWrAddr = Wire(UInt(setBits))
    val metaWrData = Wire(UInt(metaBits))
    val metaWrWay = Wire(UInt(2))
    val metaWrEn = Wire(Bool())
    val metaWrAllWays = Wire(Bool())

    val l3RdAddr = Wire(UInt(setBits + beatBits))
    val l3RdWay = Wire(UInt(2))
    val l3RdEn = Wire(Bool())
    val l3WrAddr = Wire(UInt(setBits + beatBits))
    val l3WrData = Wire(UInt(dataBits))
    val l3WrWay = Wire(UInt(2))
    val l3WrEn = Wire(Bool())

    val tagReads = Seq.tabulate(ways) { w =>
      StorageArray(s"hnTag_w$w", sets, tagBits, tagRdAddr, tagWrAddr, tagWrData, tagWrEn & (tagWrWay === w.U(2)), tagRdEn, io.clock)
    }
    val metaReads = Seq.tabulate(ways) { w =>
      StorageArray(s"hnMeta_w$w", sets, metaBits, tagRdAddr, metaWrAddr, metaWrData,
        (metaWrEn & (metaWrWay === w.U(2))) | metaWrAllWays, tagRdEn, io.clock)
    }
    val l3DataReads = Option.when(hasL3)(Seq.tabulate(ways) { w =>
      StorageArray(s"l3Data_w$w", sets * lineBeats, dataBits, l3RdAddr, l3WrAddr, l3WrData, l3WrEn & (l3WrWay === w.U(2)), l3RdEn & (l3RdWay === w.U(2)), io.clock)
    })

    // 4-MSHR Non-Blocking Coherence Engine
    // States:
    //  0=IDLE, 1=WB_RECV_DAT, 2=SEND_SNP, 3=WAIT_SNP, 4=MEM_REQ, 5=MEM_WAIT,
    //  6=SEND_RSP, 7=MEM_WB_REQ, 8=MEM_WB_DAT, 9=L3_READ, 10=SEND_DAT, 11=L3_WRITE
    val mState = Seq.fill(mshrCount)(RegInit(0.U(4)))
    val mReq = Seq.fill(mshrCount)(Reg(new CoherentReq(lp)))
    val mWay = Seq.fill(mshrCount)(RegInit(0.U(2)))
    val mHit = Seq.fill(mshrCount)(RegInit(false.B))
    val mUncached = Seq.fill(mshrCount)(RegInit(false.B))
    val mIsWb = Seq.fill(mshrCount)(RegInit(false.B))
    val mSharers = Seq.fill(mshrCount)(RegInit(0.B(4)))
    val mHasOwner = Seq.fill(mshrCount)(RegInit(false.B))
    val mOwner = Seq.fill(mshrCount)(RegInit(0.U(2)))
    val mL3Dirty = Seq.fill(mshrCount)(RegInit(false.B))

    val mEvictActive = Seq.fill(mshrCount)(RegInit(false.B))
    val mEvictSnpPending = Seq.fill(mshrCount)(RegInit(false.B))
    val mEvictAddr = Seq.fill(mshrCount)(RegInit(0.U(64)))
    val mEvictL3Dirty = Seq.fill(mshrCount)(RegInit(false.B))

    val mSnpNeed = Seq.fill(mshrCount)(RegInit(0.B(4)))
    val mSnpSent = Seq.fill(mshrCount)(RegInit(0.B(4)))
    val mSnpDone = Seq.fill(mshrCount)(RegInit(0.B(4)))
    val mSnpInv = Seq.fill(mshrCount)(RegInit(false.B))
    val mSnpFwd = Seq.fill(mshrCount)(RegInit(false.B))
    val mSnpFwdTarget = Seq.fill(mshrCount)(RegInit(0.U(2)))
    val mSnpAddr = Seq.fill(mshrCount)(RegInit(0.U(64)))
    val mSnpTxnId = Seq.fill(mshrCount)(RegInit(0.U(lp.txnIdBits)))
    val mFwdDone = Seq.fill(mshrCount)(RegInit(false.B))
    val mFwdWasDirty = Seq.fill(mshrCount)(RegInit(false.B))
    val mGotSnpData = Seq.fill(mshrCount)(RegInit(false.B))
    val mExpectSnpData = Seq.fill(mshrCount)(RegInit(false.B))
    val mGotCompAck = Seq.fill(mshrCount)(RegInit(false.B))

    val mLine = Seq.fill(mshrCount)(Seq.fill(lineBeats)(Reg(UInt(dataBits))))
    val mBeat = Seq.fill(mshrCount)(RegInit(0.U(beatBits)))
    val mFault = Seq.fill(mshrCount)(RegInit(false.B))
    val mRespDirty = Seq.fill(mshrCount)(RegInit(false.B))
    val mWrMask = Seq.fill(mshrCount)(RegInit(0.U(dataBytes)))
    val mMemWbDoneNext = Seq.fill(mshrCount)(RegInit(0.U(4)))
    val mWaitMemWbRsp = Seq.fill(mshrCount)(RegInit(false.B))
    val mSnpIsL3ReadNext = Seq.fill(mshrCount)(RegInit(false.B))
    val mNeedDirCommit = Seq.fill(mshrCount)(RegInit(false.B))
    val hasDma = parameter.enableCoherentDmaPort
    val mIsDma = Option.when(hasDma)(Seq.fill(mshrCount)(RegInit(false.B)))
    val mDmaData = Option.when(hasDma)(Seq.fill(mshrCount)(Seq.fill(lineBeats)(RegInit(0.U(dataBits)))))
    val mDmaMask = Option.when(hasDma)(Seq.fill(mshrCount)(Seq.fill(lineBeats)(RegInit(0.U(dataBytes)))))

    def mergeBeat(oldBeat: Referable[UInt], newBeat: Referable[UInt], byteMask: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
      (0 until dataBytes).reverse.map { b =>
        val nb = newBeat.asBits.bits(b * 8 + 7, b * 8)
        val ob = oldBeat.asBits.bits(b * 8 + 7, b * 8)
        byteMask.asBits.bit(b).?(nb, ob)
      }.reduce(_ ## _).asUInt

    // 1-stage Lookup pipeline register
    val lkValid = RegInit(false.B)
    val lkReq = Reg(new CoherentReq(lp))

    val activeCount = mState.map(s => (s =/= 0.U(4)).?(1.U(3), 0.U(3))).reduce((a, b) => (a + b).asBits.bits(2, 0).asUInt)
    io.activeMshrs := activeCount
    io.snoopPulse := false.B
    io.l3HitPulse := false.B

    // Reset sweep for large SRAM L3 valid bits
    metaWrAllWays := !initDone
    when(!initDone) {
      when(initCnt === (sets - 1).U(setBits)) { initDone := true.B }
        .otherwise { initCnt := (initCnt + 1.U(setBits)).asBits.bits(setBits - 1, 0).asUInt }
    }

    val mFree = mState.map(_ === 0.U(4))
    val anyMshrFree = mFree.reduce(_ | _)
    val freeMshrIdx = mFree.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(2)) {
      case (p, (f, i)) => f.?(i.U(2), p)
    }

    val inReq = io.rn.req.bits
    val inIsUncached = (inReq.opcode === CoherentReqOp.ReadNoSnp.U(4)) | (inReq.opcode === CoherentReqOp.WriteNoSnp.U(4))
    val reqHazard = (0 until mshrCount).map { m =>
      val busy = mState(m) =/= 0.U(4)
      val sameLine = !inIsUncached & !mUncached(m) & (
        lineMatches(mReq(m).addr, inReq.addr) |
        (mEvictActive(m) & lineMatches(mEvictAddr(m), inReq.addr)))
      // Allow concurrent requests from different clusters with same local txnId unless a snoop is active/pending
      val sameSrcTxn = (mReq(m).srcId === inReq.srcId) & (mReq(m).txnId === inReq.txnId)
      val mWillSnp = (mState(m) === 2.U(4)) | (mState(m) === 3.U(4)) | mEvictSnpPending(m) |
        ((mState(m) === 1.U(4)) & (mSnpNeed(m) =/= 0.B(4)))
      val sameSnpTxn = mWillSnp & (mSnpTxnId(m) === inReq.txnId)
      // Serialize uncached/MMIO requests per HN
      val uncachedSer = inIsUncached & mUncached(m)
      busy & (sameLine | sameSrcTxn | sameSnpTxn | uncachedSer)
    }.reduce(_ | _) | (lkValid & (!inIsUncached & lineMatches(lkReq.addr, inReq.addr) | (lkReq.txnId === inReq.txnId)))

    val l3WrMshrs = (0 until mshrCount).map(m => mState(m) === 11.U(4))
    val anyL3Wr = l3WrMshrs.reduce(_ | _)
    val l3WrIdx = l3WrMshrs.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(2)) {
      case (p, (v, i)) => v.?(i.U(2), p)
    }
    val l3RdMshrs = (0 until mshrCount).map(m => mState(m) === 9.U(4))
    val anyL3Rd = l3RdMshrs.reduce(_ | _)
    val l3RdIdx = l3RdMshrs.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(2)) {
      case (p, (v, i)) => v.?(i.U(2), p)
    }
    val dirCommitMshrs = (0 until mshrCount).map(m => (mState(m) =/= 0.U(4)) & mNeedDirCommit(m))
    val anyDirCommit = dirCommitMshrs.reduce(_ | _)
    val dirCommitIdx = dirCommitMshrs.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(2)) {
      case (p, (v, i)) => v.?(i.U(2), p)
    }

    val canAcceptReq = initDone & !lkValid & anyMshrFree & !reqHazard & !anyDirCommit & !anyL3Wr
    io.rn.req.ready := canAcceptReq
    val acceptReq = io.rn.req.valid & canAcceptReq

    // Default SRAM controls
    tagRdAddr := lineSet(inReq.addr)
    tagRdEn := acceptReq & !inIsUncached
    tagWrAddr := 0.U(setBits); tagWrData := 0.U(tagBits); tagWrWay := 0.U(2); tagWrEn := false.B
    metaWrAddr := initDone.?(0.U(setBits), initCnt)
    metaWrData := 0.U(metaBits); metaWrWay := 0.U(2); metaWrEn := false.B
    l3RdAddr := 0.U(setBits + beatBits); l3RdWay := 0.U(2); l3RdEn := false.B
    l3WrAddr := 0.U(setBits + beatBits); l3WrData := 0.U(dataBits); l3WrWay := 0.U(2); l3WrEn := false.B

    validBits.foreach { vb =>
      when(tagRdEn) {
        rdValidWays.get := (0 until ways).reverse.map(w => (vb(w).asUInt >> tagRdAddr).asBits.bit(0).asBits).reduce(_ ## _)
      }
    }

    // Fast path for uncached ReadNoSnp / WriteNoSnp: bypass directory SRAM directly into MSHR!
    when(acceptReq) {
      when(inIsUncached) {
        val m = freeMshrIdx
        for idx <- 0 until mshrCount do
          when(m === idx.U(2)) {
            mReq(idx) :<= inReq
            mUncached(idx) := true.B
            mIsWb(idx) := inReq.opcode === CoherentReqOp.WriteNoSnp.U(4)
            mHit(idx) := false.B
            mEvictActive(idx) := false.B
            mEvictSnpPending(idx) := false.B
            mFwdDone(idx) := false.B
            mGotSnpData(idx) := false.B
            mExpectSnpData(idx) := false.B
            mGotCompAck(idx) := false.B
            mFault(idx) := false.B
            mBeat(idx) := 0.U(beatBits)
            mWrMask(idx) := (0.B(dataBytes - 8) ## inReq.mask.asBits).asUInt
            mMemWbDoneNext(idx) := 0.U(4)
            mWaitMemWbRsp(idx) := false.B
            mNeedDirCommit(idx) := false.B
            mSnpNeed(idx) := 0.B(4)
            mSnpInv(idx) := false.B
            mSnpFwd(idx) := false.B
            mIsDma.foreach(_(idx) := false.B)
            mState(idx) := (inReq.opcode === CoherentReqOp.WriteNoSnp.U(4)).?(1.U(4), 4.U(4))
          }
      }.otherwise {
        lkValid := true.B
        lkReq :<= inReq
      }
    }

    // -----------------------------------------------------------------------
    // 1. Lookup Stage (1 cycle after acceptReq) -> Allocate MSHR
    // -----------------------------------------------------------------------
    when(lkValid) {
      lkValid := false.B
      val lkSet = lineSet(lkReq.addr)
      val lkTag = lineTag(lkReq.addr)
      val wayValids = (0 until ways).map(w => rdValidWays.map(_.bit(w)).getOrElse(metaReads(w).asBits.bit(8)))
      val matches = (0 until ways).map(w => wayValids(w) & (tagReads(w) === lkTag))
      val hitAny = matches.reduce(_ | _)
      val hitWay = matches(0).?(0.U(2), matches(1).?(1.U(2), matches(2).?(2.U(2), 3.U(2))))
      val wayClaimed = (0 until ways).map(w =>
        (0 until mshrCount).map(m =>
          (mState(m) =/= 0.U(4)) & !mUncached(m) &
            mIsDma.map(d => !d(m) | mHit(m)).getOrElse(true.B) &
            (lineSet(mReq(m).addr) === lkSet) & (mWay(m) === w.U(2))).reduce(_ | _))
      val wayInvFree = (0 until ways).map(w => !wayValids(w) & !wayClaimed(w))
      val rotWays = (0 until ways).map(k => (victimPtr + k.U(2)).asBits.bits(1, 0).asUInt)
      val rotFree = rotWays.map(rw => (0 until ways).map(w => (rw === w.U(2)) & !wayClaimed(w)).reduce(_ | _))
      val rotVictim = rotFree(0).?(rotWays(0), rotFree(1).?(rotWays(1), rotFree(2).?(rotWays(2), rotWays(3))))
      val victimWay = wayInvFree(0).?(0.U(2), wayInvFree(1).?(1.U(2),
        wayInvFree(2).?(2.U(2), wayInvFree(3).?(3.U(2), rotVictim))))
      val useWay = hitAny.?(hitWay, victimWay)

      val useMeta = Wire(UInt(metaBits)); useMeta := metaReads(0)
      for w <- 1 until ways do when(useWay === w.U(2)) { useMeta := metaReads(w) }
      val victTag = Wire(UInt(tagBits)); victTag := tagReads(0)
      for w <- 1 until ways do when(victimWay === w.U(2)) { victTag := tagReads(w) }
      val victValid = (0 until ways).map(w => (victimWay === w.U(2)) & wayValids(w)).reduce(_ | _)

      val curL3Dirty = useMeta.asBits.bit(7)
      val curHasOwner = useMeta.asBits.bit(6)
      val curOwner = useMeta.asBits.bits(5, 4).asUInt
      val curSharers = useMeta.asBits.bits(3, 0)

      val reqCluster = lkReq.srcId.asBits.bits(1, 0).asUInt
      val isDmaReq = if hasDma then lkReq.srcId.asBits.bit(3) else false.B
      val selfMask = isDmaReq.?(0.B(4), (1.U(4) << reqCluster).asBits.bits(3, 0))
      val ownerMask = (1.U(4) << curOwner).asBits.bits(3, 0)
      val allSharers = curSharers | curHasOwner.?(ownerMask, 0.B(4))
      val peerSharers = allSharers & ~selfMask

      val peerIsOwner = hitAny & curHasOwner & (isDmaReq | (curOwner =/= reqCluster))
      val isRdSh = lkReq.opcode === CoherentReqOp.ReadShared.U(4)
      val rawIsClUn = lkReq.opcode === CoherentReqOp.CleanUnique.U(4)
      val reqStillSharer = hitAny & ((allSharers & selfMask) =/= 0.B(4))
      val isClUnToRdUn = rawIsClUn & (!reqStillSharer | peerIsOwner | (hasL3.B & curL3Dirty))
      val isClUn = rawIsClUn & !isClUnToRdUn
      val isRdUn = (lkReq.opcode === CoherentReqOp.ReadUnique.U(4)) | isClUnToRdUn
      val isWbFull = lkReq.opcode === CoherentReqOp.WriteBackFull.U(4)
      val isWrUn = if hasDma then lkReq.opcode === CoherentReqOp.WriteUnique.U(4) else false.B
      val isCmo = lkReq.opcode === CoherentReqOp.CmoCleanInv.U(4)

      val victKey = victTag.asBits ## lkSet.asBits
      val victHi = victKey.bits(keyBits - 1, 2)
      val victLo = victKey.bits(1, 0)
      val victHnBits = if hnCount == 2 then io.hnId.asBits.bit(0).asBits else io.hnId.asBits
      val victAddr = (0.B(64 - parameter.physicalAddressBits) ## victHi ## victHnBits ## victLo ## 0.B(6)).asUInt
      val needVictEvict = !hitAny & !isWbFull & !isCmo & !isDmaReq & !isWrUn & victValid & ((allSharers =/= 0.B(4)) | (hasL3.B & curL3Dirty))

      val reqSnpMask = isRdSh.?(peerIsOwner.?(ownerMask, 0.B(4)),
        (isRdUn | isClUn).?(peerSharers,
          (isCmo | isWrUn).?(hitAny.?(allSharers, 0.B(4)), 0.B(4))))
      val reqNeedSnp = reqSnpMask =/= 0.B(4)

      when(!hitAny & !isWbFull & !isCmo & !isDmaReq & !isWrUn) { victimPtr := (victimPtr + 1.U(2)).asBits.bits(1, 0).asUInt }

      val m = freeMshrIdx
      for idx <- 0 until mshrCount do
        when(m === idx.U(2)) {
          mReq(idx) :<= lkReq
          when(isClUnToRdUn) { mReq(idx).opcode := CoherentReqOp.ReadUnique.U(4) }
          mWay(idx) := useWay
          mHit(idx) := hitAny
          mUncached(idx) := false.B
          mIsWb(idx) := isWbFull | isWrUn
          mIsDma.foreach(_(idx) := isDmaReq | isWrUn)
          mSharers(idx) := hitAny.?(curSharers, 0.B(4))
          mHasOwner(idx) := hitAny & curHasOwner
          mOwner(idx) := curOwner
          mL3Dirty(idx) := hitAny & curL3Dirty
          mEvictActive(idx) := !hitAny & !isWbFull & !isCmo & !isDmaReq & !isWrUn & victValid
          mEvictSnpPending(idx) := needVictEvict & (allSharers =/= 0.B(4))
          mEvictAddr(idx) := victAddr
          mEvictL3Dirty(idx) := hasL3.B & curL3Dirty
          mFwdDone(idx) := false.B
          mFwdWasDirty(idx) := false.B
          mGotSnpData(idx) := false.B
          mExpectSnpData(idx) := false.B
          mGotCompAck(idx) := false.B
          mFault(idx) := false.B
          mRespDirty(idx) := false.B
          mBeat(idx) := 0.U(beatBits)
          mMemWbDoneNext(idx) := 0.U(4)
          mWaitMemWbRsp(idx) := false.B
          mNeedDirCommit(idx) := false.B
          mSnpIsL3ReadNext(idx) := false.B
          mSnpInv(idx) := false.B
          mSnpFwd(idx) := false.B

          when(isWbFull | isWrUn) {
            // Wait for CopyBackWrData / NonCopyBackWrData beats from cluster or DMA
            mSnpNeed(idx) := isWrUn.?(reqSnpMask, 0.B(4))
            mSnpSent(idx) := 0.B(4)
            mSnpDone(idx) := 0.B(4)
            mSnpInv(idx) := true.B
            mSnpFwd(idx) := false.B
            mSnpAddr(idx) := lineBase(lkReq.addr)
            mSnpTxnId(idx) := lkReq.txnId
            mState(idx) := 1.U(4)
          }.otherwise {
            when(needVictEvict) {
              when(allSharers =/= 0.B(4)) {
                mSnpNeed(idx) := allSharers
                mSnpSent(idx) := 0.B(4)
                mSnpDone(idx) := 0.B(4)
                mSnpInv(idx) := true.B
                mSnpFwd(idx) := false.B
                mSnpAddr(idx) := victAddr
                mSnpTxnId(idx) := lkReq.txnId
                mState(idx) := 2.U(4) // Back-invalidate victim sharers!
              }.otherwise {
                // Only L3 dirty victim (no L2 sharers) -> read L3 slice & writeback to DRAM!
                mMemWbDoneNext(idx) := 4.U(4)
                mState(idx) := 9.U(4)
              }
            }.otherwise {
              when(reqNeedSnp) {
                // Targeted snoop ONLY to sharers/owner! DMA disables direct C2C forward so HN captures SnpRespData.
                mSnpNeed(idx) := reqSnpMask
                mSnpSent(idx) := 0.B(4)
                mSnpDone(idx) := 0.B(4)
                mSnpInv(idx) := !isRdSh
                // Direct C2C forward on ReadUnique is safe only when the owner is the sole peer sharer.
                mSnpFwd(idx) := !isDmaReq & peerIsOwner & (isRdSh | (isRdUn & (peerSharers === ownerMask)))
                mSnpFwdTarget(idx) := curOwner
                mSnpAddr(idx) := lineBase(lkReq.addr)
                mSnpTxnId(idx) := lkReq.txnId
                mState(idx) := 2.U(4)
              }.otherwise {
                when(isClUn) {
                  mSharers(idx) := selfMask
                  mHasOwner(idx) := true.B
                  mOwner(idx) := reqCluster
                  mL3Dirty(idx) := false.B
                  mNeedDirCommit(idx) := true.B
                  mState(idx) := 6.U(4) // Immediate Comp!
                }.otherwise {
                  when(isCmo) {
                    mSharers(idx) := 0.B(4)
                    mHasOwner(idx) := false.B
                    mL3Dirty(idx) := false.B
                    mNeedDirCommit(idx) := hitAny
                    when(hitAny & hasL3.B & curL3Dirty) {
                      mMemWbDoneNext(idx) := 6.U(4)
                      mState(idx) := 9.U(4) // Drain dirty L3 line to DRAM!
                    }.otherwise {
                      mState(idx) := 6.U(4)
                    }
                  }.otherwise {
                    // ReadShared or ReadUnique with 0 peer snoops!
                    when(hasL3.B & hitAny) {
                      io.l3HitPulse := true.B
                      mSnpIsL3ReadNext(idx) := false.B
                      mState(idx) := 9.U(4) // Direct L3 Slice Hit (0 DRAM reads!)
                    }.otherwise {
                      mState(idx) := 4.U(4) // Fetch from DRAM via memLink!
                    }
                  }
                }
              }
            }
          }
        }
    }

    // -----------------------------------------------------------------------
    // 2. Class-2 Sink Drain: rn.datOut & rn.rspOut (ALWAYS READY -> Deadlock-Free!)
    //    Includes 16-entry earlyWbBuf (>= 15-entry 4-cluster ceiling) so CopyBackWrData/NonCopyBackWrData
    //    arriving during lkValid or ahead of REQ on the independent DAT channel is never dropped!
    // -----------------------------------------------------------------------
    val earlyWbCnt = 16
    val earlyWbBits = 4
    val earlyWbValid = Seq.fill(earlyWbCnt)(RegInit(false.B))
    val earlyWbDone = Seq.fill(earlyWbCnt)(RegInit(false.B))
    val earlyWbSrc = Seq.fill(earlyWbCnt)(RegInit(0.U(lp.nodeIdBits)))
    val earlyWbTxn = Seq.fill(earlyWbCnt)(RegInit(0.U(lp.txnIdBits)))
    val earlyWbMask = Seq.fill(earlyWbCnt)(RegInit(0.U(dataBytes)))
    val earlyWbBeatMask = Option.when(hasDma)(Seq.fill(earlyWbCnt)(Seq.fill(lineBeats)(RegInit(0.U(dataBytes)))))
    val earlyWbLine = Seq.fill(earlyWbCnt)(Seq.fill(lineBeats)(Reg(UInt(dataBits))))
    val allDmaMask = ((BigInt(1) << dataBytes) - 1).U(dataBytes)

    io.rn.datOut.ready := true.B
    io.rn.rspOut.ready := true.B

    when(io.rn.datOut.valid) {
      val d = io.rn.datOut.bits
      val isSnpDat = d.opcode === CoherentDatOp.SnpRespData.U(3)
      val earlyMatches = (0 until earlyWbCnt).map(e =>
        earlyWbValid(e) & !earlyWbDone(e) & (earlyWbSrc(e) === d.srcId) & (earlyWbTxn(e) === d.txnId))
      val hitEarly = earlyMatches.reduce(_ | _)
      val mshrWbMatches = (0 until mshrCount).map(m =>
        (mState(m) === 1.U(4)) & !isSnpDat & !hitEarly & (mReq(m).txnId === d.txnId) & (mReq(m).srcId === d.srcId))
      val hitMshrWb = mshrWbMatches.reduce(_ | _)

      for m <- 0 until mshrCount do
        val matchWb = mshrWbMatches(m)
        val matchSnp = ((mState(m) === 2.U(4)) | (mState(m) === 3.U(4))) & isSnpDat & (mSnpTxnId(m) === d.txnId)
        val isWrUnM = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
        when(matchWb | matchSnp) {
          for b <- 0 until lineBeats do
            when(d.beat === b.U(beatBits)) {
              when(matchWb & isWrUnM) {
                mDmaData.foreach(_(m)(b) := d.data)
                mDmaMask.foreach(_(m)(b) := d.mask)
              }.otherwise {
                mLine(m)(b) := d.data
              }
            }
          when(matchWb) {
            when(mUncached(m)) { mWrMask(m) := d.mask }
            when(d.last) {
              when(mUncached(m)) {
                mMemWbDoneNext(m) := 6.U(4)
                mState(m) := 7.U(4)
              }.otherwise {
                when(isWrUnM) {
                  mDmaMask.foreach { dm =>
                    val fullLine = (0 until lineBeats).map { b =>
                      val bm = (d.beat === b.U(beatBits)).?(d.mask, dm(m)(b))
                      bm === allDmaMask
                    }.reduce(_ & _)
                    when(mSnpNeed(m) =/= 0.B(4)) {
                      mState(m) := 2.U(4) // Snoop & invalidate all CPU sharers/owners first!
                    }.otherwise {
                      when(fullLine) {
                        for b <- 0 until lineBeats do
                          mLine(m)(b) := (d.beat === b.U(beatBits)).?(d.data, mDmaData.get(m)(b))
                        mSharers(m) := 0.B(4)
                        mHasOwner(m) := false.B
                        if hasL3 then
                          when(mHit(m)) {
                            mL3Dirty(m) := true.B
                            mBeat(m) := 0.U(beatBits)
                            mState(m) := 11.U(4)
                          }.otherwise {
                            mMemWbDoneNext(m) := 6.U(4)
                            mState(m) := 7.U(4)
                          }
                        else
                          mMemWbDoneNext(m) := 6.U(4)
                          mNeedDirCommit(m) := mHit(m)
                          mState(m) := 7.U(4)
                      }.otherwise {
                        when(hasL3.B & mHit(m)) {
                          mBeat(m) := 0.U(beatBits)
                          mState(m) := 9.U(4) // Read base line from L3, then DMA_MERGE!
                        }.otherwise {
                          mState(m) := 4.U(4) // Fetch base line from DRAM, then DMA_MERGE!
                        }
                      }
                    }
                  }
                }.otherwise {
                  val srcCluster = mReq(m).srcId.asBits.bits(1, 0).asUInt
                  val srcBit = (1.U(4) << srcCluster).asBits.bits(3, 0)
                  val isStillOwner = mHit(m) & mHasOwner(m) & (mOwner(m) === srcCluster)
                  when(isStillOwner) {
                    mSharers(m) := mSharers(m) & ~srcBit
                    mHasOwner(m) := false.B
                    if hasL3 then
                      mL3Dirty(m) := true.B
                      mBeat(m) := 0.U(beatBits)
                      mState(m) := 11.U(4)
                    else
                      mMemWbDoneNext(m) := 6.U(4)
                      mNeedDirCommit(m) := true.B
                      mState(m) := 7.U(4)
                  }.otherwise {
                    // Stale WriteBackFull (ownership already transferred by snoop): drop & ack!
                    mNeedDirCommit(m) := false.B
                    mState(m) := 6.U(4)
                  }
                }
              }
            }
          }.otherwise {
            when(d.last) { mGotSnpData(m) := true.B }
          }
        }

      // Buffer early write data (arrived during lkValid or ahead of REQ on independent DAT channel)
      when(!isSnpDat & !hitMshrWb) {
        val allocIdx = (0 until earlyWbCnt).reverse.foldLeft[Referable[UInt]](0.U(earlyWbBits)) { (prev, e) =>
          (!earlyWbValid(e)).?(e.U(earlyWbBits), prev)
        }
        val hitEarlyIdx = (0 until earlyWbCnt).reverse.foldLeft[Referable[UInt]](0.U(earlyWbBits)) { (prev, e) =>
          earlyMatches(e).?(e.U(earlyWbBits), prev)
        }
        val targetE = hitEarly.?(hitEarlyIdx, allocIdx)
        for e <- 0 until earlyWbCnt do
          when(targetE === e.U(earlyWbBits)) {
            earlyWbValid(e) := true.B
            earlyWbSrc(e) := d.srcId
            earlyWbTxn(e) := d.txnId
            earlyWbMask(e) := d.mask
            for b <- 0 until lineBeats do
              when(d.beat === b.U(beatBits)) {
                earlyWbLine(e)(b) := d.data
                earlyWbBeatMask.foreach(_(e)(b) := d.mask)
              }
            when(d.last) { earlyWbDone(e) := true.B }
          }
      }
    }

    // Hand off completed earlyWbBuf line atomically to matching MSHR in state 1 (WB_RECV_DAT)
    for e <- 0 until earlyWbCnt do
      when(earlyWbValid(e) & earlyWbDone(e)) {
        for m <- 0 until mshrCount do
          when((mState(m) === 1.U(4)) & (mReq(m).srcId === earlyWbSrc(e)) & (mReq(m).txnId === earlyWbTxn(e))) {
            val isWrUnM = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
            when(isWrUnM) {
              mDmaData.foreach { dd =>
                val dm = mDmaMask.get
                val ebMask = earlyWbBeatMask.get
                for b <- 0 until lineBeats do { dd(m)(b) := earlyWbLine(e)(b); dm(m)(b) := ebMask(e)(b) }
                val fullLine = (0 until lineBeats).map(b => ebMask(e)(b) === allDmaMask).reduce(_ & _)
                when(mSnpNeed(m) =/= 0.B(4)) {
                  mState(m) := 2.U(4)
                }.otherwise {
                  when(fullLine) {
                    for b <- 0 until lineBeats do mLine(m)(b) := earlyWbLine(e)(b)
                    mSharers(m) := 0.B(4)
                    mHasOwner(m) := false.B
                    if hasL3 then
                      when(mHit(m)) {
                        mL3Dirty(m) := true.B
                        mBeat(m) := 0.U(beatBits)
                        mState(m) := 11.U(4)
                      }.otherwise {
                        mMemWbDoneNext(m) := 6.U(4)
                        mState(m) := 7.U(4)
                      }
                    else
                      mMemWbDoneNext(m) := 6.U(4)
                      mNeedDirCommit(m) := mHit(m)
                      mState(m) := 7.U(4)
                  }.otherwise {
                    when(hasL3.B & mHit(m)) {
                      mBeat(m) := 0.U(beatBits)
                      mState(m) := 9.U(4)
                    }.otherwise {
                      mState(m) := 4.U(4)
                    }
                  }
                }
              }
            }.otherwise {
              for b <- 0 until lineBeats do mLine(m)(b) := earlyWbLine(e)(b)
              when(mUncached(m)) {
                mWrMask(m) := earlyWbMask(e)
                mMemWbDoneNext(m) := 6.U(4)
                mState(m) := 7.U(4)
              }.otherwise {
                val srcCluster = mReq(m).srcId.asBits.bits(1, 0).asUInt
                val srcBit = (1.U(4) << srcCluster).asBits.bits(3, 0)
                val isStillOwner = mHit(m) & mHasOwner(m) & (mOwner(m) === srcCluster)
                when(isStillOwner) {
                  mSharers(m) := mSharers(m) & ~srcBit
                  mHasOwner(m) := false.B
                  if hasL3 then
                    mL3Dirty(m) := true.B
                    mBeat(m) := 0.U(beatBits)
                    mState(m) := 11.U(4)
                  else
                    mMemWbDoneNext(m) := 6.U(4)
                    mNeedDirCommit(m) := true.B
                    mState(m) := 7.U(4)
                }.otherwise {
                  mNeedDirCommit(m) := false.B
                  mState(m) := 6.U(4)
                }
              }
            }
            earlyWbValid(e) := false.B
            earlyWbDone(e) := false.B
          }
      }

    when(io.rn.rspOut.valid) {
      val r = io.rn.rspOut.bits
      val isCompAck = r.opcode === CoherentRspOp.CompAck.U(3)
      val srcCluster = r.srcId.asBits.bits(1, 0).asUInt
      val srcBit = (1.U(4) << srcCluster).asBits.bits(3, 0)
      for m <- 0 until mshrCount do
        when(isCompAck) {
          when((mState(m) =/= 0.U(4)) & !mUncached(m) & (mReq(m).srcId === r.srcId) & (mReq(m).txnId === r.txnId)) {
            mGotCompAck(m) := true.B
          }
        }.otherwise {
          when(((mState(m) === 2.U(4)) | (mState(m) === 3.U(4))) & (mSnpTxnId(m) === r.txnId) & ((mSnpNeed(m) & srcBit) =/= 0.B(4))) {
            mSnpDone(m) := mSnpDone(m) | srcBit
            val fwdAck = r.exclusiveOk & mSnpFwd(m)
            when(fwdAck) {
              mFwdDone(m) := true.B
              mFwdWasDirty(m) := r.dirty
            }
            when(r.dirty & !fwdAck) {
              mExpectSnpData(m) := true.B
            }
          }
        }
    }

    // -----------------------------------------------------------------------
    // 3. Class-1 Snoop Issuer (state 2 -> state 3, stall-locked for Decoupled stability)
    // -----------------------------------------------------------------------
    val snpLock = RegInit(false.B)
    val snpLockIdx = RegInit(0.U(2))
    val snpRr = RegInit(0.U(2))
    val snpMshrs = (0 until mshrCount).map(m => mState(m) === 2.U(4))
    val anySnpMshr = snpLock.?(
      (0 until mshrCount).map(m => (snpLockIdx === m.U(2)) & snpMshrs(m)).reduce(_ | _),
      snpMshrs.reduce(_ | _))
    val snpMshrIdx = snpLock.?(snpLockIdx, DitDahA1MemoryArbiter.select(snpMshrs, snpRr))
    val curSnpRem = Wire(Bits(4)); curSnpRem := 0.B(4)
    val curSnpAddr = Wire(UInt(64)); curSnpAddr := 0.U(64)
    val curSnpTxn = Wire(UInt(lp.txnIdBits)); curSnpTxn := 0.U(lp.txnIdBits)
    val curSnpInv = Wire(Bool()); curSnpInv := false.B
    val curSnpFwd = Wire(Bool()); curSnpFwd := false.B
    val curSnpFwdTgt = Wire(UInt(2)); curSnpFwdTgt := 0.U(2)
    val curSnpReqSrc = Wire(UInt(lp.nodeIdBits)); curSnpReqSrc := 0.U(lp.nodeIdBits)
    for m <- 0 until mshrCount do
      when(anySnpMshr & (snpMshrIdx === m.U(2))) {
        curSnpRem := mSnpNeed(m) & ~mSnpSent(m)
        curSnpAddr := mSnpAddr(m)
        curSnpTxn := mSnpTxnId(m)
        curSnpInv := mSnpInv(m)
        curSnpFwd := mSnpFwd(m)
        curSnpFwdTgt := mSnpFwdTarget(m)
        curSnpReqSrc := mReq(m).srcId
      }
    val snpTgtCluster = curSnpRem.bit(0).?(0.U(2), curSnpRem.bit(1).?(1.U(2), curSnpRem.bit(2).?(2.U(2), 3.U(2))))
    val snpTgtBit = (1.U(4) << snpTgtCluster).asBits.bits(3, 0)
    val doFwdHere = curSnpFwd & (snpTgtCluster === curSnpFwdTgt)

    val snpOutValid = anySnpMshr & (curSnpRem =/= 0.B(4))
    io.rn.snp.valid := snpOutValid
    io.rn.snp.bits.opcode := curSnpInv.?(CoherentSnpOp.SnpUnique.U(3), CoherentSnpOp.SnpShared.U(3))
    io.rn.snp.bits.addr := curSnpAddr
    io.rn.snp.bits.txnId := curSnpTxn
    io.rn.snp.bits.srcId := (0.B(lp.nodeIdBits - 3) ## 1.B(1) ## io.hnId.asBits).asUInt
    io.rn.snp.bits.dstId := (0.B(lp.nodeIdBits - 2) ## snpTgtCluster.asBits).asUInt
    io.rn.snp.bits.fwdId := curSnpReqSrc
    io.rn.snp.bits.retToSrc := doFwdHere
    io.rn.snp.bits.invalidate := curSnpInv

    when(snpOutValid) {
      when(io.rn.snp.ready) {
        snpLock := false.B
        snpRr := (snpMshrIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        io.snoopPulse := true.B
        for m <- 0 until mshrCount do
          when(snpMshrIdx === m.U(2)) {
            val nextSent = mSnpSent(m) | snpTgtBit
            mSnpSent(m) := nextSent
            when(nextSent === mSnpNeed(m)) { mState(m) := 3.U(4) }
          }
      }.otherwise {
        snpLock := true.B
        snpLockIdx := snpMshrIdx
      }
    }

    // Complete WAIT_SNP (state 3): wait until all SnpResp AND any expected SnpRespData arrive!
    for m <- 0 until mshrCount do
      when((mState(m) === 3.U(4)) & (mSnpDone(m) === mSnpNeed(m)) & (!mExpectSnpData(m) | mGotSnpData(m))) {
        val reqCluster = mReq(m).srcId.asBits.bits(1, 0).asUInt
        val selfMask = (1.U(4) << reqCluster).asBits.bits(3, 0)
        val isRdSh = mReq(m).opcode === CoherentReqOp.ReadShared.U(4)
        val isRdUn = mReq(m).opcode === CoherentReqOp.ReadUnique.U(4)
        val isClUn = mReq(m).opcode === CoherentReqOp.CleanUnique.U(4)
        val isCmo = mReq(m).opcode === CoherentReqOp.CmoCleanInv.U(4)
        val isWrUn = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
        val isDmaM = mIsDma.map(_(m)).getOrElse(false.B)

        when(mEvictSnpPending(m)) {
          mEvictSnpPending(m) := false.B
          mExpectSnpData(m) := false.B
          when(mGotSnpData(m)) {
            mGotSnpData(m) := false.B
            mMemWbDoneNext(m) := 4.U(4)
            mState(m) := 7.U(4) // Writeback evicted dirty line to DRAM, then fetch new line!
          }.otherwise {
            when(hasL3.B & mEvictL3Dirty(m)) {
              mMemWbDoneNext(m) := 4.U(4)
              mState(m) := 9.U(4) // Read dirty L3 victim & writeback to DRAM!
            }.otherwise {
              mState(m) := 4.U(4) // Clean eviction done -> fetch new line!
            }
          }
        }.otherwise {
          when(isWrUn) {
            mDmaData.foreach { dd =>
              val dm = mDmaMask.get
              val fullLine = (0 until lineBeats).map(b => dm(m)(b) === allDmaMask).reduce(_ & _)
              mSharers(m) := 0.B(4)
              mHasOwner(m) := false.B
              when(fullLine | mGotSnpData(m)) {
                for b <- 0 until lineBeats do
                  mLine(m)(b) := fullLine.?(dd(m)(b), mergeBeat(mLine(m)(b), dd(m)(b), dm(m)(b)))
                if hasL3 then
                  when(mHit(m)) {
                    mL3Dirty(m) := true.B
                    mBeat(m) := 0.U(beatBits)
                    mState(m) := 11.U(4)
                  }.otherwise {
                    mMemWbDoneNext(m) := 6.U(4)
                    mState(m) := 7.U(4)
                  }
                else
                  mMemWbDoneNext(m) := 6.U(4)
                  mNeedDirCommit(m) := mHit(m)
                  mState(m) := 7.U(4)
              }.otherwise {
                when(hasL3.B & mHit(m)) {
                  mBeat(m) := 0.U(beatBits)
                  mState(m) := 9.U(4) // Read base line from L3, then DMA_MERGE!
                }.otherwise {
                  mState(m) := 4.U(4) // Fetch base line from DRAM, then DMA_MERGE!
                }
              }
            }
          }.otherwise {
            when(mFwdDone(m)) {
              // Direct cross-cluster C2C CompDataFwd ALREADY delivered to requester!
              mSharers(m) := (isRdSh & !mSnpInv(m)).?(mSharers(m) | selfMask, selfMask)
              mHasOwner(m) := isRdUn | mFwdWasDirty(m)
              mOwner(m) := reqCluster
              mL3Dirty(m) := false.B
              mNeedDirCommit(m) := true.B
              mState(m) := 12.U(4) // Commit directory & wait for CompAck (0 DRAM traffic!)
            }.otherwise {
              when(isClUn) {
                mSharers(m) := selfMask
                mHasOwner(m) := true.B
                mOwner(m) := reqCluster
                mL3Dirty(m) := false.B
                mNeedDirCommit(m) := true.B
                mState(m) := 6.U(4)
              }.otherwise {
                when(isCmo) {
                  mSharers(m) := 0.B(4)
                  mHasOwner(m) := false.B
                  mL3Dirty(m) := false.B
                  when(mGotSnpData(m)) {
                    mMemWbDoneNext(m) := 6.U(4)
                    mNeedDirCommit(m) := true.B
                    mState(m) := 7.U(4)
                  }.otherwise {
                    when(hasL3.B & mL3Dirty(m)) {
                      mMemWbDoneNext(m) := 6.U(4)
                      mNeedDirCommit(m) := true.B
                      mState(m) := 9.U(4)
                    }.otherwise {
                      mNeedDirCommit(m) := true.B
                      mState(m) := 6.U(4)
                    }
                  }
                }.otherwise {
                  when(mGotSnpData(m)) {
                    when(isDmaM) {
                      // Dirty line snooped for IO-coherent DMA read: L2 cleared dirty, so persist to L3/DRAM then return to DMA!
                      mHasOwner(m) := false.B
                      mRespDirty(m) := false.B
                      mBeat(m) := 0.U(beatBits)
                      if hasL3 then
                        mL3Dirty(m) := true.B
                        mState(m) := 11.U(4)
                      else
                        mMemWbDoneNext(m) := 10.U(4)
                        mNeedDirCommit(m) := true.B
                        mState(m) := 7.U(4)
                    }.otherwise {
                      mSharers(m) := isRdSh.?(mSharers(m) | selfMask, selfMask)
                      mHasOwner(m) := true.B
                      mOwner(m) := reqCluster
                      mRespDirty(m) := true.B
                      mNeedDirCommit(m) := true.B
                      mBeat(m) := 0.U(beatBits)
                      mState(m) := 10.U(4)
                    }
                  }.otherwise {
                    when(mSnpInv(m)) {
                      mSharers(m) := mSharers(m) & ~mSnpNeed(m)
                      mHasOwner(m) := false.B
                    }
                    when(hasL3.B & mHit(m)) {
                      mState(m) := 9.U(4)
                    }.otherwise {
                      mState(m) := 4.U(4)
                    }
                  }
                }
              }
            }
          }
        }
      }

    // -----------------------------------------------------------------------
    // 4. Memory-side CoherentLink (MEM_REQ=4, MEM_WAIT=5, MEM_WB_REQ=7, MEM_WB_DAT=8)
    // -----------------------------------------------------------------------
    val memReqLock = RegInit(false.B)
    val memReqLockIdx = RegInit(0.U(2))
    val memReqRr = RegInit(0.U(2))
    val memReqMshrs = (0 until mshrCount).map(m => (mState(m) === 4.U(4)) | (mState(m) === 7.U(4)))
    val anyMemReq = memReqLock.?(
      (0 until mshrCount).map(m => (memReqLockIdx === m.U(2)) & memReqMshrs(m)).reduce(_ | _),
      memReqMshrs.reduce(_ | _))
    val memReqIdx = memReqLock.?(memReqLockIdx, DitDahA1MemoryArbiter.select(memReqMshrs, memReqRr))

    val selMemReq = Wire(new CoherentReq(lp)); selMemReq :<= mReq(0)
    val selMemIsWb = Wire(Bool()); selMemIsWb := mState(0) === 7.U(4)
    val selMemUnc = Wire(Bool()); selMemUnc := mUncached(0)
    val selMemVict = Wire(UInt(64)); selMemVict := mEvictAddr(0)
    val selMemUseVict = Wire(Bool()); selMemUseVict := (mMemWbDoneNext(0) === 4.U(4))
    for m <- 1 until mshrCount do
      when(memReqIdx === m.U(2)) {
        selMemReq :<= mReq(m); selMemIsWb := mState(m) === 7.U(4); selMemUnc := mUncached(m)
        selMemVict := mEvictAddr(m); selMemUseVict := (mMemWbDoneNext(m) === 4.U(4))
      }

    io.mem.req.valid := anyMemReq
    io.mem.req.bits :<= selMemReq
    io.mem.req.bits.opcode := selMemIsWb.?(
      selMemUnc.?(CoherentReqOp.WriteNoSnp.U(4), CoherentReqOp.WriteBackFull.U(4)),
      selMemUnc.?(CoherentReqOp.ReadNoSnp.U(4), CoherentReqOp.ReadShared.U(4)))
    io.mem.req.bits.addr := (selMemIsWb & selMemUseVict).?(selMemVict, selMemUnc.?(selMemReq.addr, lineBase(selMemReq.addr)))
    io.mem.req.bits.txnId := (0.B(lp.txnIdBits - 4) ## io.hnId.asBits ## memReqIdx.asBits).asUInt
    io.mem.req.bits.write := selMemIsWb
    when(anyMemReq) {
      when(io.mem.req.ready) {
        memReqLock := false.B
        memReqRr := (memReqIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        for m <- 0 until mshrCount do
          when(memReqIdx === m.U(2)) {
            mBeat(m) := 0.U(beatBits)
            when(mState(m) === 7.U(4)) { mWaitMemWbRsp(m) := true.B; mState(m) := 8.U(4) }
              .otherwise { mState(m) := 5.U(4) }
          }
      }.otherwise {
        memReqLock := true.B
        memReqLockIdx := memReqIdx
      }
    }

    // mem.datOut (state 8: frame-locked WriteBackFull / WriteNoSnp)
    val memDatLock = RegInit(false.B)
    val memDatLockIdx = RegInit(0.U(2))
    val memDatRr = RegInit(0.U(2))
    val memWbDatMshrs = (0 until mshrCount).map(m => mState(m) === 8.U(4))
    val anyMemWbDat = memDatLock.?(
      (0 until mshrCount).map(m => (memDatLockIdx === m.U(2)) & memWbDatMshrs(m)).reduce(_ | _),
      memWbDatMshrs.reduce(_ | _))
    val memWbDatIdx = memDatLock.?(memDatLockIdx, DitDahA1MemoryArbiter.select(memWbDatMshrs, memDatRr))
    val memDatBeat = Wire(UInt(beatBits)); memDatBeat := mBeat(0)
    val memDatUnc = Wire(Bool()); memDatUnc := mUncached(0)
    val memDatMask = Wire(UInt(dataBytes)); memDatMask := mWrMask(0)
    val memDatSrcId = Wire(UInt(lp.nodeIdBits)); memDatSrcId := mReq(0).srcId
    val memDatPayload = Wire(UInt(dataBits)); memDatPayload := mLine(0)(0)
    for m <- 0 until mshrCount do
      when(memWbDatIdx === m.U(2)) {
        memDatBeat := mBeat(m); memDatUnc := mUncached(m); memDatMask := mWrMask(m); memDatSrcId := mReq(m).srcId
        for b <- 0 until lineBeats do when(mBeat(m) === b.U(beatBits)) { memDatPayload := mLine(m)(b) }
      }

    io.mem.datOut.valid := anyMemWbDat
    io.mem.datOut.bits.opcode := memDatUnc.?(CoherentDatOp.NonCopyBackWrData.U(3), CoherentDatOp.CopyBackWrData.U(3))
    io.mem.datOut.bits.txnId := (0.B(lp.txnIdBits - 4) ## io.hnId.asBits ## memWbDatIdx.asBits).asUInt
    io.mem.datOut.bits.srcId := memDatSrcId
    io.mem.datOut.bits.dstId := 0.U(lp.nodeIdBits)
    io.mem.datOut.bits.beat := memDatUnc.?(0.U(beatBits), memDatBeat)
    io.mem.datOut.bits.last := memDatUnc | (memDatBeat === (lineBeats - 1).U(beatBits))
    io.mem.datOut.bits.data := memDatPayload
    io.mem.datOut.bits.mask := memDatUnc.?(memDatMask, ((BigInt(1) << dataBytes) - 1).U(dataBytes))
    io.mem.datOut.bits.dirty := !memDatUnc
    io.mem.datOut.bits.fault := false.B
    io.mem.datOut.bits.exclusiveOk := false.B

    when(anyMemWbDat) {
      when(io.mem.datOut.ready) {
        when(io.mem.datOut.bits.last) {
          memDatLock := false.B
          memDatRr := (memWbDatIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        }.otherwise { memDatLock := true.B; memDatLockIdx := memWbDatIdx }
        for m <- 0 until mshrCount do
          when(memWbDatIdx === m.U(2)) {
            when(mUncached(m) | (mBeat(m) === (lineBeats - 1).U(beatBits))) {
              mBeat(m) := 0.U(beatBits)
              mState(m) := 5.U(4) // Wait for WriteResp from memLink
            }.otherwise {
              mBeat(m) := (mBeat(m) + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt
            }
          }
      }.otherwise {
        memDatLock := true.B
        memDatLockIdx := memWbDatIdx
      }
    }

    // mem.datIn & mem.rspIn (ALWAYS READY -> Deadlock-Free!)
    io.mem.datIn.ready := true.B
    io.mem.rspIn.ready := true.B
    io.mem.snp.ready := false.B
    io.mem.rspOut.valid := false.B
    io.mem.rspOut.bits.opcode := 0.U(3)
    io.mem.rspOut.bits.txnId := 0.U(lp.txnIdBits)
    io.mem.rspOut.bits.srcId := 0.U(lp.nodeIdBits)
    io.mem.rspOut.bits.dstId := 0.U(lp.nodeIdBits)
    io.mem.rspOut.bits.fault := false.B
    io.mem.rspOut.bits.exclusiveOk := false.B
    io.mem.rspOut.bits.dirty := false.B

    when(io.mem.datIn.valid) {
      val mIdx = io.mem.datIn.bits.txnId.asBits.bits(1, 0).asUInt
      for m <- 0 until mshrCount do
        when((mState(m) === 5.U(4)) & !mWaitMemWbRsp(m) & (mIdx === m.U(2))) {
          for b <- 0 until lineBeats do
            when(io.mem.datIn.bits.beat === b.U(beatBits)) { mLine(m)(b) := io.mem.datIn.bits.data }
          val nextFault = mFault(m) | io.mem.datIn.bits.fault
          mFault(m) := nextFault
          when(io.mem.datIn.bits.last) {
            mBeat(m) := 0.U(beatBits)
            mRespDirty(m) := false.B
            when(mUncached(m)) {
              mState(m) := 10.U(4)
            }.otherwise {
              val isWrUnM = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
              val isDmaM = mIsDma.map(_(m)).getOrElse(false.B)
              when(isWrUnM) {
                mDmaData.foreach { dd =>
                  val dm = mDmaMask.get
                  mSharers(m) := 0.B(4)
                  mHasOwner(m) := false.B
                  when(nextFault) {
                    mNeedDirCommit(m) := mHit(m)
                    mState(m) := 6.U(4)
                  }.otherwise {
                    for b <- 0 until lineBeats do
                      val curBase = (io.mem.datIn.bits.beat === b.U(beatBits)).?(io.mem.datIn.bits.data, mLine(m)(b))
                      mLine(m)(b) := mergeBeat(curBase, dd(m)(b), dm(m)(b))
                    mMemWbDoneNext(m) := 6.U(4)
                    mNeedDirCommit(m) := mHit(m)
                    mState(m) := 7.U(4)
                  }
                }
              }.otherwise {
                when(isDmaM) {
                  // Non-caching DMA read miss: return DRAM line directly without polluting directory or L3!
                  mState(m) := 10.U(4)
                }.otherwise {
                  val reqCluster = mReq(m).srcId.asBits.bits(1, 0).asUInt
                  val selfMask = (1.U(4) << reqCluster).asBits.bits(3, 0)
                  val isRdUn = mReq(m).opcode === CoherentReqOp.ReadUnique.U(4)
                  mSharers(m) := isRdUn.?(selfMask, mSharers(m) | selfMask)
                  mHasOwner(m) := isRdUn
                  mOwner(m) := reqCluster
                  mL3Dirty(m) := false.B
                  when(nextFault) {
                    mNeedDirCommit(m) := mEvictActive(m) | (mHit(m) & mSnpInv(m))
                    mState(m) := 10.U(4)
                  }.otherwise {
                    if hasL3 then mState(m) := 11.U(4) // Install fetched line into L3 slice, then SEND_DAT!
                    else
                      mNeedDirCommit(m) := true.B
                      mState(m) := 10.U(4)
                  }
                }
              }
            }
          }
        }
    }

    when(io.mem.rspIn.valid) {
      val mIdx = io.mem.rspIn.bits.txnId.asBits.bits(1, 0).asUInt
      for m <- 0 until mshrCount do
        when((mState(m) === 5.U(4)) & (mIdx === m.U(2))) {
          mFault(m) := mFault(m) | io.mem.rspIn.bits.fault
          when(mWaitMemWbRsp(m)) {
            mWaitMemWbRsp(m) := false.B
            mMemWbDoneNext(m) := 0.U(4)
            mState(m) := mMemWbDoneNext(m) // Either 6 (SEND_RSP) or 4 (MEM_REQ for victim miss)
          }.otherwise {
            mState(m) := 6.U(4)
          }
        }
    }

    // -----------------------------------------------------------------------
    // 5. Optional Sliced L3 SRAM Read (state 9) & Write (state 11)
    // -----------------------------------------------------------------------
    l3DataReads.foreach { l3Reads =>
      val l3RdCap = RegInit(false.B)
      val l3RdCapIdx = RegInit(0.U(2))
      val l3RdCapBeat = RegInit(0.U(beatBits))
      val l3RdGo = anyL3Rd & !anyL3Wr
      l3RdCap := l3RdGo
      l3RdCapIdx := l3RdIdx
      for m <- 0 until mshrCount do
        when(l3RdGo & (l3RdIdx === m.U(2))) {
          val rdAddr = (mMemWbDoneNext(m) === 4.U(4)).?(mEvictAddr(m), mReq(m).addr)
          l3RdEn := true.B
          l3RdWay := mWay(m)
          l3RdAddr := (lineSet(rdAddr).asBits ## mBeat(m).asBits).asUInt
          l3RdCapBeat := mBeat(m)
          when(mBeat(m) === (lineBeats - 1).U(beatBits)) {
            mBeat(m) := 0.U(beatBits)
            val isWrUnM = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
            val isDmaM = mIsDma.map(_(m)).getOrElse(false.B)
            when((mMemWbDoneNext(m) === 4.U(4)) | (mReq(m).opcode === CoherentReqOp.CmoCleanInv.U(4))) {
              mState(m) := 7.U(4) // Writeback dirty L3 line to DRAM!
            }.otherwise {
              when(isWrUnM) {
                mState(m) := 14.U(4) // 1-cycle DMA_MERGE after l3RdCap latches final beat!
              }.otherwise {
                when(isDmaM) {
                  mRespDirty(m) := false.B
                  mState(m) := 10.U(4) // Stream L3 hit directly to DMA without touching sharers!
                }.otherwise {
                  val reqCluster = mReq(m).srcId.asBits.bits(1, 0).asUInt
                  val selfMask = (1.U(4) << reqCluster).asBits.bits(3, 0)
                  val isRdUn = mReq(m).opcode === CoherentReqOp.ReadUnique.U(4)
                  mSharers(m) := isRdUn.?(selfMask, mSharers(m) | selfMask)
                  mHasOwner(m) := isRdUn
                  mOwner(m) := reqCluster
                  mRespDirty(m) := isRdUn & mL3Dirty(m)
                  when(isRdUn) { mL3Dirty(m) := false.B }
                  mNeedDirCommit(m) := true.B
                  mState(m) := 10.U(4) // Stream L3 hit directly to Cluster!
                }
              }
            }
          }.otherwise {
            mBeat(m) := (mBeat(m) + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt
          }
        }
      when(l3RdCap) {
        val capWay = Wire(UInt(2)); capWay := mWay(0)
        for m <- 1 until mshrCount do when(l3RdCapIdx === m.U(2)) { capWay := mWay(m) }
        val rDat = Wire(UInt(dataBits)); rDat := l3Reads(0)
        for w <- 1 until ways do when(capWay === w.U(2)) { rDat := l3Reads(w) }
        for m <- 0 until mshrCount do
          when(l3RdCapIdx === m.U(2)) {
            for b <- 0 until lineBeats do when(l3RdCapBeat === b.U(beatBits)) { mLine(m)(b) := rDat }
          }
      }

      // L3 SRAM write (state 11)
      when(anyL3Wr) {
        for m <- 0 until mshrCount do
          when(l3WrIdx === m.U(2)) {
            val wrDat = Wire(UInt(dataBits)); wrDat := mLine(m)(0)
            for b <- 1 until lineBeats do when(mBeat(m) === b.U(beatBits)) { wrDat := mLine(m)(b) }
            l3WrEn := true.B
            l3WrAddr := (lineSet(mReq(m).addr).asBits ## mBeat(m).asBits).asUInt
            l3WrWay := mWay(m)
            l3WrData := wrDat
            when(mBeat(m) === (lineBeats - 1).U(beatBits)) {
              mBeat(m) := 0.U(beatBits)
              mNeedDirCommit(m) := true.B
              mState(m) := mIsWb(m).?(6.U(4), 10.U(4))
            }.otherwise {
              mBeat(m) := (mBeat(m) + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt
            }
          }
      }

      // 1-cycle DMA partial-line merge after L3_READ completes l3RdCap (state 14)
      if hasDma then
        for m <- 0 until mshrCount do
          when((mState(m) === 14.U(4)) & !(l3RdCap & (l3RdCapIdx === m.U(2)))) {
            for b <- 0 until lineBeats do
              mLine(m)(b) := mergeBeat(mLine(m)(b), mDmaData.get(m)(b), mDmaMask.get(m)(b))
            mSharers(m) := 0.B(4)
            mHasOwner(m) := false.B
            mL3Dirty(m) := true.B
            mBeat(m) := 0.U(beatBits)
            mState(m) := 11.U(4) // Commit merged line back into L3 slice!
          }
    }

    // -----------------------------------------------------------------------
    // 6. Directory Commit (1 cycle, shared SRAM write port!)
    // -----------------------------------------------------------------------
    when(initDone & anyDirCommit) {
      val dReq = Wire(new CoherentReq(lp)); dReq :<= mReq(0)
      val dWay = Wire(UInt(2)); dWay := mWay(0)
      val dSharers = Wire(Bits(4)); dSharers := mSharers(0)
      val dHasOwner = Wire(Bool()); dHasOwner := mHasOwner(0)
      val dOwner = Wire(UInt(2)); dOwner := mOwner(0)
      val dL3Dirty = Wire(Bool()); dL3Dirty := mL3Dirty(0)
      val dFault = Wire(Bool()); dFault := mFault(0)
      val dClear = Wire(Bool()); dClear := (mReq(0).opcode === CoherentReqOp.CmoCleanInv.U(4))
      for m <- 1 until mshrCount do
        when(dirCommitIdx === m.U(2)) {
          dReq :<= mReq(m); dWay := mWay(m); dSharers := mSharers(m)
          dHasOwner := mHasOwner(m); dOwner := mOwner(m); dL3Dirty := mL3Dirty(m)
          dFault := mFault(m)
          dClear := mReq(m).opcode === CoherentReqOp.CmoCleanInv.U(4)
        }
      val dSet = lineSet(dReq.addr)
      val dTag = lineTag(dReq.addr)
      val keepValid = !dClear & !dFault & (hasL3.B | (dSharers =/= 0.B(4)) | dHasOwner)
      tagWrEn := keepValid
      tagWrAddr := dSet; tagWrWay := dWay; tagWrData := dTag
      metaWrEn := true.B
      metaWrAddr := dSet; metaWrWay := dWay
      metaWrData := (keepValid.asBits ## dL3Dirty.asBits ## dHasOwner.asBits ## dOwner.asBits ## dSharers).asUInt
      validBits.foreach { vb =>
        for w <- 0 until ways do
          when(dWay === w.U(2)) {
            val mask = (1.U(sets) << dSet).asBits.bits(sets - 1, 0)
            vb(w) := keepValid.?(vb(w) | mask, vb(w) & ~mask)
          }
      }
      for m <- 0 until mshrCount do
        when(dirCommitIdx === m.U(2)) {
          mNeedDirCommit(m) := false.B
          mEvictActive(m) := false.B
          when(mState(m) === 12.U(4)) {
            mState(m) := mGotCompAck(m).?(0.U(4), 13.U(4))
          }
        }
    }

    // -----------------------------------------------------------------------
    // 7. Ring-side Response Emitters: rn.rspIn (state 6, stall-locked) & rn.datIn (state 10)
    // -----------------------------------------------------------------------
    val rspLock = RegInit(false.B)
    val rspLockIdx = RegInit(0.U(2))
    val rspRr = RegInit(0.U(2))
    val rspMshrs = (0 until mshrCount).map(m => (mState(m) === 6.U(4)) & !mNeedDirCommit(m))
    val anyRsp = rspLock.?(
      (0 until mshrCount).map(m => (rspLockIdx === m.U(2)) & rspMshrs(m)).reduce(_ | _),
      rspMshrs.reduce(_ | _))
    val rspIdx = rspLock.?(rspLockIdx, DitDahA1MemoryArbiter.select(rspMshrs, rspRr))
    val selRspReq = Wire(new CoherentReq(lp)); selRspReq :<= mReq(0)
    val selRspWb = Wire(Bool()); selRspWb := mIsWb(0)
    val selRspFault = Wire(Bool()); selRspFault := mFault(0)
    for m <- 1 until mshrCount do
      when(rspIdx === m.U(2)) { selRspReq :<= mReq(m); selRspWb := mIsWb(m); selRspFault := mFault(m) }

    io.rn.rspIn.valid := anyRsp
    io.rn.rspIn.bits.opcode := selRspWb.?(CoherentRspOp.WriteResp.U(3), CoherentRspOp.Comp.U(3))
    io.rn.rspIn.bits.txnId := selRspReq.txnId
    io.rn.rspIn.bits.srcId := (0.B(lp.nodeIdBits - 3) ## 1.B(1) ## io.hnId.asBits).asUInt
    io.rn.rspIn.bits.dstId := selRspReq.srcId
    io.rn.rspIn.bits.fault := selRspFault
    io.rn.rspIn.bits.exclusiveOk := true.B
    io.rn.rspIn.bits.dirty := false.B

    when(anyRsp) {
      when(io.rn.rspIn.ready) {
        rspLock := false.B
        rspRr := (rspIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        for m <- 0 until mshrCount do
          when(rspIdx === m.U(2)) {
            val isDmaM = mIsDma.map(_(m)).getOrElse(false.B)
            val needAck = !mUncached(m) & !mIsWb(m) & !isDmaM & (mReq(m).opcode =/= CoherentReqOp.CmoCleanInv.U(4))
            mEvictActive(m) := false.B
            mState(m) := (needAck & !mGotCompAck(m)).?(13.U(4), 0.U(4))
          }
      }.otherwise {
        rspLock := true.B
        rspLockIdx := rspIdx
      }
    }

    // rn.datIn (state 10, frame-locked multi-beat CompData)
    val datLock = RegInit(false.B)
    val datLockIdx = RegInit(0.U(2))
    val datRr = RegInit(0.U(2))
    val datMshrs = (0 until mshrCount).map(m => (mState(m) === 10.U(4)) & !mNeedDirCommit(m))
    val anyDat = datLock.?(
      (0 until mshrCount).map(m => (datLockIdx === m.U(2)) & datMshrs(m)).reduce(_ | _),
      datMshrs.reduce(_ | _))
    val datIdx = datLock.?(datLockIdx, DitDahA1MemoryArbiter.select(datMshrs, datRr))
    val selDatReq = Wire(new CoherentReq(lp)); selDatReq :<= mReq(0)
    val selDatUnc = Wire(Bool()); selDatUnc := mUncached(0)
    val selDatBeat = Wire(UInt(beatBits)); selDatBeat := mBeat(0)
    val selDatFault = Wire(Bool()); selDatFault := mFault(0)
    val selDatDirty = Wire(Bool()); selDatDirty := mRespDirty(0)
    val selDatVal = Wire(UInt(dataBits)); selDatVal := mLine(0)(0)
    for m <- 0 until mshrCount do
      when(datIdx === m.U(2)) {
        selDatReq :<= mReq(m); selDatUnc := mUncached(m); selDatBeat := mBeat(m)
        selDatFault := mFault(m); selDatDirty := mRespDirty(m)
        for b <- 0 until lineBeats do when(mBeat(m) === b.U(beatBits)) { selDatVal := mLine(m)(b) }
      }

    io.rn.datIn.valid := anyDat
    io.rn.datIn.bits.opcode := CoherentDatOp.CompData.U(3)
    io.rn.datIn.bits.txnId := selDatReq.txnId
    io.rn.datIn.bits.srcId := (0.B(lp.nodeIdBits - 3) ## 1.B(1) ## io.hnId.asBits).asUInt
    io.rn.datIn.bits.dstId := selDatReq.srcId
    io.rn.datIn.bits.beat := selDatUnc.?(0.U(beatBits), selDatBeat)
    io.rn.datIn.bits.last := selDatUnc | (selDatBeat === (lineBeats - 1).U(beatBits))
    io.rn.datIn.bits.data := selDatVal
    io.rn.datIn.bits.mask := ((BigInt(1) << dataBytes) - 1).U(dataBytes)
    io.rn.datIn.bits.dirty := selDatDirty
    io.rn.datIn.bits.fault := selDatFault
    io.rn.datIn.bits.exclusiveOk := selDatReq.opcode === CoherentReqOp.ReadUnique.U(4)

    when(anyDat) {
      when(io.rn.datIn.ready) {
        when(io.rn.datIn.bits.last) {
          datLock := false.B
          datRr := (datIdx + 1.U(2)).asBits.bits(1, 0).asUInt
          for m <- 0 until mshrCount do
            when(datIdx === m.U(2)) {
              val isDmaM = mIsDma.map(_(m)).getOrElse(false.B)
              mBeat(m) := 0.U(beatBits)
              mEvictActive(m) := false.B
              mState(m) := (!mUncached(m) & !isDmaM & !mGotCompAck(m)).?(13.U(4), 0.U(4))
            }
        }.otherwise {
          datLock := true.B
          datLockIdx := datIdx
          for m <- 0 until mshrCount do
            when(datIdx === m.U(2)) { mBeat(m) := (mBeat(m) + 1.U(beatBits)).asBits.bits(beatBits - 1, 0).asUInt }
        }
      }.otherwise {
        datLock := true.B
        datLockIdx := datIdx
      }
    }

    // Complete WAIT_COMP_ACK (state 13): release MSHR once requester confirms line install!
    for m <- 0 until mshrCount do
      when((mState(m) === 13.U(4)) & mGotCompAck(m)) {
        mState(m) := 0.U(4)
      }

    DitDahA1InterconnectFormal.homeNode(
      parameter, io, mState, mReq, mUncached, mHasOwner, mOwner, mEvictActive, mEvictAddr,
      mSnpFwd, mSnpNeed, mSnpFwdTarget, l3RdEn, l3WrEn
    )
