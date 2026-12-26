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

    val singleCluster = parameter.clusterCount == 1
    val hnCount = if singleCluster then parameter.axiMemPorts else if parameter.clusterCount <= 2 then 2 else 4
    val activeClusters = ((1 << parameter.clusterCount) - 1).B(4)
    val hnBits = Integer.numberOfTrailingZeros(hnCount)
    val hnShift = if singleCluster then 6 + hnBits else 8 + hnBits
    val hasL3 = parameter.l3CacheBytes > 0
    val ways = 4
    val mshrCount = 4
    val sets = if hasL3 then (parameter.l3CacheBytes / hnCount) / (ways * 64) else 256
    val setBits = Integer.numberOfTrailingZeros(sets)
    val keyBits = parameter.physicalAddressBits - 6 - hnBits
    val tagBits = keyBits - setBits
    // Directory metadata: [8]=valid (SRAM mode when hasL3), [7]=l3Dirty, [6]=hasOwner, [5:4]=ownerCluster, [3:0]=sharers
    val metaBits = 9

    // Bijective line key excluding the HN-select bits while preserving bank bits when multi-cluster
    def lineKey(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bits] =
      if singleCluster then addr.asBits.bits(parameter.physicalAddressBits - 1, 6 + hnBits)
      else addr.asBits.bits(parameter.physicalAddressBits - 1, hnShift) ## addr.asBits.bits(7, 6)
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

    val rowBits = setBits + lp.rowBeatBits
    val l3RdAddr = Wire(UInt(rowBits))
    val l3RdWay = Wire(UInt(2))
    val l3RdEn = Wire(Bool())
    val l3WrAddr = Wire(UInt(rowBits))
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
    //  6=SEND_RSP, 7=MEM_WB_REQ, 8=MEM_WB_DAT, 9=L3_READ, 10=SEND_DAT, 11=L3_WRITE,
    //  12=DIR_COMMIT or retained writeback, 13=WAIT_ACK, 14=DMA_MERGE, 15=CHECK_WRITE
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
    val mSnpDataFault = Seq.fill(mshrCount)(RegInit(false.B))
    val mSnpDataSrc = Seq.fill(mshrCount)(RegInit(0.B(4)))
    val mSnpFailed = Seq.fill(mshrCount)(RegInit(0.B(4)))
    val mRetain = Seq.fill(mshrCount)(RegInit(false.B))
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

    val activeCount = balancedReduce(mState.map(s => (s =/= 0.U(4)).?(1.U(3), 0.U(3))))((a, b) => (a + b).asBits.bits(2, 0).asUInt)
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
    val inIsAtomic = inReq.opcode === CoherentReqOp.Atomic.U(4)
    val inIsUncached = (inReq.opcode === CoherentReqOp.ReadNoSnp.U(4)) | (inReq.opcode === CoherentReqOp.WriteNoSnp.U(4))
    val reqHazard = balancedReduce((0 until mshrCount).map { m =>
      val busy = mState(m) =/= 0.U(4)
      val sameLine = !inIsUncached & !mUncached(m) & (
        lineMatches(mReq(m).addr, inReq.addr) |
        (mEvictActive(m) & lineMatches(mEvictAddr(m), inReq.addr)))
      // Allow concurrent requests from different clusters with same local txnId unless a snoop is active/pending
      val sameSrcTxn = (mReq(m).srcId === inReq.srcId) & (mReq(m).txnId === inReq.txnId)
      val mWillSnp = (mState(m) === 2.U(4)) | (mState(m) === 3.U(4)) | mEvictSnpPending(m) |
        (((mState(m) === 1.U(4)) | (mState(m) === 15.U(4))) & (mSnpNeed(m) =/= 0.B(4)))
      val sameSnpTxn = mWillSnp & (mSnpTxnId(m) === inReq.txnId)
      // Serialize uncached/MMIO requests per HN
      val uncachedSer = inIsUncached & mUncached(m)
      busy & ((sameLine | uncachedSer) | (sameSrcTxn | sameSnpTxn))
    })(_ | _)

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
    val dirCommitMshrs = (0 until mshrCount).map { m =>
      val completed = (mState(m) === 6.U(4)) | (mState(m) === 10.U(4)) | (mState(m) === 12.U(4))
      completed & mNeedDirCommit(m) & !mWaitMemWbRsp(m)
    }
    val anyDirCommit = dirCommitMshrs.reduce(_ | _)
    val dirCommitIdx = dirCommitMshrs.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(2)) {
      case (p, (v, i)) => v.?(i.U(2), p)
    }

    val canAcceptReq = (initDone & !lkValid & anyMshrFree) & (!anyDirCommit & !anyL3Wr) & !reqHazard
    io.rn.req.ready := canAcceptReq
    val acceptReq = io.rn.req.valid & canAcceptReq

    // Default SRAM controls
    tagRdAddr := lineSet(inReq.addr)
    tagRdEn := acceptReq & !inIsUncached & !inIsAtomic
    tagWrAddr := 0.U(setBits); tagWrData := 0.U(tagBits); tagWrWay := 0.U(2); tagWrEn := false.B
    metaWrAddr := initDone.?(0.U(setBits), initCnt)
    metaWrData := 0.U(metaBits); metaWrWay := 0.U(2); metaWrEn := false.B
    l3RdAddr := 0.U(rowBits); l3RdWay := 0.U(2); l3RdEn := false.B
    l3WrAddr := 0.U(rowBits); l3WrData := 0.U(dataBits); l3WrWay := 0.U(2); l3WrEn := false.B

    validBits.foreach { vb =>
      when(tagRdEn) {
        rdValidWays.get := (0 until ways).reverse.map(w => (vb(w).asUInt >> tagRdAddr).asBits.bit(0).asBits).reduce(_ ## _)
      }
    }

    // Fast path for uncached ReadNoSnp / WriteNoSnp: bypass directory SRAM directly into MSHR!
    when(acceptReq) {
      when(inIsUncached | inIsAtomic) {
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
            mFault(idx) := inIsAtomic
            mRetain(idx) := false.B
            mRespDirty(idx) := false.B
            mBeat(idx) := 0.U(beatBits)
            mWrMask(idx) := inReq.mask
            mMemWbDoneNext(idx) := 0.U(4)
            mWaitMemWbRsp(idx) := false.B
            mNeedDirCommit(idx) := false.B
            mSnpNeed(idx) := 0.B(4)
            mSnpInv(idx) := false.B
            mSnpFwd(idx) := false.B
            mIsDma.foreach(_(idx) := false.B)
          }
      }.otherwise {
        lkValid := true.B
        lkReq :<= inReq
      }
    }

    // -----------------------------------------------------------------------
    // 1. Lookup Stage (1 cycle after acceptReq) -> Allocate MSHR
    // -----------------------------------------------------------------------
    val lookupState = Wire(UInt(4)); lookupState := 0.U(4)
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

      val useMeta = balancedReduce(matches.indices.map { w =>
        matches(w).?(metaReads(w).asBits, 0.B(metaBits))
      })(_ | _).asUInt
      val victTag = Wire(UInt(tagBits)); victTag := tagReads(0)
      for w <- 1 until ways do when(victimWay === w.U(2)) { victTag := tagReads(w) }
      val victim = (0 until ways).map(w => (victimWay === w.U(2)) & wayValids(w))
      val victValid = balancedReduce(victim)(_ | _)
      val victDirty = balancedReduce(victim.indices.map(w => victim(w) & metaReads(w).asBits.bit(7)))(_ | _)
      val victSharers = balancedReduce(victim.indices.map { w =>
        val meta = metaReads(w).asBits
        val owner = (1.U(4) << meta.bits(5, 4).asUInt).asBits.bits(3, 0)
        val sharers = meta.bits(3, 0) | meta.bit(6).?(owner, 0.B(4))
        victim(w).?(sharers & activeClusters, 0.B(4))
      })(_ | _)
      val victNeedSnp = victSharers =/= 0.B(4)

      val curL3Dirty = useMeta.asBits.bit(7)
      val curHasOwner = useMeta.asBits.bit(6)
      val curOwner = useMeta.asBits.bits(5, 4).asUInt
      val curSharers = useMeta.asBits.bits(3, 0)

      val reqCluster = lkReq.srcId.asBits.bits(1, 0).asUInt
      val isDmaReq = if hasDma then lkReq.srcId.asBits.bit(3) else false.B
      val selfMask = isDmaReq.?(0.B(4), (1.U(4) << reqCluster).asBits.bits(3, 0))
      val ownerMask = (1.U(4) << curOwner).asBits.bits(3, 0)
      val allSharers = (curSharers | curHasOwner.?(ownerMask, 0.B(4))) & activeClusters
      val peerSharers = allSharers & ~selfMask

      val peerIsOwner = hitAny & curHasOwner & ((peerSharers & ownerMask) =/= 0.B(4))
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
      val victAddr = if singleCluster then
        if hnCount == 1 then (0.B(64 - parameter.physicalAddressBits) ## victKey ## 0.B(6)).asUInt
        else if hnCount == 2 then (0.B(64 - parameter.physicalAddressBits) ## victKey ## io.hnId.asBits.bit(0).asBits ## 0.B(6)).asUInt
        else (0.B(64 - parameter.physicalAddressBits) ## victKey ## io.hnId.asBits ## 0.B(6)).asUInt
      else
        val victHi = victKey.bits(keyBits - 1, 2)
        val victLo = victKey.bits(1, 0)
        val victHnBits = if hnCount == 2 then io.hnId.asBits.bit(0).asBits else io.hnId.asBits
        (0.B(64 - parameter.physicalAddressBits) ## victHi ## victHnBits ## victLo ## 0.B(6)).asUInt
      val evict = !hitAny & !isWbFull & !isCmo & !isDmaReq & !isWrUn
      val needVictEvict = evict & (victNeedSnp | (hasL3.B & victDirty))

      val reqTargets = isRdSh.?(peerIsOwner.?(ownerMask, 0.B(4)),
        ((lkReq.opcode === CoherentReqOp.ReadUnique.U(4)) | rawIsClUn).?(peerSharers,
          (isCmo | isWrUn).?(allSharers, 0.B(4))))
      val reqSnpMask = hitAny.?(reqTargets & activeClusters, 0.B(4))
      val reqNeedSnp = reqSnpMask =/= 0.B(4)

      when(evict) { victimPtr := (victimPtr + 1.U(2)).asBits.bits(1, 0).asUInt }
      val victimState = victNeedSnp.?(2.U(4), 9.U(4))
      val readState = (hasL3.B & hitAny).?(9.U(4), 4.U(4))
      val cmoState = (hasL3.B & hitAny & curL3Dirty).?(9.U(4), 6.U(4))
      val localState = isCmo.?(cmoState, isClUn.?(6.U(4), readState))
      lookupState := (isWbFull | isWrUn).?(1.U(4), needVictEvict.?(victimState, reqNeedSnp.?(2.U(4), localState)))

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
          mSharers(idx) := hitAny.?(curSharers & activeClusters, 0.B(4))
          mHasOwner(idx) := hitAny & curHasOwner
          mOwner(idx) := curOwner
          mL3Dirty(idx) := hitAny & curL3Dirty
          mEvictActive(idx) := evict & victValid
          mEvictSnpPending(idx) := evict & victNeedSnp
          mEvictAddr(idx) := victAddr
          mEvictL3Dirty(idx) := hasL3.B & victDirty
          mFwdDone(idx) := false.B
          mFwdWasDirty(idx) := false.B
          mGotSnpData(idx) := false.B
          mExpectSnpData(idx) := false.B
          mGotCompAck(idx) := false.B
          mFault(idx) := false.B
          mSnpDataFault(idx) := false.B
          mSnpFailed(idx) := 0.B(4)
          mRetain(idx) := false.B
          mRespDirty(idx) := false.B
          mBeat(idx) := 0.U(beatBits)
          mWaitMemWbRsp(idx) := false.B
          mSnpIsL3ReadNext(idx) := false.B
          mSnpNeed(idx) := evict.?(victSharers, reqSnpMask)
          mSnpSent(idx) := 0.B(4)
          mSnpDone(idx) := 0.B(4)
          mSnpInv(idx) := evict | !isRdSh
          mSnpAddr(idx) := evict.?(victAddr, lineBase(lkReq.addr))
          mSnpTxnId(idx) := lkReq.txnId
          // Unique forwarding requires a single peer so the home can account for every invalidation.
          mSnpFwd(idx) := !isDmaReq & peerIsOwner & (isRdSh | (isRdUn & (peerSharers === ownerMask)))
          mSnpFwdTarget(idx) := curOwner

          val localCmo = isCmo & hitAny & !reqNeedSnp
          val localUpgrade = isClUn & !reqNeedSnp
          val drainVictim = evict & hasL3.B & victDirty & !victNeedSnp
          val drainCmo = localCmo & hasL3.B & curL3Dirty
          mMemWbDoneNext(idx) := drainVictim.?(4.U(4), drainCmo.?(6.U(4), 0.U(4)))
          mNeedDirCommit(idx) := localCmo | localUpgrade
          when(localUpgrade) {
            mSharers(idx) := selfMask
            mHasOwner(idx) := true.B
            mOwner(idx) := reqCluster
            mL3Dirty(idx) := false.B
          }
          when(localCmo) {
            mSharers(idx) := 0.B(4)
            mHasOwner(idx) := false.B
            mL3Dirty(idx) := false.B
          }
          when(hasL3.B & hitAny & (isRdSh | isRdUn) & !reqNeedSnp) { io.l3HitPulse := true.B }
        }
    }

    // -----------------------------------------------------------------------
    // 2. Class-2 Sink Drain: rn.datOut & rn.rspOut (ALWAYS READY -> Deadlock-Free!)
    //    Includes 16-entry earlyWbBuf (>= 15-entry 4-cluster ceiling) so CopyBackWrData/NonCopyBackWrData
    //    arriving during lkValid or ahead of REQ on the independent DAT channel is never dropped!
    // -----------------------------------------------------------------------
    val earlyWbCnt = 16
    val wbComplete = Seq.fill(mshrCount)(Wire(Bool()))
    wbComplete.foreach(_ := false.B)
    val earlyWbValid = Seq.fill(earlyWbCnt)(RegInit(false.B))
    val earlyWbDone = Seq.fill(earlyWbCnt)(RegInit(false.B))
    val earlyWbFault = Seq.fill(earlyWbCnt)(RegInit(false.B))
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
      val hitEarly = balancedReduce(earlyMatches)(_ | _)
      val mshrWbMatches = (0 until mshrCount).map(m =>
        (mState(m) === 1.U(4)) & !isSnpDat & !hitEarly & (mReq(m).txnId === d.txnId) & (mReq(m).srcId === d.srcId))
      val hitMshrWb = mshrWbMatches.reduce(_ | _)

      for m <- 0 until mshrCount do
        val matchWb = mshrWbMatches(m)
        val srcBit = (1.U(4) << d.srcId.asBits.bits(1, 0).asUInt).asBits.bits(3, 0)
        val matchSnp = ((mState(m) === 2.U(4)) | (mState(m) === 3.U(4))) & isSnpDat &
          (mSnpTxnId(m) === d.txnId) & ((mSnpNeed(m) & srcBit) =/= 0.B(4))
        val isWrUnM = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
        when(matchWb | matchSnp) {
          when(d.fault) { mFault(m) := true.B }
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
            wbComplete(m) := d.last
          }.otherwise {
            mExpectSnpData(m) := true.B
            when(d.fault) { mSnpDataFault(m) := true.B }
            when(d.last) {
              mGotSnpData(m) := true.B
              mSnpDataSrc(m) := srcBit
            }
          }
        }


      // Buffer early write data (arrived during lkValid or ahead of REQ on independent DAT channel)
      when(!isSnpDat & !hitMshrWb) {
        for e <- 0 until earlyWbCnt do
          val firstFree = !earlyWbValid(e) & (if e == 0 then true.B
            else balancedReduce(earlyWbValid.take(e).map[Referable[Bool]](identity))(_ & _))
          when(earlyMatches(e) | (!hitEarly & firstFree)) {
            earlyWbValid(e) := true.B
            earlyWbFault(e) := d.fault | (hitEarly & earlyWbFault(e))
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
    for m <- 0 until mshrCount do
      val received = (0 until earlyWbCnt).map(e =>
        earlyWbValid(e) & earlyWbDone(e) & (mReq(m).srcId === earlyWbSrc(e)) & (mReq(m).txnId === earlyWbTxn(e)))
      def earlyField(width: Int, field: Int => Referable[UInt])(using Block): Referable[UInt] =
        balancedReduce(received.indices.map(e => received(e).?(field(e).asBits, 0.B(width))))(_ | _).asUInt
      when((mState(m) === 1.U(4)) & balancedReduce(received)(_ | _)) {
        val isWrUnM = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
        for b <- 0 until lineBeats do
          val data = earlyField(dataBits, e => earlyWbLine(e)(b))
          when(isWrUnM) {
            mDmaData.foreach(_(m)(b) := data)
            mDmaMask.foreach(_(m)(b) := earlyField(dataBytes, e => earlyWbBeatMask.get(e)(b)))
          }.otherwise { mLine(m)(b) := data }
        when(!isWrUnM) { mWrMask(m) := earlyField(dataBytes, e => earlyWbMask(e)) }
        mFault(m) := mFault(m) | balancedReduce(received.indices.map(e => received(e) & earlyWbFault(e)))(_ | _)
        wbComplete(m) := true.B
        for e <- received.indices do
          when(received(e)) {
            earlyWbValid(e) := false.B
            earlyWbDone(e) := false.B
            earlyWbFault(e) := false.B
          }
      }

    // Both arrival orders reach this point with the full frame and its accumulated status.
    for m <- 0 until mshrCount do
      when(mState(m) === 15.U(4)) {
        val src = mReq(m).srcId.asBits.bits(1, 0).asUInt
        val isOwner = mHit(m) & mHasOwner(m) & (mOwner(m) === src)
        val isWrUn = if hasDma then mReq(m).opcode === CoherentReqOp.WriteUnique.U(4) else false.B
        val cachedWrite = !mFault(m) & !mUncached(m)
        when(mFault(m)) { mState(m) := 6.U(4) }
        when(!mFault(m) & mUncached(m)) {
          mMemWbDoneNext(m) := 6.U(4)
          mState(m) := 7.U(4)
        }
        when(cachedWrite & isWrUn) {
          mDmaData.foreach { dd =>
            val full = balancedReduce(mDmaMask.get(m).map(_ === allDmaMask))(_ & _)
            val snoop = mSnpNeed(m) =/= 0.B(4)
            when(snoop | !full) {
              mState(m) := snoop.?(2.U(4), (hasL3.B & mHit(m)).?(9.U(4), 4.U(4)))
            }.otherwise {
              for b <- 0 until lineBeats do mLine(m)(b) := dd(m)(b)
              mSharers(m) := 0.B(4)
              mHasOwner(m) := false.B
              when(hasL3.B & mHit(m)) {
                mL3Dirty(m) := true.B
                mState(m) := 11.U(4)
              }.otherwise {
                mMemWbDoneNext(m) := 6.U(4)
                mNeedDirCommit(m) := mHit(m)
                mState(m) := 7.U(4)
              }
            }
          }
        }
        when(cachedWrite & !isWrUn & isOwner) {
          mSharers(m) := mSharers(m) & ~(1.U(4) << src).asBits.bits(3, 0)
          mHasOwner(m) := false.B
          if hasL3 then
            mL3Dirty(m) := true.B
            mState(m) := 11.U(4)
          else
            mMemWbDoneNext(m) := 6.U(4)
            mNeedDirCommit(m) := true.B
            mState(m) := 7.U(4)
        }
        when(cachedWrite & !isWrUn & !isOwner) { mState(m) := 6.U(4) }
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
            when(r.fault) {
              mFault(m) := true.B
              mSnpFailed(m) := mSnpFailed(m) | srcBit
            }
            val fwdAck = !r.fault & r.exclusiveOk & mSnpFwd(m)
            when(fwdAck) {
              mFwdDone(m) := true.B
              mFwdWasDirty(m) := r.dirty
            }
            when(r.dirty & !r.fault & !fwdAck) {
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

    def faultState(m: Int)(using Block): Referable[UInt] =
      val op = mReq(m).opcode
      ((op === CoherentReqOp.ReadShared.U(4)) | (op === CoherentReqOp.ReadUnique.U(4))).?(10.U(4), 6.U(4))

    // Only a complete, good snoop frame can replace an owner that relinquished its dirty copy.
    def failTransaction(m: Int)(using Block): Unit =
      val retain = mGotSnpData(m) & !mSnpDataFault(m) & ((mSnpFailed(m) & mSnpDataSrc(m)) === 0.B(4))
      mFault(m) := true.B
      mNeedDirCommit(m) := false.B
      mEvictSnpPending(m) := false.B
      mRespDirty(m) := false.B
      mBeat(m) := 0.U(beatBits)
      mRetain(m) := retain
      mState(m) := (hasL3.B & retain).?(11.U(4), faultState(m))
      when(retain) {
        mHasOwner(m) := false.B
        mSharers(m) := mSnpInv(m).?(mSnpFailed(m), mSharers(m))
        mL3Dirty(m) := hasL3.B
        mMemWbDoneNext(m) := mEvictActive(m).?(4.U(4), 6.U(4))
      }

    // Drain all requested snoops and the complete data frame before acting on status.
    for m <- 0 until mshrCount do
      val drained = (mState(m) === 3.U(4)) & (mSnpDone(m) === mSnpNeed(m)) & (!mExpectSnpData(m) | mGotSnpData(m))
      when(drained & mFault(m)) { failTransaction(m) }
      when(drained & !mFault(m)) {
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
                  val merged = fullLine.?(dd(m)(b), mergeBeat(mLine(m)(b), dd(m)(b), dm(m)(b)))
                  if hasL3 then mLine(m)(b) := merged
                  else
                    // Preserve the pre-DMA dirty copy until memory accepts the merged line.
                    dd(m)(b) := merged
                    when(!mGotSnpData(m)) { mLine(m)(b) := merged }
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
        val mergedDma = if hasDma && !hasL3 then
          mGotSnpData(m) & !mRetain(m) & (mReq(m).opcode === CoherentReqOp.WriteUnique.U(4))
        else false.B
        for b <- 0 until lineBeats do
          when(mBeat(m) === b.U(beatBits)) {
            memDatPayload := (if hasDma && !hasL3 then mergedDma.?(mDmaData.get(m)(b), mLine(m)(b)) else mLine(m)(b))
          }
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

    val readAccepted = (0 until mshrCount).map(m =>
      anyMemReq & io.mem.req.ready & (memReqIdx === m.U(2)) & (mState(m) === 4.U(4)))
    when(io.mem.datIn.valid) {
      val mIdx = io.mem.datIn.bits.txnId.asBits.bits(1, 0).asUInt
      for m <- 0 until mshrCount do
        when(((mState(m) === 5.U(4)) | readAccepted(m)) & !mWaitMemWbRsp(m) & (mIdx === m.U(2))) {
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
        val lastWrite = anyMemWbDat & io.mem.datOut.ready & io.mem.datOut.bits.last & (memWbDatIdx === m.U(2))
        when(((mState(m) === 5.U(4)) | lastWrite | readAccepted(m)) & (mIdx === m.U(2))) {
          val failed = io.mem.rspIn.bits.fault
          when(mWaitMemWbRsp(m)) {
            mWaitMemWbRsp(m) := false.B
            when(mRetain(m)) {
              // A retained write has already reported the error to its requester.
              mState(m) := 12.U(4)
              mNeedDirCommit(m) := !failed
              mGotCompAck(m) := true.B
              mFault(m) := failed
            }.otherwise {
              when(failed) {
                failTransaction(m)
              }.otherwise {
                mGotSnpData(m) := false.B
                mMemWbDoneNext(m) := 0.U(4)
                mState(m) := mMemWbDoneNext(m)
              }
            }
          }.otherwise {
            mFault(m) := mFault(m) | failed
            mState(m) := failed.?(faultState(m), 6.U(4))
          }
        }
    }

    // Without L3 the MSHR is the dirty buffer. Space retries out and keep both address hazards.
    if !hasL3 then
      val retry = RegInit(0.U(5))
      val retained = (0 until mshrCount).map(m => (mState(m) === 12.U(4)) & mRetain(m) & !mNeedDirCommit(m))
      when(retained.reduce(_ | _)) { retry := (retry + 1.U(5)).asBits.bits(4, 0).asUInt }
      for m <- 0 until mshrCount do
        when(retained(m) & (retry === 31.U(5))) { mState(m) := 7.U(4) }

    // -----------------------------------------------------------------------
    // 5. Optional Sliced L3 SRAM Read (state 9) & Write (state 11)
    // -----------------------------------------------------------------------
    val l3FirstPending = Seq.fill(mshrCount)(Wire(Bool()))
    l3FirstPending.foreach(_ := false.B)
    l3DataReads.foreach { l3Reads =>
      val l3RdCap = RegInit(false.B)
      val l3RdCapIdx = RegInit(0.U(2))
      val l3RdCapBeat = RegInit(0.U(beatBits))
      val l3RdGo = anyL3Rd & !anyL3Wr
      l3RdCap := l3RdGo
      l3RdCapIdx := l3RdIdx
      for m <- 0 until mshrCount do
        if lineBeats == 1 then l3FirstPending(m) := l3RdCap & (l3RdCapIdx === m.U(2))
        when(l3RdGo & (l3RdIdx === m.U(2))) {
          val rdAddr = (mMemWbDoneNext(m) === 4.U(4)).?(mEvictAddr(m), mReq(m).addr)
          l3RdEn := true.B
          l3RdWay := mWay(m)
          l3RdAddr := lp.dataRow(lineSet(rdAddr), mBeat(m))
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
            l3WrAddr := lp.dataRow(lineSet(mReq(m).addr), mBeat(m))
            l3WrWay := mWay(m)
            l3WrData := wrDat
            when(mBeat(m) === (lineBeats - 1).U(beatBits)) {
              mBeat(m) := 0.U(beatBits)
              mNeedDirCommit(m) := true.B
              mState(m) := mRetain(m).?(faultState(m), mIsWb(m).?(6.U(4), 10.U(4)))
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
      val dRetain = Wire(Bool()); dRetain := mRetain(0)
      val dRetainedAddr = Wire(UInt(64)); dRetainedAddr := mSnpAddr(0)
      val dClear = Wire(Bool()); dClear := (mReq(0).opcode === CoherentReqOp.CmoCleanInv.U(4))
      for m <- 1 until mshrCount do
        when(dirCommitIdx === m.U(2)) {
          dReq :<= mReq(m); dWay := mWay(m); dSharers := mSharers(m)
          dHasOwner := mHasOwner(m); dOwner := mOwner(m); dL3Dirty := mL3Dirty(m)
          dFault := mFault(m)
          dRetain := mRetain(m)
          dRetainedAddr := mSnpAddr(m)
          dClear := mReq(m).opcode === CoherentReqOp.CmoCleanInv.U(4)
        }
      val dSet = lineSet(dReq.addr)
      val dTag = lineTag(dRetain.?(dRetainedAddr, dReq.addr))
      val keepValid = (dRetain | (!dClear & !dFault)) & (hasL3.B | (dSharers =/= 0.B(4)) | dHasOwner)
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
          mRetain(m) := false.B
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
    io.rn.rspIn.bits.exclusiveOk := !selRspFault
    io.rn.rspIn.bits.dirty := false.B

    when(anyRsp) {
      when(io.rn.rspIn.ready) {
        rspLock := false.B
        rspRr := (rspIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        for m <- 0 until mshrCount do
          when(rspIdx === m.U(2)) {
            val isDmaM = mIsDma.map(_(m)).getOrElse(false.B)
            val needAck = !mUncached(m) & !mIsWb(m) & !isDmaM & (mReq(m).opcode =/= CoherentReqOp.CmoCleanInv.U(4))
            when(!mRetain(m)) { mEvictActive(m) := false.B }
            mState(m) := (needAck & !mGotCompAck(m)).?(13.U(4), mRetain(m).?(12.U(4), 0.U(4)))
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
    val datMshrs = (0 until mshrCount).map(m => (mState(m) === 10.U(4)) & !mNeedDirCommit(m) & !l3FirstPending(m))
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
    io.rn.datIn.bits.data := selDatFault.?(0.U(dataBits), selDatVal)
    io.rn.datIn.bits.mask := ((BigInt(1) << dataBytes) - 1).U(dataBytes)
    io.rn.datIn.bits.dirty := !selDatFault & selDatDirty
    io.rn.datIn.bits.fault := selDatFault
    io.rn.datIn.bits.exclusiveOk := !selDatFault & (selDatReq.opcode === CoherentReqOp.ReadUnique.U(4))

    when(anyDat) {
      when(io.rn.datIn.ready) {
        when(io.rn.datIn.bits.last) {
          datLock := false.B
          datRr := (datIdx + 1.U(2)).asBits.bits(1, 0).asUInt
          for m <- 0 until mshrCount do
            when(datIdx === m.U(2)) {
              val isDmaM = mIsDma.map(_(m)).getOrElse(false.B)
              mBeat(m) := 0.U(beatBits)
              when(!mRetain(m)) { mEvictActive(m) := false.B }
              mState(m) := (!mUncached(m) & !isDmaM & !mGotCompAck(m)).?(13.U(4), mRetain(m).?(12.U(4), 0.U(4)))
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

    val directAlloc = acceptReq & (inIsUncached | inIsAtomic)
    val directState = inIsAtomic.?(6.U(4), (inReq.opcode === CoherentReqOp.WriteNoSnp.U(4)).?(1.U(4), 4.U(4)))
    for m <- 0 until mshrCount do
      when((mState(m) === 13.U(4)) & mGotCompAck(m)) {
        mState(m) := mRetain(m).?(12.U(4), 0.U(4))
      }
      when(wbComplete(m)) { mState(m) := 15.U(4) }
      // Allocation targets a free slot, independent of every live transaction's next state.
      when((lkValid | directAlloc) & (freeMshrIdx === m.U(2))) {
        mState(m) := lkValid.?(lookupState, directState)
      }

    DitDahA1InterconnectFormal.homeNode(
      parameter, io, mState, mReq, mUncached, mHasOwner, mOwner, mEvictActive, mEvictAddr,
      mSnpFwd, mSnpNeed, mSnpFwdTarget, l3RdEn, l3WrEn
    )
