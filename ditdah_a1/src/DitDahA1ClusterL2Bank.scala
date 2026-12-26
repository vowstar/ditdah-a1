// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Request presented from DitDahA1ClusterCrossbar to one of the 4 L2 banks. */
class ClusterBankReq(parameter: DitDahA1Parameter) extends Bundle:
  val hartId = Aligned(UInt(2))
  val clientKind = Aligned(UInt(2)) // 0=I$, 1=D$, 2=WideMem
  val mem = Aligned(new MemoryRequest(parameter))
  val wideData = Option.when(parameter.hasNativeVectorMemory)(Aligned(UInt(parameter.vectorMemBits)))
  val wideMask = Option.when(parameter.hasNativeVectorMemory)(Aligned(UInt(parameter.vectorMemBytes)))

/** Response returned from one L2 bank to DitDahA1ClusterCrossbar. */
class ClusterBankResp(parameter: DitDahA1Parameter) extends Bundle:
  val hartId = Aligned(UInt(2))
  val clientKind = Aligned(UInt(2))
  val mem = Aligned(new MemoryResponse)
  val wideData = Option.when(parameter.hasNativeVectorMemory)(Aligned(UInt(parameter.vectorMemBits)))
  val reservationBegin = Option.when(parameter.enableA)(Aligned(Bool()))

class DitDahA1ClusterL2BankIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val bankId = Flipped(UInt(2))
  val clusterId = Flipped(UInt(2))
  val upReq = Flipped(new Decoupled(new ClusterBankReq(parameter)))
  val upResp = Aligned(new Decoupled(new ClusterBankResp(parameter)))
  val probe = Aligned(Vec(math.min(4, parameter.hartCount), new CacheProbePort(parameter)))
  val link = Aligned(new CoherentLinkPort(parameter.coherentLinkParameter))
  val activeMshrs = Aligned(UInt(3))
  val idle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))
  val flushReq = Option.when(parameter.enablePowerControl)(Flipped(Bool()))
  val flushDone = Option.when(parameter.enablePowerControl)(Aligned(Bool()))
  val reservationInvalidate = Option.when(parameter.enableA)(Aligned(Vec(math.min(4, parameter.hartCount), Bool())))

/** 4-way, 4-MSHR non-blocking writeback Cluster L2 bank with exact 4-bit L1 directory,
  * targeted intra-cluster dirty C2C forwarding, local AMO/LR/SC, and CoherentLink port.
  */
@generator
object DitDahA1ClusterL2Bank extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1ClusterL2BankIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String =
    val n = math.min(4, parameter.hartCount)
    if n == 4 then "DitDahA1ClusterL2Bank" else s"DitDahA1ClusterL2Bank_${n}h"

  private def addFast64(a: Referable[UInt], b: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val slices = (0 until 8).map { i =>
      val sa = a.asBits.bits(i * 8 + 7, i * 8)
      val sb = b.asBits.bits(i * 8 + 7, i * 8)
      val s0 = ((0.B(1) ## sa).asUInt + (0.B(1) ## sb).asUInt).asBits.bits(8, 0)
      val s1 = ((0.B(1) ## sa).asUInt + (0.B(1) ## sb).asUInt + 1.U(9)).asBits.bits(8, 0)
      (s0.bits(7, 0), s1.bits(7, 0), s0.bit(8), s1.bit(8))
    }
    val g0 = slices.map(_._3)
    val p0 = slices.map(_._4)
    val g1 = (0 until 8).map(i => if i == 0 then g0(0) else g0(i) | (p0(i) & g0(i - 1)))
    val p1 = (0 until 8).map(i => if i == 0 then p0(0) else p0(i) & p0(i - 1))
    val g2 = (0 until 8).map(i => if i < 2 then g1(i) else g1(i) | (p1(i) & g1(i - 2)))
    val p2 = (0 until 8).map(i => if i < 2 then p1(i) else p1(i) & p1(i - 2))
    val g3 = (0 until 8).map(i => if i < 4 then g2(i) else g2(i) | (p2(i) & g2(i - 4)))
    (0 until 8).reverse.map { i =>
      val cin = if i == 0 then false.B else g3(i - 1)
      cin.?(slices(i)._2, slices(i)._1)
    }.reduce(_ ## _).asUInt

  private def ltFast64(a: Referable[UInt], b: Referable[UInt], unsigned: Referable[Bool])
    (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val flip = !unsigned
    val ua = ((a.asBits.bit(63) ^ flip).asBits ## a.asBits.bits(62, 0)).asUInt
    val ub = ((b.asBits.bit(63) ^ flip).asBits ## b.asBits.bits(62, 0)).asUInt
    val lt0 = (0 until 8).map(i => ua.asBits.bits(i * 8 + 7, i * 8).asUInt < ub.asBits.bits(i * 8 + 7, i * 8).asUInt)
    val eq0 = (0 until 8).map(i => ua.asBits.bits(i * 8 + 7, i * 8) === ub.asBits.bits(i * 8 + 7, i * 8))
    val lt1 = (0 until 4).map(k => lt0(2 * k + 1) | (eq0(2 * k + 1) & lt0(2 * k)))
    val eq1 = (0 until 4).map(k => eq0(2 * k + 1) & eq0(2 * k))
    val lt2 = (0 until 2).map(k => lt1(2 * k + 1) | (eq1(2 * k + 1) & lt1(2 * k)))
    val eq2 = (0 until 2).map(k => eq1(2 * k + 1) & eq1(2 * k))
    lt2(1) | (eq2(1) & lt2(0))

  private def computeAmo(op: Referable[UInt], size: Referable[UInt], oldVal: Referable[UInt], srcVal: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    def sext(v: Referable[UInt]): Referable[UInt] =
      (size === 2.U(3)).?((v.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## v.asBits.bits(31, 0)).asUInt, v)
    val left = sext(oldVal)
    val right = sext(srcVal)
    val less = ltFast64(left, right, op.asBits.bit(3))
    val logical = Wire(UInt(64)); logical := right
    when(op === 4.U(5)) { logical := (left.asBits ^ right.asBits).asUInt }
    when(op === 8.U(5)) { logical := (left.asBits | right.asBits).asUInt }
    when(op === 12.U(5)) { logical := (left.asBits & right.asBits).asUInt }
    val minMax = (less ^ op.asBits.bit(2)).?(left, right)
    val useLogical = (op === 1.U(5)) | (op === 4.U(5)) | (op === 8.U(5)) | (op === 12.U(5))
    op.asBits.bit(4).?(minMax, useLogical.?(logical, addFast64(left, right)))

  private def mergeBytes(oldWord: Referable[UInt], newWord: Referable[UInt], mask: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until 8).reverse.map { b =>
      val nByte = newWord.asBits.bits(b * 8 + 7, b * 8)
      val oByte = oldWord.asBits.bits(b * 8 + 7, b * 8)
      mask.asBits.bit(b).?(nByte, oByte)
    }.reduce(_ ## _).asUInt

  private def clearMatchingRes(
    localHarts: Int,
    paHi: Int,
    resValid: Seq[Reg[Bool]],
    resAddr: Seq[Referable[UInt]],
    resInvPulse: Seq[Wire[Bool]],
    targetAddr: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): Unit =
    for h <- 0 until localHarts do
      when(resAddr(h).asBits.bits(paHi - 3, 3) === targetAddr.asBits.bits(paHi, 6)) {
        when(resValid(h)) { resInvPulse(h) := true.B }
        resValid(h) := false.B
      }

  private def buildLinkDatOut(
    parameter: DitDahA1Parameter,
    link: CoherentLinkParameter,
    mshrCount: Int,
    lineBeats: Int,
    beatBits: Int,
    wordsPerBeat: Int,
    dataBytes: Int,
    io: Interface[DitDahA1ClusterL2BankIO],
    snpState: Reg[UInt],
    snpBeat: Reg[UInt],
    snpReg: Referable[CoherentSnp],
    snpWasDirty: Referable[Bool],
    snpLine: Seq[Referable[UInt]],
    mState: Seq[Reg[UInt]],
    mBeat: Seq[Reg[UInt]],
    mVictimAddr: Seq[Referable[UInt]],
    mLine: Seq[Seq[Referable[UInt]]]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val datOutLocked = RegInit(false.B)
    val datOutLockSnp = RegInit(false.B)
    val datOutLockIdx = RegInit(0.U(2))
    val wbDatMshrs = (0 until mshrCount).map(m => mState(m) === 7.U(3))
    val anyWbDat = wbDatMshrs.reduce(_ | _)
    val wbDatRr = RegInit(0.U(2))
    val rawWbDatIdx = DitDahA1MemoryArbiter.select(wbDatMshrs, wbDatRr)
    val selSnpDat = datOutLocked.?(datOutLockSnp, snpState === 4.U(3))
    val wbDatIdx = datOutLocked.?(datOutLockIdx, rawWbDatIdx)
    val selWbDat = datOutLocked.?(
      (0 until mshrCount).map(m => (datOutLockIdx === m.U(2)) & wbDatMshrs(m)).reduce(_ | _),
      anyWbDat)

    val wbCurBeat = Wire(UInt(beatBits)); wbCurBeat := mBeat(0).asBits.bits(beatBits - 1, 0).asUInt
    val wbTargetHn = Wire(UInt(2))
    wbTargetHn := (if parameter.clusterCount == 2 then (0.B(1) ## mVictimAddr(0).asBits.bit(8).asBits).asUInt else mVictimAddr(0).asBits.bits(9, 8).asUInt)
    for m <- 1 until mshrCount do
      when(wbDatIdx === m.U(2)) {
        wbCurBeat := mBeat(m).asBits.bits(beatBits - 1, 0).asUInt
        wbTargetHn := (if parameter.clusterCount == 2 then (0.B(1) ## mVictimAddr(m).asBits.bit(8).asBits).asUInt else mVictimAddr(m).asBits.bits(9, 8).asUInt)
      }

    val outBeatSel = selSnpDat.?(snpBeat.asBits.bits(beatBits - 1, 0).asUInt, wbCurBeat)
    val datOutWords = Seq.tabulate(wordsPerBeat) { w =>
      val dw = Wire(UInt(64)); dw := 0.U(64)
      for b <- 0 until lineBeats do
        when(outBeatSel === b.U(beatBits)) {
          when(selSnpDat) { dw := snpLine(b * wordsPerBeat + w) }
            .otherwise {
              for m <- 0 until mshrCount do when(wbDatIdx === m.U(2)) { dw := mLine(m)(b * wordsPerBeat + w) }
            }
        }
      dw
    }

    val datOutValid = selSnpDat.?(snpState === 4.U(3), selWbDat)
    io.link.datOut.valid := datOutValid
    io.link.datOut.bits.opcode := selSnpDat.?(
      snpReg.retToSrc.?(CoherentDatOp.CompDataFwd.U(3), CoherentDatOp.SnpRespData.U(3)),
      CoherentDatOp.CopyBackWrData.U(3))
    io.link.datOut.bits.txnId := selSnpDat.?(
      snpReg.txnId,
      (0.B(link.txnIdBits - 4) ## io.bankId.asBits ## wbDatIdx.asBits).asUInt)
    io.link.datOut.bits.srcId := (0.B(link.nodeIdBits - 2) ## io.clusterId.asBits).asUInt
    io.link.datOut.bits.dstId := selSnpDat.?(
      snpReg.retToSrc.?(snpReg.fwdId, snpReg.srcId),
      (0.B(link.nodeIdBits - 3) ## 1.B(1) ## wbTargetHn.asBits).asUInt)
    io.link.datOut.bits.beat := outBeatSel
    io.link.datOut.bits.last := outBeatSel === (lineBeats - 1).U(beatBits)
    io.link.datOut.bits.data := datOutWords.reverse.map(_.asBits).reduce(_ ## _).asUInt
    io.link.datOut.bits.mask := ((BigInt(1) << dataBytes) - 1).U(dataBytes)
    io.link.datOut.bits.dirty := selSnpDat.?(snpWasDirty, true.B)
    io.link.datOut.bits.fault := false.B
    io.link.datOut.bits.exclusiveOk := false.B

    when(datOutValid) {
      when(io.link.datOut.ready) {
        when(io.link.datOut.bits.last) { datOutLocked := false.B }
          .otherwise { datOutLocked := true.B; datOutLockSnp := selSnpDat; datOutLockIdx := wbDatIdx }
        when(selSnpDat) {
          when(snpBeat.asBits.bits(beatBits - 1, 0).asUInt === (lineBeats - 1).U(beatBits)) { snpBeat := 0.U(3); snpState := 5.U(3) }
            .otherwise { snpBeat := (snpBeat + 1.U(3)).asBits.bits(2, 0).asUInt }
        }.otherwise {
          for m <- 0 until mshrCount do
            when(wbDatIdx === m.U(2)) {
              when(wbCurBeat === (lineBeats - 1).U(beatBits)) {
                wbDatRr := ((m + 1) % mshrCount).U(2)
                mBeat(m) := 0.U(3)
                mState(m) := 3.U(3)
              }.otherwise {
                mBeat(m) := (mBeat(m) + 1.U(3)).asBits.bits(2, 0).asUInt
              }
            }
        }
      }.otherwise {
        datOutLocked := true.B
        datOutLockSnp := selSnpDat
        datOutLockIdx := wbDatIdx
      }
    }

  private def buildLinkRspOut(
    parameter: DitDahA1Parameter,
    link: CoherentLinkParameter,
    mshrCount: Int,
    io: Interface[DitDahA1ClusterL2BankIO],
    snpState: Reg[UInt],
    snpHit: Referable[Bool],
    snpWasDirty: Referable[Bool],
    snpReg: Referable[CoherentSnp],
    snpUncancelledWb: Reg[Bool],
    mReq: Seq[Referable[ClusterBankReq]],
    mSendCompAck: Seq[Reg[Bool]]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): (Referable[Bool], Referable[Bool]) =
    val rspOutLock = RegInit(false.B)
    val rspOutLockSnp = RegInit(false.B)
    val rspOutLockIdx = RegInit(0.U(2))
    val ackMshrs = (0 until mshrCount).map[Referable[Bool]](m => mSendCompAck(m))
    val anyAckMshr = ackMshrs.reduce(_ | _)
    val ackRr = RegInit(0.U(2))
    val rawAckMshrIdx = DitDahA1MemoryArbiter.select(ackMshrs, ackRr)
    val sendSnpRsp = rspOutLock.?(rspOutLockSnp & (snpState === 5.U(3)), snpState === 5.U(3))
    val ackMshrIdx = rspOutLock.?(rspOutLockIdx, rawAckMshrIdx)
    val sendAckRsp = rspOutLock.?(
      !rspOutLockSnp & (0 until mshrCount).map(m => (rspOutLockIdx === m.U(2)) & ackMshrs(m)).reduce(_ | _),
      (snpState =/= 5.U(3)) & anyAckMshr)
    val ackAddr = Wire(UInt(64)); ackAddr := mReq(0).mem.address
    for m <- 1 until mshrCount do when(ackMshrIdx === m.U(2)) { ackAddr := mReq(m).mem.address }
    val ackHnId = if parameter.clusterCount == 2 then (0.B(1) ## ackAddr.asBits.bit(8).asBits) else ackAddr.asBits.bits(9, 8)
    val rspOutValid = sendSnpRsp | sendAckRsp

    io.link.rspOut.valid := rspOutValid
    io.link.rspOut.bits.opcode := sendSnpRsp.?(
      (!snpHit).?(CoherentRspOp.SnpRespI.U(3),
        snpWasDirty.?(CoherentRspOp.SnpRespDirtyFwd.U(3),
          snpReg.invalidate.?(CoherentRspOp.SnpRespI.U(3), CoherentRspOp.SnpRespS.U(3)))),
      CoherentRspOp.CompAck.U(3))
    io.link.rspOut.bits.txnId := sendSnpRsp.?(
      snpReg.txnId,
      (0.B(link.txnIdBits - 4) ## io.bankId.asBits ## ackMshrIdx.asBits).asUInt)
    io.link.rspOut.bits.srcId := (0.B(link.nodeIdBits - 2) ## io.clusterId.asBits).asUInt
    io.link.rspOut.bits.dstId := sendSnpRsp.?(
      snpReg.srcId,
      (0.B(link.nodeIdBits - 3) ## 1.B(1) ## ackHnId).asUInt)
    io.link.rspOut.bits.fault := false.B
    io.link.rspOut.bits.exclusiveOk := sendSnpRsp & snpHit &
      (snpReg.retToSrc | (if parameter.clusterCount == 1 && parameter.enableCoherentDmaPort then snpUncancelledWb else false.B))
    io.link.rspOut.bits.dirty := sendSnpRsp & snpWasDirty
    when(rspOutValid) {
      when(io.link.rspOut.ready) {
        rspOutLock := false.B
        when(sendSnpRsp) { snpState := 0.U(3); snpUncancelledWb := false.B }
          .otherwise {
            ackRr := (ackMshrIdx + 1.U(2)).asBits.bits(1, 0).asUInt
            for m <- 0 until mshrCount do
              when(ackMshrIdx === m.U(2)) { mSendCompAck(m) := false.B }
          }
      }.otherwise {
        rspOutLock := true.B
        rspOutLockSnp := sendSnpRsp
        rspOutLockIdx := ackMshrIdx
      }
    }
    (rspOutLock, rspOutLockSnp)

  private def buildSnoopTagCheck(
    parameter: DitDahA1Parameter,
    localHarts: Int,
    ways: Int,
    mshrCount: Int,
    sets: Int,
    setBits: Int,
    metaBits: Int,
    dataBits: Int,
    lineBeats: Int,
    wordsPerBeat: Int,
    acceptSnp: Referable[Bool],
    ioSnpBits: Referable[CoherentSnp],
    snpReg: Reg[CoherentSnp],
    snpState: Reg[UInt],
    snpBeat: Reg[UInt],
    snpHit: Reg[Bool],
    snpWay: Reg[UInt],
    snpWasDirty: Reg[Bool],
    snpUncancelledWb: Reg[Bool],
    snpNeedL2Write: Reg[Bool],
    snpProbeNeed: Reg[Bits],
    snpProbeSent: Reg[Bits],
    snpProbeDone: Reg[Bits],
    snpLine: Seq[Reg[UInt]],
    rdValidWays: Referable[Bits],
    tagReads: Seq[Referable[UInt]],
    metaReads: Seq[Referable[UInt]],
    dataReads: Seq[Referable[UInt]],
    mState: Seq[Reg[UInt]],
    mWaitWbRsp: Seq[Referable[Bool]],
    mVictimAddr: Seq[Referable[UInt]],
    mLine: Seq[Seq[Referable[UInt]]],
    mVictimDirty: Seq[Reg[Bool]],
    mDirty: Seq[Reg[Bool]],
    mAfterWb: Seq[Referable[UInt]],
    anyReqMshr: Referable[Bool],
    reqMshrIdx: Referable[UInt],
    resValid: Seq[Reg[Bool]],
    resAddr: Seq[Referable[UInt]],
    resInvPulse: Seq[Wire[Bool]],
    vbSnpClr: Seq[Wire[Bits]],
    metaWrEn: Wire[Bool],
    metaWrAddr: Wire[UInt],
    metaWrWay: Wire[UInt],
    metaWrData: Wire[UInt]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    def lineMatches(a: Referable[UInt], b: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      a.asBits.bits(parameter.physicalAddressBits - 1, 6) === b.asBits.bits(parameter.physicalAddressBits - 1, 6)
    when(acceptSnp) {
      snpReg :<= ioSnpBits
      snpState := 1.U(3)
      snpBeat := 0.U(3)
      snpWasDirty := false.B
    }
    when(snpState === 1.U(3)) {
      val sSet = snpReg.addr.asBits.bits(setBits + 7, 8).asUInt
      val sTag = snpReg.addr.asBits.bits(parameter.physicalAddressBits - 1, setBits + 8).asUInt
      val sMatches = (0 until ways).map(w => rdValidWays.bit(w) & (tagReads(w) === sTag))
      val sHit = sMatches.reduce(_ | _)
      val sWay = sMatches(0).?(0.U(2), sMatches(1).?(1.U(2), sMatches(2).?(2.U(2), 3.U(2))))
      val sMeta = Wire(UInt(metaBits)); sMeta := metaReads(0)
      for w <- 1 until ways do when(sWay === w.U(2)) { sMeta := metaReads(w) }
      val sData0 = Wire(UInt(dataBits)); sData0 := dataReads(0)
      for w <- 1 until ways do when(sWay === w.U(2)) { sData0 := dataReads(w) }
      val sDirty = sMeta.asBits.bit(8)
      val sL1Dirty = sMeta.asBits.bit(7)
      val sL1Owner = sMeta.asBits.bits(6, 5).asUInt
      val sSharers = sMeta.asBits.bits(4, 1).bits(localHarts - 1, 0)
      val sOwnerMask = (1.U(localHarts) << sL1Owner).asBits.bits(localHarts - 1, 0)
      val pMask = snpReg.invalidate.?(sSharers | sL1Dirty.?(sOwnerMask, 0.B(localHarts)), sL1Dirty.?(sOwnerMask, 0.B(localHarts)))

      val wbHitVec = (0 until mshrCount).map(m =>
        ((mState(m) === 6.U(3)) | (mState(m) === 7.U(3)) | ((mState(m) === 3.U(3)) & mWaitWbRsp(m))) &
          (mVictimDirty(m) | mDirty(m)) & lineMatches(mVictimAddr(m), snpReg.addr))
      val wbHitAny = wbHitVec.reduce(_ | _)
      val wbHitIdx = wbHitVec.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(2)) {
        case (p, (v, i)) => v.?(i.U(2), p)
      }

      when(snpReg.invalidate) {
        for h <- 0 until localHarts do
          when(lineMatches((resAddr(h).asBits ## 0.B(3)).asUInt, snpReg.addr)) {
            when(resValid(h)) { resInvPulse(h) := true.B }
            resValid(h) := false.B
          }
      }

      when(wbHitAny) {
        snpHit := true.B
        snpWasDirty := true.B
        snpNeedL2Write := false.B
        snpProbeNeed := 0.B(localHarts)
        snpProbeSent := 0.B(localHarts)
        snpProbeDone := 0.B(localHarts)
        for slot <- 0 until 8 do
          val wv = Wire(UInt(64)); wv := mLine(0)(slot)
          for m <- 1 until mshrCount do when(wbHitIdx === m.U(2)) { wv := mLine(m)(slot) }
          snpLine(slot) := wv
        when(sHit) {
          for w <- 0 until ways do
            when(sWay === w.U(2)) { vbSnpClr(w) := (1.U(sets) << sSet).asBits.bits(sets - 1, 0) }
        }
        val wbCancelled = (0 until mshrCount).map(m =>
          (wbHitIdx === m.U(2)) & (mState(m) === 6.U(3)) & !(anyReqMshr & (reqMshrIdx === m.U(2)))
        ).reduce(_ | _)
        snpUncancelledWb := !wbCancelled
        for m <- 0 until mshrCount do
          when(wbHitIdx === m.U(2)) {
            // The snoop now carries this copy, even if an outstanding write later fails.
            mVictimDirty(m) := false.B
            mDirty(m) := false.B
            when(wbCancelled) { mState(m) := mAfterWb(m) }
          }
        snpBeat := 0.U(3)
        snpState := 4.U(3)
      }.otherwise {
        snpHit := sHit
        snpWay := sWay
        snpWasDirty := sHit & (sDirty | sL1Dirty)
        snpUncancelledWb := false.B
        snpNeedL2Write := sHit & !snpReg.invalidate & sL1Dirty
        snpProbeNeed := sHit.?(pMask, 0.B(localHarts))
        snpProbeSent := 0.B(localHarts)
        snpProbeDone := 0.B(localHarts)
        when(snpReg.retToSrc) {
          for w <- 0 until wordsPerBeat do snpLine(w) := sData0.asBits.bits(w * 64 + 63, w * 64).asUInt
        }

        when(!sHit) {
          snpState := 5.U(3)
        }.otherwise {
          when(snpReg.invalidate) {
            for w <- 0 until ways do
              when(sWay === w.U(2)) { vbSnpClr(w) := (1.U(sets) << sSet).asBits.bits(sets - 1, 0) }
          }.otherwise {
            metaWrEn := true.B; metaWrAddr := sSet; metaWrWay := sWay
            metaWrData := (0.B(2) ## sMeta.asBits.bits(6, 1) ## 0.B(1)).asUInt
          }
          val needProbe = pMask =/= 0.B(localHarts)
          val responseOnly = !sDirty & !sL1Dirty & !snpReg.retToSrc & !needProbe
          val capturedLine = (lineBeats == 1).B & snpReg.retToSrc
          snpBeat := (snpReg.retToSrc & !capturedLine).?(1.U(3), 0.U(3))
          snpState := responseOnly.?(5.U(3), capturedLine.?(needProbe.?(3.U(3), 4.U(3)), 2.U(3)))
        }
      }
    }

  private def buildSnoopDataStages(
    link: CoherentLinkParameter,
    localHarts: Int,
    ways: Int,
    lineBeats: Int,
    beatBits: Int,
    wordsPerBeat: Int,
    dataBits: Int,
    setBits: Int,
    snpRdIssue: Referable[Bool],
    snpCapValid: Referable[Bool],
    snpCapBeat: Referable[UInt],
    snpState: Reg[UInt],
    snpBeat: Reg[UInt],
    snpWay: Referable[UInt],
    snpProbeNeed: Referable[Bits],
    snpProbeDone: Referable[Bits],
    snpWasDirty: Referable[Bool],
    snpNeedL2Write: Reg[Bool],
    snpReg: Referable[CoherentSnp],
    snpLine: Seq[Reg[UInt]],
    dataReads: Seq[Referable[UInt]],
    dataWrEn: Wire[Bool],
    dataWrAddr: Wire[UInt],
    dataWrWay: Wire[UInt],
    dataWrData: Wire[UInt]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    when(snpRdIssue) {
      snpBeat := (snpBeat === (lineBeats - 1).U(3)).?(0.U(3), (snpBeat + 1.U(3)).asBits.bits(2, 0).asUInt)
    }
    when(snpCapValid & (snpCapBeat === (lineBeats - 1).U(beatBits))) {
      snpBeat := 0.U(3)
      snpState := (snpProbeNeed =/= 0.B(localHarts)).?(3.U(3), (snpWasDirty | snpReg.retToSrc).?(4.U(3), 5.U(3)))
    }
    when(snpCapValid) {
      val sData = Wire(UInt(dataBits)); sData := dataReads(0)
      for w <- 1 until ways do when(snpWay === w.U(2)) { sData := dataReads(w) }
      for b <- 0 until lineBeats do
        when(snpCapBeat === b.U(beatBits)) {
          for w <- 0 until wordsPerBeat do
            snpLine(b * wordsPerBeat + w) := sData.asBits.bits(w * 64 + 63, w * 64).asUInt
        }
    }
    when((snpState === 3.U(3)) & (snpProbeDone === snpProbeNeed)) {
      snpBeat := 0.U(3)
      snpState := snpNeedL2Write.?(6.U(3), (snpWasDirty | snpReg.retToSrc).?(4.U(3), 5.U(3)))
    }
    when(snpState === 6.U(3)) {
      val snpBeatIdx = snpBeat.asBits.bits(beatBits - 1, 0).asUInt
      val snpWrWords = Seq.tabulate(wordsPerBeat) { w =>
        val sw = Wire(UInt(64)); sw := snpLine(w)
        for b <- 1 until lineBeats do when(snpBeatIdx === b.U(beatBits)) { sw := snpLine(b * wordsPerBeat + w) }
        sw
      }
      dataWrEn := true.B
      dataWrAddr := link.dataRow(snpReg.addr.asBits.bits(setBits + 7, 8).asUInt, snpBeatIdx)
      dataWrWay := snpWay
      dataWrData := snpWrWords.reverse.map(_.asBits).reduce(_ ## _).asUInt
      when(snpBeatIdx === (lineBeats - 1).U(beatBits)) {
        snpBeat := 0.U(3)
        snpNeedL2Write := false.B
        snpState := (snpWasDirty | snpReg.retToSrc).?(4.U(3), 5.U(3))
      }.otherwise {
        snpBeat := (snpBeat + 1.U(3)).asBits.bits(2, 0).asUInt
      }
    }

  private case class PrefetchOutputs(
    pushValid: Referable[Bool],
    pushAddr: Referable[UInt],
    pushSrcPage: Referable[UInt],
    acceptPf: Referable[Bool],
    issueAddr: Referable[UInt],
    issueSrcPage: Referable[UInt],
    idle: Referable[Bool]
  )

  private def buildPrefetcher(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1ClusterL2BankIO],
    setBits: Int,
    acceptUp: Referable[Bool],
    lkValid: Referable[Bool],
    lkReq: Referable[ClusterBankReq],
    lkFastStreaming: Referable[Bool],
    sramRdBusy: Referable[Bool],
    activeCount: Referable[UInt],
    pfDownBusy: Referable[Bool],
    mState: Seq[Referable[UInt]],
    mReq: Seq[Referable[ClusterBankReq]],
    mWay: Seq[Referable[UInt]],
    mOwnsWay: Seq[Referable[Bool]],
    mVictimDirty: Seq[Referable[Bool]],
    mWaitWbRsp: Seq[Referable[Bool]],
    mVictimAddr: Seq[Referable[UInt]],
    mProbeAddr: Seq[Referable[UInt]],
    snpState: Referable[UInt],
    snpHit: Referable[Bool],
    snpWay: Referable[UInt],
    snpReg: Referable[CoherentSnp]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): PrefetchOutputs =
    val ways = 4
    val mshrCount = 4
    val pfEntries = 16
    val pfQEntries = 8
    val paHi = parameter.physicalAddressBits - 1

    def lineSet(addr: Referable[UInt])(using Block): Referable[UInt] = addr.asBits.bits(setBits + 7, 8).asUInt
    def lineBase(addr: Referable[UInt])(using Block): Referable[UInt] = (addr.asBits.bits(63, 6) ## 0.B(6)).asUInt
    def lineMatches(a: Referable[UInt], b: Referable[UInt])(using Block): Referable[Bool] =
      a.asBits.bits(paHi, 6) === b.asBits.bits(paHi, 6)

    val pfValid = Seq.fill(pfEntries)(RegInit(false.B))
    val pfPage = Seq.fill(pfEntries)(RegInit(0.U(52)))
    val pfLastIdx = Seq.fill(pfEntries)(RegInit(0.U(4)))
    val pfStride = Seq.fill(pfEntries)(RegInit(0.U(5)))
    val pfConf = Seq.fill(pfEntries)(RegInit(0.U(2)))
    val pfReplPtr = RegInit(0.U(4))

    val pfQValid = Seq.fill(pfQEntries)(RegInit(false.B))
    val pfQAddr = Seq.fill(pfQEntries)(RegInit(0.U(64)))
    val pfQSrcPage = Seq.fill(pfQEntries)(RegInit(0.U(52)))

    val pfTrainValid = RegInit(false.B)
    val pfTrainAddr = RegInit(0.U(64))
    val pfPend2Valid = RegInit(false.B)
    val pfPend2Addr = RegInit(0.U(64))
    val pfPend2SrcPage = RegInit(0.U(52))

    val upTrainCand = acceptUp & (io.upReq.bits.mem.cacheOperation === 0.U(2)) &
      !io.upReq.bits.mem.write & !io.upReq.bits.mem.atomic
    pfTrainValid := upTrainCand
    when(upTrainCand) { pfTrainAddr := lineBase(io.upReq.bits.mem.address) }

    def addrInFlightMshr(addr: Referable[UInt])(using Block): Referable[Bool] =
      (0 until mshrCount).map(m =>
        (mState(m) =/= 0.U(3)) & (lineMatches(mReq(m).mem.address, addr) |
          ((mVictimDirty(m) | mWaitWbRsp(m)) & lineMatches(mVictimAddr(m), addr)) |
          ((mState(m) === 1.U(3)) & lineMatches(mProbeAddr(m), addr)))
      ).reduce(_ | _)

    def addrInFlight(addr: Referable[UInt])(using Block): Referable[Bool] =
      addrInFlightMshr(addr) | (lkValid & lineMatches(lkReq.mem.address, addr)) |
        ((snpState =/= 0.U(3)) & lineMatches(snpReg.addr, addr)) |
        (io.link.snp.valid & lineMatches(io.link.snp.bits.addr, addr)) |
        (acceptUp & lineMatches(io.upReq.bits.mem.address, addr))

    val pfQInFlightMshr = (0 until pfQEntries).map(q => addrInFlightMshr(pfQAddr(q)))
    val pfQConflict = (0 until pfQEntries).map { q =>
      pfQInFlightMshr(q) |
        (lkValid & lineMatches(lkReq.mem.address, pfQAddr(q))) |
        ((snpState =/= 0.U(3)) & lineMatches(snpReg.addr, pfQAddr(q))) |
        (io.link.snp.valid & lineMatches(io.link.snp.bits.addr, pfQAddr(q))) |
        (acceptUp & lineMatches(io.upReq.bits.mem.address, pfQAddr(q))) |
        !DitDahA1Memory.dataCacheable(parameter, pfQAddr(q), 64)
    }
    for q <- 0 until pfQEntries do
      when(pfQValid(q) & pfQConflict(q)) { pfQValid(q) := false.B }

    // Selection depends solely on registered MSHR/pfQ state; idle gate ensures !upReq, !snp, !lkValid
    val pfQReadyVec = (0 until pfQEntries).map(q => pfQValid(q) & !pfQInFlightMshr(q))
    val pfQAnyReady = pfQReadyVec.reduce(_ | _)
    val pfQSelIdx = pfQReadyVec.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(3)) {
      case (p, (v, i)) => v.?(i.U(3), p)
    }
    val pfSelAddr = Wire(UInt(64)); pfSelAddr := pfQAddr(0)
    val pfSelSrcPage = Wire(UInt(52)); pfSelSrcPage := pfQSrcPage(0)
    for q <- 1 until pfQEntries do
      when(pfQSelIdx === q.U(3)) { pfSelAddr := pfQAddr(q); pfSelSrcPage := pfQSrcPage(q) }

    // activeCount < 2 & snpState == 0 guarantees <= 1 of 4 ways claimed (zero way-exhaustion possible)
    val canAcceptPf = !io.upReq.valid & !lkValid & !lkFastStreaming & !sramRdBusy &
      (snpState === 0.U(3)) & !io.link.snp.valid & (activeCount < 2.U(3)) & !pfDownBusy &
      DitDahA1Memory.dataCacheable(parameter, pfSelAddr, 64)
    val acceptPf = pfQAnyReady & canAcceptPf

    when(acceptPf) {
      for q <- 0 until pfQEntries do
        when(pfQSelIdx === q.U(3)) { pfQValid(q) := false.B }
    }

    val trainPmaOk = pfTrainValid & DitDahA1Memory.dataCacheable(parameter, pfTrainAddr, 64)
    val trainPage = pfTrainAddr.asBits.bits(63, 12).asUInt
    val trainIdx = pfTrainAddr.asBits.bits(11, 8).asUInt
    val tblHits = (0 until pfEntries).map(e => pfValid(e) & (pfPage(e) === trainPage))
    val tblHitAny = balancedReduce(tblHits)(_ | _)
    def history(entries: Seq[Referable[UInt]], width: Int): Referable[UInt] =
      balancedReduce(tblHits.indices.map(e => tblHits(e).?(entries(e).asBits, 0.B(width))))(_ | _).asUInt
    val hitLastIdx = history(pfLastIdx, 4)
    val hitStride = history(pfStride, 5)
    val hitConf = history(pfConf, 2)

    val delta5 = ((0.B(1) ## trainIdx.asBits).asUInt - (0.B(1) ## hitLastIdx.asBits).asUInt).asBits.bits(4, 0).asUInt
    val nonZeroDelta = (delta5 =/= 0.U(5)) & (delta5 =/= 16.U(5))
    val sameStride = (hitConf =/= 0.U(2)) & (delta5 === hitStride)
    val emitPf = trainPmaOk & tblHitAny & nonZeroDelta & ((hitConf === 0.U(2)) | sameStride | (hitConf === 1.U(2)))

    val step1 = ((0.B(1) ## trainIdx.asBits).asUInt + delta5).asBits.bits(4, 0).asUInt
    val step2 = ((0.B(2) ## trainIdx.asBits).asUInt + (delta5.asBits ## 0.B(1)).asUInt).asBits.bits(5, 0)
    val inPage1 = !step1.asBits.bit(4)
    val inPage2 = inPage1 & (step2.bits(5, 4) === 0.B(2))
    val predValid = RegInit(false.B)
    val predSecond = RegInit(false.B)
    val predPage = Reg(UInt(52))
    val predIdx1 = Reg(UInt(4))
    val predIdx2 = Reg(UInt(4))
    predValid := emitPf & inPage1
    predSecond := inPage2
    when(emitPf) {
      predPage := trainPage
      predIdx1 := step1.asBits.bits(3, 0).asUInt
      predIdx2 := step2.bits(3, 0).asUInt
    }
    val cand1Addr = (predPage.asBits ## predIdx1.asBits ## io.bankId.asBits ## 0.B(6)).asUInt
    val cand2Addr = (predPage.asBits ## predIdx2.asBits ## io.bankId.asBits ## 0.B(6)).asUInt
    val cand1Ok = predValid & DitDahA1Memory.dataCacheable(parameter, cand1Addr, 64)
    val cand2Ok = predSecond & DitDahA1Memory.dataCacheable(parameter, cand2Addr, 64)

    when(trainPmaOk) {
      when(tblHitAny) {
        when(nonZeroDelta) {
          for e <- 0 until pfEntries do
            when(tblHits(e)) {
              pfLastIdx(e) := trainIdx
              when(sameStride) {
                when(pfConf(e) < 3.U(2)) { pfConf(e) := (pfConf(e) + 1.U(2)).asBits.bits(1, 0).asUInt }
              }.otherwise {
                when(pfConf(e) <= 1.U(2)) {
                  pfStride(e) := delta5
                  pfConf(e) := 1.U(2)
                }.otherwise {
                  pfConf(e) := (pfConf(e) - 1.U(2)).asBits.bits(1, 0).asUInt
                }
              }
            }
        }
      }.otherwise {
        for e <- 0 until pfEntries do
          when(pfReplPtr === e.U(4)) {
            pfValid(e) := true.B
            pfPage(e) := trainPage
            pfLastIdx(e) := trainIdx
            pfStride(e) := 0.U(5)
            pfConf(e) := 0.U(2)
          }
        pfReplPtr := (pfReplPtr + 1.U(4)).asBits.bits(3, 0).asUInt
      }
    }

    val usePend2 = !cand1Ok & pfPend2Valid
    val rawPushV = cand1Ok | usePend2
    val rawPushAddr = cand1Ok.?(cand1Addr, pfPend2Addr)
    val rawPushPage = cand1Ok.?(predPage, pfPend2SrcPage)
    val pushDupQ = (0 until pfQEntries).map(q => pfQValid(q) & lineMatches(pfQAddr(q), rawPushAddr)).reduce(_ | _)
    val pushFreeVec = (0 until pfQEntries).map(q => !pfQValid(q))
    val pushAnyFree = pushFreeVec.reduce(_ | _)
    val pushSlot = pushFreeVec.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(3)) {
      case (p, (f, i)) => f.?(i.U(3), p)
    }
    val pushPmaOk = DitDahA1Memory.dataCacheable(parameter, rawPushAddr, 64)
    val doPush = rawPushV & pushPmaOk & pushAnyFree & !pushDupQ & !addrInFlight(rawPushAddr)

    when(doPush) {
      for q <- 0 until pfQEntries do
        when(pushSlot === q.U(3)) {
          pfQValid(q) := true.B
          pfQAddr(q) := rawPushAddr
          pfQSrcPage(q) := rawPushPage
        }
    }
    when(cand1Ok) {
      pfPend2Valid := cand2Ok
      pfPend2Addr := cand2Addr
      pfPend2SrcPage := predPage
    }.otherwise {
      when(pfPend2Valid) { pfPend2Valid := false.B }
    }
    val pfIdle = if parameter.enablePowerControl then
      !pfTrainValid & !predValid & !pfPend2Valid & !pfQValid.reduce[Referable[Bool]](_ | _)
    else true.B
    PrefetchOutputs(doPush, rawPushAddr, rawPushPage, acceptPf, pfSelAddr, pfSelSrcPage, pfIdle)

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect, "DitDahA1ClusterL2Bank requires clusterInterconnect")
    val io = summon[Interface[DitDahA1ClusterL2BankIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val link = parameter.coherentLinkParameter
    val dataBits = link.dataBits
    val dataBytes = link.dataBytes
    val lineBeats = link.lineBeats
    val beatBits = link.beatBits
    val wordsPerBeat = dataBits / 64
    val wordShift = Integer.numberOfTrailingZeros(wordsPerBeat)
    val localHarts = math.min(4, parameter.hartCount)
    val ways = 4
    val mshrCount = 4

    // 4-bank interleaved capacity: 32/64/128 KiB per bank -> 128/256/512 sets per way
    val totalL2Bytes = if parameter.l2CacheBytes == 0 then 131072 else parameter.l2CacheBytes
    val bankBytes = totalL2Bytes / 4
    val sets = bankBytes / (ways * 64)
    val setBits = Integer.numberOfTrailingZeros(sets)
    val tagBits = parameter.physicalAddressBits - setBits - 8
    // Metadata bits per line: [8]=dirty, [7]=l1Dirty, [6:5]=l1Owner, [4:1]=sharers, [0]=exclusive
    val metaBits = 9

    def lineSet(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      addr.asBits.bits(setBits + 7, 8).asUInt
    def lineTag(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      addr.asBits.bits(parameter.physicalAddressBits - 1, setBits + 8).asUInt
    def lineBase(addr: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      (addr.asBits.bits(63, 6) ## 0.B(6)).asUInt

    // Per-way valid bitmaps (instant 1-cycle reset) + lightweight 2-bit rotating victim pointer
    val validBits = Seq.fill(ways)(RegInit(0.B(sets)))
    val rdValidWays = RegInit(0.B(ways))
    val vbEvictClr = Seq.fill(ways)(Wire(Bits(sets)))
    val vbFlushClr = Seq.fill(ways)(Wire(Bits(sets)))
    val vbCommitSet = Seq.fill(ways)(Wire(Bits(sets)))
    val vbCommitClr = Seq.fill(ways)(Wire(Bits(sets)))
    val vbSnpClr = Seq.fill(ways)(Wire(Bits(sets)))
    for w <- 0 until ways do
      vbEvictClr(w) := 0.B(sets)
      vbFlushClr(w) := 0.B(sets)
      vbCommitSet(w) := 0.B(sets)
      vbCommitClr(w) := 0.B(sets)
      vbSnpClr(w) := 0.B(sets)
    val victimPtr = RegInit(0.U(2))

    // SRAM read/write control wires (arbitrated cleanly between lookup, MSHR fill/evict, and snoop)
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

    val rowBits = setBits + link.rowBeatBits
    val dataRdAddr = Wire(UInt(rowBits))
    val dataRdEn = Wire(Bool())
    val dataRdAllWays = Wire(Bool())
    val dataRdWay = Wire(UInt(2))
    val dataWrAddr = Wire(UInt(rowBits))
    val dataWrData = Wire(UInt(dataBits))
    val dataWrWay = Wire(UInt(2))
    val dataWrEn = Wire(Bool())

    // 4-way StorageArray SRAMs (replaced via memory-replacement skill for FPGA/ASIC!)
    val tagReads = Seq.tabulate(ways) { w =>
      StorageArray(s"l2Tag_w$w", sets, tagBits, tagRdAddr, tagWrAddr, tagWrData, tagWrEn & (tagWrWay === w.U(2)), tagRdEn, io.clock)
    }
    val metaReads = Seq.tabulate(ways) { w =>
      StorageArray(s"l2Meta_w$w", sets, metaBits, tagRdAddr, metaWrAddr, metaWrData, metaWrEn & (metaWrWay === w.U(2)), tagRdEn, io.clock)
    }
    val dataReads = Seq.tabulate(ways) { w =>
      StorageArray(s"l2Data_w$w", sets * lineBeats, dataBits, dataRdAddr, dataWrAddr, dataWrData,
        dataWrEn & (dataWrWay === w.U(2)), dataRdEn & (dataRdAllWays | (dataRdWay === w.U(2))), io.clock)
    }

    // Per-hart bank-local LR/SC reservation table + cluster-local Zawrs wake-up pulse
    val resValid = Seq.fill(localHarts)(RegInit(false.B))
    val resAddr = Seq.fill(localHarts)(RegInit(0.U(61)))
    val resInvPulse = Seq.fill(localHarts)(Wire(Bool()))
    for h <- 0 until localHarts do
      resInvPulse(h) := false.B
      io.reservationInvalidate.foreach(_(h) := resInvPulse(h))

    // 4-entry Non-Blocking MSHR table
    // States: 0=Idle, 1=ProbeL1, 2=SendDownReq, 3=WaitDown, 4=CommitAndResp, 5=VictimRd, 6=VictimWbReq, 7=VictimWbDat
    val mState = Seq.fill(mshrCount)(RegInit(0.U(3)))
    val mReq = Seq.fill(mshrCount)(Reg(new ClusterBankReq(parameter)))
    val mWay = Seq.fill(mshrCount)(RegInit(0.U(2)))
    val mOwnsWay = Seq.fill(mshrCount)(RegInit(false.B))
    val mHit = Seq.fill(mshrCount)(RegInit(false.B))
    val mVictimDirty = Seq.fill(mshrCount)(RegInit(false.B))
    val mVictimAddr = Seq.fill(mshrCount)(RegInit(0.U(64)))
    val mDirty = Seq.fill(mshrCount)(RegInit(false.B))
    val mExclusive = Seq.fill(mshrCount)(RegInit(false.B))
    val mSharers = Seq.fill(mshrCount)(RegInit(0.B(4)))
    val mL1Dirty = Seq.fill(mshrCount)(RegInit(false.B))
    val mL1Owner = Seq.fill(mshrCount)(RegInit(0.U(2)))
    val mProbeNeed = Seq.fill(mshrCount)(RegInit(0.B(localHarts)))
    val mProbeSent = Seq.fill(mshrCount)(RegInit(0.B(localHarts)))
    val mProbeDone = Seq.fill(mshrCount)(RegInit(0.B(localHarts)))
    val mProbeInv = Seq.fill(mshrCount)(RegInit(false.B))
    val mProbeAddr = Seq.fill(mshrCount)(RegInit(0.U(64)))
    val mAfterWb = Seq.fill(mshrCount)(RegInit(0.U(3)))
    val mLine = Seq.fill(mshrCount)(Seq.fill(8)(Reg(UInt(64))))
    val mBeat = Seq.fill(mshrCount)(RegInit(0.U(3)))
    val mFault = Seq.fill(mshrCount)(RegInit(false.B))
    val mWriteDone = Seq.fill(mshrCount)(RegInit(false.B))
    val mRespDone = Seq.fill(mshrCount)(RegInit(false.B))
    val mAmoOld = Seq.fill(mshrCount)(RegInit(0.U(64)))
    val mScSuccess = Seq.fill(mshrCount)(RegInit(false.B))
    val mWaitWbRsp = Seq.fill(mshrCount)(RegInit(false.B))
    val mWbRspSeen = Seq.fill(mshrCount)(RegInit(false.B))
    val mNeedCompAck = Seq.fill(mshrCount)(RegInit(false.B))
    val mSendCompAck = Seq.fill(mshrCount)(RegInit(false.B))
    val mReleaseOwnsL1 = Seq.fill(mshrCount)(RegInit(false.B))
    val mSnpInv = Seq.fill(mshrCount)(RegInit(false.B))
    val hasPf = parameter.enableL2Prefetch
    val mIsPf = Option.when(hasPf)(Seq.fill(mshrCount)(RegInit(false.B)))
    val mPfSrcPage = Option.when(hasPf)(Seq.fill(mshrCount)(RegInit(0.U(52))))

    // Dedicated Snoop FSM (Priority 1 - never blocked by REQ or WaitDown MSHRs!)
    // States: 0=Idle, 1=TagCheck, 2=DataRead, 3=ProbeL1, 4=SendDat, 5=SendRsp, 6=WbL2
    val snpState = RegInit(0.U(3))
    val snpReg = Reg(new CoherentSnp(link))
    val snpWay = RegInit(0.U(2))
    val snpHit = RegInit(false.B)
    val snpWasDirty = RegInit(false.B)
    val snpUncancelledWb = RegInit(false.B)
    val snpNeedL2Write = RegInit(false.B)
    val snpProbeNeed = RegInit(0.B(localHarts))
    val snpProbeSent = RegInit(0.B(localHarts))
    val snpProbeDone = RegInit(0.B(localHarts))
    val snpLine = Seq.fill(8)(Reg(UInt(64)))
    val snpBeat = RegInit(0.U(3))

    // 1-stage Lookup pipeline register
    val lkValid = RegInit(false.B)
    val lkIsPf = Option.when(hasPf)(RegInit(false.B))
    val lkPfSrcPage = Option.when(hasPf)(RegInit(0.U(52)))
    val lkReq = Reg(new ClusterBankReq(parameter))
    val lkHitBeat = RegInit(0.U(3))
    val lkFastStreaming = RegInit(false.B)
    val lkFastWay = Reg(UInt(2))
    val lkFastLine = Seq.fill(8)(Reg(UInt(64)))
    val lkFastBeatLoad = RegInit(false.B)

    val active = mState.map(_ =/= 0.U(3))
    val activeCount = balancedReduce(active.map(_.?(1.U(3), 0.U(3))))((a, b) => (a + b).asBits.bits(2, 0).asUInt)
    io.activeMshrs := activeCount

    val mFree = mState.map(_ === 0.U(3))
    val anyMshrFree = mFree.reduce(_ | _)
    val freeMshrIdx = mFree.zipWithIndex.reverse.foldLeft[Referable[UInt]](0.U(2)) {
      case (prev, (f, idx)) => f.?(idx.U(2), prev)
    }
    def lineMatches(a: Referable[UInt], b: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      a.asBits.bits(parameter.physicalAddressBits - 1, 6) === b.asBits.bits(parameter.physicalAddressBits - 1, 6)

    val reqLineHazard = (0 until mshrCount).map(m =>
      (mState(m) =/= 0.U(3)) & (lineMatches(mReq(m).mem.address, io.upReq.bits.mem.address) |
        ((mVictimDirty(m) | mWaitWbRsp(m)) & lineMatches(mVictimAddr(m), io.upReq.bits.mem.address)) |
        ((mState(m) === 1.U(3)) & lineMatches(mProbeAddr(m), io.upReq.bits.mem.address)))
    ).reduce(_ | _) | (lkValid & lineMatches(lkReq.mem.address, io.upReq.bits.mem.address)) |
      ((snpState =/= 0.U(3)) & lineMatches(snpReg.addr, io.upReq.bits.mem.address))

    val snpMshrConflict = (0 until mshrCount).map(m =>
      (mState(m) =/= 0.U(3)) & (mState(m) =/= 2.U(3)) & (mState(m) =/= 3.U(3)) & (mState(m) =/= 6.U(3)) &
        (lineMatches(mReq(m).mem.address, io.link.snp.bits.addr) |
          (mVictimDirty(m) & lineMatches(mVictimAddr(m), io.link.snp.bits.addr)) |
          ((mState(m) === 1.U(3)) & lineMatches(mProbeAddr(m), io.link.snp.bits.addr)))
    ).reduce(_ | _) | (lkValid & lineMatches(lkReq.mem.address, io.link.snp.bits.addr))

    // Lookup supplies beat zero. Returning to zero stops issue during the final capture.
    val victimRdMshrs = (0 until mshrCount).map(m => (mState(m) === 5.U(3)) & (mBeat(m) =/= 0.U(3)))
    val anyVictimRd = victimRdMshrs.reduce(_ | _)
    val victimRdRr = RegInit(0.U(2))
    val victimRdIdx = DitDahA1MemoryArbiter.select(victimRdMshrs, victimRdRr)
    val activeInvSnp = mReq.map(r => (snpState =/= 0.U(3)) & snpReg.invalidate & lineMatches(r.mem.address, snpReg.addr))
    val commitWrMshrs = (0 until mshrCount).map(m => (mState(m) === 4.U(3)) & !mWriteDone(m) & !activeInvSnp(m))
    val anyCommitWr = commitWrMshrs.reduce(_ | _)
    val commitRr = RegInit(0.U(2))
    val commitLock = RegInit(false.B)
    val commitOwner = RegInit(0.U(2))
    val commitWrIdx = commitLock.?(commitOwner, DitDahA1MemoryArbiter.select(commitWrMshrs, commitRr))
    val respMshrs = (0 until mshrCount).map(m => (mState(m) === 4.U(3)) & mWriteDone(m) & !mRespDone(m))
    val anyRespMshr = respMshrs.reduce(_ | _)
    val respRr = RegInit(0.U(2))
    val rawRespMshrIdx = DitDahA1MemoryArbiter.select(respMshrs, respRr)
    // Non-preemptible frame lock on io.upResp so 8-beat cache-line refills never interleave mid-burst!
    val upRespLock = RegInit(false.B)
    val upRespLockFast = RegInit(false.B)
    val upRespLockMshr = RegInit(0.U(2))
    val respMshrIdx = upRespLock.?(upRespLockMshr, rawRespMshrIdx)

    // Optional power-down clean-invalidate flush state (blocks upstream only, preserves Priority 1 snoops)
    val flReq = io.flushReq.getOrElse(false.B)
    val flState = Option.when(parameter.enablePowerControl)(RegInit(0.U(2))) // 0=Scan, 1=Eval, 2=WaitMshr
    val flSet = Option.when(parameter.enablePowerControl)(RegInit(0.U(setBits)))
    val flCapSet = Option.when(parameter.enablePowerControl)(RegInit(0.U(setBits)))
    val flCapWay = Option.when(parameter.enablePowerControl)(RegInit(0.U(2)))
    val flDone = Option.when(parameter.enablePowerControl)(RegInit(false.B))
    val flEval: Referable[Bool] = flState.map(_ === 1.U(2)).getOrElse(false.B)

    // Priority 1: Snoop accept (never waits on REQ/M_WAIT_DOWN; waits <= lineBeats for lkValid/anyCommitWr/flEval to prevent RUW!)
    val acceptSnp = (snpState === 0.U(3)) & io.link.snp.valid & !snpMshrConflict & !lkFastStreaming & !lkValid & !anyCommitWr & !flEval
    io.link.snp.ready := (snpState === 0.U(3)) & !snpMshrConflict & !lkFastStreaming & !lkValid & !anyCommitWr & !flEval

    // Upstream accept (blocked only if SRAM read port busy or committing validBits to avoid RAW on validBits)
    val upSet = lineSet(io.upReq.bits.mem.address)
    val upSnpClaim = (snpState =/= 0.U(3)) & snpHit & (lineSet(snpReg.addr) === upSet)
    val upWayClaimed = (0 until ways).map(w =>
      (0 until mshrCount).map(m => (mState(m) =/= 0.U(3)) & mOwnsWay(m) & (lineSet(mReq(m).mem.address) === upSet) & (mWay(m) === w.U(2))).reduce(_ | _) |
        (upSnpClaim & (snpWay === w.U(2))))
    val upAllWaysClaimed = upWayClaimed.reduce(_ & _)
    val sramRdBusyNoSnp = (snpState === 2.U(3)) | (snpState === 6.U(3)) | anyVictimRd | lkFastBeatLoad | anyCommitWr | (snpState === 1.U(3)) | flEval
    val sramRdBusy = acceptSnp | sramRdBusyNoSnp
    val canAcceptUp = !flReq & !lkValid & !lkFastStreaming & !sramRdBusy & anyMshrFree & !reqLineHazard & !upAllWaysClaimed
    io.upReq.ready := canAcceptUp
    val acceptUp = io.upReq.valid & canAcceptUp

    // Optional 8-entry Hardware Stride/Stream Prefetcher (idle-gated, 4 KiB page-bounded, PMA-checked)
    val pfDownBusy = Wire(Bool()); pfDownBusy := false.B
    val pfOut = if hasPf then
      buildPrefetcher(
        parameter, io, setBits, acceptUp, lkValid, lkReq, lkFastStreaming, sramRdBusyNoSnp, activeCount, pfDownBusy,
        mState, mReq, mWay, mOwnsWay, mVictimDirty, mWaitWbRsp, mVictimAddr, mProbeAddr,
        snpState, snpHit, snpWay, snpReg
      )
    else
      PrefetchOutputs(false.B, 0.U(64), 0.U(52), false.B, 0.U(64), 0.U(52), true.B)
    val pfPushValid = pfOut.pushValid
    val pfPushAddr = pfOut.pushAddr
    val pfPushSrcPage = pfOut.pushSrcPage
    val acceptPf = pfOut.acceptPf
    val pfIssueAddr = pfOut.issueAddr
    val pfIssueSrcPage = pfOut.issueSrcPage

    val snpCapValid = RegInit(false.B)
    val snpCapBeat = RegInit(0.U(beatBits))
    val snpRdIssue = (snpState === 2.U(3)) & !(snpCapValid & (snpCapBeat === (lineBeats - 1).U(beatBits)))
    snpCapValid := snpRdIssue
    snpCapBeat := snpBeat.asBits.bits(beatBits - 1, 0).asUInt
    val victimRdGrant = anyVictimRd & !acceptSnp & (snpState =/= 2.U(3)) & (snpState =/= 6.U(3)) & !anyCommitWr
    val lkFastRdGrant = lkFastBeatLoad & !acceptSnp & (snpState =/= 2.U(3)) & (snpState =/= 6.U(3)) & !anyVictimRd & !anyCommitWr

    // Default SRAM controls
    val flReadIssue = Wire(Bool()); flReadIssue := false.B
    val flPickWayW = Wire(UInt(2)); flPickWayW := 0.U(2)
    tagRdAddr := flReadIssue.?(flSet.getOrElse(0.U(setBits)), acceptPf.?(lineSet(pfIssueAddr), upSet))
    tagRdEn := acceptUp | acceptPf | flReadIssue
    dataRdAddr := flReadIssue.?(link.dataRow(flSet.getOrElse(0.U(setBits)), 0.U(beatBits)), link.dataRow(upSet, 0.U(beatBits)))
    dataRdEn := acceptUp | flReadIssue
    dataRdAllWays := acceptUp
    dataRdWay := flReadIssue.?(flPickWayW, 0.U(2))

    tagWrAddr := 0.U(setBits); tagWrData := 0.U(tagBits); tagWrWay := 0.U(2); tagWrEn := false.B
    metaWrAddr := 0.U(setBits); metaWrData := 0.U(metaBits); metaWrWay := 0.U(2); metaWrEn := false.B
    dataWrAddr := 0.U(rowBits); dataWrData := 0.U(dataBits); dataWrWay := 0.U(2); dataWrEn := false.B

    when(acceptSnp) {
      tagRdAddr := lineSet(io.link.snp.bits.addr)
      tagRdEn := true.B
      dataRdAddr := link.dataRow(lineSet(io.link.snp.bits.addr), 0.U(beatBits))
      dataRdEn := io.link.snp.bits.retToSrc
      dataRdAllWays := true.B
    }.otherwise {
      when(snpRdIssue) {
        dataRdAddr := link.dataRow(lineSet(snpReg.addr), snpBeat)
        dataRdEn := true.B
        dataRdAllWays := false.B
        dataRdWay := snpWay
      }.otherwise {
        when(victimRdGrant) {
          dataRdEn := true.B
          dataRdAllWays := false.B
          for m <- 0 until mshrCount do
            when(victimRdIdx === m.U(2)) {
              dataRdAddr := link.dataRow(lineSet(mVictimAddr(m)), mBeat(m))
              dataRdWay := mWay(m)
            }
        }.otherwise {
          when(lkFastRdGrant) {
            dataRdAddr := link.dataRow(lineSet(lkReq.mem.address), lkHitBeat)
            dataRdEn := true.B
            dataRdAllWays := false.B
            dataRdWay := lkFastWay
          }
        }
      }
    }

    // Single shared validBits read on tagRdEn -> eliminates 12x redundant barrel shifters!
    when(tagRdEn) {
      rdValidWays := (0 until ways).reverse.map(w => (validBits(w).asUInt >> tagRdAddr).asBits.bit(0).asBits).reduce(_ ## _)
    }

    // Lookup stage evaluation (1 cycle after acceptUp!)
    val lkSet = lineSet(lkReq.mem.address)
    val lkTag = lineTag(lkReq.mem.address)
    val lkMatches = (0 until ways).map(w => rdValidWays.bit(w) & (tagReads(w) === lkTag))
    val lkHitAny = lkMatches.reduce(_ | _)
    val lkHitWay = lkMatches(0).?(0.U(2), lkMatches(1).?(1.U(2), lkMatches(2).?(2.U(2), 3.U(2))))
    // Exclude any way currently claimed by an active MSHR or snoop in the same set -> zero same-set overwrite!
    val wayClaimed = (0 until ways).map(w =>
      (0 until mshrCount).map(m => (mState(m) =/= 0.U(3)) & mOwnsWay(m) & (lineSet(mReq(m).mem.address) === lkSet) & (mWay(m) === w.U(2))).reduce(_ | _) |
        ((snpState =/= 0.U(3)) & snpHit & (lineSet(snpReg.addr) === lkSet) & (snpWay === w.U(2))))
    val wayInvalidFree = (0 until ways).map(w => !rdValidWays.bit(w) & !wayClaimed(w))
    val rotWays = (0 until ways).map(k => (victimPtr + k.U(2)).asBits.bits(1, 0).asUInt)
    val rotFree = rotWays.map(rw => (0 until ways).map(w => (rw === w.U(2)) & !wayClaimed(w)).reduce(_ | _))
    val lkRotVictim = rotFree(0).?(rotWays(0), rotFree(1).?(rotWays(1), rotFree(2).?(rotWays(2), rotWays(3))))
    val lkVictimWay = wayInvalidFree(0).?(0.U(2), wayInvalidFree(1).?(1.U(2),
      wayInvalidFree(2).?(2.U(2), wayInvalidFree(3).?(3.U(2), lkRotVictim))))
    val lkUseWay = lkHitAny.?(lkHitWay, lkVictimWay)
    val lkMeta = Wire(UInt(metaBits)); lkMeta := metaReads(0)
    for w <- 1 until ways do when(lkUseWay === w.U(2)) { lkMeta := metaReads(w) }
    val lkData0 = Wire(UInt(dataBits)); lkData0 := dataReads(0)
    for w <- 1 until ways do when(lkUseWay === w.U(2)) { lkData0 := dataReads(w) }
    val lkVictimTag = Wire(UInt(tagBits)); lkVictimTag := tagReads(0)
    for w <- 1 until ways do when(lkVictimWay === w.U(2)) { lkVictimTag := tagReads(w) }

    val lkDirty = lkMeta.asBits.bit(8)
    val lkL1Dirty = lkMeta.asBits.bit(7)
    val lkL1Owner = lkMeta.asBits.bits(6, 5).asUInt
    val lkSharers = lkMeta.asBits.bits(4, 1)
    val lkExclusive = lkMeta.asBits.bit(0)
    val lkVictimValid = (0 until ways).map(w => (lkVictimWay === w.U(2)) & rdValidWays.bit(w)).reduce(_ | _)

    val lkOp = lkReq.mem.cacheOperation
    val lkIsRead = (lkOp === 0.U(2)) & !lkReq.mem.write & !lkReq.mem.atomic
    val lkIsLineRead = lkIsRead & (lkReq.mem.size === 6.U(3)) & !lkReq.mem.wide.getOrElse(false.B)
    val lkIsWrite = (lkOp === 0.U(2)) & lkReq.mem.write & !lkReq.mem.atomic
    val lkIsAcquire = lkOp === 1.U(2)
    val lkIsRelease = lkOp === 2.U(2)
    val lkIsCmo = lkOp === 3.U(2)
    val lkIsLr = lkReq.mem.atomic & (lkReq.mem.atomicOperation === 2.U(5))
    val lkIsSc = lkReq.mem.atomic & (lkReq.mem.atomicOperation === 3.U(5))
    val lkIsAmo = lkReq.mem.atomic & !lkIsLr & !lkIsSc
    val lkNeedsUnique = lkIsWrite | lkIsAcquire | lkIsSc | lkIsAmo
    val lkWordIdx = lkReq.mem.address.asBits.bits(5, 3).asUInt
    val lkBeat0HasWord = if wordsPerBeat == 8 then true.B else lkWordIdx < wordsPerBeat.U(3)

    val lkIsPfVal = lkIsPf.getOrElse(false.B)
    val lkHitL1Dirty = (0 until ways).map(w => lkMatches(w) & metaReads(w).asBits.bit(7)).reduce(_ | _)
    val lkCleanHit = lkValid & !lkIsPfVal & lkHitAny & !lkHitL1Dirty & lkIsRead & !lkReq.mem.wide.getOrElse(false.B)
    val lkFastWordHit = lkCleanHit & !lkIsLineRead & lkBeat0HasWord & !upRespLock

    io.upResp.valid := false.B
    io.upResp.bits.hartId := 0.U(2)
    io.upResp.bits.clientKind := 0.U(2)
    io.upResp.bits.mem.data := 0.U(64)
    io.upResp.bits.mem.fault := false.B
    io.upResp.bits.mem.tag := 0.U(8)
    io.upResp.bits.mem.last := true.B
    io.upResp.bits.wideData.foreach(_ := 0.U(parameter.vectorMemBits))
    io.upResp.bits.reservationBegin.foreach(_ := false.B)

    when(acceptUp) {
      lkValid := true.B
      lkIsPf.foreach(_ := false.B)
      lkReq :<= io.upReq.bits
    }
    if hasPf then
      when(acceptPf) {
        lkValid := true.B
        lkIsPf.get := true.B
        lkPfSrcPage.get := pfIssueSrcPage
        lkReq.hartId := 0.U(2)
        lkReq.clientKind := 0.U(2)
        lkReq.mem.cacheOperation := 0.U(2)
        lkReq.mem.address := pfIssueAddr
        lkReq.mem.data := 0.U(64)
        lkReq.mem.size := 6.U(3)
        lkReq.mem.mask := 255.U(8)
        lkReq.mem.tag := 0.U(8)
        lkReq.mem.write := false.B
        lkReq.mem.fetch := false.B
        lkReq.mem.privileged := true.B
        lkReq.mem.atomic := false.B
        lkReq.mem.atomicOperation := 0.U(5)
        lkReq.mem.scEligible := false.B
        lkReq.mem.refillSize := 6.U(3)
        lkReq.mem.pbmt.foreach(_ := 0.U(2))
        lkReq.mem.debug.foreach(_ := false.B)
        lkReq.mem.wide.foreach(_ := false.B)
        lkReq.wideData.foreach(_ := 0.U(parameter.vectorMemBits))
        lkReq.wideMask.foreach(_ := 0.U(parameter.vectorMemBytes))
      }

    val fastBeat0 = balancedReduce(lkMatches.indices.map(w => lkMatches(w).?(dataReads(w).asBits, 0.B(dataBits))))(_ | _)
    val fastWordVal = balancedReduce(lkMatches.indices.map { way =>
      val word = balancedReduce((0 until wordsPerBeat).map { w =>
        (lkWordIdx === w.U(3)).?(dataReads(way).asBits.bits(w * 64 + 63, w * 64), 0.B(64))
      })(_ | _)
      lkMatches(way).?(word, 0.B(64))
    })(_ | _).asUInt
    val shiftFast = (lkReq.mem.address.asBits.bits(2, 0) ## 0.B(3)).asUInt
    val maskFast = Wire(UInt(64)); maskFast := ((BigInt(1) << 64) - 1).U(64)
    for sz <- 0 to 2 do when(lkReq.mem.size === sz.U(3)) { maskFast := ((BigInt(1) << (8 << sz)) - 1).U(64) }
    val fastReadData = ((fastWordVal >> shiftFast).asBits & maskFast.asBits).asUInt

    when(lkFastWordHit) {
      io.upResp.valid := true.B
      io.upResp.bits.hartId := lkReq.hartId
      io.upResp.bits.clientKind := lkReq.clientKind
      io.upResp.bits.mem.data := fastReadData
      io.upResp.bits.mem.fault := false.B
      io.upResp.bits.mem.tag := lkReq.mem.tag
      io.upResp.bits.mem.last := true.B
      when(!io.upResp.ready) {
        upRespLock := true.B
        upRespLockFast := true.B
      }
    }

    val lkCapturedBeat = RegInit(0.U(3))
    def wordBeat(idx: Referable[UInt]): Referable[UInt] =
      if lineBeats == 1 then 0.U(3)
      else if wordShift == 0 then idx
      else (0.B(wordShift) ## idx.asBits.bits(2, wordShift)).asUInt
    val lkWordBeat = wordBeat(lkWordIdx)
    when(lkCleanHit) {
      lkValid := false.B
      lkFastStreaming := !lkFastWordHit | !io.upResp.ready
      lkCapturedBeat := 0.U(3)
      lkFastWay := lkHitWay
      for w <- 0 until wordsPerBeat do
        lkFastLine(w) := fastBeat0.bits(w * 64 + 63, w * 64).asUInt
      if lineBeats > 1 then
        lkHitBeat := lkIsLineRead.?(1.U(3), lkWordBeat)
        lkFastBeatLoad := lkIsLineRead | !lkBeat0HasWord
      when(lkReq.clientKind === 1.U(2)) {
        val hitMeta = balancedReduce(lkMatches.indices.map(w => lkMatches(w).?(metaReads(w).asBits, 0.B(metaBits))))(_ | _)
        val newSharers = hitMeta.bits(4, 1) | (1.U(4) << lkReq.hartId).asBits.bits(3, 0)
        metaWrEn := true.B; metaWrAddr := lkSet; metaWrWay := lkHitWay
        metaWrData := (hitMeta.bits(8, 5) ## newSharers ## hitMeta.bit(0).asBits).asUInt
      }
    }

    val lkFastCapturing = RegInit(false.B)
    val lkFastCapBeat = RegInit(0.U(3))
    lkFastCapturing := lkFastRdGrant
    lkFastCapBeat := lkHitBeat
    when(lkFastRdGrant) {
      when(!lkIsLineRead | (lkHitBeat === (lineBeats - 1).U(3))) { lkFastBeatLoad := false.B }
        .otherwise { lkHitBeat := (lkHitBeat + 1.U(3)).asBits.bits(2, 0).asUInt }
    }
    when(lkFastCapturing) {
      lkCapturedBeat := lkFastCapBeat
      val rdDat = Wire(UInt(dataBits)); rdDat := dataReads(0)
      for w <- 1 until ways do when(lkFastWay === w.U(2)) { rdDat := dataReads(w) }
      for b <- 1 until lineBeats do
        when(lkFastCapBeat === b.U(3)) {
          for w <- 0 until wordsPerBeat do
            lkFastLine(b * wordsPerBeat + w) := rdDat.asBits.bits(w * 64 + 63, w * 64).asUInt
        }
    }

    val lkStreamWord = RegInit(0.U(3))
    val pickIdx = lkIsLineRead.?(lkStreamWord, lkWordIdx)
    val lkFastReady = lkFastStreaming & (wordBeat(pickIdx) <= lkCapturedBeat)
    val useFastStream = upRespLock.?(upRespLockFast & lkFastReady, !lkFastWordHit & lkFastReady)
    val useMshrResp = upRespLock.?(!upRespLockFast & anyRespMshr, !lkFastWordHit & !lkFastReady & anyRespMshr)

    when(useFastStream) {
      val curWord = Wire(UInt(64)); curWord := lkFastLine(0)
      for w <- 1 until 8 do when(pickIdx === w.U(3)) { curWord := lkFastLine(w) }
      io.upResp.valid := true.B
      io.upResp.bits.hartId := lkReq.hartId
      io.upResp.bits.clientKind := lkReq.clientKind
      io.upResp.bits.mem.data := lkIsLineRead.?(curWord, ((curWord >> shiftFast).asBits & maskFast.asBits).asUInt)
      io.upResp.bits.mem.fault := false.B
      io.upResp.bits.mem.tag := lkReq.mem.tag
      io.upResp.bits.mem.last := !lkIsLineRead | (lkStreamWord === 7.U(3))
      when(io.upResp.ready) {
        when(!lkIsLineRead | (lkStreamWord === 7.U(3))) {
          lkFastStreaming := false.B
          lkStreamWord := 0.U(3)
          upRespLock := false.B
        }.otherwise {
          lkStreamWord := (lkStreamWord + 1.U(3)).asBits.bits(2, 0).asUInt
          upRespLock := true.B
          upRespLockFast := true.B
        }
      }.otherwise {
        upRespLock := true.B
        upRespLockFast := true.B
      }
    }

    // MSHR allocation (prefetches hitting L2, conflicting with snoop, or displacing dirty/L1-shared victims drop cleanly!)
    val lkOwnerBit = (1.U(4) << lkL1Owner).asBits.bits(localHarts - 1, 0)
    val lkAllSharers = lkSharers.bits(localHarts - 1, 0) | lkL1Dirty.?(lkOwnerBit, 0.B(localHarts))
    val lkVictimBusy = lkDirty | lkL1Dirty | (lkSharers.bits(localHarts - 1, 0) =/= 0.B(localHarts))
    val lkPfDrop = lkValid & lkIsPfVal & (lkHitAny | (snpState =/= 0.U(3)) | io.link.snp.valid | (lkVictimValid & lkVictimBusy))
    when(lkPfDrop) {
      lkValid := false.B
      lkIsPf.foreach(_ := false.B)
    }
    val lkVictimPa = (0.B(64 - parameter.physicalAddressBits) ## lkVictimTag.asBits ## lkSet.asBits ## io.bankId.asBits ## 0.B(6)).asUInt
    val selResV = Wire(Bool()); selResV := resValid(0)
    val selResA = Wire(UInt(61)); selResA := resAddr(0)
    for h <- 1 until localHarts do
      when(lkReq.hartId === h.U(2)) { selResV := resValid(h); selResA := resAddr(h) }
    val scLocalOk = lkIsSc & lkReq.mem.scEligible & selResV & (selResA === lkReq.mem.address.asBits.bits(63, 3).asUInt)
    val lkNeedMshr = lkValid & !lkCleanHit & !lkPfDrop
    val allocState = Wire(UInt(3)); allocState := 0.U(3)
    val lkEvictingAny = lkNeedMshr & !lkHitAny & !lkIsRelease & !lkIsCmo & !(lkIsSc & !scLocalOk) & lkVictimValid
    when(lkEvictingAny) {
      clearMatchingRes(localHarts, parameter.physicalAddressBits - 1, resValid, resAddr, resInvPulse, lkVictimPa)
    }
    when(lkNeedMshr) {
      lkValid := false.B
      lkIsPf.foreach(_ := false.B)
      when(lkIsSc & !scLocalOk) {
        for h <- 0 until localHarts do
          when(lkReq.hartId === h.U(2)) { resValid(h) := false.B }
      }
      val m = freeMshrIdx
      val selfBit = (1.U(4) << lkReq.hartId).asBits.bits(localHarts - 1, 0)
      val ownerBit = lkOwnerBit
      val allSharers = lkAllSharers
      val peerSharers = allSharers & ~selfBit
      val needDirtyC2c = lkHitAny & lkL1Dirty & !(lkIsAcquire & (lkL1Owner === lkReq.hartId))
      val needPeerInv = lkHitAny & lkNeedsUnique & (peerSharers =/= 0.B(localHarts))
      val needAllInv = lkHitAny & (lkIsCmo | lkIsAmo | lkIsSc | lkIsWrite | lkReq.mem.wide.getOrElse(false.B)) & (allSharers =/= 0.B(localHarts))
      val probeMask = lkIsRelease.?(selfBit,
        needAllInv.?(allSharers,
          needPeerInv.?(peerSharers,
            needDirtyC2c.?(ownerBit, 0.B(localHarts)))))
      val needProbe = probeMask =/= 0.B(localHarts)
      val victimNeedsWb = !lkHitAny & !lkIsRelease & !lkIsCmo & !(lkIsSc & !scLocalOk) & lkVictimValid & (lkDirty | lkL1Dirty)
      val victimHasSharers = !lkHitAny & !lkIsRelease & !lkIsCmo & !(lkIsSc & !scLocalOk) & lkVictimValid & (allSharers =/= 0.B(localHarts))
      val victimPa = lkVictimPa
      val releaseOwnsL1 = lkHitAny & lkL1Dirty & (lkL1Owner === lkReq.hartId)
      val probeOrLoad = (if lineBeats > 1 then 5.U(3) else 1.U(3))
      val hitState = if lineBeats > 1 then 5.U(3) else
        needProbe.?(1.U(3), (lkNeedsUnique & !lkExclusive).?(2.U(3),
          lkIsCmo.?(lkDirty.?(6.U(3), 2.U(3)), 4.U(3))))
      val wbState = if lineBeats > 1 then 5.U(3) else victimHasSharers.?(1.U(3), 6.U(3))
      val missState = victimNeedsWb.?(wbState, victimHasSharers.?(1.U(3), 2.U(3)))
      allocState := (lkIsSc & !scLocalOk).?(4.U(3),
        lkIsRelease.?(releaseOwnsL1.?(probeOrLoad, 4.U(3)), lkHitAny.?(hitState, missState)))

      when(!lkHitAny & !lkIsRelease & !lkIsCmo & !(lkIsSc & !scLocalOk)) { victimPtr := (victimPtr + 1.U(2)).asBits.bits(1, 0).asUInt }
      // Immediately clear evicted victim or CMO line validBit
      val evictingVictim = !lkHitAny & !lkIsRelease & !lkIsCmo & !(lkIsSc & !scLocalOk) & lkVictimValid
      when(evictingVictim | (lkHitAny & lkIsCmo)) {
        for w <- 0 until ways do
          when(lkUseWay === w.U(2)) { vbEvictClr(w) := (1.U(sets) << lkSet).asBits.bits(sets - 1, 0) }
      }

      for idx <- 0 until mshrCount do
        when(m === idx.U(2)) {
          mReq(idx) :<= lkReq
          mWay(idx) := lkUseWay
          mOwnsWay(idx) := !(lkIsSc & !scLocalOk) & lkIsRelease.?(releaseOwnsL1, lkHitAny | !lkIsCmo)
          mReleaseOwnsL1(idx) := lkIsRelease & releaseOwnsL1
          mHit(idx) := lkHitAny
          mVictimDirty(idx) := victimNeedsWb
          mVictimAddr(idx) := victimPa
          mDirty(idx) := lkHitAny & lkDirty
          mExclusive(idx) := (lkHitAny | victimNeedsWb) & lkExclusive
          mSharers(idx) := lkHitAny.?(lkSharers, 0.B(4))
          mL1Dirty(idx) := lkHitAny & lkL1Dirty
          mL1Owner(idx) := lkL1Owner
          mFault(idx) := false.B
          mWriteDone(idx) := false.B
          mRespDone(idx) := lkIsPfVal
          mIsPf.foreach(_(idx) := lkIsPfVal)
          mPfSrcPage.foreach(_(idx) := lkPfSrcPage.get)
          mScSuccess(idx) := scLocalOk
          mWaitWbRsp(idx) := false.B
          mWbRspSeen(idx) := false.B
          mNeedCompAck(idx) := false.B
          mSendCompAck(idx) := false.B
          mSnpInv(idx) := false.B
          for w <- 0 until wordsPerBeat do
            mLine(idx)(w) := lkData0.asBits.bits(w * 64 + 63, w * 64).asUInt
          when(lkIsSc & !scLocalOk) {
            mWriteDone(idx) := true.B
          }.otherwise {
            when(lkIsRelease) {
              when(releaseOwnsL1) {
                mProbeNeed(idx) := selfBit
                mProbeSent(idx) := 0.B(localHarts)
                mProbeDone(idx) := 0.B(localHarts)
                mProbeInv(idx) := true.B
                mProbeAddr(idx) := lineBase(lkReq.mem.address)
                mVictimAddr(idx) := lineBase(lkReq.mem.address)
                mAfterWb(idx) := 4.U(3)
              }
            }.otherwise {
              when(lkHitAny) {
                mProbeNeed(idx) := needProbe.?(probeMask, 0.B(localHarts))
                mProbeSent(idx) := 0.B(localHarts)
                mProbeDone(idx) := 0.B(localHarts)
                mProbeInv(idx) := lkNeedsUnique | lkIsCmo | lkReq.mem.wide.getOrElse(false.B)
                mProbeAddr(idx) := lineBase(lkReq.mem.address)
                mVictimAddr(idx) := lineBase(lkReq.mem.address)
                mAfterWb(idx) := (lkNeedsUnique & !lkExclusive).?(2.U(3),
                  lkIsCmo.?(2.U(3), 4.U(3)))
              }.otherwise {
                when(victimNeedsWb | victimHasSharers) {
                  mProbeNeed(idx) := allSharers
                  mProbeSent(idx) := 0.B(localHarts)
                  mProbeDone(idx) := 0.B(localHarts)
                  mProbeInv(idx) := true.B
                  mProbeAddr(idx) := victimPa
                  mAfterWb(idx) := 2.U(3)
                }
              }
            }
          }
        }
    }

    // -----------------------------------------------------------------------
    // 1. Targeted Local L1 Probe Arbitration (non-preemptible lock per probe owner!)
    // -----------------------------------------------------------------------
    val snpProbeActive = snpState === 3.U(3)
    val probeMshrs = (0 until mshrCount).map(m => mState(m) === 1.U(3))
    val anyProbeMshr = probeMshrs.reduce(_ | _)
    val probeRr = RegInit(0.U(2))
    val rawProbeMshrIdx = DitDahA1MemoryArbiter.select(probeMshrs, probeRr)
    val probeLock = RegInit(false.B)
    val probeLockIsSnp = RegInit(false.B)
    val probeLockMshr = RegInit(0.U(2))

    val useSnpProbe = probeLock.?(probeLockIsSnp & snpProbeActive, snpProbeActive)
    val useMshrProbe = probeLock.?(!probeLockIsSnp & anyProbeMshr, !snpProbeActive & anyProbeMshr)
    val probeMshrIdx = probeLock.?(probeLockMshr, rawProbeMshrIdx)

    // Active probe owner's muxed control signals
    val activeNeed = Wire(Bits(localHarts)); activeNeed := 0.B(localHarts)
    val activeSent = Wire(Bits(localHarts)); activeSent := 0.B(localHarts)
    val activeDone = Wire(Bits(localHarts)); activeDone := 0.B(localHarts)
    val activeAddr = Wire(UInt(64)); activeAddr := 0.U(64)
    val activeInv = Wire(Bool()); activeInv := false.B
    val activeProbeEn = useSnpProbe | useMshrProbe
    when(useMshrProbe & (activeDone === activeNeed)) {
      probeRr := (probeMshrIdx + 1.U(2)).asBits.bits(1, 0).asUInt
    }

    when(useSnpProbe) {
      activeNeed := snpProbeNeed
      activeSent := snpProbeSent
      activeDone := snpProbeDone
      activeAddr := lineBase(snpReg.addr)
      activeInv := snpReg.invalidate
    }.otherwise {
      for m <- 0 until mshrCount do
        when(useMshrProbe & (probeMshrIdx === m.U(2))) {
          activeNeed := mProbeNeed(m)
          activeSent := mProbeSent(m)
          activeDone := mProbeDone(m)
          activeAddr := mProbeAddr(m)
          activeInv := mProbeInv(m)
        }
    }

    // Lock probe owner once active until all of its probes complete (prevents mid-probe preemption deadlock!)
    when(!probeLock & activeProbeEn & (activeDone =/= activeNeed)) {
      probeLock := true.B
      probeLockIsSnp := useSnpProbe
      probeLockMshr := probeMshrIdx
    }
    when(probeLock) {
      when(probeLockIsSnp) {
        when(!snpProbeActive | (snpProbeDone === snpProbeNeed)) { probeLock := false.B }
      }.otherwise {
        for m <- 0 until mshrCount do
          when((probeLockMshr === m.U(2)) & ((mState(m) =/= 1.U(3)) | (mProbeDone(m) === mProbeNeed(m)))) {
            probeLock := false.B
          }
      }
    }

    // Only the locked owner can have outstanding probes. Keep arbitration off the response path.
    val pendingMshr = balancedReduce((0 until mshrCount).map { m =>
      (probeLockMshr === m.U(2)).?(mProbeSent(m) & ~mProbeDone(m), 0.B(localHarts))
    })(_ | _)
    val pendingProbe = probeLockIsSnp.?(snpProbeSent & ~snpProbeDone, pendingMshr)
    val prRespCands = (0 until localHarts).map(h => pendingProbe.bit(h) & io.probe(h).response.valid)
    val prRespAny = probeLock & balancedReduce(prRespCands)(_ | _)
    val prGrant = prRespCands.indices.map { h =>
      if h == 0 then prRespCands(h) else prRespCands(h) & !balancedReduce(prRespCands.take(h))(_ | _)
    }

    val prReqFires = (0 until localHarts).map { h =>
      val p = io.probe(h)
      p.clean.foreach(_ => ())
      p.dropSet.foreach(_ := false.B)
      p.dropLen.foreach(_ := 0.U(3))
      val reqV = activeProbeEn & activeNeed.bit(h) & !activeSent.bit(h)
      p.request.valid := reqV
      p.request.bits.address := activeAddr
      p.request.bits.invalidate := activeInv
      p.response.ready := probeLock & prGrant(h)
      reqV & p.request.ready
    }
    // Single combined bitmask update -> zero lost bits when multiple harts accept probes in the same cycle!
    val prSentMask = (0 until localHarts).reverse.map(h => prReqFires(h).asBits).reduce(_ ## _)

    def probeField(width: Int, field: Int => Referable[UInt]): Referable[UInt] =
      balancedReduce(prGrant.indices.map(h => prGrant(h).?(field(h).asBits, 0.B(width))))(_ | _).asUInt
    val selRespData = probeField(dataBits, h => io.probe(h).response.bits.data)
    val selRespMask = probeField(dataBytes, h => io.probe(h).response.bits.mask)
    val selRespWord = probeField(3, h => io.probe(h).response.bits.word)
    val selRespLast = balancedReduce(prGrant.indices.map(h => prGrant(h) & io.probe(h).response.bits.last))(_ | _)
    val prRespBeat = if lineBeats == 1 then 0.U(1) else selRespWord.asBits.bits(2, wordShift).asUInt
    val prRespDirty = selRespMask =/= 0.U(dataBytes)
    val prDoneBit = prGrant.reverse.map(_.asBits).reduce(_ ## _)

    val oldBeatWords = Seq.tabulate(wordsPerBeat) { w =>
      balancedReduce((0 until lineBeats).map { b =>
        val slot = b * wordsPerBeat + w
        val old = balancedReduce((0 until mshrCount).map { m =>
          (probeLockMshr === m.U(2)).?(mLine(m)(slot).asBits, 0.B(64))
        })(_ | _)
        (prRespBeat === b.U(beatBits)).?(probeLockIsSnp.?(snpLine(slot).asBits, old), 0.B(64))
      })(_ | _).asUInt
    }
    val mergedBeatWords = Seq.tabulate(wordsPerBeat) { w =>
      val wData = selRespData.asBits.bits(w * 64 + 63, w * 64).asUInt
      val wMask = selRespMask.asBits.bits(w * 8 + 7, w * 8).asUInt
      mergeBytes(oldBeatWords(w), wData, wMask)
    }

    when(useSnpProbe) {
      when(prSentMask =/= 0.B(localHarts)) { snpProbeSent := snpProbeSent | prSentMask }
      when(prRespAny) {
        when(prRespDirty) {
          snpWasDirty := true.B
          for b <- 0 until lineBeats do
            when(prRespBeat === b.U(beatBits)) {
              for w <- 0 until wordsPerBeat do snpLine(b * wordsPerBeat + w) := mergedBeatWords(w)
            }
        }
        when(selRespLast) { snpProbeDone := snpProbeDone | prDoneBit }
      }
    }.otherwise {
      when(useMshrProbe) {
        for m <- 0 until mshrCount do
          when(probeMshrIdx === m.U(2)) {
            when(prSentMask =/= 0.B(localHarts)) { mProbeSent(m) := mProbeSent(m) | prSentMask }
            when(prRespAny) {
              when(prRespDirty) {
                mDirty(m) := true.B
                for b <- 0 until lineBeats do
                  when(prRespBeat === b.U(beatBits)) {
                    for w <- 0 until wordsPerBeat do mLine(m)(b * wordsPerBeat + w) := mergedBeatWords(w)
                  }
              }
              when(selRespLast) { mProbeDone(m) := mProbeDone(m) | prDoneBit }
            }
          }
      }
    }

    // Complete M_PROBE_L1 transitions
    for m <- 0 until mshrCount do
      when((mState(m) === 1.U(3)) & (mProbeDone(m) === mProbeNeed(m))) {
        mL1Dirty(m) := false.B
        when(mProbeInv(m)) {
          mSharers(m) := mSharers(m) & ~(0.B(4 - localHarts) ## mProbeNeed(m))
        }
        when(mVictimDirty(m)) {
          mState(m) := 6.U(3)
        }.otherwise {
          when(mReq(m).mem.cacheOperation === 2.U(2)) {
            mState(m) := 4.U(3)
          }.otherwise {
            when((mReq(m).mem.cacheOperation === 3.U(2)) & mDirty(m)) {
              mState(m) := 6.U(3)
            }.otherwise {
              mState(m) := mAfterWb(m)
            }
          }
        }
      }

    // -----------------------------------------------------------------------
    // 2. Victim / Hit Line SRAM Read (state 5)
    // -----------------------------------------------------------------------
    val victimRdCapture = RegInit(false.B)
    val victimRdCapIdx = RegInit(0.U(2))
    val victimRdCapBeat = RegInit(0.U(beatBits))
    victimRdCapture := victimRdGrant
    victimRdCapIdx := victimRdIdx
    for m <- 0 until mshrCount do
      when(victimRdGrant & (victimRdIdx === m.U(2))) {
        victimRdCapBeat := mBeat(m).asBits.bits(beatBits - 1, 0).asUInt
        victimRdRr := ((m + 1) % mshrCount).U(2)
        mBeat(m) := (mBeat(m) === (lineBeats - 1).U(3)).?(0.U(3), (mBeat(m) + 1.U(3)).asBits.bits(2, 0).asUInt)
      }
      when(victimRdCapture & (victimRdCapIdx === m.U(2)) & (victimRdCapBeat === (lineBeats - 1).U(beatBits))) {
        mBeat(m) := 0.U(3)
        when(mProbeNeed(m) =/= 0.B(localHarts)) { mState(m) := 1.U(3) }
          .otherwise {
            when(mVictimDirty(m) | ((mReq(m).mem.cacheOperation === 3.U(2)) & mDirty(m))) { mState(m) := 6.U(3) }
              .otherwise { mState(m) := mAfterWb(m) }
          }
      }
    when(victimRdCapture) {
      val capWay = Wire(UInt(2)); capWay := mWay(0)
      for m <- 1 until mshrCount do when(victimRdCapIdx === m.U(2)) { capWay := mWay(m) }
      val rdDat = Wire(UInt(dataBits)); rdDat := dataReads(0)
      for w <- 1 until ways do when(capWay === w.U(2)) { rdDat := dataReads(w) }
      for m <- 0 until mshrCount do
        when(victimRdCapIdx === m.U(2)) {
          for b <- 0 until lineBeats do
            when(victimRdCapBeat === b.U(beatBits)) {
              for w <- 0 until wordsPerBeat do
                when(b.U(beatBits) =/= 0.U(beatBits) | mVictimDirty(m)) {
                  mLine(m)(b * wordsPerBeat + w) := rdDat.asBits.bits(w * 64 + 63, w * 64).asUInt
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // 3. CoherentLink REQ Channel (SendDownReq state 2 & VictimWbReq state 6, stall-locked)
    // -----------------------------------------------------------------------
    val reqOutLock = RegInit(false.B)
    val reqOutLockIdx = RegInit(0.U(2))
    val reqMshrs = (0 until mshrCount).map { m =>
      val held = reqOutLock & (reqOutLockIdx === m.U(2))
      val demand = (mState(m) === 2.U(3)) & (!activeInvSnp(m) | held)
      (demand | (mState(m) === 6.U(3))) & !mSendCompAck(m)
    }
    val anyReqMshr = reqOutLock.?(
      (0 until mshrCount).map(m => (reqOutLockIdx === m.U(2)) & reqMshrs(m)).reduce(_ | _),
      reqMshrs.reduce(_ | _))
    pfDownBusy := anyReqMshr
    val reqRr = RegInit(0.U(2))
    val reqMshrIdx = reqOutLock.?(reqOutLockIdx, DitDahA1MemoryArbiter.select(reqMshrs, reqRr))

    val selReqMem = Wire(new MemoryRequest(parameter)); selReqMem :<= mReq(0).mem
    val selReqHit = Wire(Bool()); selReqHit := mHit(0)
    val selReqWb = Wire(Bool()); selReqWb := mState(0) === 6.U(3)
    val selReqVict = Wire(UInt(64)); selReqVict := mVictimAddr(0)
    val selReqIsPf = Wire(Bool()); selReqIsPf := mIsPf.map(_(0)).getOrElse(false.B)
    val selReqPfSrcPage = Wire(UInt(52)); selReqPfSrcPage := mPfSrcPage.map(_(0)).getOrElse(0.U(52))
    for m <- 1 until mshrCount do
      when(reqMshrIdx === m.U(2)) {
        selReqMem :<= mReq(m).mem; selReqHit := mHit(m); selReqWb := mState(m) === 6.U(3); selReqVict := mVictimAddr(m)
        selReqIsPf := mIsPf.map(_(m)).getOrElse(false.B)
        selReqPfSrcPage := mPfSrcPage.map(_(m)).getOrElse(0.U(52))
      }
    val selReqUnique = selReqMem.write | (selReqMem.cacheOperation === 1.U(2)) |
      (selReqMem.atomic & (selReqMem.atomicOperation =/= 2.U(5)))
    val selReqOp = selReqWb.?(CoherentReqOp.WriteBackFull.U(4),
      (selReqMem.cacheOperation === 3.U(2)).?(CoherentReqOp.CmoCleanInv.U(4),
        (selReqHit & selReqUnique).?(CoherentReqOp.CleanUnique.U(4),
          selReqUnique.?(CoherentReqOp.ReadUnique.U(4), CoherentReqOp.ReadShared.U(4)))))

    val reqTargetAddr = selReqWb.?(selReqVict, lineBase(selReqMem.address))
    val reqHnId = if parameter.clusterCount == 2 then (0.B(1) ## reqTargetAddr.asBits.bit(8).asBits) else reqTargetAddr.asBits.bits(9, 8)
    io.link.req.valid := anyReqMshr
    io.link.req.bits.opcode := selReqOp
    io.link.req.bits.addr := reqTargetAddr
    io.link.req.bits.txnId := (0.B(link.txnIdBits - 4) ## io.bankId.asBits ## reqMshrIdx.asBits).asUInt
    io.link.req.bits.srcId := (0.B(link.nodeIdBits - 2) ## io.clusterId.asBits).asUInt
    io.link.req.bits.dstId := (0.B(link.nodeIdBits - 3) ## 1.B(1) ## reqHnId).asUInt
    io.link.req.bits.size := 6.U(3)
    io.link.req.bits.mask := 255.U(8)
    io.link.req.bits.data := 0.U(64)
    io.link.req.bits.atomicOp := 0.U(5)
    io.link.req.bits.pbmt := 0.U(2)
    io.link.req.bits.fetch := !selReqWb & selReqMem.fetch
    io.link.req.bits.privileged := selReqWb | selReqMem.privileged
    io.link.req.bits.scEligible := false.B
    io.link.req.bits.write := selReqWb | selReqUnique
    io.link.req.bits.cacheOp := selReqWb.?(0.U(2), selReqMem.cacheOperation)

    when(anyReqMshr) {
      when(io.link.req.ready) {
        reqOutLock := false.B
        reqRr := (reqMshrIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        for m <- 0 until mshrCount do
          when(reqMshrIdx === m.U(2)) {
            mBeat(m) := 0.U(3)
            when(mState(m) === 6.U(3)) { mWaitWbRsp(m) := true.B; mState(m) := 7.U(3) }
              .otherwise { mState(m) := 3.U(3) }
          }
      }.otherwise {
        reqOutLock := true.B
        reqOutLockIdx := reqMshrIdx
      }
    }

    // -----------------------------------------------------------------------
    // 4. CoherentLink DAT_OUT & RSP_OUT (Frame-locked multi-beat, Snoop priority > Victim Writeback!)
    // -----------------------------------------------------------------------
    buildLinkDatOut(
      parameter, link, mshrCount, lineBeats, beatBits, wordsPerBeat, dataBytes, io,
      snpState, snpBeat, snpReg, snpWasDirty, snpLine,
      mState, mBeat, mVictimAddr, mLine
    )
    val (rspOutLock, rspOutLockSnp) = buildLinkRspOut(
      parameter, link, mshrCount, io,
      snpState, snpHit, snpWasDirty, snpReg, snpUncancelledWb, mReq, mSendCompAck
    )

    // -----------------------------------------------------------------------
    // 5. CoherentLink DAT_IN & RSP_IN Sinks (ALWAYS READY -> Deadlock-Free!)
    // -----------------------------------------------------------------------
    io.link.datIn.ready := true.B
    io.link.rspIn.ready := true.B

    val reqAccepted = (0 until mshrCount).map(m => anyReqMshr & io.link.req.ready & (reqMshrIdx === m.U(2)))
    val waitingDemand = (0 until mshrCount).map(m =>
      ((mState(m) === 3.U(3)) & !mWaitWbRsp(m)) | ((mState(m) === 2.U(3)) & reqAccepted(m)))
    val invalidateNow = (0 until mshrCount).map { m =>
      val atAccept = acceptSnp & io.link.snp.bits.invalidate & lineMatches(mReq(m).mem.address, io.link.snp.bits.addr)
      val atTag = (snpState === 1.U(3)) & lineMatches(mReq(m).mem.address, snpReg.addr)
      val invalidate = atAccept | (atTag & snpReg.invalidate)
      val sending = mState(m) === 2.U(3)
      when((sending | (mState(m) === 3.U(3))) & (atAccept | atTag)) { mExclusive(m) := false.B }
      when(active(m) & invalidate) {
        mScSuccess(m) := false.B
        when(sending & !(anyReqMshr & (reqMshrIdx === m.U(2)))) {
          mHit(m) := false.B
          mIsPf.foreach(pf => when(pf(m)) { mState(m) := 0.U(3) })
        }.otherwise {
          when(mHit(m) & (sending | waitingDemand(m))) { mSnpInv(m) := true.B }
        }
      }
      invalidate
    }

    when(io.link.datIn.valid) {
      val mIdx = io.link.datIn.bits.txnId.asBits.bits(1, 0).asUInt
      for m <- 0 until mshrCount do
        when(waitingDemand(m) & (mIdx === m.U(2))) {
          for b <- 0 until lineBeats do
            when(io.link.datIn.bits.beat === b.U(beatBits)) {
              for w <- 0 until wordsPerBeat do
                mLine(m)(b * wordsPerBeat + w) := io.link.datIn.bits.data.asBits.bits(w * 64 + 63, w * 64).asUInt
            }
          mFault(m) := mFault(m) | io.link.datIn.bits.fault
          when(io.link.datIn.bits.last) {
            mBeat(m) := 0.U(3); mDirty(m) := io.link.datIn.bits.dirty; mExclusive(m) := io.link.datIn.bits.exclusiveOk; mNeedCompAck(m) := true.B; mSnpInv(m) := false.B; mState(m) := 4.U(3)
          }
        }
    }

    for m <- 0 until mshrCount do
      val rsp = io.link.rspIn.bits
      val matched = io.link.rspIn.valid & (rsp.txnId.asBits.bits(1, 0).asUInt === m.U(2))
      val wbRsp = matched & (mWaitWbRsp(m) | ((mState(m) === 6.U(3)) & reqAccepted(m)))
      when(wbRsp) {
        mWbRspSeen(m) := true.B
        mFault(m) := mFault(m) | rsp.fault
      }
      val snoopVictim = acceptSnp & lineMatches(mVictimAddr(m), io.link.snp.bits.addr)
      when((mState(m) === 3.U(3)) & mWaitWbRsp(m) & (mWbRspSeen(m) | wbRsp) & !snoopVictim) {
        mWaitWbRsp(m) := false.B
        mWbRspSeen(m) := false.B
        when(mFault(m) | (wbRsp & rsp.fault)) {
          mVictimDirty(m) := mVictimDirty(m) | mDirty(m)
          mScSuccess(m) := false.B
          when(mAfterWb(m) === 0.U(3)) { mState(m) := 0.U(3) }.otherwise { mState(m) := 4.U(3) }
        }.otherwise {
          mVictimDirty(m) := false.B
          mDirty(m) := false.B
          mState(m) := mAfterWb(m)
        }
      }
      when(matched & waitingDemand(m)) {
        val needsAck = mReq(m).mem.cacheOperation =/= 3.U(2)
        mSnpInv(m) := false.B
        when(mHit(m) & (mSnpInv(m) | invalidateNow(m)) & !rsp.fault & needsAck) {
          mSendCompAck(m) := true.B
          mHit(m) := false.B
          mSharers(m) := 0.B(4)
          mState(m) := 2.U(3)
        }.otherwise {
          mFault(m) := mFault(m) | rsp.fault
          mExclusive(m) := rsp.exclusiveOk & !rsp.fault
          mNeedCompAck(m) := needsAck
          mState(m) := 4.U(3)
        }
      }

    // -----------------------------------------------------------------------
    // 6. Single Shared MSHR Commit Stage (1 AMO ALU + 1 byte merger + 1 SRAM writer!)
    // -----------------------------------------------------------------------
    val cReq = Wire(new ClusterBankReq(parameter)); cReq :<= mReq(0)
    val cWay = Wire(UInt(2)); cWay := mWay(0)
    val cHit = Wire(Bool()); cHit := mHit(0)
    val cDirty = Wire(Bool()); cDirty := mDirty(0)
    val cExclusive = Wire(Bool()); cExclusive := mExclusive(0)
    val cSharers = Wire(Bits(4)); cSharers := mSharers(0)
    val cFault = Wire(Bool()); cFault := mFault(0)
    val cScOk = Wire(Bool()); cScOk := mScSuccess(0)
    val cBeat = Wire(UInt(3)); cBeat := mBeat(0)
    val cReleaseOwnsL1 = Wire(Bool()); cReleaseOwnsL1 := mReleaseOwnsL1(0)
    val cLine = Seq.tabulate(8) { slot =>
      val w = Wire(UInt(64)); w := mLine(0)(slot)
      for m <- 1 until mshrCount do when(commitWrIdx === m.U(2)) { w := mLine(m)(slot) }
      w
    }
    for m <- 1 until mshrCount do
      when(commitWrIdx === m.U(2)) {
        cReq :<= mReq(m); cWay := mWay(m); cHit := mHit(m); cDirty := mDirty(m); cExclusive := mExclusive(m)
        cSharers := mSharers(m); cFault := mFault(m); cScOk := mScSuccess(m); cBeat := mBeat(m)
        cReleaseOwnsL1 := mReleaseOwnsL1(m)
      }

    val cmr = cReq.mem
    val cSet = lineSet(cmr.address)
    val cRestore = (0 until mshrCount).map(m => (commitWrIdx === m.U(2)) & mVictimDirty(m) & mFault(m)).reduce(_ | _)
    val cVictimTag = balancedReduce((0 until mshrCount).map(m =>
      (commitWrIdx === m.U(2)).?(lineTag(mVictimAddr(m)).asBits, 0.B(tagBits))))(_ | _).asUInt
    val cTag = cRestore.?(cVictimTag, lineTag(cmr.address))
    val cWordIdx = cmr.address.asBits.bits(5, 3).asUInt
    val cShift = (cmr.address.asBits.bits(2, 0) ## 0.B(3)).asUInt
    val cShiftedMask = (cmr.mask << cmr.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
    val cShiftedData = (cmr.data << cShift).asBits.bits(63, 0).asUInt
    val cIsWrite = (cmr.cacheOperation === 0.U(2)) & cmr.write & !cmr.atomic
    val cIsAcquire = cmr.cacheOperation === 1.U(2)
    val cIsRelease = cmr.cacheOperation === 2.U(2)
    val cIsCmo = cmr.cacheOperation === 3.U(2)
    val cIsLr = cmr.atomic & (cmr.atomicOperation === 2.U(5))
    val cIsSc = cmr.atomic & (cmr.atomicOperation === 3.U(5))
    val cIsAmo = cmr.atomic & !cIsLr & !cIsSc
    val cIsWide = cmr.wide.getOrElse(false.B)

    val cCurWord = Wire(UInt(64)); cCurWord := cLine(0)
    for slot <- 1 until 8 do when(cWordIdx === slot.U(3)) { cCurWord := cLine(slot) }
    // RV64A AMOs are strictly 32-bit (addr[2]=0/1) or 64-bit -> 2:1 half-word select replaces two 64-bit barrel shifters
    val cAmoHiWord = (cmr.size === 2.U(3)) & cmr.address.asBits.bit(2)
    val cOldExtract = (cmr.size === 2.U(3)).?(
      (0.B(32) ## cAmoHiWord.?(cCurWord.asBits.bits(63, 32), cCurWord.asBits.bits(31, 0))).asUInt,
      cCurWord
    )
    val cAmoVal = computeAmo(cmr.atomicOperation, cmr.size, cOldExtract, cmr.data)
    val cAmoShifted = cAmoHiWord.?((cAmoVal.asBits.bits(31, 0) ## 0.B(32)).asUInt, cAmoVal)
    val cScalarWrVal = cIsAmo.?(cAmoShifted, cShiftedData)
    val cScalarMerged = mergeBytes(cCurWord, cScalarWrVal, cShiftedMask)

    // Wide vector write: aligned naturally to vectorMemBytes (e.g. 16B -> pairs of 64b words)
    val wWords = parameter.vectorMemBits / 64
    val wMerged = cReq.wideData.map { wData =>
      val wMask = cReq.wideMask.get
      Seq.tabulate(wWords) { k =>
        val idx = (cWordIdx + k.U(3)).asBits.bits(2, 0).asUInt
        val ow = Wire(UInt(64)); ow := cLine(0)
        for s <- 1 until 8 do when(idx === s.U(3)) { ow := cLine(s) }
        val kData = wData.asBits.bits(k * 64 + 63, k * 64).asUInt
        val kMask = wMask.asBits.bits(k * 8 + 7, k * 8).asUInt
        mergeBytes(ow, kData, kMask)
      }
    }

    val doCommit = anyCommitWr & !lkCleanHit & (snpState =/= 1.U(3)) & (snpState =/= 2.U(3)) & (snpState =/= 6.U(3))
    when(doCommit) {
      val doScalarModify = !cFault & ((cIsWrite & !cIsWide) | (cIsSc & cScOk) | cIsAmo)
      val doWideModify = !cFault & cIsWide & cmr.write
      val cBeatIdx = cBeat.asBits.bits(beatBits - 1, 0).asUInt
      val doInstall = cRestore | (!cFault & !cIsCmo & !(cIsRelease & !cReleaseOwnsL1))

      when(cBeat === 0.U(3)) {
        for m <- 0 until mshrCount do
          when(commitWrIdx === m.U(2)) {
            mAmoOld(m) := cOldExtract
            when(doScalarModify) {
              for slot <- 0 until 8 do when(cWordIdx === slot.U(3)) { mLine(m)(slot) := cScalarMerged }
              mDirty(m) := true.B
            }
            wMerged.foreach { wm =>
              when(doWideModify) {
                for k <- 0 until wWords do
                  val idx = (cWordIdx + k.U(3)).asBits.bits(2, 0).asUInt
                  for slot <- 0 until 8 do when(idx === slot.U(3)) { mLine(m)(slot) := wm(k) }
                mDirty(m) := true.B
              }
            }
          }
        when(!cFault) {
          when(cIsLr) {
            for h <- 0 until localHarts do
              when(cReq.hartId === h.U(2)) { resValid(h) := true.B; resAddr(h) := cmr.address.asBits.bits(63, 3).asUInt }
          }
          when(cIsWrite | cIsAcquire | cIsAmo | (cIsSc & cScOk) | cIsCmo) {
            clearMatchingRes(localHarts, parameter.physicalAddressBits - 1, resValid, resAddr, resInvPulse, cmr.address)
          }
          when(cIsSc) {
            for h <- 0 until localHarts do
              when(cReq.hartId === h.U(2)) { resValid(h) := false.B }
          }
        }
      }

      // Compute post-modify beat data so beat 0 writes the UPDATED word on the same cycle!
      when(doInstall) {
        dataWrEn := true.B
        dataWrAddr := link.dataRow(cSet, cBeatIdx)
        dataWrWay := cWay
        val wrWords = Seq.tabulate(wordsPerBeat) { w =>
          val slotVal = Wire(UInt(64)); slotVal := cLine(w)
          for b <- 1 until lineBeats do when(cBeatIdx === b.U(beatBits)) { slotVal := cLine(b * wordsPerBeat + w) }
          val curSlot = if wordShift == 0 then cBeatIdx else if lineBeats == 1 then w.U(3)
            else (cBeatIdx.asBits ## w.U(wordShift).asBits).asUInt
          val outW = Wire(UInt(64))
          outW := ((cBeat === 0.U(3)) & doScalarModify & (cWordIdx === curSlot)).?(cScalarMerged, slotVal)
          wMerged.foreach { wm =>
            when((cBeat === 0.U(3)) & doWideModify) {
              for k <- 0 until wWords do
                when(((cWordIdx + k.U(3)).asBits.bits(2, 0).asUInt) === curSlot) { outW := wm(k) }
            }
          }
          outW
        }
        dataWrData := wrWords.reverse.map(_.asBits).reduce(_ ## _).asUInt
      }

      when(!doInstall | (cBeatIdx === (lineBeats - 1).U(beatBits))) {
        commitLock := false.B
        commitRr := (commitWrIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        when(doInstall) {
          tagWrEn := true.B; tagWrAddr := cSet; tagWrWay := cWay; tagWrData := cTag
          val newSharers = cIsAcquire.?(
            (1.U(4) << cReq.hartId).asBits.bits(3, 0),
            (cIsWrite | cIsAmo | cIsWide | (cIsSc & cScOk)).?(0.B(4),
              ((cmr.cacheOperation === 0.U(2)) & !cmr.write & !cmr.atomic & (cReq.clientKind === 1.U(2))).?(
                cSharers | (1.U(4) << cReq.hartId).asBits.bits(3, 0), cSharers)))
          val newDirty = cDirty | cIsWrite | cIsAmo | (cIsSc & cScOk) | cIsAcquire
          val newExclusive = cIsWrite | cIsAcquire | cIsAmo | cIsSc | cExclusive
          metaWrEn := true.B; metaWrAddr := cSet; metaWrWay := cWay
          val newMeta = (newDirty.asBits ## cIsAcquire.asBits ## cReq.hartId.asBits ## newSharers ## newExclusive.asBits).asUInt
          // A failed eviction restores the merged victim in its original set and way.
          metaWrData := cRestore.?((1.B(1) ## 0.B(7) ## cExclusive.asBits).asUInt, newMeta)
          for w <- 0 until ways do
            when(cWay === w.U(2)) { vbCommitSet(w) := (1.U(sets) << cSet).asBits.bits(sets - 1, 0) }
        }.otherwise {
          when(cIsCmo & cHit) {
            for w <- 0 until ways do
              when(cWay === w.U(2)) { vbCommitClr(w) := (1.U(sets) << cSet).asBits.bits(sets - 1, 0) }
          }
        }
        for m <- 0 until mshrCount do
          when(commitWrIdx === m.U(2)) {
            mBeat(m) := 0.U(3)
            mWriteDone(m) := true.B
            when(mNeedCompAck(m)) {
              mNeedCompAck(m) := false.B
              mSendCompAck(m) := true.B
            }
          }
      }.otherwise {
        commitLock := true.B
        commitOwner := commitWrIdx
        for m <- 0 until mshrCount do
          when(commitWrIdx === m.U(2)) { mBeat(m) := (mBeat(m) + 1.U(3)).asBits.bits(2, 0).asUInt }
      }
    }

    // -----------------------------------------------------------------------
    // 6b. Single Shared MSHR Upstream Response Formatter
    // -----------------------------------------------------------------------
    when(useMshrResp) {
      val rReq = Wire(new ClusterBankReq(parameter)); rReq :<= mReq(0)
      val rFault = Wire(Bool()); rFault := mFault(0)
      val rScOk = Wire(Bool()); rScOk := mScSuccess(0)
      val rAmoOld = Wire(UInt(64)); rAmoOld := mAmoOld(0)
      val rBeat = Wire(UInt(3)); rBeat := mBeat(0)
      val rLine = Seq.tabulate(8) { slot =>
        val w = Wire(UInt(64)); w := mLine(0)(slot)
        for m <- 1 until mshrCount do when(respMshrIdx === m.U(2)) { w := mLine(m)(slot) }
        w
      }
      for m <- 1 until mshrCount do
        when(respMshrIdx === m.U(2)) {
          rReq :<= mReq(m); rFault := mFault(m); rScOk := mScSuccess(m); rAmoOld := mAmoOld(m); rBeat := mBeat(m)
        }
      val rmr = rReq.mem
      val rIsLine = (rmr.cacheOperation === 0.U(2)) & !rmr.write & !rmr.atomic & (rmr.size === 6.U(3)) & !rmr.wide.getOrElse(false.B)
      val rIsLr = rmr.atomic & (rmr.atomicOperation === 2.U(5))
      val rIsSc = rmr.atomic & (rmr.atomicOperation === 3.U(5))
      val rIsAmo = rmr.atomic & !rIsLr & !rIsSc
      val rPickWord = rIsLine.?(rBeat, rmr.address.asBits.bits(5, 3).asUInt)
      val rCurWord = Wire(UInt(64)); rCurWord := rLine(0)
      for slot <- 1 until 8 do when(rPickWord === slot.U(3)) { rCurWord := rLine(slot) }
      val rShift = (rmr.address.asBits.bits(2, 0) ## 0.B(3)).asUInt
      val rMask = Wire(UInt(64)); rMask := ((BigInt(1) << 64) - 1).U(64)
      for sz <- 0 to 2 do when(rmr.size === sz.U(3)) { rMask := ((BigInt(1) << (8 << sz)) - 1).U(64) }
      val rScalarRead = ((rCurWord >> rShift).asBits & rMask.asBits).asUInt

      io.upResp.valid := true.B
      io.upResp.bits.hartId := rReq.hartId
      io.upResp.bits.clientKind := rReq.clientKind
      io.upResp.bits.mem.data := rFault.?(0.U(64), rIsSc.?(rScOk.?(0.U(64), 1.U(64)),
        rIsAmo.?(rAmoOld, rIsLine.?(rCurWord, (rmr.write | (rmr.cacheOperation =/= 0.U(2))).?(0.U(64), rScalarRead)))))
      io.upResp.bits.mem.fault := rFault
      io.upResp.bits.mem.tag := rmr.tag
      io.upResp.bits.mem.last := !rIsLine | (rBeat === 7.U(3))
      io.upResp.bits.reservationBegin.foreach(_ := rIsLr & !rFault)
      io.upResp.bits.wideData.foreach { wOut =>
        val baseW = rmr.address.asBits.bits(5, 3).asUInt
        val wideData = (0 until wWords).reverse.map { k =>
          val idx = (baseW + k.U(3)).asBits.bits(2, 0).asUInt
          val wv = Wire(UInt(64)); wv := rLine(0)
          for s <- 1 until 8 do when(idx === s.U(3)) { wv := rLine(s) }
          wv.asBits
        }.reduce(_ ## _).asUInt
        wOut := rFault.?(0.U(parameter.vectorMemBits), wideData)
      }
      when(io.upResp.ready) {
        when(!rIsLine | (rBeat === 7.U(3))) {
          upRespLock := false.B
          respRr := (respMshrIdx + 1.U(2)).asBits.bits(1, 0).asUInt
        }.otherwise {
          upRespLock := true.B
          upRespLockFast := false.B
          upRespLockMshr := respMshrIdx
        }
        for m <- 0 until mshrCount do
          when(respMshrIdx === m.U(2)) {
            when(!rIsLine | (rBeat === 7.U(3))) { mRespDone(m) := true.B }
              .otherwise { mBeat(m) := (mBeat(m) + 1.U(3)).asBits.bits(2, 0).asUInt }
          }
      }.otherwise {
        upRespLock := true.B
        upRespLockFast := false.B
        upRespLockMshr := respMshrIdx
      }
    }

    // Race-free MSHR release once commit, upResp, and CompAck are all complete!
    for m <- 0 until mshrCount do
      when((mState(m) === 4.U(3)) & mWriteDone(m) & mRespDone(m) & !mSendCompAck(m)) {
        mState(m) := 0.U(3)
      }
      when(lkNeedMshr & (freeMshrIdx === m.U(2))) {
        mState(m) := allocState
        mBeat(m) := (allocState === 5.U(3)).?(1.U(3), 0.U(3))
      }

    // -----------------------------------------------------------------------
    // 7. Snoop FSM transitions (TagCheck -> DataRead -> ProbeL1 -> SendDat/Rsp)
    // -----------------------------------------------------------------------
    buildSnoopTagCheck(
      parameter, localHarts, ways, mshrCount, sets, setBits, metaBits, dataBits, lineBeats, wordsPerBeat,
      acceptSnp, io.link.snp.bits, snpReg, snpState, snpBeat, snpHit, snpWay, snpWasDirty,
      snpUncancelledWb, snpNeedL2Write, snpProbeNeed, snpProbeSent, snpProbeDone, snpLine,
      rdValidWays, tagReads, metaReads, dataReads, mState, mWaitWbRsp, mVictimAddr,
      mLine, mVictimDirty, mDirty, mAfterWb,
      anyReqMshr, reqMshrIdx, resValid, resAddr, resInvPulse, vbSnpClr,
      metaWrEn, metaWrAddr, metaWrWay, metaWrData
    )
    buildSnoopDataStages(
      link, localHarts, ways, lineBeats, beatBits, wordsPerBeat, dataBits, setBits,
      snpRdIssue, snpCapValid, snpCapBeat, snpState, snpBeat, snpWay, snpProbeNeed, snpProbeDone, snpWasDirty,
      snpNeedL2Write, snpReg, snpLine, dataReads, dataWrEn, dataWrAddr, dataWrWay, dataWrData
    )

    // Optional power-down clean-invalidate flush FSM
    if parameter.enablePowerControl then
      val st = flState.get
      val curSet = flSet.get
      val capSet = flCapSet.get
      val capWay = flCapWay.get
      val done = flDone.get
      val anyBankValid = (0 until ways).map(w => validBits(w) =/= 0.B(sets)).reduce(_ | _)
      val setWayValid = (0 until ways).map(w => (validBits(w).asUInt >> curSet).asBits.bit(0))
      val setHasValid = setWayValid.reduce(_ | _)
      val pickWay = setWayValid(0).?(0.U(2), setWayValid(1).?(1.U(2), setWayValid(2).?(2.U(2), 3.U(2))))
      flPickWayW := pickWay
      val bankQuiescedForFlush = !balancedReduce(active)(_ | _) & (snpState === 0.U(3)) &
        !acceptSnp & !acceptUp & !acceptPf & !sramRdBusyNoSnp &
        !lkValid & !lkFastStreaming & !lkFastCapturing & !victimRdCapture & pfOut.idle
      when(!flReq) {
        st := 0.U(2)
        curSet := 0.U(setBits)
        done := false.B
      }.otherwise {
        when(st === 0.U(2)) {
          when(!done) {
            when(!anyBankValid & bankQuiescedForFlush) {
              done := true.B
            }.otherwise {
              when(setHasValid) {
                when(bankQuiescedForFlush) {
                  flReadIssue := true.B
                  capSet := curSet
                  capWay := pickWay
                  st := 1.U(2)
                }
              }.otherwise {
                curSet := (curSet === (sets - 1).U(setBits)).?(0.U(setBits), (curSet + 1.U(setBits)).asBits.bits(setBits - 1, 0).asUInt)
              }
            }
          }
        }.otherwise {
          when(st === 1.U(2)) {
            val flTag = Wire(UInt(tagBits)); flTag := tagReads(0)
            val flMeta = Wire(UInt(metaBits)); flMeta := metaReads(0)
            val flData0 = Wire(UInt(dataBits)); flData0 := dataReads(0)
            for w <- 1 until ways do
              when(capWay === w.U(2)) {
                flTag := tagReads(w)
                flMeta := metaReads(w)
                flData0 := dataReads(w)
              }
            val flStillValid = (0 until ways).map(w => (capWay === w.U(2)) & rdValidWays.bit(w)).reduce(_ | _)
            val flDirty = flMeta.asBits.bit(8)
            val flL1Dirty = flMeta.asBits.bit(7)
            val flL1Owner = flMeta.asBits.bits(6, 5).asUInt
            val flSharers = flMeta.asBits.bits(4, 1)
            val flOwnerBit = (1.U(4) << flL1Owner).asBits.bits(localHarts - 1, 0)
            val flAllSharers = flSharers.bits(localHarts - 1, 0) | flL1Dirty.?(flOwnerBit, 0.B(localHarts))
            val flNeedWb = flDirty | flL1Dirty
            val flHasSharers = flAllSharers =/= 0.B(localHarts)
            val flPa = (0.B(64 - parameter.physicalAddressBits) ## flTag.asBits ## capSet.asBits ## io.bankId.asBits ## 0.B(6)).asUInt
            when(flStillValid) {
              for w <- 0 until ways do
                when(capWay === w.U(2)) { vbFlushClr(w) := (1.U(sets) << capSet).asBits.bits(sets - 1, 0) }
              clearMatchingRes(localHarts, parameter.physicalAddressBits - 1, resValid, resAddr, resInvPulse, flPa)
              when(flNeedWb | flHasSharers) {
                mReq(0).mem.address := flPa
                mReq(0).mem.cacheOperation := 3.U(2)
                mWay(0) := capWay
                mOwnsWay(0) := false.B
                mReleaseOwnsL1(0) := false.B
                mHit(0) := false.B
                mVictimDirty(0) := flNeedWb
                mVictimAddr(0) := flPa
                mDirty(0) := flDirty
                mExclusive(0) := flNeedWb
                mSharers(0) := flSharers
                mL1Dirty(0) := flL1Dirty
                mL1Owner(0) := flL1Owner
                mFault(0) := false.B
                mWriteDone(0) := true.B
                mRespDone(0) := true.B
                mIsPf.foreach(_(0) := false.B)
                mWaitWbRsp(0) := false.B
                mWbRspSeen(0) := false.B
                mNeedCompAck(0) := false.B
                mSendCompAck(0) := false.B
                mSnpInv(0) := false.B
                mProbeNeed(0) := flAllSharers
                mProbeSent(0) := 0.B(localHarts)
                mProbeDone(0) := 0.B(localHarts)
                mProbeInv(0) := true.B
                mProbeAddr(0) := flPa
                mAfterWb(0) := 0.U(3)
                for w <- 0 until wordsPerBeat do
                  mLine(0)(w) := flData0.asBits.bits(w * 64 + 63, w * 64).asUInt
                val flNextMshrState =
                  if lineBeats > 1 then flNeedWb.?(5.U(3), 1.U(3))
                  else flHasSharers.?(1.U(3), 6.U(3))
                mState(0) := flNextMshrState
                mBeat(0) := (flNextMshrState === 5.U(3)).?(1.U(3), 0.U(3))
                st := 2.U(2)
              }.otherwise {
                st := 0.U(2)
              }
            }.otherwise {
              st := 0.U(2)
            }
          }.otherwise {
            when(mState(0) === 0.U(3)) { st := 0.U(2) }
          }
        }
      }
      io.flushDone.get := done & (st === 0.U(2)) & !balancedReduce(active)(_ | _) & (snpState === 0.U(3))

    // Atomic single-point validBits update (eliminates multi-writer clobber between evict, commit, flush, and snoop)
    for w <- 0 until ways do
      validBits(w) := (validBits(w) | vbCommitSet(w)) & ~(vbEvictClr(w) | vbFlushClr(w) | vbCommitClr(w) | vbSnpClr(w))

    io.idle.foreach { idle =>
      val flIdle = flState.map(_ === 0.U(2)).getOrElse(true.B)
      idle := flIdle & !balancedReduce(active)(_ | _) & (snpState === 0.U(3)) & !lkValid & !lkFastStreaming &
        !lkFastCapturing & !victimRdCapture & pfOut.idle
    }

    DitDahA1InterconnectFormal.clusterL2Bank(
      parameter, io, setBits,
      tagRdEn, tagWrEn, metaWrEn, dataRdEn, dataRdAllWays, dataRdWay, dataWrEn, dataWrWay,
      lkValid, lkNeedMshr, lkHitAny, lkVictimWay, lkUseWay, lkReq,
      lkIsPfVal, lkVictimValid, lkDirty, lkL1Dirty, lkSharers,
      mState, mReq, mWay, mOwnsWay, mWaitWbRsp, mFault, mDirty, mReleaseOwnsL1, mHit, mSnpInv, mSendCompAck, mVictimAddr,
      doCommit, cIsRelease, cReleaseOwnsL1, cHit, snpUncancelledWb,
      snpState, snpHit, snpWay, snpReg, snpProbeNeed, rspOutLock, rspOutLockSnp,
      pfPushValid, pfPushAddr, pfPushSrcPage, acceptPf, pfIssueAddr, pfIssueSrcPage,
      selReqIsPf, selReqPfSrcPage, mIsPf, mRespDone, useMshrResp, respMshrIdx
    )
