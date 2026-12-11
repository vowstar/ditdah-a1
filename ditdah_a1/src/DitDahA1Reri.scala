// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1ReriIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  private val nRecords = math.max(1, parameter.reriRecords)
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val memory = Flipped(new MemoryPort(parameter))
  val errorIn = Flipped(Vec(nRecords, new ReriErrorEvent))
  val ceIrq = Aligned(Bool())
  val ueRnmi = Aligned(Bool())
  val validSummary = Aligned(UInt(nRecords))

/** Standard RISC-V RAS Error-Record Register Interface (RERI 1.0) MMIO bank.
  *
  * Register map (12-bit offset from bank base, 64-bit registers, 32/64-bit access):
  * - 0x000               : vendor_imp_id (RO)
  * - 0x008               : bank_info     (RO)
  * - 0x010               : valid_summary (RO, bit i == status_i.v)
  * - 0x040 + i*0x40 + 00 : control_i     (RW: [0] else, [1] cece, [3:2] ces, [5:4] ues)
  * - 0x040 + i*0x40 + 08 : status_i      (RW1C [5:0]: v,ce,ue,mo,av,iv; RO ec/src/counts)
  * - 0x040 + i*0x40 + 10 : addr_i        (RO: captured error address)
  * - 0x040 + i*0x40 + 18 : info_i        (RO: syndrome, errorCode, sourceId, ce/ue counts)
  */
@generator
object DitDahA1Reri extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1ReriIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Reri"

  private def orTreeBits(items: Seq[Referable[Bits]], width: Int)(using Arena, Context, Block, InstanceContext): Referable[Bits] =
    if items.isEmpty then 0.B(width)
    else if items.size == 1 then items.head
    else
      val (left, right) = items.splitAt(items.size / 2)
      orTreeBits(left, width) | orTreeBits(right, width)

  private def orTreeBool(items: Seq[Referable[Bool]])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if items.isEmpty then false.B
    else if items.size == 1 then items.head
    else
      val (left, right) = items.splitAt(items.size / 2)
      orTreeBool(left) | orTreeBool(right)

  private def satInc16(v: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val lo = v.asBits.bits(7, 0).asUInt
    val hi = v.asBits.bits(15, 8).asUInt
    val loAll1 = lo === 0xff.U(8)
    val hiAll1 = hi === 0xff.U(8)
    val loNext = (lo + 1.U(8)).asBits.bits(7, 0)
    val hiInc = (hi + 1.U(8)).asBits.bits(7, 0)
    val hiNext = loAll1.?(hiInc, hi.asBits)
    (loAll1 & hiAll1).?(0xffff.U(16), (hiNext ## loNext).asUInt)

  def architecture(parameter: DitDahA1Parameter) =
    val nRecords = math.max(1, parameter.reriRecords)
    val io = summon[Interface[DitDahA1ReriIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    // Control fields default to logging enabled, CE->IRQ (1), UE->RNMI (2).
    val ctrlLogEn = Seq.fill(nRecords)(RegInit(true.B))
    val ctrlCeCntEn = Seq.fill(nRecords)(RegInit(true.B))
    val ctrlCes = Seq.fill(nRecords)(RegInit(1.U(2)))
    val ctrlUes = Seq.fill(nRecords)(RegInit(2.U(2)))

    // Sticky status fields (W1C by software).
    val stV = Seq.fill(nRecords)(RegInit(false.B))
    val stCe = Seq.fill(nRecords)(RegInit(false.B))
    val stUe = Seq.fill(nRecords)(RegInit(false.B))
    val stMo = Seq.fill(nRecords)(RegInit(false.B))
    val stAv = Seq.fill(nRecords)(RegInit(false.B))
    val stIv = Seq.fill(nRecords)(RegInit(false.B))
    val stEc = Seq.fill(nRecords)(RegInit(0.U(8)))
    val stSrc = Seq.fill(nRecords)(RegInit(0.U(8)))
    val stSyn = Seq.fill(nRecords)(RegInit(0.U(8)))
    val stAddr = Seq.fill(nRecords)(RegInit(0.U(64)))
    val ceCount = Seq.fill(nRecords)(RegInit(0.U(16)))
    val ueCount = Seq.fill(nRecords)(RegInit(0.U(16)))

    val memPending = RegInit(false.B)
    val memResp = Reg(new MemoryResponse)

    val req = io.memory.request.bits
    val accepted = io.memory.request.valid & io.memory.request.ready
    val isWord = (req.size === 2.U(3)) & (req.address.asBits.bits(1, 0) === 0.B(2)) & (!req.write | (req.mask === 15.U(8)))
    val isDword = (req.size === 3.U(3)) & (req.address.asBits.bits(2, 0) === 0.B(3)) & (!req.write | (req.mask === 255.U(8)))
    val permitted = !req.fetch & !req.atomic & (isWord | isDword)
    val offBits = req.address.asBits.bits(11, 0)
    val upperHalf = isWord & offBits.bit(2)
    val doWrite = accepted & permitted & req.write

    io.memory.request.ready := !memPending
    io.memory.response.valid := memPending
    io.memory.response.bits :<= memResp

    val summaryBits = stV.reverse.map[Referable[Bits]](_.asBits).reduce(_ ## _).asUInt
    io.validSummary := summaryBits

    val vendorImpId = BigInt("0000010000010001", 16).B(64)
    val bankInfo = ((BigInt(0x0100) << 32) | (BigInt(nRecords) << 16)).B(64)
    val validSummary64 = if nRecords == 64 then summaryBits.asBits else (0.B(64 - nRecords) ## summaryBits.asBits)

    val pageTopZero = offBits.bits(11, 10) === 0.B(2)
    val blockIdx = offBits.bits(9, 6)
    val inLow4 = !offBits.bit(5)
    val fieldSel = offBits.bits(4, 3)

    val isHeaderBlock = pageTopZero & (blockIdx === 0.B(4)) & inLow4
    val hitVendor = isHeaderBlock & (fieldSel === 0.B(2))
    val hitBankInfo = isHeaderBlock & (fieldSel === 1.B(2))
    val hitValidSum = isHeaderBlock & (fieldSel === 2.B(2))
    val hdrValid = hitVendor | hitBankInfo | hitValidSum
    val hdrWord = (hitVendor.?(vendorImpId, 0.B(64))) | (hitBankInfo.?(bankInfo, 0.B(64))) | (hitValidSum.?(validSummary64, 0.B(64)))

    val w1cV = Wire(Vec(nRecords, Bool()))
    val hwLogged = Wire(Vec(nRecords, Bool()))

    val recReadTerms = scala.collection.mutable.ArrayBuffer[Referable[Bits]](hdrWord)
    val recValidTerms = scala.collection.mutable.ArrayBuffer[Referable[Bool]](hdrValid)

    for i <- 0 until nRecords do
      val ctrlReg = 0.B(58) ## ctrlUes(i).asBits ## ctrlCes(i).asBits ## ctrlCeCntEn(i).asBits ## ctrlLogEn(i).asBits
      val statusReg = ueCount(i).asBits ## ceCount(i).asBits ## 0.B(8) ## stSrc(i).asBits ## stEc(i).asBits ##
        0.B(2) ## stIv(i).asBits ## stAv(i).asBits ## stMo(i).asBits ## stUe(i).asBits ## stCe(i).asBits ## stV(i).asBits
      val infoReg = ueCount(i).asBits ## ceCount(i).asBits ## 0.B(8) ## stSrc(i).asBits ## stEc(i).asBits ## stSyn(i).asBits

      val hitRec = pageTopZero & (blockIdx === (i + 1).B(4)) & inLow4
      val hitCtrl = hitRec & (fieldSel === 0.B(2))
      val hitStatus = hitRec & (fieldSel === 1.B(2))
      val recWord = fieldSel.bit(1).?(
        fieldSel.bit(0).?(infoReg, stAddr(i).asBits),
        fieldSel.bit(0).?(statusReg, ctrlReg)
      )
      recValidTerms += hitRec
      recReadTerms += hitRec.?(recWord, 0.B(64))

      val wrCtrlLo = doWrite & hitCtrl & !upperHalf
      when(wrCtrlLo) {
        val w = req.data.asBits
        val cesIn = w.bits(3, 2)
        val uesIn = w.bits(5, 4)
        ctrlLogEn(i) := w.bit(0)
        ctrlCeCntEn(i) := w.bit(1)
        ctrlCes(i) := (cesIn === 3.B(2)).?(0.U(2), cesIn.asUInt)
        ctrlUes(i) := (uesIn === 3.B(2)).?(0.U(2), uesIn.asUInt)
      }

      val wrStatusLo = doWrite & hitStatus & !upperHalf
      val wMask = wrStatusLo.?(req.data.asBits.bits(5, 0), 0.B(6))
      val clrV = wMask.bit(0)
      w1cV(i) := clrV

      val ev = io.errorIn(i)
      val logEvt = ev.valid & ctrlLogEn(i)
      hwLogged(i) := logEvt
      val logCe = logEvt & !ev.uncorrected
      val logUe = logEvt & ev.uncorrected

      // Clearing status_i.v clears all sticky record fields before evaluating a simultaneous HW event.
      val vSurvive = stV(i) & !clrV
      val ceSurvive = stCe(i) & !(wMask.bit(1) | clrV)
      val ueSurvive = stUe(i) & !(wMask.bit(2) | clrV)
      val moSurvive = stMo(i) & !(wMask.bit(3) | clrV)
      val avSurvive = stAv(i) & !(wMask.bit(4) | clrV)
      val ivSurvive = stIv(i) & !(wMask.bit(5) | clrV)
      val capturePayload = logEvt & (!vSurvive | (!ueSurvive & ev.uncorrected))

      val nextV = vSurvive | logEvt
      val nextCe = ceSurvive | logCe
      val nextUe = ueSurvive | logUe
      val nextMo = moSurvive | (logEvt & vSurvive)
      val nextAv = avSurvive | (capturePayload & ev.addrValid)
      val nextIv = ivSurvive | capturePayload

      stV(i) := nextV
      stCe(i) := nextCe
      stUe(i) := nextUe
      stMo(i) := nextMo
      stAv(i) := nextAv
      stIv(i) := nextIv

      when(capturePayload) {
        stEc(i) := ev.errorCode
        stSrc(i) := ev.sourceId
        stSyn(i) := ev.syndrome
        when(ev.addrValid) { stAddr(i) := ev.addr }
          .otherwise { when(clrV) { stAddr(i) := 0.U(64) } }
      }.otherwise {
        when(clrV) {
          stEc(i) := 0.U(8)
          stSrc(i) := 0.U(8)
          stSyn(i) := 0.U(8)
          stAddr(i) := 0.U(64)
        }
      }

      val ceSat = satInc16(ceCount(i))
      val ueSat = satInc16(ueCount(i))
      val clearCeCnt = wMask.bit(0) | wMask.bit(1)
      val clearUeCnt = wMask.bit(0) | wMask.bit(2)
      when(logCe & ctrlCeCntEn(i)) { ceCount(i) := clearCeCnt.?(1.U(16), ceSat) }
        .otherwise { when(clearCeCnt) { ceCount(i) := 0.U(16) } }
      when(logUe) { ueCount(i) := clearUeCnt.?(1.U(16), ueSat) }
        .otherwise { when(clearUeCnt) { ueCount(i) := 0.U(16) } }

    val addrValid = orTreeBool(recValidTerms.toSeq)
    val readVal64 = orTreeBits(recReadTerms.toSeq, 64).asUInt

    val recCeIrqs = (0 until nRecords).map(i => stV(i) & ((stCe(i) & (ctrlCes(i) === 1.U(2))) | (stUe(i) & (ctrlUes(i) === 1.U(2)))))
    val recUeRnmis = (0 until nRecords).map(i => stV(i) & ((stUe(i) & (ctrlUes(i) === 2.U(2))) | (stCe(i) & (ctrlCes(i) === 2.U(2)))))
    io.ceIrq := orTreeBool(recCeIrqs)
    io.ueRnmi := orTreeBool(recUeRnmis)

    val finalReadData = isWord.?(
      (0.B(32) ## upperHalf.?(readVal64.asBits.bits(63, 32), readVal64.asBits.bits(31, 0))).asUInt,
      readVal64
    )

    when(io.memory.response.valid & io.memory.response.ready) { memPending := false.B }
    when(accepted) {
      memPending := true.B
      memResp.data := (permitted & addrValid & !req.write).?(finalReadData, 0.U(64))
      memResp.fault := !(permitted & addrValid)
      memResp.tag := req.tag
      memResp.last := true.B
    }

    DitDahA1RasFormal.reri(
      parameter, io, stV, stCe, stUe, stMo, stAv, stIv, stSyn, stAddr, ctrlCes, ctrlUes, w1cV, hwLogged
    )
