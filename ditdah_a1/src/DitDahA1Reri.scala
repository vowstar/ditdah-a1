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
  * - 0x010               : valid_summary (RO, bit i+1 == status_i.v)
  * - 0x040 + i*0x40 + 00 : control_i     (else, cece, ces, uecs, sinv, srdp)
  * - 0x040 + i*0x40 + 08 : status_i      (CEC and CECO writable while invalid)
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

    val stV = Seq.fill(nRecords)(RegInit(false.B))
    val stRdip = Seq.fill(nRecords)(RegInit(false.B))
    val stCeco = Seq.fill(nRecords)(RegInit(false.B))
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
    val bankInfo = ((BigInt(1) << 56) | (BigInt(nRecords) << 16)).B(64)
    val validSummary64 = 0.B(63 - nRecords) ## summaryBits.asBits ## 1.B(1)

    val pageTopZero = offBits.bits(11, 10) === 0.B(2)
    val blockIdx = offBits.bits(9, 6)
    val inLow4 = !offBits.bit(5)
    val fieldSel = offBits.bits(4, 3)

    val isHeaderBlock = pageTopZero & (blockIdx === 0.B(4)) & inLow4
    val hitVendor = isHeaderBlock & (fieldSel === 0.B(2))
    val hitBankInfo = isHeaderBlock & (fieldSel === 1.B(2))
    val hitValidSum = isHeaderBlock & (fieldSel === 2.B(2))
    val hdrWord = (hitVendor.?(vendorImpId, 0.B(64))) | (hitBankInfo.?(bankInfo, 0.B(64))) | (hitValidSum.?(validSummary64, 0.B(64)))

    val invalidate = Wire(Vec(nRecords, Bool()))
    val hwLogged = Wire(Vec(nRecords, Bool()))
    val writeHi = upperHalf.?(req.data.asBits.bits(31, 0), req.data.asBits.bits(63, 32))

    val recReadTerms = scala.collection.mutable.ArrayBuffer[Referable[Bits]](hdrWord)

    for i <- 0 until nRecords do
      val ctrlReg = 0.B(56) ## ctrlUes(i).asBits ## 0.B(2) ## ctrlCes(i).asBits ## ctrlCeCntEn(i).asBits ## ctrlLogEn(i).asBits
      val statusReg = ceCount(i).asBits ## 0.B(16) ## stEc(i).asBits ##
        stRdip(i).asBits ## 0.B(1) ## stCeco(i).asBits ## 0.B(5) ##
        0.B(3) ## stAv(i).asBits ## stIv(i).asBits ## 0.B(4) ## stMo(i).asBits ##
        0.B(2) ## stUe(i).asBits ## 0.B(1) ## stCe(i).asBits ## stV(i).asBits
      val infoReg = ueCount(i).asBits ## ceCount(i).asBits ## 0.B(8) ## stSrc(i).asBits ## stEc(i).asBits ## stSyn(i).asBits

      val hitRec = pageTopZero & (blockIdx === (i + 1).B(4)) & inLow4
      val hitCtrl = hitRec & (fieldSel === 0.B(2))
      val hitStatus = hitRec & (fieldSel === 1.B(2))
      val recWord = fieldSel.bit(1).?(
        fieldSel.bit(0).?(infoReg, stAddr(i).asBits),
        fieldSel.bit(0).?(statusReg, ctrlReg)
      )
      recReadTerms += hitRec.?(recWord, 0.B(64))

      val wrCtrlLo = doWrite & hitCtrl & !upperHalf
      when(wrCtrlLo) {
        val w = req.data.asBits
        val cesIn = w.bits(3, 2)
        val uesIn = w.bits(7, 6)
        ctrlLogEn(i) := w.bit(0)
        ctrlCeCntEn(i) := w.bit(1)
        ctrlCes(i) := (cesIn === 3.B(2)).?(0.U(2), cesIn.asUInt)
        ctrlUes(i) := (uesIn === 3.B(2)).?(0.U(2), uesIn.asUInt)
      }

      val wrCtrlHi = doWrite & hitCtrl & (isDword | upperHalf)
      val srdp = wrCtrlHi & writeHi.bit(17)
      val sinv = wrCtrlHi & writeHi.bit(16)
      val clrV = sinv & (stRdip(i) | srdp)
      invalidate(i) := clrV

      val ev = io.errorIn(i)
      val logEvt = ev.valid & ctrlLogEn(i)
      hwLogged(i) := logEvt
      val logCe = logEvt & !ev.uncorrected
      val logUe = logEvt & ev.uncorrected

      val vSurvive = stV(i) & !clrV
      val capturePayload = logEvt & (!vSurvive | (!stUe(i) & ev.uncorrected))
      val sameSeverity = logEvt & (stUe(i) === ev.uncorrected)
      stV(i) := vSurvive | logEvt
      stRdip(i) := logEvt.?(!vSurvive, stRdip(i) | srdp)
      stCe(i) := (vSurvive & stCe(i)) | logCe
      stUe(i) := (vSurvive & stUe(i)) | logUe
      stMo(i) := vSurvive & !capturePayload & (stMo(i) | sameSeverity)
      stAv(i) := capturePayload.?(ev.addrValid, vSurvive & stAv(i))
      stIv(i) := capturePayload | (vSurvive & stIv(i))

      when(capturePayload) {
        stEc(i) := ev.errorCode
        stSrc(i) := ev.sourceId
        stSyn(i) := ev.syndrome
        stAddr(i) := ev.addrValid.?(ev.addr, 0.U(64))
      }.otherwise {
        when(clrV) {
          stEc(i) := 0.U(8)
          stSrc(i) := 0.U(8)
          stSyn(i) := 0.U(8)
          stAddr(i) := 0.U(64)
        }
      }

      when(doWrite & hitStatus & !stV(i) & !logEvt) {
        when(!upperHalf) { stCeco(i) := req.data.asBits.bit(21) }
        when(isDword | upperHalf) { ceCount(i) := writeHi.bits(31, 16).asUInt }
      }
      when(logCe & ctrlCeCntEn(i)) {
        ceCount(i) := (ceCount(i) + 1.U(16)).asBits.bits(15, 0).asUInt
        when(ceCount(i) === 0xffff.U(16)) { stCeco(i) := true.B }
      }
      when(logUe) { ueCount(i) := clrV.?(1.U(16), satInc16(ueCount(i))) }
        .otherwise { when(clrV) { ueCount(i) := 0.U(16) } }

    val readVal64 = orTreeBits(recReadTerms.toSeq, 64).asUInt

    val ceSignal = (0 until nRecords).map(i => ctrlCeCntEn(i).?(stCeco(i), stV(i) & stCe(i)))
    def signal(level: Int): Referable[Bool] = orTreeBool((0 until nRecords).map { i =>
      (ceSignal(i) & (ctrlCes(i) === level.U(2))) | (stV(i) & stUe(i) & (ctrlUes(i) === level.U(2)))
    })
    io.ceIrq := signal(1)
    io.ueRnmi := signal(2)

    val finalReadData = isWord.?(
      (0.B(32) ## upperHalf.?(readVal64.asBits.bits(63, 32), readVal64.asBits.bits(31, 0))).asUInt,
      readVal64
    )

    when(io.memory.response.valid & io.memory.response.ready) { memPending := false.B }
    when(accepted) {
      memPending := true.B
      memResp.data := (permitted & !req.write).?(finalReadData, 0.U(64))
      memResp.fault := !permitted
      memResp.tag := req.tag
      memResp.last := true.B
    }

    DitDahA1RasFormal.reri(
      parameter, io, stV, stCe, stUe, stMo, stAv, stIv, stSyn, stAddr, ctrlCes, ctrlUes,
      ctrlCeCntEn, ceCount, stCeco, stRdip, invalidate, hwLogged
    )
