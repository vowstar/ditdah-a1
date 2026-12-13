// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1TriggersIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val csr = Flipped(new TriggerCsrPort)
  val priv = Flipped(UInt(2))
  val virt = Flipped(Bool())
  val dataPriv = Flipped(UInt(2))
  val dataVirt = Flipped(Bool())
  val checkExecValid = Flipped(Bool())
  val checkExecHalfword = Flipped(Bool())
  val checkMemValid = Flipped(Bool())
  val checkPc = Flipped(UInt(64))
  val checkLoad = Flipped(Bool())
  val checkStore = Flipped(Bool())
  val checkAddr = Flipped(UInt(64))
  val checkSize = Flipped(UInt(3))
  val matchFire = Aligned(Bool())
  val matchDebug = Aligned(Bool())
  val matchTval = Aligned(UInt(64))
  val matchGva = Aligned(Bool())
  val matchMask = Aligned(UInt(parameter.triggerCount))
  val anyActive = Aligned(Bool())
  val commitTriggerFire = Flipped(Bool())
  val commitTriggerMask = Flipped(UInt(parameter.triggerCount))
  val commitRetire = Flipped(Bool())
  val commitTrap = Flipped(Bool())
  val commitTrapCause = Flipped(UInt(64))
  val postTriggerDebug = Aligned(Bool())
  val icountFlush = Aligned(Bool())

@generator
object DitDahA1Triggers extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1TriggersIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Triggers"
  def architecture(parameter: DitDahA1Parameter) =
    val n = parameter.triggerCount
    require(n > 0 && (n & (n - 1)) == 0, "DitDahA1Triggers requires power-of-two triggerCount > 0")
    val io = summon[Interface[DitDahA1TriggersIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val idxBits = math.max(1, 32 - Integer.numberOfLeadingZeros(n - 1))
    val selection = Option.when(n > 1)(RegInit(0.U(idxBits)))
    val tselect = selection.getOrElse(0.U(1))
    val tType = Seq.fill(n)(RegInit(15.U(4)))
    val tDmode = Seq.fill(n)(RegInit(false.B))
    val tHit = Seq.fill(n)(RegInit(false.B))
    val tAction = Seq.fill(n)(RegInit(false.B))
    val tChain = Seq.fill(n)(RegInit(false.B))
    val tMatch = Seq.fill(n)(RegInit(0.U(2)))
    val tSize = Seq.fill(n)(RegInit(0.U(3)))
    val tPriv = Seq.fill(n)(RegInit(0.U(5)))
    val tAccess = Seq.fill(n)(RegInit(0.U(3)))
    val tCount = Seq.fill(n)(RegInit(0.U(14)))
    val tPending = Seq.fill(n)(RegInit(false.B))
    val tTrapPending = Seq.fill(n)(RegInit(false.B))
    val tdata2 = Seq.fill(n)(RegInit(0.U(64)))
    val napotMask = Seq.fill(n)(RegInit(BigInt("fffffffffffffffe", 16).U(64)))
    val tMselect = Seq.fill(n)(RegInit(false.B))
    val tMvalue = Seq.fill(n)(RegInit(0.U(13)))
    val tSselect = Seq.fill(n)(RegInit(false.B))
    val tSvalue = Seq.fill(n)(RegInit(0.U(32)))
    val regCtxMatch = Seq.fill(n)(RegInit(true.B))
    val regAnyActive = RegInit(false.B)

    val mte = RegInit(false.B)
    val mpte = RegInit(false.B)
    val mcontext = RegInit(0.U(13))
    val scontext = RegInit(0.U(32))

    val rAddr = io.csr.readAddress
    val wAddr = io.csr.writeAddress
    val wData = io.csr.writeData
    val wBits = wData.asBits
    val csrWrite = io.csr.write
    val debugMode = io.csr.debugMode

    val privMaskVal =
      (if parameter.enableHypervisorMode then 24 else 0) |
      4 |
      (if parameter.enableSupervisorMode then 2 else 0) |
      (if parameter.enableUserMode then 1 else 0)
    val privMask = privMaskVal.B(5)

    // CSR read decoding
    val csrHit = Wire(Bool())
    val csrReadData = Wire(UInt(64))
    csrHit := false.B
    csrReadData := 0.U(64)

    def formatTdata1(i: Int)(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      val ty = tType(i)
      val dm = tDmode(i).asBits
      val ht = tHit(i).asBits
      val ac = 0.B(3) ## tAction(i).asBits
      val ac6 = 0.B(5) ## tAction(i).asBits
      val ch = (if i == n - 1 then false.B else tChain(i)).asBits
      val mt = 0.B(2) ## tMatch(i).asBits
      val sz = tSize(i).asBits
      val pv = tPriv(i).asBits
      val acc = tAccess(i).asBits
      val mc = 2.B(4) ## dm ## 63.B(6) ## 0.B(30) ## 0.B(1) ## sz.bit(2).asBits ## ht ## 0.B(2) ##
        sz.bits(1, 0) ## ac ## ch ## mt ## pv.bit(2).asBits ## 0.B(1) ## pv.bit(1).asBits ## pv.bit(0).asBits ## acc
      val mc6 = 6.B(4) ## dm ## 0.B(34) ## pv.bits(4, 3) ## ht ##
        0.B(2) ## 0.B(1) ## sz ## ac ## ch ## mt ## pv.bit(2).asBits ## 0.B(1) ## pv.bit(1).asBits ## pv.bit(0).asBits ## acc
      val ic = 3.B(4) ## dm ## 0.B(32) ## pv.bit(4).asBits ## pv.bit(3).asBits ## ht ## tCount(i).asBits ##
        pv.bit(2).asBits ## tPending(i).asBits ## pv.bit(1).asBits ## pv.bit(0).asBits ## ac6
      val ie = ty.asBits ## dm ## ht ## 0.B(45) ## pv.bit(4).asBits ## pv.bit(3).asBits ## 0.B(1) ##
        pv.bit(2).asBits ## 0.B(1) ## pv.bit(1).asBits ## pv.bit(0).asBits ## ac6
      val dis = 15.B(4) ## dm ## 0.B(59)
      val out = Wire(UInt(64))
      out := dis.asUInt
      when(ty === 2.U(4)) { out := mc.asUInt }
      when(ty === 6.U(4)) { out := mc6.asUInt }
      when(ty === 3.U(4)) { out := ic.asUInt }
      when((ty === 4.U(4)) | (ty === 5.U(4))) { out := ie.asUInt }
      out

    val selTdata1 = Wire(UInt(64))
    val selTdata2 = Wire(UInt(64))
    val selTdata3 = Wire(UInt(64))
    selTdata1 := 0.U(64)
    selTdata2 := 0.U(64)
    selTdata3 := 0.U(64)
    for i <- 0 until n do
      when(tselect === i.U(idxBits)) {
        selTdata1 := formatTdata1(i)
        selTdata2 := tdata2(i)
        selTdata3 := (tMvalue(i).asBits ## tMselect(i).asBits ## 0.B(16) ## tSvalue(i).asBits ## 0.B(1) ## tSselect(i).asBits).asUInt
      }

    when(rAddr === 0x7a0.U(12)) { csrHit := true.B; csrReadData := (0.B(64 - idxBits) ## tselect.asBits).asUInt }
    when(rAddr === 0x7a1.U(12)) { csrHit := true.B; csrReadData := selTdata1 }
    when(rAddr === 0x7a2.U(12)) { csrHit := true.B; csrReadData := selTdata2 }
    when(rAddr === 0x7a3.U(12)) { csrHit := true.B; csrReadData := selTdata3 }
    when(rAddr === 0x7a4.U(12)) { csrHit := true.B; csrReadData := 0x0100807cL.U(64) }
    when(rAddr === 0x7a5.U(12)) { csrHit := true.B; csrReadData := (0.B(56) ## mpte.asBits ## 0.B(3) ## mte.asBits ## 0.B(3)).asUInt }
    when(rAddr === 0x7a8.U(12)) { csrHit := true.B; csrReadData := (0.B(51) ## mcontext.asBits).asUInt }
    if parameter.enableSupervisorMode then
      when(rAddr === 0x5a8.U(12)) { csrHit := true.B; csrReadData := (0.B(32) ## scontext.asBits).asUInt }
    if parameter.enableHypervisorMode then
      when(rAddr === 0x6a8.U(12)) { csrHit := true.B; csrReadData := (0.B(51) ## mcontext.asBits).asUInt }

    io.csr.csrHit := csrHit
    io.csr.csrReadData := csrReadData

    // Privilege and context matching helpers
    def matchPriv(priv: Referable[UInt], virt: Referable[Bool], pv: Referable[Bits]): Referable[Bool] =
      if parameter.enableHypervisorMode then
        virt.?((priv === 1.U(2)).?(pv.bit(4), pv.bit(3)),
          (priv === 3.U(2)).?(pv.bit(2), (priv === 1.U(2)).?(pv.bit(1), pv.bit(0))))
      else
        (priv === 3.U(2)).?(pv.bit(2), (priv === 1.U(2)).?(pv.bit(1), pv.bit(0)))

    val execPrivMatch = (0 until n).map(i => !debugMode & matchPriv(io.priv, io.virt, tPriv(i).asBits))
    val memPrivMatch = (0 until n).map(i => !debugMode & matchPriv(io.dataPriv, io.dataVirt, tPriv(i).asBits))
    val mModeNow = (io.priv === 3.U(2)) & !io.virt
    val actionAllowedNow = (0 until n).map(i => tAction(i) | !mModeNow | mte)
    val trapDestM = (io.csr.trapDestPriv === 3.U(2)) & !io.csr.trapDestVirt

    // Shallow 6-level binary tree comparator sharing diff = a ^ b across eq, napot, lt, and ge = !lt.
    def compareAddr(addr: Referable[UInt], i: Int)(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      val a = addr.asBits
      val b = tdata2(i).asBits
      val diff = a ^ b
      def merge(eqs: Seq[Referable[Bool]], lts: Seq[Referable[Bool]]): (Referable[Bool], Referable[Bool]) =
        if eqs.size == 1 then (eqs.head, lts.head)
        else
          val next = (0 until eqs.size by 2).map { j =>
            val hiEq = eqs(j + 1); val hiLt = lts(j + 1)
            val loEq = eqs(j); val loLt = lts(j)
            (hiEq & loEq, hiLt | (hiEq & loLt))
          }
          merge(next.map(_._1), next.map(_._2))
      val eq1 = (0 until 64).map(k => !diff.bit(k))
      val lt1 = (0 until 64).map(k => !a.bit(k) & b.bit(k))
      val (eq, lt) = merge(eq1, lt1)
      val ge = !lt
      val napot = (diff & napotMask(i).asBits) === 0.B(64)
      (tMatch(i) === 0.U(2)).?(eq, (tMatch(i) === 1.U(2)).?(napot, (tMatch(i) === 2.U(2)).?(ge, lt)))

    // Sdtrig size encoding: 1=8b, 2=16b, 3=32b, 5=64b.
    val sizeCode = (io.checkSize === 3.U(3)).?(5.U(3), (io.checkSize + 1.U(3)).asBits.bits(2, 0).asUInt)
    val isMc = (0 until n).map(i => (tType(i) === 2.U(4)) | (tType(i) === 6.U(4)))
    val rawChain = (0 until n).map(i => if i == n - 1 then false.B else isMc(i) & tChain(i))
    val isChain = (0 until n).map { i =>
      if i == n - 1 then false.B
      else rawChain(i) & isMc(i + 1) & (tDmode(i) === tDmode(i + 1))
    }

    val execHit = (0 until n).map { i =>
      val execSizeOk = (tSize(i) === 0.U(3)) | ((tSize(i) === 2.U(3)) & io.checkExecHalfword) |
        ((tSize(i) === 3.U(3)) & !io.checkExecHalfword)
      io.checkExecValid & isMc(i) & tAccess(i).asBits.bit(2) & execSizeOk & execPrivMatch(i) & regCtxMatch(i) & compareAddr(io.checkPc, i)
    }
    val memHit = (0 until n).map { i =>
      val sizeOk = (tSize(i) === 0.U(3)) | (tSize(i) === sizeCode)
      val rwOk = (io.checkLoad & tAccess(i).asBits.bit(0)) | (io.checkStore & tAccess(i).asBits.bit(1))
      io.checkMemValid & isMc(i) & rwOk & sizeOk & memPrivMatch(i) & regCtxMatch(i) & compareAddr(io.checkAddr, i)
    }
    val rawMatch = (0 until n).map(i => execHit(i) | memHit(i))

    def chainSuffix(k: Int, target: Int)(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      if k >= target then true.B
      else (k until target).map(isChain).reduce(_ & _)

    val chainOk = (0 until n).map { i =>
      if i == 0 then true.B
      else (0 until i).map(k => !chainSuffix(k, i) | rawMatch(k)).reduce(_ & _)
    }
    val chainExec = (0 until n).map { i =>
      if i == 0 then false.B
      else (0 until i).map(k => chainSuffix(k, i) & execHit(k)).reduce(_ | _)
    }
    val chainMem = (0 until n).map { i =>
      if i == 0 then false.B
      else (0 until i).map(k => chainSuffix(k, i) & memHit(k)).reduce(_ | _)
    }

    val mcFires = (0 until n).map(i => rawMatch(i) & chainOk(i) & !isChain(i) & actionAllowedNow(i))
    val pendingFires = (0 until n).map { i =>
      val countReady = tPending(i) & execPrivMatch(i) & regCtxMatch(i)
      io.checkExecValid & !debugMode & actionAllowedNow(i) & (countReady | tTrapPending(i))
    }
    val anyFires = (0 until n).map(i => mcFires(i) | pendingFires(i))
    val hitBit = (0 until n).map { i =>
      pendingFires(i) | (i until n).map(j => chainSuffix(i, j) & mcFires(j)).reduce(_ | _)
    }
    val anyDebugFire = (0 until n).map(i => anyFires(i) & tAction(i)).reduce(_ | _)
    val matchFire = anyFires.reduce(_ | _)

    val anySelectedExec = (0 until n).map { i =>
      val sel = mcFires(i) & (!anyDebugFire | tAction(i))
      sel & (execHit(i) | chainExec(i))
    }.reduce(_ | _)
    val anySelectedMem = (0 until n).map { i =>
      val sel = mcFires(i) & (!anyDebugFire | tAction(i))
      sel & (memHit(i) | chainMem(i))
    }.reduce(_ | _)
    val anySelectedPend = (0 until n).map(i => pendingFires(i) & (!anyDebugFire | tAction(i))).reduce(_ | _)

    io.matchFire := matchFire
    io.matchDebug := anyDebugFire
    io.matchTval := anySelectedExec.?(io.checkPc, anySelectedMem.?(io.checkAddr, anySelectedPend.?(0.U(64), io.checkPc)))
    io.matchGva := anySelectedExec.?(io.virt, anySelectedMem.?(io.dataVirt, false.B))
    io.matchMask := (0 until n).reverse.map[Referable[Bits]](i => hitBit(i).asBits).reduce(_ ## _).asUInt
    io.anyActive := regAnyActive & !debugMode

    // Post-commit triggers: icount, itrigger, etrigger (match pre-trap priv/virt per Sdtrig 1.0)
    val causeIsIrq = io.commitTrapCause.asBits.bit(63)
    val causeLow = io.commitTrapCause.asBits.bits(62, 6) === 0.B(57)
    val causeCode = io.commitTrapCause.asBits.bits(5, 0).asUInt
    val icountDec = (0 until n).map { i =>
      (io.commitRetire | io.commitTrap) & !debugMode & (tType(i) === 3.U(4)) &
        execPrivMatch(i) & regCtxMatch(i) & actionAllowedNow(i) & (tCount(i) =/= 0.U(14))
    }
    val icountFireNow = (0 until n).map(i => icountDec(i) & (tCount(i) === 1.U(14)))
    val itriggerFireNow = (0 until n).map { i =>
      val bitHit = (tdata2(i) >> causeCode).asBits.bit(0)
      io.commitTrap & causeIsIrq & causeLow & !debugMode & (tType(i) === 4.U(4)) & execPrivMatch(i) & regCtxMatch(i) & bitHit
    }
    val etriggerFireNow = (0 until n).map { i =>
      val bitHit = (tdata2(i) >> causeCode).asBits.bit(0)
      io.commitTrap & !causeIsIrq & causeLow & !io.commitTriggerFire & !debugMode &
        (tType(i) === 5.U(4)) & execPrivMatch(i) & regCtxMatch(i) & bitHit
    }
    val postDebug = (0 until n).map { i =>
      (itriggerFireNow(i) | etriggerFireNow(i)) & tAction(i)
    }.reduce(_ | _)
    io.postTriggerDebug := postDebug
    io.icountFlush := icountFireNow.reduce(_ | _)

    // Kogge-Stone 6-level prefix-OR computes ~(w ^ (w + 1)) for NAPOT matching.
    def computeNapotMask(bits: Referable[Bits])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      val inv = ~bits
      val s1 = inv | (inv.bits(62, 0) ## 0.B(1))
      val s2 = s1 | (s1.bits(61, 0) ## 0.B(2))
      val s4 = s2 | (s2.bits(59, 0) ## 0.B(4))
      val s8 = s4 | (s4.bits(55, 0) ## 0.B(8))
      val s16 = s8 | (s8.bits(47, 0) ## 0.B(16))
      val s32 = s16 | (s16.bits(31, 0) ## 0.B(32))
      (s32.bits(62, 0) ## 0.B(1)).asUInt

    // Next-state computation for zero-lag pre-registered ctxMatch and anyActive
    val writeMctx = csrWrite & ((wAddr === 0x7a8.U(12)) | (parameter.enableHypervisorMode.B & (wAddr === 0x6a8.U(12))))
    val writeSctx = parameter.enableSupervisorMode.B & csrWrite & (wAddr === 0x5a8.U(12))
    val nextMcontext = writeMctx.?(wBits.bits(12, 0).asUInt, mcontext)
    val nextScontext = writeSctx.?(wBits.bits(31, 0).asUInt, scontext)

    when(io.csr.mTrap) {
      mpte := mte
      mte := false.B
    }
    when(io.csr.mret) {
      mte := mpte
    }
    selection.foreach { index =>
      when(csrWrite & (wAddr === 0x7a0.U(12)) & (wBits.bits(63, idxBits) === 0.B(64 - idxBits))) {
        index := wBits.bits(idxBits - 1, 0).asUInt
      }
    }
    when(csrWrite & (wAddr === 0x7a5.U(12))) {
      mte := wBits.bit(3)
      mpte := wBits.bit(7)
    }
    when(writeMctx) { mcontext := wBits.bits(12, 0).asUInt }
    if parameter.enableSupervisorMode then
      when(writeSctx) { scontext := wBits.bits(31, 0).asUInt }

    val reqType = wBits.bits(63, 60).asUInt
    val supportedType = (reqType === 2.U(4)) | (reqType === 3.U(4)) |
      (reqType === 4.U(4)) | (reqType === 5.U(4)) | (reqType === 6.U(4)) | (reqType === 15.U(4))
    val parsedType = supportedType.?(reqType, 15.U(4))
    val parsedMc = (parsedType === 2.U(4)) | (parsedType === 6.U(4))
    val parsedDmode = debugMode & wBits.bit(59)
    val nextSlotActive = Array.ofDim[Referable[Bool]](n)
    val nextSlotPending = Array.ofDim[Referable[Bool]](n)

    for i <- 0 until n do
      val sel = tselect === i.U(idxBits)
      val canWrite = sel & (debugMode | !tDmode(i))
      val writeT1 = csrWrite & (wAddr === 0x7a1.U(12)) & canWrite & (debugMode | !wBits.bit(59))
      val writeT2 = csrWrite & (wAddr === 0x7a2.U(12)) & canWrite
      val writeT3 = csrWrite & (wAddr === 0x7a3.U(12)) & canWrite

      val nextTy = writeT1.?(parsedType, tType(i))
      val mcAct = (wBits.bits(15, 12) === 1.B(4)) & parsedDmode & parameter.enableJtag.B
      val mcMatchRaw = wBits.bits(10, 7).asUInt
      val mcMatch = (mcMatchRaw <= 3.U(4)).?(mcMatchRaw.asBits.bits(1, 0).asUInt, 0.U(2))
      val mcChain = if i == n - 1 then false.B else wBits.bit(11) & isMc(i + 1) & (parsedDmode === tDmode(i + 1))

      val rawSz2 = (wBits.bits(22, 21) ## wBits.bits(17, 16)).asUInt
      val sz2Ok = (rawSz2 === 0.U(4)) | (rawSz2 === 1.U(4)) | (rawSz2 === 2.U(4)) | (rawSz2 === 3.U(4)) | (rawSz2 === 5.U(4))
      val rawSz6 = wBits.bits(19, 16).asUInt
      val sz6Ok = (rawSz6 === 0.U(4)) | (rawSz6 === 1.U(4)) | (rawSz6 === 2.U(4)) | (rawSz6 === 3.U(4)) | (rawSz6 === 5.U(4))

      val priv2 = ((0.B(2) ## wBits.bit(6).asBits ## wBits.bit(4).asBits ## wBits.bit(3).asBits) & privMask).asUInt
      val priv6 = ((wBits.bits(24, 23) ## wBits.bit(6).asBits ## wBits.bits(4, 3)) & privMask).asUInt
      val priv3 = ((wBits.bit(26).asBits ## wBits.bit(25).asBits ## wBits.bit(9).asBits ## wBits.bit(7).asBits ## wBits.bit(6).asBits) & privMask).asUInt
      val priv45 = ((wBits.bit(12).asBits ## wBits.bit(11).asBits ## wBits.bit(9).asBits ## wBits.bit(7).asBits ## wBits.bit(6).asBits) & privMask).asUInt

      val wrPriv = (parsedType === 2.U(4)).?(priv2, (parsedType === 6.U(4)).?(priv6,
        (parsedType === 3.U(4)).?(priv3, ((parsedType === 4.U(4)) | (parsedType === 5.U(4))).?(priv45, 0.U(5)))))
      val wrAcc = parsedMc.?(wBits.bits(2, 0).asUInt, 0.U(3))
      val wrCnt = (parsedType === 3.U(4)).?(wBits.bits(23, 10).asUInt, 0.U(14))
      val wrPend = (parsedType === 3.U(4)) & wBits.bit(8)

      val decCnt = (tCount(i) - 1.U(14)).asBits.bits(13, 0).asUInt
      val rtCnt = icountDec(i).?(decCnt, tCount(i))
      val nextCnt = writeT1.?(wrCnt, rtCnt)

      val clrPend = io.commitTriggerFire & io.commitTriggerMask.asBits.bit(i)
      val nextPend = writeT1.?(wrPend, (tPending(i) & !clrPend) | icountFireNow(i))
      // Trap triggers already matched the originating context. M-mode trap entry clears mte.
      val setIePend = (itriggerFireNow(i) | etriggerFireNow(i)) & !tAction(i) & !trapDestM
      val nextTrapPend = !writeT1 & ((tTrapPending(i) & !clrPend) | setIePend)
      nextSlotPending(i) = nextPend | nextTrapPend

      val nextPriv = writeT1.?(wrPriv, tPriv(i))
      val nextAcc = writeT1.?(wrAcc, tAccess(i))
      val nextData2 = writeT2.?(wData, tdata2(i))

      val nextMsel = writeT3.?(wBits.bit(50), tMselect(i))
      val nextMval = writeT3.?(wBits.bits(63, 51).asUInt, tMvalue(i))
      val nextSsel = if parameter.enableSupervisorMode then writeT3.?(wBits.bits(1, 0) === 1.B(2), tSselect(i)) else false.B
      val nextSval = if parameter.enableSupervisorMode then writeT3.?(wBits.bits(33, 2).asUInt, tSvalue(i)) else 0.U(32)

      regCtxMatch(i) := (!nextMsel | (nextMcontext === nextMval)) &
        (if parameter.enableSupervisorMode then (!nextSsel | (nextScontext === nextSval)) else true.B)

      val armedMc = ((nextTy === 2.U(4)) | (nextTy === 6.U(4))) & (nextAcc =/= 0.U(3)) & (nextPriv =/= 0.U(5))
      val armedIc = (nextTy === 3.U(4)) & ((nextCnt =/= 0.U(14)) | nextPend) & (nextPriv =/= 0.U(5))
      val armedIe = ((nextTy === 4.U(4)) | (nextTy === 5.U(4))) & ((nextData2 =/= 0.U(64)) | nextTrapPend) & (nextPriv =/= 0.U(5))
      nextSlotActive(i) = armedMc | armedIc | armedIe

      // Runtime state updates
      when(io.commitTriggerFire & io.commitTriggerMask.asBits.bit(i)) { tHit(i) := true.B }
      when((itriggerFireNow(i) | etriggerFireNow(i)) & tAction(i)) { tHit(i) := true.B }
      tCount(i) := nextCnt
      tPending(i) := nextPend
      tTrapPending(i) := nextTrapPend

      // CSR writes
      when(writeT1) {
        if i > 0 then
          when(!parsedMc | (tDmode(i - 1) =/= parsedDmode)) { tChain(i - 1) := false.B }
        tType(i) := parsedType
        tDmode(i) := parsedDmode
        tHit(i) := false.B
        tAction(i) := false.B
        tChain(i) := false.B
        tMatch(i) := 0.U(2)
        tSize(i) := 0.U(3)
        tPriv(i) := wrPriv
        tAccess(i) := wrAcc

        when(parsedType === 2.U(4)) {
          tHit(i) := wBits.bit(20)
          tSize(i) := sz2Ok.?(rawSz2.asBits.bits(2, 0).asUInt, 0.U(3))
          tAction(i) := mcAct
          tChain(i) := mcChain
          tMatch(i) := mcMatch
        }
        when(parsedType === 6.U(4)) {
          tHit(i) := wBits.bit(22)
          tSize(i) := sz6Ok.?(rawSz6.asBits.bits(2, 0).asUInt, 0.U(3))
          tAction(i) := mcAct
          tChain(i) := mcChain
          tMatch(i) := mcMatch
        }
        when(parsedType === 3.U(4)) {
          tHit(i) := wBits.bit(24)
          tAction(i) := (wBits.bits(5, 0) === 1.B(6)) & parsedDmode & parameter.enableJtag.B
        }
        when((parsedType === 4.U(4)) | (parsedType === 5.U(4))) {
          tHit(i) := wBits.bit(58)
          tAction(i) := (wBits.bits(5, 0) === 1.B(6)) & parsedDmode & parameter.enableJtag.B
        }
      }
      when(writeT2) {
        tdata2(i) := wData
        napotMask(i) := computeNapotMask(wBits)
      }
      when(writeT3) {
        tMvalue(i) := nextMval
        tMselect(i) := nextMsel
        tSvalue(i) := nextSval
        tSselect(i) := nextSsel
      }

    regAnyActive := nextSlotActive.toSeq.reduce(_ | _)

    DitDahA1DebugFormal.triggers(
      parameter, io, tselect, tType, tDmode, tAction, tChain, tMatch, tPriv, tAccess,
      (0 until n).map(i => tPending(i) | tTrapPending(i)), tdata2, tMselect, tMvalue, tSselect, tSvalue, mcontext, scontext, regCtxMatch,
      mte, rawChain, isChain, rawMatch, mcFires, icountFireNow, etriggerFireNow,
      trapDestM, nextSlotPending.toSeq
    )

/** Backend glue helpers for hardware triggers and RISC-V Trace Ingress output. */
object DitDahA1BackendDebug:
  def connectTriggers(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1BackendIO],
    csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
    triggers: Option[Instance[DitDahA1TriggersIO, DitDahA1UnitProbe]],
    debugging: Referable[Bool],
    resultValid: Referable[Bool],
    resultPacket: Referable[ResultPacket],
    trigChecked: Option[Reg[Bool]],
    trigFireReg: Option[Reg[Bool]]
  )(using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool]) =
    // After entry the live cause can change as the backend clears pending requests.
    io.debug.foreach { debug =>
      when(debugging) { debug.haltedByReq := csr.io.debug.get.haltedByReq }
    }
    triggers.foreach { t =>
      t.io.clock := io.clock
      t.io.reset := io.reset
      t.io.csr :<>= csr.io.triggerCsr.get
      t.io.priv := csr.io.privilege
      t.io.virt := csr.io.virtualMode.getOrElse(false.B)
      t.io.dataPriv := csr.io.dataPrivilege
      t.io.dataVirt := csr.io.dataVirtualMode.getOrElse(false.B)
      t.io.checkExecValid := resultValid & !debugging
      t.io.checkMemValid := resultValid & !debugging & !resultPacket.instruction.fault
      t.io.checkPc := resultPacket.instruction.pc
      t.io.checkLoad := resultPacket.load
      t.io.checkStore := resultPacket.store
      t.io.checkAddr := resultPacket.address
      t.io.checkSize := resultPacket.memorySize
    }
    val triggersActive = triggers.map(_.io.anyActive).getOrElse(false.B)
    val trigHold = if parameter.triggerCount > 0 then resultValid & triggersActive & !trigChecked.get else false.B
    val resultTrigFire = if parameter.triggerCount > 0 then trigChecked.get & trigFireReg.get else false.B
    (triggersActive, trigHold, resultTrigFire,
      triggers.map(_.io.postTriggerDebug).getOrElse(false.B),
      triggers.map(_.io.icountFlush).getOrElse(false.B))

  def updateTriggerPipe(
    triggers: Option[Instance[DitDahA1TriggersIO, DitDahA1UnitProbe]],
    resultValid: Referable[Bool],
    trigHold: Referable[Bool],
    trigChecked: Option[Reg[Bool]],
    trigFireReg: Option[Reg[Bool]],
    trigDebugReg: Option[Reg[Bool]],
    trigTvalReg: Option[Reg[UInt]],
    trigMaskReg: Option[Reg[UInt]],
    trigGvaReg: Option[Reg[Bool]],
    resultAdvance: Referable[Bool],
    redirect: Referable[Bool],
    lateRedirect: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext): Unit =
    triggers.foreach { t =>
      when(trigHold & !redirect & !lateRedirect) {
        trigChecked.get := true.B
        trigFireReg.get := t.io.matchFire
        trigDebugReg.get := t.io.matchDebug
        trigTvalReg.get := t.io.matchTval
        trigMaskReg.get := t.io.matchMask
        trigGvaReg.foreach(_ := t.io.matchGva)
      }
      when(resultAdvance | redirect | lateRedirect | !resultValid) {
        trigChecked.get := false.B
        trigFireReg.get := false.B
      }
    }

  def applyTriggerResult(
    parameter: DitDahA1Parameter,
    resultValid: Referable[Bool],
    resultTrigFire: Referable[Bool],
    trigDebugReg: Option[Reg[Bool]],
    trigTvalReg: Option[Reg[UInt]],
    trigMaskReg: Option[Reg[UInt]],
    trigGvaReg: Option[Reg[Bool]],
    out0: Referable[ResultPacket]
  )(using Arena, Context, Block, InstanceContext): Unit =
    if parameter.triggerCount > 0 then
      when(resultValid & resultTrigFire) {
        out0.instruction.fault := true.B
        out0.instruction.cause := 3.U(64)
        out0.instruction.tval := trigTvalReg.get
        out0.instruction.gva.foreach(_ := trigGvaReg.get)
        out0.load := false.B
        out0.store := false.B
        out0.atomic := false.B
        out0.csrWrite := false.B
        out0.rdWrite := false.B
        out0.fpWrite.foreach(_ := false.B)
        out0.mret := false.B
        out0.sret := false.B
        out0.fenceI := false.B
        out0.sfenceVma := false.B
        out0.wfi := false.B
        out0.triggerDebug.get := trigDebugReg.get
        out0.triggerMask.get := trigMaskReg.get
      }

  def connectHwTrace(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1BackendIO],
    csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
    retire: Referable[Decoupled[ResultPacket]],
    retired: Referable[Bool],
    retireCount: Referable[UInt],
    retirement: Referable[Vec[ResultPacket]],
    debugging: Referable[Bool],
    debugBreak: Referable[Bool],
    debugTriggerBreak: Referable[Bool],
    triggerFireCommit: Referable[Bool],
    postTriggerDebug: Referable[Bool],
    takeInterrupt: Referable[Bool],
    resumePc: Option[Reg[UInt]],
    interruptCause: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): Unit =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    io.hwTrace.foreach { tr =>
      val nonDebugRetire = retired & !debugging & !debugBreak & !debugTriggerBreak
      val normalRetire = nonDebugRetire & !retire.bits.instruction.fault
      val syncTrap = nonDebugRetire & retire.bits.instruction.fault
      val halfwords = (0 until width).map { lane =>
        val len = retirement(lane).instruction.length
        val hw = (len === 2.U(3)).?(1.U(4), 2.U(4))
        (normalRetire & (lane.U < retireCount)).?(hw, 0.U(4))
      }.reduce((a, b) => (a + b).asBits.bits(3, 0).asUInt)
      val lastPkt = Wire(new ResultPacket(parameter))
      lastPkt :<= retirement(0)
      for lane <- 1 until width do
        when(retireCount === (lane + 1).U(countBits)) { lastPkt :<= retirement(lane) }
      val enc = lastPkt.instruction.instruction.asBits
      val isComp = lastPkt.instruction.length === 2.U(3)
      val taken = lastPkt.branchTaken.get
      val op = enc.bits(6, 0)
      val rd = enc.bits(11, 7).asUInt
      val rs1 = enc.bits(19, 15).asUInt
      val rdLink = (rd === 1.U(5)) | (rd === 5.U(5))
      val rs1Link = (rs1 === 1.U(5)) | (rs1 === 5.U(5))
      val normalItype = Wire(UInt(4))
      normalItype := 0.U(4)
      when(!isComp) {
        when(lastPkt.mret | lastPkt.sret) { normalItype := 3.U(4) }
        when(op === 0x63.B(7)) { normalItype := taken.?(5.U(4), 4.U(4)) }
        when(op === 0x6f.B(7)) { normalItype := rdLink.?(11.U(4), (rd === 0.U(5)).?(13.U(4), 9.U(4))) }
        when(op === 0x67.B(7)) {
          normalItype := (rdLink & rs1Link & (rd =/= rs1)).?(14.U(4),
            rdLink.?(10.U(4), ((rd === 0.U(5)) & rs1Link).?(15.U(4), (rd === 0.U(5)).?(12.U(4), 8.U(4)))))
        }
      }
      if parameter.enableC then
        val cOp = enc.bits(1, 0)
        val cF3 = enc.bits(15, 13)
        val cRs1 = enc.bits(11, 7).asUInt
        val cRs2 = enc.bits(6, 2).asUInt
        val cRs1Link = (cRs1 === 1.U(5)) | (cRs1 === 5.U(5))
        when(isComp) {
          when((cOp === 1.B(2)) & ((cF3 === 6.B(3)) | (cF3 === 7.B(3)))) { normalItype := taken.?(5.U(4), 4.U(4)) }
          when((cOp === 1.B(2)) & (cF3 === 5.B(3))) { normalItype := 13.U(4) }
          when((cOp === 2.B(2)) & (cF3 === 4.B(3)) & (cRs2 === 0.U(5)) & (cRs1 =/= 0.U(5))) {
            normalItype := enc.bit(12).?((cRs1 === 5.U(5)).?(14.U(4), 10.U(4)), cRs1Link.?(15.U(4), 12.U(4)))
          }
        }
      tr.itype := takeInterrupt.?(2.U(4), syncTrap.?(1.U(4), normalRetire.?(normalItype, 0.U(4))))
      tr.iaddr := takeInterrupt.?(resumePc.getOrElse(0.U(64)), retirement(0).instruction.pc)
      tr.iretire := halfwords
      tr.ilastsize := takeInterrupt.?(false.B, syncTrap.?(retire.bits.instruction.length === 4.U(3),
        normalRetire & (lastPkt.instruction.length === 4.U(3))))
      tr.cause := takeInterrupt.?(interruptCause, syncTrap.?(retire.bits.instruction.cause, 0.U(64)))
      tr.tval := syncTrap.?(retire.bits.instruction.tval, 0.U(64))
      tr.priv := (csr.io.virtualMode.getOrElse(false.B).asBits ## csr.io.privilege.asBits).asUInt
      tr.trigger := triggerFireCommit | postTriggerDebug
    }
