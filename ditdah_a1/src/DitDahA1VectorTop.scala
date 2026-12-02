// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

@generator
object DitDahA1VectorTop extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorTopIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorTop"

  private def computeVlmax(vlen: Int, sew: Referable[UInt], lmul: Referable[UInt], vlBits: Int)
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt]) =
    val base = Wire(UInt(vlBits))
    base := (vlen / 8).U(vlBits)
    when(sew === 1.U(3)) { base := (vlen / 16).U(vlBits) }
    when(sew === 2.U(3)) { base := (vlen / 32).U(vlBits) }
    when(sew === 3.U(3)) { base := (vlen / 64).U(vlBits) }
    val vlmax = Wire(UInt(vlBits))
    vlmax := base
    when(lmul === 1.U(3)) { vlmax := (base.asBits.bits(vlBits - 2, 0) ## 0.B(1)).asUInt }
    when(lmul === 2.U(3)) { vlmax := (base.asBits.bits(vlBits - 3, 0) ## 0.B(2)).asUInt }
    when(lmul === 3.U(3)) { vlmax := (base.asBits.bits(vlBits - 4, 0) ## 0.B(3)).asUInt }
    when(lmul === 7.U(3)) { vlmax := (0.B(1) ## base.asBits.bits(vlBits - 1, 1)).asUInt }
    when(lmul === 6.U(3)) { vlmax := (0.B(2) ## base.asBits.bits(vlBits - 1, 2)).asUInt }
    when(lmul === 5.U(3)) { vlmax := (0.B(3) ## base.asBits.bits(vlBits - 1, 3)).asUInt }
    val sewOk = sew <= 3.U(3)
    val lmulOk = (lmul <= 3.U(3)) |
      ((lmul === 7.U(3)) & (sew <= 2.U(3))) |
      ((lmul === 6.U(3)) & (sew <= 1.U(3))) |
      ((lmul === 5.U(3)) & (sew === 0.U(3)))
    (sewOk & lmulOk, vlmax)

  private def splat64(value: Referable[UInt], sew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val b0 = value.asBits.bits(7, 0)
    val h0 = value.asBits.bits(15, 0)
    val w0 = value.asBits.bits(31, 0)
    val rep8 = (b0 ## b0 ## b0 ## b0 ## b0 ## b0 ## b0 ## b0).asUInt
    val rep16 = (h0 ## h0 ## h0 ## h0).asUInt
    val rep32 = (w0 ## w0).asUInt
    val out = Wire(UInt(64))
    out := value
    when(sew === 0.U(2)) { out := rep8 }
    when(sew === 1.U(2)) { out := rep16 }
    when(sew === 2.U(2)) { out := rep32 }
    out

  private def regGroupAligned(reg: Referable[UInt], lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val ok = Wire(Bool())
    ok := true.B
    when(lmul === 1.U(3)) { ok := !reg.asBits.bit(0) }
    when(lmul === 2.U(3)) { ok := reg.asBits.bits(1, 0) === 0.B(2) }
    when(lmul === 3.U(3)) { ok := reg.asBits.bits(2, 0) === 0.B(3) }
    ok

  private def emulRegs(lmul: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val regs = Wire(UInt(4))
    regs := 1.U(4)
    when(lmul === 1.U(3)) { regs := 2.U(4) }
    when(lmul === 2.U(3)) { regs := 4.U(4) }
    when(lmul === 3.U(3)) { regs := 8.U(4) }
    regs

  private def initCommit(parameter: DitDahA1Parameter, commitBuf: Reg[VectorCommit],
      tag: Referable[UInt], rd: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Unit =
    commitBuf.tag := tag
    commitBuf.rdWrite := false.B
    commitBuf.fpWrite.foreach(_ := false.B)
    commitBuf.rd := rd
    commitBuf.scalarResult := 0.U(64)
    commitBuf.writeVtypeVl := false.B
    commitBuf.nextVl := 0.U(parameter.vectorVlBits)
    commitBuf.nextVtype := 0.U(64)
    commitBuf.writeVstart := false.B
    commitBuf.nextVstart := 0.U(parameter.vectorVstartBits)
    commitBuf.setVxsat := false.B
    commitBuf.setVsDirty := false.B
    commitBuf.fpFlags.foreach(_ := 0.U(5))
    commitBuf.setFpDirty.foreach(_ := false.B)
    commitBuf.fault := false.B
    commitBuf.cause := 0.U(64)
    commitBuf.tval := 0.U(64)
    commitBuf.guestValue.foreach(_ := 0.U(62))
    commitBuf.implicitRead.foreach(_ := false.B)
    commitBuf.gva.foreach(_ := false.B)

  private def wordToLaneAndAddr(baseReg: Referable[UInt], wordIdx: Referable[UInt],
      lanes: Int, lanesShift: Int, wordsShift: Int, addrBits: Int, wordBits: Int)
      (using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt]) =
    val base = if wordsShift == 0 then baseReg else (baseReg.asBits ## 0.B(wordsShift)).asUInt
    val lane = if lanes == 1 then 0.U(1) else wordIdx.asBits.bits(lanesShift - 1, 0).asUInt
    val wordDivL = if lanes == 1 then wordIdx else (0.B(lanesShift) ## wordIdx.asBits.bits(wordBits - 1, lanesShift)).asUInt
    val addr = ((base + wordDivL.asBits.bits(addrBits - 1, 0).asUInt).asBits.bits(addrBits - 1, 0)).asUInt
    (lane, addr)

  private def checkIntLegality(dec: VectorIntDecoded, oldVill: Referable[Bool], oldSew: Referable[UInt],
      oldLmul: Referable[UInt], dRd: Referable[UInt], dRs1: Referable[UInt],
      dRs2: Referable[UInt], dVm: Referable[Bool], vstartZero: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val isDouble = dec.widening | dec.narrowing
    val isExt = dec.extShift =/= 0.U(2)
    val sLmul = (oldLmul.asBits.bit(2).?(1.B(1), 0.B(1)) ## oldLmul.asBits).asSInt
    val sWideEmul = (sLmul + 1.S(4)).asBits.bits(3, 0).asSInt
    val wideOk = !isDouble | ((oldSew <= 2.U(3)) & (sWideEmul <= 3.S(4)))
    val wideEmul = sWideEmul.asBits.bits(2, 0).asUInt

    val sExtSub = Wire(SInt(4))
    sExtSub := 0.S(4)
    when(dec.extShift === 1.U(2)) { sExtSub := 1.S(4) }
    when(dec.extShift === 2.U(2)) { sExtSub := 2.S(4) }
    when(dec.extShift === 3.U(2)) { sExtSub := 3.S(4) }
    val sExtEmul = (sLmul - sExtSub).asBits.bits(3, 0).asSInt
    val extSewOk = (dec.extShift === 0.U(2)) |
      ((dec.extShift === 1.U(2)) & (oldSew >= 1.U(3))) |
      ((dec.extShift === 2.U(2)) & (oldSew >= 2.U(3))) |
      ((dec.extShift === 3.U(2)) & (oldSew === 3.U(3)))
    val extOk = !isExt | (extSewOk & (sExtEmul >= (-3).S(4)))
    val extEmul = sExtEmul.asBits.bits(2, 0).asUInt

    val vdEmul = dec.maskDest.?(0.U(3), dec.widening.?(wideEmul, oldLmul))
    val vs2Emul = (dec.wideVs2 | dec.narrowing).?(wideEmul, isExt.?(extEmul, oldLmul))
    val alignOk = regGroupAligned(dRd, vdEmul) &
      (!dec.needsVs2 | regGroupAligned(dRs2, vs2Emul)) &
      (!dec.needsVs1 | regGroupAligned(dRs1, oldLmul))

    val v0Ok = dVm | dec.maskDest | (dRd =/= 0.U(5))
    val nRegs = emulRegs(oldLmul)
    val nRegs5 = (0.B(1) ## nRegs.asBits).asUInt
    val wideVs2OverlapBad = dec.widening & !dec.wideVs2 & dec.needsVs2 & (dRs2 === dRd)
    val wideVs1OverlapBad = dec.widening & dec.needsVs1 & (dRs1 === dRd)
    val narrOverlapBad = dec.narrowing & (oldLmul <= 3.U(3)) &
      (dRd === ((dRs2 + nRegs5).asBits.bits(4, 0).asUInt))
    val extSrcRegs = emulRegs(extEmul)
    val extSrcRegs5 = (0.B(1) ## extSrcRegs.asBits).asUInt
    val extTop = ((dRd + nRegs5).asBits.bits(4, 0).asUInt - extSrcRegs5).asBits.bits(4, 0).asUInt
    val extInVd = (dRs2 >= dRd) & ((0.B(1) ## dRs2.asBits).asUInt < ((0.B(1) ## dRd.asBits).asUInt + (0.B(2) ## nRegs.asBits).asUInt))
    val extOverlapBad = isExt & extInVd & ((sExtEmul < 0.S(4)) | (dRs2 =/= extTop))
    val maskDstVs2Bad = dec.maskDest & (oldLmul >= 1.U(3)) & (oldLmul <= 3.U(3)) &
      (dRd > dRs2) & ((0.B(1) ## dRd.asBits).asUInt < ((0.B(1) ## dRs2.asBits).asUInt + (0.B(2) ## nRegs.asBits).asUInt))
    val maskDstVs1Bad = dec.maskDest & dec.needsVs1 & (oldLmul >= 1.U(3)) & (oldLmul <= 3.U(3)) &
      (dRd > dRs1) & ((0.B(1) ## dRd.asBits).asUInt < ((0.B(1) ## dRs1.asBits).asUInt + (0.B(2) ## nRegs.asBits).asUInt))

    val overlapOk = !(wideVs2OverlapBad | wideVs1OverlapBad | narrOverlapBad | extOverlapBad | maskDstVs2Bad | maskDstVs1Bad)
    dec.valid & !oldVill & vstartZero & wideOk & extOk & alignOk & v0Ok & overlapOk

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorTopIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lanes = parameter.vectorLanes
    val wordsPerReg = parameter.vectorWordsPerRegPerLane
    val wordsShift = Integer.numberOfTrailingZeros(wordsPerReg)
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val vlen = parameter.vectorVlen
    val vlenBytes = parameter.vectorVlenBytes
    val groupBeatBits = parameter.vectorGroupBeatBits
    val wordBits = vlBits

    val vrf = DitDahA1VectorVrf.instantiate(parameter)
    vrf.io.clock := io.clock
    vrf.io.reset := io.reset
    val v0Full = vrf.io.v0Full

    val intUnits = Seq.tabulate(lanes) { l =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"int_lane_$l")
      DitDahA1VectorInt.instantiate(parameter)
    }
    val fpUnits = Seq.tabulate(lanes) { l =>
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"fp_lane_$l")
      DitDahA1VectorFp.instantiate(parameter)
    }
    val perm = DitDahA1VectorPerm.instantiate(parameter)
    val lsu = DitDahA1VectorLsu.instantiate(parameter)

    for l <- 0 until lanes do
      intUnits(l).io.clock := io.clock
      intUnits(l).io.reset := io.reset
      intUnits(l).io.flush := io.flush
      intUnits(l).io.req.valid := false.B
      intUnits(l).io.req.bits.tag := 0.U(4)
      intUnits(l).io.req.bits.op := 0.U(7)
      intUnits(l).io.req.bits.sew := 0.U(2)
      intUnits(l).io.req.bits.vxrm := 0.U(2)
      intUnits(l).io.req.bits.signed := false.B
      intUnits(l).io.req.bits.widening := false.B
      intUnits(l).io.req.bits.narrowing := false.B
      intUnits(l).io.req.bits.masked := false.B
      intUnits(l).io.req.bits.carryMask := false.B
      intUnits(l).io.req.bits.vs1 := 0.U(64)
      intUnits(l).io.req.bits.vs2 := 0.U(64)
      intUnits(l).io.req.bits.vs2Hi := 0.U(64)
      intUnits(l).io.req.bits.vd := 0.U(64)
      intUnits(l).io.req.bits.mask := 0.U(8)
      intUnits(l).io.req.bits.activeMask := 0.U(8)
      intUnits(l).io.resp.ready := false.B

      fpUnits(l).io.clock := io.clock
      fpUnits(l).io.reset := io.reset
      fpUnits(l).io.flush := io.flush
      fpUnits(l).io.req.valid := false.B
      fpUnits(l).io.req.bits.tag := 0.U(4)
      fpUnits(l).io.req.bits.op := 0.U(6)
      fpUnits(l).io.req.bits.sew := 0.U(2)
      fpUnits(l).io.req.bits.frm := 0.U(3)
      fpUnits(l).io.req.bits.widening := false.B
      fpUnits(l).io.req.bits.narrowing := false.B
      fpUnits(l).io.req.bits.masked := false.B
      fpUnits(l).io.req.bits.vs1 := 0.U(64)
      fpUnits(l).io.req.bits.vs2 := 0.U(64)
      fpUnits(l).io.req.bits.vs2Hi := 0.U(64)
      fpUnits(l).io.req.bits.vd := 0.U(64)
      fpUnits(l).io.req.bits.mask := 0.U(4)
      fpUnits(l).io.req.bits.elemActive := 0.U(4)
      fpUnits(l).io.req.bits.byteMask := 0.U(8)
      fpUnits(l).io.req.bits.byteMaskHi := 0.U(8)
      fpUnits(l).io.resp.ready := false.B

    perm.io.clock := io.clock
    perm.io.reset := io.reset
    perm.io.flush := io.flush
    perm.io.req.valid := false.B
    perm.io.req.bits.tag := 0.U(parameter.vectorQueueIdBits)
    perm.io.req.bits.op := 0.U(6)
    perm.io.req.bits.sew := 0.U(2)
    perm.io.req.bits.lmul := 0.U(3)
    perm.io.req.bits.frm := 0.U(3)
    perm.io.req.bits.widening := false.B
    perm.io.req.bits.ordered := false.B
    perm.io.req.bits.masked := false.B
    perm.io.req.bits.ta := false.B
    perm.io.req.bits.ma := false.B
    perm.io.req.bits.vl := 0.U(vlBits)
    perm.io.req.bits.vstart := 0.U(vstartBits)
    perm.io.req.bits.vs1 := 0.U(5)
    perm.io.req.bits.vs2 := 0.U(5)
    perm.io.req.bits.vd := 0.U(5)
    perm.io.req.bits.scalar := 0.U(64)
    perm.io.req.bits.v0Mask := 0.U(vlen)
    perm.io.resp.ready := false.B
    perm.io.fpRedReq.ready := false.B
    perm.io.fpRedResp.valid := false.B
    perm.io.fpRedResp.bits.tag := 0.U(4)
    perm.io.fpRedResp.bits.result := 0.U(64)
    perm.io.fpRedResp.bits.resultHi := 0.U(64)
    perm.io.fpRedResp.bits.maskResult := 0.U(4)
    perm.io.fpRedResp.bits.byteMask := 0.U(8)
    perm.io.fpRedResp.bits.byteMaskHi := 0.U(8)
    perm.io.fpRedResp.bits.fflags := 0.U(5)

    lsu.io.clock := io.clock
    lsu.io.reset := io.reset
    lsu.io.flush := io.flush
    lsu.io.storeAllowed := io.storeAllowed
    lsu.io.pmp.foreach(_ :<= io.pmp.get)
    io.translation.foreach(_ :<>= lsu.io.translation.get)
    io.wideMem :<>= lsu.io.wideMem
    io.slowMem :<>= lsu.io.slowMem
    lsu.io.req.valid := false.B
    lsu.io.resp.ready := false.B

    // FSM states (5 bits: 0..31)
    val sIdle          = 0.U(5)
    val sIntMaskRdReq  = 1.U(5)
    val sIntMaskRdWait = 2.U(5)
    val sIntRdReq      = 3.U(5)
    val sIntRdWait     = 4.U(5)
    val sIntExecReq    = 5.U(5)
    val sIntExecWait   = 6.U(5)
    val sIntWrLo       = 7.U(5)
    val sIntWrHi       = 8.U(5)
    val sIntMaskWr     = 9.U(5)
    val sPermWait      = 10.U(5)
    val sLsuWait       = 11.U(5)
    val sCommit        = 12.U(5)
    val sFpParRdReq    = 13.U(5)
    val sFpParRdWait   = 14.U(5)
    val sFpParExecReq  = 15.U(5)
    val sFpParExecWait = 16.U(5)
    val sFpParWr       = 17.U(5)
    val sFpSeqRdReq    = 18.U(5)
    val sFpSeqRdWait   = 19.U(5)
    val sFpSeqExecReq  = 20.U(5)
    val sFpSeqExecWait = 21.U(5)
    val sFpSeqWr0      = 22.U(5)
    val sFpSeqWr1      = 23.U(5)
    val sFpRedInitReq  = 24.U(5)
    val sFpRedInitWait = 25.U(5)
    val sFpRedStep     = 26.U(5)
    val sFpRedWait     = 27.U(5)
    val sFpMvSlide     = 28.U(5)
    val sFpMvSlideWait = 29.U(5)
    val sFpMaskFlush   = 30.U(5)

    val state = RegInit(sIdle)
    val disp = Reg(new VectorDispatch(parameter))
    val commitBuf = Reg(new VectorCommit(parameter))

    // Shared lane-beat progress registers (used by Int or FP parallel paths)
    val beatIdx = RegInit(0.U(groupBeatBits))
    val totalBeats = RegInit(0.U(groupBeatBits + 1))
    val maskBeatIdx = RegInit(0.U(groupBeatBits))
    val intVxsatAcc = RegInit(false.B)
    val rdSent = Seq.fill(4)(Seq.fill(lanes)(RegInit(false.B)))
    val rdGot = Seq.fill(4)(Seq.fill(lanes)(RegInit(false.B)))
    val rdData = Seq.fill(4)(Seq.fill(lanes)(Reg(UInt(64))))
    val execSent = Seq.fill(lanes)(RegInit(false.B))
    val execGot = Seq.fill(lanes)(RegInit(false.B))
    val resLo = Seq.fill(lanes)(Reg(UInt(64)))
    val resHi = Seq.fill(lanes)(Reg(UInt(64)))
    val resMask = Seq.fill(lanes)(Reg(UInt(8)))
    val resBmaskLo = Seq.fill(lanes)(Reg(UInt(8)))
    val resBmaskHi = Seq.fill(lanes)(Reg(UInt(8)))
    val wrSent = Seq.fill(lanes)(RegInit(false.B))
    val vdMaskBytes = Seq.fill(vlenBytes)(RegInit(0.U(8)))
    val vdMaskDirty = Seq.fill(vlenBytes)(RegInit(false.B))

    // FP decoded control & sequential/reduction/slide1 registers
    val fpOpReg       = RegInit(0.U(6))
    val fpKindReg     = RegInit(0.U(3))
    val fpScalarVfReg = RegInit(false.B)
    val fpWidReg      = RegInit(false.B)
    val fpNarReg      = RegInit(false.B)
    val fpWideVs2Reg  = RegInit(false.B)
    val fpRdVs1Reg    = RegInit(false.B)
    val fpRdVs2Reg    = RegInit(false.B)
    val fpRdVdReg     = RegInit(false.B)
    val fpWrMaskReg   = RegInit(false.B)
    val fpWidenRedReg = RegInit(false.B)
    val fpIsMergeReg  = RegInit(false.B)
    val fpFlagsAcc    = RegInit(0.U(5))
    val fpMaskSnap    = RegInit(0.U(vlen))
    val fpWord        = RegInit(0.U(wordBits))
    val fpTotalWords  = RegInit(0.U(wordBits + 1))
    val fpSeqSub      = RegInit(0.U(3))
    val fpSeqVs1      = RegInit(0.U(64))
    val fpSeqVs2      = RegInit(0.U(64))
    val fpSeqVs2Hi    = RegInit(0.U(64))
    val fpSeqVd       = RegInit(0.U(64))
    val fpSeqResLo    = RegInit(0.U(64))
    val fpSeqResHi    = RegInit(0.U(64))
    val fpSeqBM0      = RegInit(0.U(8))
    val fpSeqBM1      = RegInit(0.U(8))
    val fpMaskWord    = RegInit(0.U(64))
    val fpMaskEnWord  = RegInit(0.U(64))
    val fpMaskCurWord = RegInit(0.U(wordBits))
    val fpMaskFlushSt = RegInit(0.U(2))
    val fpMaskOldWord = RegInit(0.U(64))
    val fpMaskFinal   = RegInit(false.B)
    val fpElem        = RegInit(0.U(vlBits))
    val fpRedAcc      = RegInit(0.U(64))
    val fpRedPhase    = RegInit(0.U(2))
    val fpSlidePhase  = RegInit(0.U(3))

    // Default VRF + sub-engine VRF port tie-offs
    for l <- 0 until lanes do
      for p <- 0 until 3 do
        vrf.io.lanes(l).read(p).req.valid := false.B
        vrf.io.lanes(l).read(p).req.bits.addr := 0.U(addrBits)
        vrf.io.lanes(l).read(p).resp.ready := false.B
      vrf.io.lanes(l).auxRead.req.valid := false.B
      vrf.io.lanes(l).auxRead.req.bits.addr := 0.U(addrBits)
      vrf.io.lanes(l).auxRead.resp.ready := false.B
      vrf.io.lanes(l).write.req.valid := false.B
      vrf.io.lanes(l).write.req.bits.addr := 0.U(addrBits)
      vrf.io.lanes(l).write.req.bits.data := 0.U(64)
      vrf.io.lanes(l).write.req.bits.byteMask := 0.U(8)
      vrf.io.lanes(l).auxWrite.req.valid := false.B
      vrf.io.lanes(l).auxWrite.req.bits.addr := 0.U(addrBits)
      vrf.io.lanes(l).auxWrite.req.bits.data := 0.U(64)
      vrf.io.lanes(l).auxWrite.req.bits.byteMask := 0.U(8)

      perm.io.vrfRead(l).req.ready := false.B
      perm.io.vrfRead(l).resp.valid := false.B
      perm.io.vrfRead(l).resp.bits.data := 0.U(64)
      perm.io.vrfWrite(l).req.ready := false.B
      lsu.io.vrfRead(l).req.ready := false.B
      lsu.io.vrfRead(l).resp.valid := false.B
      lsu.io.vrfRead(l).resp.bits.data := 0.U(64)
      lsu.io.vrfWrite(l).req.ready := false.B

    def trapIllegal(d: Referable[VectorDispatch])(using Block): Unit =
      initCommit(parameter, commitBuf, d.tag, d.instruction.asBits.bits(11, 7).asUInt)
      commitBuf.fault := true.B
      commitBuf.cause := 2.U(64)
      commitBuf.tval := (0.B(32) ## d.instruction.asBits).asUInt
      state := sCommit

    def clearBeatTrackers()(using Block): Unit =
      for p <- 0 until 4; l <- 0 until lanes do
        rdSent(p)(l) := false.B
        rdGot(p)(l) := false.B
      for l <- 0 until lanes do
        execSent(l) := false.B
        execGot(l) := false.B
        wrSent(l) := false.B

    // io.idle is pure registered state (no combinational flush dependency).
    io.idle := (state === sIdle) & lsu.io.req.ready
    io.dispatch.ready := (state === sIdle) & lsu.io.req.ready & !io.flush
    io.commit.valid := state === sCommit
    io.commit.bits :<= commitBuf

    // =========================================================================
    // Unified Dispatch Decode Across All 5 Disjoint Engines (391 Base / 643 Seg)
    // =========================================================================
    val d = io.dispatch.bits
    val insn = d.instruction.asBits
    val opcode = insn.bits(6, 0)
    val dRd = insn.bits(11, 7).asUInt
    val funct3 = insn.bits(14, 12)
    val dRs1 = insn.bits(19, 15).asUInt
    val dRs2 = insn.bits(24, 20).asUInt
    val dVm = insn.bit(25)

    val isOpV = opcode === 0x57.B(7)
    val isVsetvli = isOpV & (funct3 === 7.B(3)) & !insn.bit(31)
    val isVsetivli = isOpV & (funct3 === 7.B(3)) & (insn.bits(31, 30) === 3.B(2))
    val isVsetvl = isOpV & (funct3 === 7.B(3)) & (insn.bits(31, 25) === 0x40.B(7))
    val isVset = isVsetvli | isVsetivli | isVsetvl

    val rawVtype = Wire(UInt(64))
    rawVtype := (0.B(53) ## insn.bits(30, 20)).asUInt
    when(isVsetivli) { rawVtype := (0.B(54) ## insn.bits(29, 20)).asUInt }
    when(isVsetvl) { rawVtype := d.scalar2 }
    val newSew = rawVtype.asBits.bits(5, 3).asUInt
    val newLmul = rawVtype.asBits.bits(2, 0).asUInt
    val (newRatioOk, newVlmax) = computeVlmax(vlen, newSew, newLmul, vlBits)
    val vtypeReservedZero = rawVtype.asBits.bits(63, 8) === 0.B(56)
    val newTypeLegal = vtypeReservedZero & newRatioOk

    val oldVill = d.csr.vtype.asBits.bit(63)
    val oldSew = d.csr.vtype.asBits.bits(5, 3).asUInt
    val oldLmul = d.csr.vtype.asBits.bits(2, 0).asUInt
    val (_, oldVlmax) = computeVlmax(vlen, oldSew, oldLmul, vlBits)
    val keepVlMode = !isVsetivli & (dRs1 === 0.U(5)) & (dRd === 0.U(5))
    val setMaxMode = !isVsetivli & (dRs1 === 0.U(5)) & (dRd =/= 0.U(5))
    val keepVlOk = !oldVill & (newVlmax === oldVlmax)
    val vsetLegal = newTypeLegal & (!keepVlMode | keepVlOk)

    val avlVal = isVsetivli.?((0.B(59) ## dRs1.asBits).asUInt, d.scalar1)
    val vlmax64 = (0.B(64 - vlBits) ## newVlmax.asBits).asUInt
    val minAvl = (avlVal < vlmax64).?(avlVal.asBits.bits(vlBits - 1, 0).asUInt, newVlmax)
    val computedVl = keepVlMode.?(d.csr.vl, setMaxMode.?(newVlmax, minAvl))
    val finalVl = vsetLegal.?(computedVl, 0.U(vlBits))
    val finalVtype = vsetLegal.?((0.B(56) ## rawVtype.asBits.bits(7, 0)).asUInt, (1.B(1) ## 0.B(63)).asUInt)

    val vstartNonZero = d.csr.vstart =/= 0.U(vstartBits)
    val vstartZero = !vstartNonZero
    val (isLsuOp, lsuLegal, lsuReqBits) = DitDahA1VectorLsu.decodeLsu(parameter, d, v0Full)
    val fpDec = VectorFpDecode.decode(parameter, d.instruction, d.csr.vtype, d.csr.frm, d.csr.fpEnabled, vstartZero)
    val permDec = VectorPermOp.decode(d.instruction, oldVill, oldSew, oldLmul, vstartNonZero)
    val intDec = VectorIntOp.decode(d.instruction, parameter.enableZvbb)
    val intLegal = checkIntLegality(intDec, oldVill, oldSew, oldLmul, dRd, dRs1, dRs2, dVm, vstartZero)
    val narrowRegs = emulRegs(oldLmul)

    lsu.io.req.bits :<= lsuReqBits

    when(io.dispatch.valid & io.dispatch.ready) {
      disp :<= d
      when(!d.csr.vectorEnabled) {
        trapIllegal(d)
      }.otherwise {
        when(isVset) {
          initCommit(parameter, commitBuf, d.tag, dRd)
          commitBuf.rdWrite := dRd =/= 0.U(5)
          commitBuf.scalarResult := (0.B(64 - vlBits) ## finalVl.asBits).asUInt
          commitBuf.writeVtypeVl := true.B
          commitBuf.nextVl := finalVl
          commitBuf.nextVtype := finalVtype
          commitBuf.writeVstart := true.B
          commitBuf.nextVstart := 0.U(vstartBits)
          commitBuf.setVsDirty := true.B
          state := sCommit
        }.otherwise {
          when(isLsuOp) {
            when(!lsuLegal) {
              trapIllegal(d)
            }.otherwise {
              lsu.io.req.valid := true.B
              state := sLsuWait
            }
          }.otherwise {
            when(fpDec.isFpOpcode) {
              when(!fpDec.legal) {
                trapIllegal(d)
              }.otherwise {
                fpOpReg       := fpDec.op
                fpKindReg     := fpDec.kind
                fpScalarVfReg := fpDec.isScalarVf
                fpWidReg      := fpDec.widening
                fpNarReg      := fpDec.narrowing
                fpWideVs2Reg  := fpDec.wideVs2
                fpRdVs1Reg    := fpDec.readsVs1
                fpRdVs2Reg    := fpDec.readsVs2
                fpRdVdReg     := fpDec.readsVd
                fpWrMaskReg   := fpDec.writesMask
                fpWidenRedReg := fpDec.isWidenRed
                fpIsMergeReg  := fpDec.isMerge
                fpFlagsAcc    := 0.U(5)
                fpMaskSnap    := v0Full
                val vstartExt = (0.B(vlBits - vstartBits) ## d.csr.vstart.asBits).asUInt
                val noBody = (d.csr.vl === 0.U(vlBits)) | (vstartExt >= d.csr.vl)
                when(fpDec.kind === VectorFpOp.KindMvFS.U(3)) {
                  fpSlidePhase := 0.U(3)
                  state := sFpMvSlide
                }.otherwise {
                  when(fpDec.kind === VectorFpOp.KindMvSF.U(3)) {
                    when(noBody | vstartNonZero) {
                      initCommit(parameter, commitBuf, d.tag, dRd)
                      commitBuf.writeVstart := true.B
                      commitBuf.nextVstart := 0.U(vstartBits)
                      commitBuf.setVsDirty := vstartNonZero
                      state := sCommit
                    }.otherwise {
                      fpSlidePhase := 0.U(3)
                      state := sFpMvSlide
                    }
                  }.otherwise {
                    when(noBody) {
                      initCommit(parameter, commitBuf, d.tag, dRd)
                      commitBuf.writeVstart := true.B
                      commitBuf.nextVstart := 0.U(vstartBits)
                      commitBuf.setVsDirty := vstartNonZero
                      state := sCommit
                    }.otherwise {
                      when(fpDec.kind === VectorFpOp.KindReduction.U(3)) {
                        fpElem := 0.U(vlBits)
                        fpRedPhase := 0.U(2)
                        state := sFpRedInitReq
                      }.otherwise {
                        when((fpDec.kind === VectorFpOp.KindSlide1Up.U(3)) | (fpDec.kind === VectorFpOp.KindSlide1Down.U(3))) {
                          fpElem := vstartExt
                          fpSlidePhase := 0.U(3)
                          state := sFpMvSlide
                        }.otherwise {
                          val beatsVal = if wordsShift == 0 then narrowRegs else (narrowRegs.asBits ## 0.B(wordsShift)).asUInt
                          when(fpDec.widening | fpDec.narrowing | fpDec.writesMask) {
                            val totalWShift = wordsShift + lanesShift
                            val totalW = if totalWShift == 0 then (0.B(wordBits + 1 - 4) ## narrowRegs.asBits).asUInt
                              else (0.B(wordBits + 1 - 4 - totalWShift) ## narrowRegs.asBits ## 0.B(totalWShift)).asUInt
                            fpWord := 0.U(wordBits)
                            fpTotalWords := totalW
                            fpSeqSub := 0.U(3)
                            fpMaskWord := 0.U(64)
                            fpMaskEnWord := 0.U(64)
                            fpMaskCurWord := 0.U(wordBits)
                            fpMaskFinal := false.B
                            state := sFpSeqRdReq
                          }.otherwise {
                            beatIdx := 0.U(groupBeatBits)
                            totalBeats := beatsVal
                            clearBeatTrackers()
                            state := sFpParRdReq
                          }
                        }
                      }
                    }
                  }
                }
              }
            }.otherwise {
              when(permDec.matched) {
                when(!permDec.legal) {
                  trapIllegal(d)
                }.otherwise {
                  perm.io.req.valid := true.B
                  perm.io.req.bits.tag := d.tag
                  perm.io.req.bits.op := permDec.op
                  perm.io.req.bits.sew := oldSew.asBits.bits(1, 0).asUInt
                  perm.io.req.bits.lmul := oldLmul
                  perm.io.req.bits.frm := d.csr.frm
                  perm.io.req.bits.widening := permDec.widening
                  perm.io.req.bits.ordered := permDec.ordered
                  perm.io.req.bits.masked := !dVm
                  perm.io.req.bits.ta := d.csr.vtype.asBits.bit(6)
                  perm.io.req.bits.ma := d.csr.vtype.asBits.bit(7)
                  perm.io.req.bits.vl := d.csr.vl
                  perm.io.req.bits.vstart := d.csr.vstart
                  perm.io.req.bits.vs1 := dRs1
                  perm.io.req.bits.vs2 := dRs2
                  perm.io.req.bits.vd := dRd
                  perm.io.req.bits.scalar := d.scalar1
                  perm.io.req.bits.v0Mask := v0Full
                  state := sPermWait
                }
              }.otherwise {
                when(intLegal) {
                  val vstartExt = (0.B(vlBits - vstartBits) ## d.csr.vstart.asBits).asUInt
                  intVxsatAcc := false.B
                  when((d.csr.vl === 0.U(vlBits)) | (vstartExt >= d.csr.vl)) {
                    initCommit(parameter, commitBuf, d.tag, dRd)
                    commitBuf.writeVstart := true.B
                    commitBuf.nextVstart := 0.U(vstartBits)
                    commitBuf.setVsDirty := vstartNonZero
                    state := sCommit
                  }.otherwise {
                    beatIdx := 0.U(groupBeatBits)
                    maskBeatIdx := 0.U(groupBeatBits)
                    totalBeats := (if wordsShift == 0 then narrowRegs else (narrowRegs.asBits ## 0.B(wordsShift)).asUInt)
                    clearBeatTrackers()
                    for bi <- 0 until vlenBytes do vdMaskDirty(bi) := false.B
                    state := intDec.maskDest.?(sIntMaskRdReq, sIntRdReq)
                  }
                }.otherwise {
                  trapIllegal(d)
                }
              }
            }
          }
        }
      }
    }

    // Shared fields from latched disp
    val cInsn = disp.instruction.asBits
    val cVd = cInsn.bits(11, 7).asUInt
    val cVs1 = cInsn.bits(19, 15).asUInt
    val cVs2 = cInsn.bits(24, 20).asUInt
    val cVm = cInsn.bit(25)
    val cSew = disp.csr.vtype.asBits.bits(4, 3).asUInt
    val cVstartExt = (0.B(vlBits - vstartBits) ## disp.csr.vstart.asBits).asUInt
    val beatExtAddr = (0.B(addrBits - groupBeatBits) ## beatIdx.asBits).asUInt
    def baseLaneAddr(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt
    val vs1LaneAddr = ((baseLaneAddr(cVs1) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vs2LaneAddr = ((baseLaneAddr(cVs2) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vdLaneAddr  = ((baseLaneAddr(cVd) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val fpScalarSplat = VectorFpOp.unboxAndSplat(disp.fpScalar.getOrElse(0.U(64)), cSew)

    // =========================================================================
    // Engine 1: VectorPermMask VRF Routing & Completion
    // =========================================================================
    when(state === sPermWait) {
      for l <- 0 until lanes do
        vrf.io.lanes(l).auxRead.req.valid := perm.io.vrfRead(l).req.valid
        vrf.io.lanes(l).auxRead.req.bits :<= perm.io.vrfRead(l).req.bits
        perm.io.vrfRead(l).req.ready := vrf.io.lanes(l).auxRead.req.ready
        perm.io.vrfRead(l).resp.valid := vrf.io.lanes(l).auxRead.resp.valid
        perm.io.vrfRead(l).resp.bits :<= vrf.io.lanes(l).auxRead.resp.bits
        vrf.io.lanes(l).auxRead.resp.ready := perm.io.vrfRead(l).resp.ready
        vrf.io.lanes(l).auxWrite.req.valid := perm.io.vrfWrite(l).req.valid
        vrf.io.lanes(l).auxWrite.req.bits :<= perm.io.vrfWrite(l).req.bits
        perm.io.vrfWrite(l).req.ready := vrf.io.lanes(l).auxWrite.req.ready
      perm.io.resp.ready := true.B
      when(perm.io.resp.valid) {
        val r = perm.io.resp.bits
        initCommit(parameter, commitBuf, r.tag, cVd)
        commitBuf.rdWrite := r.hasScalar & (cVd =/= 0.U(5))
        commitBuf.scalarResult := r.scalarResult
        commitBuf.writeVstart := true.B
        commitBuf.nextVstart := 0.U(vstartBits)
        commitBuf.setVsDirty := r.setVsDirty | (disp.csr.vstart =/= 0.U(vstartBits))
        commitBuf.fault := r.fault
        commitBuf.cause := r.cause
        commitBuf.tval := r.tval
        state := sCommit
      }
    }

    // =========================================================================
    // Engine 2: VectorLsu VRF Routing & Completion (incl. flush drain)
    // =========================================================================
    when((state === sLsuWait) | !lsu.io.req.ready) {
      for l <- 0 until lanes do
        vrf.io.lanes(l).auxRead.req.valid := lsu.io.vrfRead(l).req.valid
        vrf.io.lanes(l).auxRead.req.bits :<= lsu.io.vrfRead(l).req.bits
        lsu.io.vrfRead(l).req.ready := vrf.io.lanes(l).auxRead.req.ready
        lsu.io.vrfRead(l).resp.valid := vrf.io.lanes(l).auxRead.resp.valid
        lsu.io.vrfRead(l).resp.bits :<= vrf.io.lanes(l).auxRead.resp.bits
        vrf.io.lanes(l).auxRead.resp.ready := lsu.io.vrfRead(l).resp.ready
        vrf.io.lanes(l).auxWrite.req.valid := lsu.io.vrfWrite(l).req.valid
        vrf.io.lanes(l).auxWrite.req.bits :<= lsu.io.vrfWrite(l).req.bits
        lsu.io.vrfWrite(l).req.ready := vrf.io.lanes(l).auxWrite.req.ready
    }
    when(state === sLsuWait) {
      lsu.io.resp.ready := true.B
      when(lsu.io.resp.valid) {
        val r = lsu.io.resp.bits
        initCommit(parameter, commitBuf, r.tag, cVd)
        commitBuf.writeVtypeVl := r.fofTruncated
        commitBuf.nextVl := r.newVl
        commitBuf.nextVtype := disp.csr.vtype
        commitBuf.writeVstart := true.B
        commitBuf.nextVstart := r.nextVstart
        commitBuf.setVsDirty := r.setVsDirty
        commitBuf.fault := r.fault
        commitBuf.cause := r.cause
        commitBuf.tval := r.tval
        commitBuf.guestValue.foreach(_ := r.guestValue.get)
        commitBuf.implicitRead.foreach(_ := r.implicitRead.get)
        commitBuf.gva.foreach(_ := r.gva.get)
        state := sCommit
      }
    }

    // =========================================================================
    // Engine 3: Lane-Parallel VectorInt Sequencer (187 Opcodes)
    // =========================================================================
    connectIntSequencer(parameter, vrf, intUnits, state, disp, commitBuf,
      sIntMaskRdReq, sIntMaskRdWait, sIntRdReq, sIntRdWait, sIntExecReq, sIntExecWait,
      sIntWrLo, sIntWrHi, sIntMaskWr, sCommit,
      beatIdx, totalBeats, maskBeatIdx, intVxsatAcc,
      rdSent, rdGot, rdData, execSent, execGot, resLo, resHi, resMask, resBmaskLo, resBmaskHi, wrSent,
      vdMaskBytes, vdMaskDirty, v0Full, cVd, cVs1, cVs2, cVm, cSew, cVstartExt)

    // =========================================================================
    // Engine 4: VectorFp Sequencers (101 Opcodes + Zvfhmin)
    // =========================================================================
    connectFpParallel(parameter, vrf, fpUnits, state, disp, commitBuf,
      sFpParRdReq, sFpParRdWait, sFpParExecReq, sFpParExecWait, sFpParWr, sCommit,
      beatIdx, totalBeats, rdSent(0), rdSent(1), rdSent(2), rdGot(0), rdGot(1), rdGot(2),
      rdData(0), rdData(1), rdData(2), execSent, execGot, resLo, resBmaskLo, wrSent,
      fpOpReg, fpScalarVfReg, fpRdVs1Reg, fpRdVs2Reg, fpRdVdReg, fpIsMergeReg, fpFlagsAcc, fpMaskSnap,
      vs1LaneAddr, vs2LaneAddr, vdLaneAddr, fpScalarSplat, cVd, cVm, cSew, cVstartExt)

    connectFpSequential(parameter, vrf, fpUnits(0), state, disp, commitBuf,
      sFpSeqRdReq, sFpSeqRdWait, sFpSeqExecReq, sFpSeqExecWait, sFpSeqWr0, sFpSeqWr1, sFpMaskFlush, sCommit,
      fpWord, fpTotalWords, fpSeqSub, fpSeqVs1, fpSeqVs2, fpSeqVs2Hi, fpSeqVd,
      fpSeqResLo, fpSeqResHi, fpSeqBM0, fpSeqBM1,
      fpMaskWord, fpMaskEnWord, fpMaskCurWord, fpMaskFlushSt, fpMaskOldWord, fpMaskFinal,
      fpOpReg, fpScalarVfReg, fpWidReg, fpNarReg, fpWideVs2Reg, fpRdVs1Reg, fpRdVs2Reg, fpRdVdReg, fpWrMaskReg,
      fpFlagsAcc, fpMaskSnap, fpScalarSplat, cVd, cVs1, cVs2, cVm, cSew, cVstartExt)

    connectFpRedAndMisc(parameter, vrf, fpUnits(0), state, disp, commitBuf,
      sFpRedInitReq, sFpRedInitWait, sFpRedStep, sFpRedWait, sFpMvSlide, sFpMvSlideWait, sCommit,
      fpOpReg, fpKindReg, fpWidenRedReg, fpFlagsAcc, fpMaskSnap,
      fpElem, fpRedAcc, fpRedPhase, fpSlidePhase, fpSeqVs2, fpScalarSplat, cVd, cVs1, cVs2, cVm, cSew)

    when(state === sCommit) {
      when(io.commit.valid & io.commit.ready) { state := sIdle }
    }

    when(io.flush) {
      state := sIdle
    }

    io.vrfWriteTrace.foreach { tr =>
      val wv = Wire(Vec(lanes, Bool()))
      val wa = Wire(Vec(lanes, UInt(addrBits)))
      val wm = Wire(Vec(lanes, UInt(8)))
      val wd = Wire(Vec(lanes, UInt(64)))
      val av = Wire(Vec(lanes, Bool()))
      val aa = Wire(Vec(lanes, UInt(addrBits)))
      val am = Wire(Vec(lanes, UInt(8)))
      val ad = Wire(Vec(lanes, UInt(64)))
      for l <- 0 until lanes do
        wv(l) := vrf.io.lanes(l).write.req.valid & vrf.io.lanes(l).write.req.ready
        wa(l) := vrf.io.lanes(l).write.req.bits.addr
        wm(l) := vrf.io.lanes(l).write.req.bits.byteMask
        wd(l) := vrf.io.lanes(l).write.req.bits.data
        av(l) := vrf.io.lanes(l).auxWrite.req.valid & vrf.io.lanes(l).auxWrite.req.ready
        aa(l) := vrf.io.lanes(l).auxWrite.req.bits.addr
        am(l) := vrf.io.lanes(l).auxWrite.req.bits.byteMask
        ad(l) := vrf.io.lanes(l).auxWrite.req.bits.data
      tr.writeValid := wv.asBits.asUInt
      tr.writeAddr := wa.asBits.asUInt
      tr.writeMask := wm.asBits.asUInt
      tr.writeData := wd.asBits.asUInt
      tr.auxWriteValid := av.asBits.asUInt
      tr.auxWriteAddr := aa.asBits.asUInt
      tr.auxWriteMask := am.asBits.asUInt
      tr.auxWriteData := ad.asBits.asUInt
    }

  private def connectIntSequencer(
      parameter: DitDahA1Parameter,
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      intUnits: Seq[Instance[DitDahA1VectorIntIO, DitDahA1UnitProbe]],
      state: Reg[UInt], disp: Reg[VectorDispatch], commitBuf: Reg[VectorCommit],
      sIntMaskRdReq: Const[UInt], sIntMaskRdWait: Const[UInt], sIntRdReq: Const[UInt],
      sIntRdWait: Const[UInt], sIntExecReq: Const[UInt], sIntExecWait: Const[UInt],
      sIntWrLo: Const[UInt], sIntWrHi: Const[UInt], sIntMaskWr: Const[UInt], sCommit: Const[UInt],
      beatIdx: Reg[UInt], totalBeats: Reg[UInt], maskBeatIdx: Reg[UInt], intVxsatAcc: Reg[Bool],
      rdSent: Seq[Seq[Reg[Bool]]], rdGot: Seq[Seq[Reg[Bool]]], rdData: Seq[Seq[Reg[UInt]]],
      execSent: Seq[Reg[Bool]], execGot: Seq[Reg[Bool]],
      resLo: Seq[Reg[UInt]], resHi: Seq[Reg[UInt]], resMask: Seq[Reg[UInt]],
      resBmaskLo: Seq[Reg[UInt]], resBmaskHi: Seq[Reg[UInt]], wrSent: Seq[Reg[Bool]],
      vdMaskBytes: Seq[Reg[UInt]], vdMaskDirty: Seq[Reg[Bool]],
      v0Full: Referable[UInt], cVd: Referable[UInt], cVs1: Referable[UInt], cVs2: Referable[UInt],
      cVm: Referable[Bool], cSew: Referable[UInt], cVstartExt: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
    val wordsPerReg = parameter.vectorWordsPerRegPerLane
    val wordsShift = Integer.numberOfTrailingZeros(wordsPerReg)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val vlen = parameter.vectorVlen
    val vlenBytes = parameter.vectorVlenBytes
    val dlenShift = Integer.numberOfTrailingZeros(parameter.vectorDlenBytes)
    val groupBeatBits = parameter.vectorGroupBeatBits
    val cInsn = disp.instruction.asBits
    val cDec = VectorIntOp.decode(disp.instruction, parameter.enableZvbb)

    def baseLaneAddr(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt

    def clearBeat()(using Block): Unit =
      for p <- 0 until 4; l <- 0 until lanes do
        rdSent(p)(l) := false.B
        rdGot(p)(l) := false.B
      for l <- 0 until lanes do
        execSent(l) := false.B
        execGot(l) := false.B
        wrSent(l) := false.B

    val beatExtAddr = (0.B(addrBits - groupBeatBits) ## beatIdx.asBits).asUInt
    val wideBeatLoAddr = (0.B(addrBits - groupBeatBits - 1) ## beatIdx.asBits ## 0.B(1)).asUInt
    val wideBeatHiAddr = (wideBeatLoAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
    val extSrcBeat = Wire(UInt(groupBeatBits))
    extSrcBeat := beatIdx
    when(cDec.extShift === 1.U(2)) { extSrcBeat := (0.B(1) ## beatIdx.asBits.bits(groupBeatBits - 1, 1)).asUInt }
    when(cDec.extShift === 2.U(2)) { extSrcBeat := (0.B(2) ## beatIdx.asBits.bits(groupBeatBits - 1, 2)).asUInt }
    when(cDec.extShift === 3.U(2)) {
      extSrcBeat := (if groupBeatBits > 3 then (0.B(3) ## beatIdx.asBits.bits(groupBeatBits - 1, 3)).asUInt else 0.U(groupBeatBits))
    }
    val extSrcAddr = (0.B(addrBits - groupBeatBits) ## extSrcBeat.asBits).asUInt

    val vs1Addr = ((baseLaneAddr(cVs1) + beatExtAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val vs2Addr = ((baseLaneAddr(cVs2) + (cDec.wideVs2.?(wideBeatLoAddr, (cDec.extShift =/= 0.U(2)).?(extSrcAddr, beatExtAddr)))).asBits.bits(addrBits - 1, 0)).asUInt
    val vdAddr = ((baseLaneAddr(cVd) + (cDec.wideVd.?(wideBeatLoAddr, beatExtAddr))).asBits.bits(addrBits - 1, 0)).asUInt
    val auxHiBase = cDec.wideVd.?(baseLaneAddr(cVd), baseLaneAddr(cVs2))
    val auxHiAddr = ((auxHiBase + wideBeatHiAddr).asBits.bits(addrBits - 1, 0)).asUInt
    val needAuxHi = cDec.wideVs2 | cDec.wideVd
    val maskBeatExt = (0.B(addrBits - groupBeatBits) ## maskBeatIdx.asBits).asUInt
    val maskVdAddr = ((baseLaneAddr(cVd) + maskBeatExt).asBits.bits(addrBits - 1, 0)).asUInt

    when(state === sIntMaskRdReq) {
      for l <- 0 until lanes do
        val p = vrf.io.lanes(l).read(0)
        p.req.valid := !rdSent(0)(l)
        p.req.bits.addr := maskVdAddr
        when(p.req.valid & p.req.ready) { rdSent(0)(l) := true.B }
        p.resp.ready := true.B
        when(p.resp.valid) { rdData(0)(l) := p.resp.bits.data; rdGot(0)(l) := true.B }
      val allSent = (0 until lanes).map(l => rdSent(0)(l) | (vrf.io.lanes(l).read(0).req.valid & vrf.io.lanes(l).read(0).req.ready)).reduce(_ & _)
      when(allSent) { state := sIntMaskRdWait }
    }

    when(state === sIntMaskRdWait) {
      for l <- 0 until lanes do
        val p = vrf.io.lanes(l).read(0)
        p.resp.ready := true.B
        when(p.resp.valid) { rdData(0)(l) := p.resp.bits.data; rdGot(0)(l) := true.B }
      val allGot = (0 until lanes).map(l => rdGot(0)(l) | vrf.io.lanes(l).read(0).resp.valid).reduce(_ & _)
      when(allGot) {
        for l <- 0 until lanes do
          val wordData = vrf.io.lanes(l).read(0).resp.valid.?(vrf.io.lanes(l).read(0).resp.bits.data, rdData(0)(l))
          for w <- 0 until wordsPerReg do
            when(maskBeatIdx === w.U(groupBeatBits)) {
              for b <- 0 until 8 do
                val archByte = (w * lanes + l) * 8 + b
                vdMaskBytes(archByte) := wordData.asBits.bits(8 * b + 7, 8 * b).asUInt
            }
        clearBeat()
        when(maskBeatIdx >= (wordsPerReg - 1).U(groupBeatBits)) {
          state := sIntRdReq
        }.otherwise {
          maskBeatIdx := (maskBeatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
          state := sIntMaskRdReq
        }
      }
    }

    val portNeed = Seq(cDec.needsVs1, cDec.needsVs2, cDec.needsVd, needAuxHi)
    val portAddr = Seq(vs1Addr, vs2Addr, vdAddr, auxHiAddr)
    val vrfReads = Seq.tabulate(lanes)(l => Seq(vrf.io.lanes(l).read(0), vrf.io.lanes(l).read(1), vrf.io.lanes(l).read(2), vrf.io.lanes(l).auxRead))

    when(state === sIntRdReq) {
      for p <- 0 until 4; l <- 0 until lanes do
        val port = vrfReads(l)(p)
        port.req.valid := portNeed(p) & !rdSent(p)(l)
        port.req.bits.addr := portAddr(p)
        when(port.req.valid & port.req.ready) { rdSent(p)(l) := true.B }
        port.resp.ready := true.B
        when(port.resp.valid) { rdData(p)(l) := port.resp.bits.data; rdGot(p)(l) := true.B }
      val allSent = (for p <- 0 until 4; l <- 0 until lanes yield
        !portNeed(p) | rdSent(p)(l) | (vrfReads(l)(p).req.valid & vrfReads(l)(p).req.ready)
      ).reduce(_ & _)
      when(allSent) { state := sIntRdWait }
    }

    when(state === sIntRdWait) {
      for p <- 0 until 4; l <- 0 until lanes do
        val port = vrfReads(l)(p)
        port.resp.ready := true.B
        when(port.resp.valid) { rdData(p)(l) := port.resp.bits.data; rdGot(p)(l) := true.B }
      val allGot = (for p <- 0 until 4; l <- 0 until lanes yield
        !portNeed(p) | rdGot(p)(l) | vrfReads(l)(p).resp.valid
      ).reduce(_ & _)
      when(allGot) { state := sIntExecReq }
    }

    val imm5Sext = (cVs1.asBits.bit(4).?(((BigInt(1) << 59) - 1).B(59), 0.B(59)) ## cVs1.asBits).asUInt
    val imm5Zext = (0.B(59) ## cVs1.asBits).asUInt
    val imm6Vror = (0.B(58) ## cInsn.bit(26).asBits ## cVs1.asBits).asUInt
    val immVal = cDec.isVrorVi.?(imm6Vror, cDec.immZeroExt.?(imm5Zext, imm5Sext))
    val scalarVal = cDec.useScalar.?(disp.scalar1, immVal)
    val splatScalar = splat64(scalarVal, cSew)

    val wideVs2All = (0 until lanes).map(l => rdData(1)(l)) ++ (0 until lanes).map(l => rdData(3)(l))
    val wideVdAll = (0 until lanes).map(l => rdData(2)(l)) ++ (0 until lanes).map(l => rdData(3)(l))
    val extSrcFlat = rdData(1).reverse.map(_.asBits).reduce(_ ## _)
    val byteIdxBits = vlBits + 3
    val beatBaseByte = (0.B(byteIdxBits - groupBeatBits - dlenShift) ## beatIdx.asBits ## 0.B(dlenShift)).asUInt

    when(state === sIntExecReq) {
      for l <- 0 until lanes do
        val laneVs1 = cDec.needsVs1.?(rdData(0)(l), splatScalar)
        val ext32 = Wire(UInt(64)); ext32 := 0.U(64)
        for p2 <- 0 until 2 do
          val idx32 = p2 * lanes + l
          when(beatIdx.asBits.bit(0) === (p2 != 0).B) {
            ext32 := (0.B(32) ## extSrcFlat.bits(idx32 * 32 + 31, idx32 * 32)).asUInt
          }
        val ext16 = Wire(UInt(64)); ext16 := 0.U(64)
        for p4 <- 0 until 4 do
          val idx16 = p4 * lanes + l
          when(beatIdx.asBits.bits(1, 0) === p4.B(2)) {
            ext16 := (0.B(48) ## extSrcFlat.bits(idx16 * 16 + 15, idx16 * 16)).asUInt
          }
        val ext8 = Wire(UInt(64)); ext8 := 0.U(64)
        for p8 <- 0 until 8 do
          val idx8 = p8 * lanes + l
          when(beatIdx.asBits.bits(2, 0) === p8.B(3)) {
            ext8 := (0.B(56) ## extSrcFlat.bits(idx8 * 8 + 7, idx8 * 8)).asUInt
          }
        val extVs2 = (cDec.extShift === 1.U(2)).?(ext32, (cDec.extShift === 2.U(2)).?(ext16, ext8))

        val laneVs2 = cDec.wideVs2.?(wideVs2All(2 * l), (cDec.extShift =/= 0.U(2)).?(extVs2, rdData(1)(l)))
        val laneVs2Hi = cDec.wideVd.?(wideVdAll(2 * l + 1), wideVs2All(2 * l + 1))
        val laneVd = cDec.wideVd.?(wideVdAll(2 * l), rdData(2)(l))

        val wordBaseByte = (beatBaseByte + (l * 8).U(byteIdxBits)).asBits.bits(byteIdxBits - 1, 0).asUInt
        val wordBaseElem = Wire(UInt(byteIdxBits))
        wordBaseElem := wordBaseByte
        when(cSew === 1.U(2)) { wordBaseElem := (0.B(1) ## wordBaseByte.asBits.bits(byteIdxBits - 1, 1)).asUInt }
        when(cSew === 2.U(2)) { wordBaseElem := (0.B(2) ## wordBaseByte.asBits.bits(byteIdxBits - 1, 2)).asUInt }
        when(cSew === 3.U(2)) { wordBaseElem := (0.B(3) ## wordBaseByte.asBits.bits(byteIdxBits - 1, 3)).asUInt }

        val activeBits = (0 until 8).map { e =>
          val eFull = (wordBaseElem + e.U(byteIdxBits)).asBits.bits(byteIdxBits - 1, 0).asUInt
          val inRange = (cSew === 0.U(2)) | ((cSew === 1.U(2)) & (e < 4).B) |
            ((cSew === 2.U(2)) & (e < 2).B) | ((cSew === 3.U(2)) & (e < 1).B)
          inRange & (eFull < (0.B(3) ## disp.csr.vl.asBits).asUInt) & (eFull >= (0.B(3) ## cVstartExt.asBits).asUInt)
        }
        val maskBits = (0 until 8).map { e =>
          val eIdx = (wordBaseElem.asBits.bits(vstartBits - 1, 0).asUInt + e.U(vstartBits)).asBits.bits(vstartBits - 1, 0).asUInt
          (v0Full >> eIdx).asBits.bit(0)
        }

        val req = intUnits(l).io.req
        req.valid := !execSent(l)
        req.bits.tag := 0.U(4)
        req.bits.op := cDec.op
        req.bits.sew := cSew
        req.bits.vxrm := disp.csr.vxrm
        req.bits.signed := cDec.signed
        req.bits.widening := cDec.widening
        req.bits.narrowing := cDec.narrowing
        req.bits.masked := !cVm
        req.bits.carryMask := cDec.carryMask
        req.bits.vs1 := laneVs1
        req.bits.vs2 := laneVs2
        req.bits.vs2Hi := laneVs2Hi
        req.bits.vd := laneVd
        req.bits.mask := maskBits.reverse.map(_.asBits).reduce(_ ## _).asUInt
        req.bits.activeMask := activeBits.reverse.map(_.asBits).reduce(_ ## _).asUInt
        when(req.valid & req.ready) { execSent(l) := true.B }

      val allSent = (0 until lanes).map(l => execSent(l) | (intUnits(l).io.req.valid & intUnits(l).io.req.ready)).reduce(_ & _)
      when(allSent) { state := sIntExecWait }
    }

    when(state === sIntExecWait) {
      for l <- 0 until lanes do
        val resp = intUnits(l).io.resp
        resp.ready := !execGot(l)
        when(resp.valid & resp.ready) {
          execGot(l) := true.B
          resLo(l) := resp.bits.result
          resHi(l) := resp.bits.resultHi
          resMask(l) := resp.bits.maskResult
          resBmaskLo(l) := resp.bits.byteMask
          resBmaskHi(l) := resp.bits.byteMaskHi
          when(resp.bits.vxsat) { intVxsatAcc := true.B }
        }
      val allGot = (0 until lanes).map(l => execGot(l) | intUnits(l).io.resp.valid).reduce(_ & _)
      when(allGot) {
        when(cDec.maskDest) {
          val mResL = (0 until lanes).map(l => intUnits(l).io.resp.valid.?(intUnits(l).io.resp.bits.maskResult, resMask(l)))
          val mEnL = (0 until lanes).map(l => intUnits(l).io.resp.valid.?(intUnits(l).io.resp.bits.byteMask, resBmaskLo(l)))
          def packBeat(src: Seq[Referable[UInt]], perLane: Int)(using Block): Referable[UInt] =
            val raw = src.reverse.map(x => if perLane == 1 then x.asBits.bit(0).asBits else x.asBits.bits(perLane - 1, 0)).reduce(_ ## _)
            val pad = vlen - perLane * lanes
            (if pad > 0 then 0.B(pad) ## raw else raw).asUInt

          val resBeat = Wire(UInt(vlen))
          val enBeat = Wire(UInt(vlen))
          resBeat := packBeat(mResL, 1)
          enBeat := packBeat(mEnL, 1)
          when(cSew === 0.U(2)) { resBeat := packBeat(mResL, 8); enBeat := packBeat(mEnL, 8) }
          when(cSew === 1.U(2)) { resBeat := packBeat(mResL, 4); enBeat := packBeat(mEnL, 4) }
          when(cSew === 2.U(2)) { resBeat := packBeat(mResL, 2); enBeat := packBeat(mEnL, 2) }

          val beatBaseElemFull = Wire(UInt(byteIdxBits))
          beatBaseElemFull := beatBaseByte
          when(cSew === 1.U(2)) { beatBaseElemFull := (0.B(1) ## beatBaseByte.asBits.bits(byteIdxBits - 1, 1)).asUInt }
          when(cSew === 2.U(2)) { beatBaseElemFull := (0.B(2) ## beatBaseByte.asBits.bits(byteIdxBits - 1, 2)).asUInt }
          when(cSew === 3.U(2)) { beatBaseElemFull := (0.B(3) ## beatBaseByte.asBits.bits(byteIdxBits - 1, 3)).asUInt }
          val beatElemShift = beatBaseElemFull.asBits.bits(vstartBits - 1, 0).asUInt

          val resShifted = (resBeat << beatElemShift).asBits.bits(vlen - 1, 0)
          val enShifted = (enBeat << beatElemShift).asBits.bits(vlen - 1, 0)
          for bi <- 0 until vlenBytes do
            val oldB = vdMaskBytes(bi).asBits
            val enB = enShifted.bits(bi * 8 + 7, bi * 8)
            val resB = resShifted.bits(bi * 8 + 7, bi * 8)
            vdMaskBytes(bi) := ((oldB & ~enB) | (resB & enB)).asUInt
            when(enB =/= 0.B(8)) { vdMaskDirty(bi) := true.B }

          val nextBeat = (beatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
          val nextBeatExt = ((0.B(1) ## beatIdx.asBits).asUInt + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
          clearBeat()
          when(nextBeatExt >= totalBeats) {
            maskBeatIdx := 0.U(groupBeatBits)
            state := sIntMaskWr
          }.otherwise {
            beatIdx := nextBeat
            state := sIntRdReq
          }
        }.otherwise {
          for l <- 0 until lanes do wrSent(l) := false.B
          state := sIntWrLo
        }
      }
    }

    val wideOutData = (0 until lanes).flatMap(l => Seq(resLo(l), resHi(l)))
    val wideOutMask = (0 until lanes).flatMap(l => Seq(resBmaskLo(l), resBmaskHi(l)))
    val wrLoAddr = ((baseLaneAddr(cVd) + cDec.widening.?(wideBeatLoAddr, beatExtAddr)).asBits.bits(addrBits - 1, 0)).asUInt
    val wrHiAddr = ((baseLaneAddr(cVd) + wideBeatHiAddr).asBits.bits(addrBits - 1, 0)).asUInt

    when(state === sIntWrLo) {
      for l <- 0 until lanes do
        val dWord = cDec.widening.?(wideOutData(l), resLo(l))
        val mByte = cDec.widening.?(wideOutMask(l), resBmaskLo(l))
        val wPort = vrf.io.lanes(l).write.req
        wPort.valid := !wrSent(l) & (mByte =/= 0.U(8))
        wPort.bits.addr := wrLoAddr
        wPort.bits.data := dWord
        wPort.bits.byteMask := mByte
        when(wPort.valid & wPort.ready) { wrSent(l) := true.B }
      val allDone = (0 until lanes).map(l => wrSent(l) | !vrf.io.lanes(l).write.req.valid | vrf.io.lanes(l).write.req.ready).reduce(_ & _)
      when(allDone) {
        when(cDec.widening) {
          for l <- 0 until lanes do wrSent(l) := false.B
          state := sIntWrHi
        }.otherwise {
          val nextBeat = (beatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
          val nextBeatExt = ((0.B(1) ## beatIdx.asBits).asUInt + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
          when(nextBeatExt >= totalBeats) {
            initCommit(parameter, commitBuf, disp.tag, cVd)
            commitBuf.writeVstart := true.B
            commitBuf.nextVstart := 0.U(vstartBits)
            commitBuf.setVxsat := intVxsatAcc
            commitBuf.setVsDirty := true.B
            state := sCommit
          }.otherwise {
            beatIdx := nextBeat
            clearBeat()
            state := sIntRdReq
          }
        }
      }
    }

    when(state === sIntWrHi) {
      for l <- 0 until lanes do
        val dWord = wideOutData(lanes + l)
        val mByte = wideOutMask(lanes + l)
        val wPort = vrf.io.lanes(l).write.req
        wPort.valid := !wrSent(l) & (mByte =/= 0.U(8))
        wPort.bits.addr := wrHiAddr
        wPort.bits.data := dWord
        wPort.bits.byteMask := mByte
        when(wPort.valid & wPort.ready) { wrSent(l) := true.B }
      val allDone = (0 until lanes).map(l => wrSent(l) | !vrf.io.lanes(l).write.req.valid | vrf.io.lanes(l).write.req.ready).reduce(_ & _)
      when(allDone) {
        val nextBeat = (beatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
        val nextBeatExt = ((0.B(1) ## beatIdx.asBits).asUInt + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        when(nextBeatExt >= totalBeats) {
          initCommit(parameter, commitBuf, disp.tag, cVd)
          commitBuf.writeVstart := true.B
          commitBuf.nextVstart := 0.U(vstartBits)
          commitBuf.setVxsat := intVxsatAcc
          commitBuf.setVsDirty := true.B
          state := sCommit
        }.otherwise {
          beatIdx := nextBeat
          clearBeat()
          state := sIntRdReq
        }
      }
    }

    when(state === sIntMaskWr) {
      for l <- 0 until lanes do
        val wordVal = Wire(UInt(64)); wordVal := 0.U(64)
        val wordDirty = Wire(UInt(8)); wordDirty := 0.U(8)
        for w <- 0 until wordsPerReg do
          when(maskBeatIdx === w.U(groupBeatBits)) {
            wordVal := (0 until 8).reverse.map(b => vdMaskBytes((w * lanes + l) * 8 + b).asBits).reduce(_ ## _).asUInt
            wordDirty := (0 until 8).reverse.map(b => vdMaskDirty((w * lanes + l) * 8 + b).asBits).reduce(_ ## _).asUInt
          }
        val wPort = vrf.io.lanes(l).write.req
        wPort.valid := !wrSent(l) & (wordDirty =/= 0.U(8))
        wPort.bits.addr := maskVdAddr
        wPort.bits.data := wordVal
        wPort.bits.byteMask := wordDirty
        when(wPort.valid & wPort.ready) { wrSent(l) := true.B }
      val allDone = (0 until lanes).map(l => wrSent(l) | !vrf.io.lanes(l).write.req.valid | vrf.io.lanes(l).write.req.ready).reduce(_ & _)
      when(allDone) {
        for l <- 0 until lanes do wrSent(l) := false.B
        when(maskBeatIdx >= (wordsPerReg - 1).U(groupBeatBits)) {
          initCommit(parameter, commitBuf, disp.tag, cVd)
          commitBuf.writeVstart := true.B
          commitBuf.nextVstart := 0.U(vstartBits)
          commitBuf.setVsDirty := true.B
          state := sCommit
        }.otherwise {
          maskBeatIdx := (maskBeatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
        }
      }
    }

  private def connectFpParallel(
      parameter: DitDahA1Parameter,
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      fpUnits: Seq[Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe]],
      state: Reg[UInt], disp: Reg[VectorDispatch], commitBuf: Reg[VectorCommit],
      sFpParRdReq: Const[UInt], sFpParRdWait: Const[UInt], sFpParExecReq: Const[UInt],
      sFpParExecWait: Const[UInt], sFpParWr: Const[UInt], sCommit: Const[UInt],
      beatIdx: Reg[UInt], totalBeats: Reg[UInt],
      rd0Sent: Seq[Reg[Bool]], rd1Sent: Seq[Reg[Bool]], rd2Sent: Seq[Reg[Bool]],
      rd0Got: Seq[Reg[Bool]], rd1Got: Seq[Reg[Bool]], rd2Got: Seq[Reg[Bool]],
      src1: Seq[Reg[UInt]], src2: Seq[Reg[UInt]], srcD: Seq[Reg[UInt]],
      fpReqSent: Seq[Reg[Bool]], fpRespGot: Seq[Reg[Bool]],
      fpResLo: Seq[Reg[UInt]], fpResBM: Seq[Reg[UInt]], wrSent: Seq[Reg[Bool]],
      fpOpReg: Reg[UInt], fpScalarVfReg: Reg[Bool],
      fpRdVs1Reg: Reg[Bool], fpRdVs2Reg: Reg[Bool], fpRdVdReg: Reg[Bool],
      fpIsMergeReg: Reg[Bool], fpFlagsAcc: Reg[UInt], fpMaskSnap: Reg[UInt],
      vs1Addr: Referable[UInt], vs2Addr: Referable[UInt], vdAddr: Referable[UInt],
      fpScalarSplat: Referable[UInt], cVd: Referable[UInt], cVm: Referable[Bool],
      cSew: Referable[UInt], cVstartExt: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val groupBeatBits = parameter.vectorGroupBeatBits
    val lanesShift = Integer.numberOfTrailingZeros(lanes)

    when(state === sFpParRdReq) {
      for l <- 0 until lanes do
        vrf.io.lanes(l).read(0).req.valid := fpRdVs1Reg & !rd0Sent(l)
        vrf.io.lanes(l).read(0).req.bits.addr := vs1Addr
        when(vrf.io.lanes(l).read(0).req.valid & vrf.io.lanes(l).read(0).req.ready) { rd0Sent(l) := true.B }
        vrf.io.lanes(l).read(1).req.valid := fpRdVs2Reg & !rd1Sent(l)
        vrf.io.lanes(l).read(1).req.bits.addr := vs2Addr
        when(vrf.io.lanes(l).read(1).req.valid & vrf.io.lanes(l).read(1).req.ready) { rd1Sent(l) := true.B }
        vrf.io.lanes(l).read(2).req.valid := fpRdVdReg & !rd2Sent(l)
        vrf.io.lanes(l).read(2).req.bits.addr := vdAddr
        when(vrf.io.lanes(l).read(2).req.valid & vrf.io.lanes(l).read(2).req.ready) { rd2Sent(l) := true.B }
        vrf.io.lanes(l).read(0).resp.ready := true.B
        when(vrf.io.lanes(l).read(0).resp.valid) { src1(l) := vrf.io.lanes(l).read(0).resp.bits.data; rd0Got(l) := true.B }
        vrf.io.lanes(l).read(1).resp.ready := true.B
        when(vrf.io.lanes(l).read(1).resp.valid) { src2(l) := vrf.io.lanes(l).read(1).resp.bits.data; rd1Got(l) := true.B }
        vrf.io.lanes(l).read(2).resp.ready := true.B
        when(vrf.io.lanes(l).read(2).resp.valid) { srcD(l) := vrf.io.lanes(l).read(2).resp.bits.data; rd2Got(l) := true.B }
      val allSent = (0 until lanes).map(l =>
        (!fpRdVs1Reg | rd0Sent(l) | (vrf.io.lanes(l).read(0).req.valid & vrf.io.lanes(l).read(0).req.ready)) &
        (!fpRdVs2Reg | rd1Sent(l) | (vrf.io.lanes(l).read(1).req.valid & vrf.io.lanes(l).read(1).req.ready)) &
        (!fpRdVdReg  | rd2Sent(l) | (vrf.io.lanes(l).read(2).req.valid & vrf.io.lanes(l).read(2).req.ready))
      ).reduce(_ & _)
      when(allSent) { state := sFpParRdWait }
    }

    when(state === sFpParRdWait) {
      for l <- 0 until lanes do
        vrf.io.lanes(l).read(0).resp.ready := true.B
        when(vrf.io.lanes(l).read(0).resp.valid) { src1(l) := vrf.io.lanes(l).read(0).resp.bits.data; rd0Got(l) := true.B }
        vrf.io.lanes(l).read(1).resp.ready := true.B
        when(vrf.io.lanes(l).read(1).resp.valid) { src2(l) := vrf.io.lanes(l).read(1).resp.bits.data; rd1Got(l) := true.B }
        vrf.io.lanes(l).read(2).resp.ready := true.B
        when(vrf.io.lanes(l).read(2).resp.valid) { srcD(l) := vrf.io.lanes(l).read(2).resp.bits.data; rd2Got(l) := true.B }
      val allGot = (0 until lanes).map(l =>
        (!fpRdVs1Reg | rd0Got(l) | vrf.io.lanes(l).read(0).resp.valid) &
        (!fpRdVs2Reg | rd1Got(l) | vrf.io.lanes(l).read(1).resp.valid) &
        (!fpRdVdReg  | rd2Got(l) | vrf.io.lanes(l).read(2).resp.valid)
      ).reduce(_ & _)
      when(allGot) { state := sFpParExecReq }
    }

    when(state === sFpParExecReq) {
      val beatBaseWord = if lanesShift == 0 then (0.B(vlBits - groupBeatBits) ## beatIdx.asBits).asUInt
        else (0.B(vlBits - groupBeatBits - lanesShift) ## beatIdx.asBits ## 0.B(lanesShift)).asUInt
      for l <- 0 until lanes do
        val wIdx = (beatBaseWord + l.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        val e0 = (cSew === 2.U(2)).?((wIdx.asBits.bits(vlBits - 2, 0) ## 0.B(1)).asUInt, wIdx)
        val e1 = (e0 + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        val m0 = (fpMaskSnap >> e0.asBits.bits(vstartBits - 1, 0).asUInt).asBits.bit(0)
        val m1 = (fpMaskSnap >> e1.asBits.bits(vstartBits - 1, 0).asUInt).asBits.bit(0)
        val inB0 = (e0 < disp.csr.vl) & (e0 >= cVstartExt)
        val inB1 = (cSew === 2.U(2)) & (e1 < disp.csr.vl) & (e1 >= cVstartExt)
        val act0 = inB0 & (fpIsMergeReg | cVm | m0)
        val act1 = inB1 & (fpIsMergeReg | cVm | m1)
        val bm = (cSew === 2.U(2)).?(
          (act1.?(0xf.B(4), 0.B(4)) ## act0.?(0xf.B(4), 0.B(4))).asUInt,
          act0.?(0xff.U(8), 0.U(8))
        )
        val u = fpUnits(l).io
        u.req.valid := !fpReqSent(l)
        u.req.bits.op := fpOpReg
        u.req.bits.sew := cSew
        u.req.bits.frm := disp.csr.frm
        u.req.bits.widening := false.B
        u.req.bits.narrowing := false.B
        u.req.bits.masked := fpIsMergeReg
        u.req.bits.vs1 := fpScalarVfReg.?(fpScalarSplat, src1(l))
        u.req.bits.vs2 := src2(l)
        u.req.bits.vd := srcD(l)
        u.req.bits.mask := (0.B(2) ## m1.asBits ## m0.asBits).asUInt
        u.req.bits.elemActive := (0.B(2) ## act1.asBits ## act0.asBits).asUInt
        u.req.bits.byteMask := bm
        when(u.req.valid & u.req.ready) { fpReqSent(l) := true.B }
      val allSent = (0 until lanes).map(l => fpReqSent(l) | (fpUnits(l).io.req.valid & fpUnits(l).io.req.ready)).reduce(_ & _)
      when(allSent) { state := sFpParExecWait }
    }

    when(state === sFpParExecWait) {
      val laneFlags = Wire(Vec(lanes, UInt(5)))
      for l <- 0 until lanes do
        fpUnits(l).io.resp.ready := true.B
        laneFlags(l) := 0.U(5)
        when(fpUnits(l).io.resp.valid) {
          fpResLo(l) := fpUnits(l).io.resp.bits.result
          fpResBM(l) := fpUnits(l).io.resp.bits.byteMask
          fpRespGot(l) := true.B
          laneFlags(l) := fpUnits(l).io.resp.bits.fflags
        }
      val anyFlags = (0 until lanes).map(l => laneFlags(l).asBits).reduce(_ | _).asUInt
      fpFlagsAcc := (fpFlagsAcc.asBits | anyFlags.asBits).asUInt
      val allGot = (0 until lanes).map(l => fpRespGot(l) | fpUnits(l).io.resp.valid).reduce(_ & _)
      when(allGot) { state := sFpParWr }
    }

    when(state === sFpParWr) {
      for l <- 0 until lanes do
        vrf.io.lanes(l).write.req.valid := !wrSent(l) & (fpResBM(l) =/= 0.U(8))
        vrf.io.lanes(l).write.req.bits.addr := vdAddr
        vrf.io.lanes(l).write.req.bits.data := fpResLo(l)
        vrf.io.lanes(l).write.req.bits.byteMask := fpResBM(l)
        when(vrf.io.lanes(l).write.req.valid & vrf.io.lanes(l).write.req.ready) { wrSent(l) := true.B }
      val allWr = (0 until lanes).map(l => wrSent(l) | !vrf.io.lanes(l).write.req.valid | vrf.io.lanes(l).write.req.ready).reduce(_ & _)
      when(allWr) {
        val nextBeat = (beatIdx + 1.U(groupBeatBits)).asBits.bits(groupBeatBits - 1, 0).asUInt
        val nextBeatExt = ((0.B(1) ## beatIdx.asBits).asUInt + 1.U(groupBeatBits + 1)).asBits.bits(groupBeatBits, 0).asUInt
        when(nextBeatExt >= totalBeats) {
          initCommit(parameter, commitBuf, disp.tag, cVd)
          commitBuf.writeVstart := true.B
          commitBuf.nextVstart := 0.U(vstartBits)
          commitBuf.setVsDirty := true.B
          commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
          commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
          state := sCommit
        }.otherwise {
          beatIdx := nextBeat
          for l <- 0 until lanes do
            rd0Sent(l) := false.B; rd1Sent(l) := false.B; rd2Sent(l) := false.B
            rd0Got(l) := false.B;  rd1Got(l) := false.B;  rd2Got(l) := false.B
            fpReqSent(l) := false.B; fpRespGot(l) := false.B; wrSent(l) := false.B
          state := sFpParRdReq
        }
      }
    }

  private def connectFpSequential(
      parameter: DitDahA1Parameter,
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      fp0: Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe],
      state: Reg[UInt], disp: Reg[VectorDispatch], commitBuf: Reg[VectorCommit],
      sRdReq: Const[UInt], sRdWait: Const[UInt], sExecReq: Const[UInt],
      sExecWait: Const[UInt], sWr0: Const[UInt], sWr1: Const[UInt], sMaskFlush: Const[UInt], sCommit: Const[UInt],
      fpWord: Reg[UInt], fpTotalWords: Reg[UInt], fpSeqSub: Reg[UInt],
      fpSeqVs1: Reg[UInt], fpSeqVs2: Reg[UInt], fpSeqVs2Hi: Reg[UInt], fpSeqVd: Reg[UInt],
      fpSeqResLo: Reg[UInt], fpSeqResHi: Reg[UInt], fpSeqBM0: Reg[UInt], fpSeqBM1: Reg[UInt],
      fpMaskWord: Reg[UInt], fpMaskEnWord: Reg[UInt], fpMaskCurWord: Reg[UInt],
      fpMaskFlushSt: Reg[UInt], fpMaskOldWord: Reg[UInt], fpMaskFinal: Reg[Bool],
      fpOpReg: Reg[UInt], fpScalarVfReg: Reg[Bool], fpWidReg: Reg[Bool], fpNarReg: Reg[Bool],
      fpWideVs2Reg: Reg[Bool], fpRdVs1Reg: Reg[Bool], fpRdVs2Reg: Reg[Bool], fpRdVdReg: Reg[Bool],
      fpWrMaskReg: Reg[Bool], fpFlagsAcc: Reg[UInt], fpMaskSnap: Reg[UInt],
      fpScalarSplat: Referable[UInt], cVd: Referable[UInt], cVs1: Referable[UInt], cVs2: Referable[UInt],
      cVm: Referable[Bool], cSew: Referable[UInt], cVstartExt: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val wordBits = vlBits

    val w2 = (fpWord.asBits.bits(wordBits - 2, 0) ## 0.B(1)).asUInt
    val w2p1 = (fpWord.asBits.bits(wordBits - 2, 0) ## 1.B(1)).asUInt

    val subNeed = Wire(Bool())
    val subReg  = Wire(UInt(5))
    val subWord = Wire(UInt(wordBits))
    subNeed := false.B; subReg := cVs2; subWord := fpWord
    when(fpSeqSub === 0.U(3)) { subNeed := fpRdVs1Reg; subReg := cVs1; subWord := fpWord }
    when(fpSeqSub === 1.U(3)) { subNeed := fpRdVs2Reg; subReg := cVs2; subWord := (fpWideVs2Reg | fpNarReg).?(w2, fpWord) }
    when(fpSeqSub === 2.U(3)) { subNeed := fpWideVs2Reg | fpNarReg; subReg := cVs2; subWord := w2p1 }
    when(fpSeqSub === 3.U(3)) { subNeed := fpRdVdReg; subReg := cVd; subWord := fpWidReg.?(w2, fpWord) }
    when(fpSeqSub === 4.U(3)) { subNeed := fpRdVdReg & fpWidReg; subReg := cVd; subWord := w2p1 }

    val (rdLane, rdAddr) = wordToLaneAndAddr(subReg, subWord, lanes, lanesShift, wordsShift, addrBits, wordBits)

    when(state === sRdReq) {
      when(fpSeqSub >= 5.U(3)) {
        state := sExecReq
      }.otherwise {
        when(!subNeed) {
          fpSeqSub := (fpSeqSub + 1.U(3)).asBits.bits(2, 0).asUInt
        }.otherwise {
          for l <- 0 until lanes do
            val sel = if lanes == 1 then true.B else rdLane === l.U(lanesShift)
            vrf.io.lanes(l).auxRead.req.valid := sel
            vrf.io.lanes(l).auxRead.req.bits.addr := rdAddr
            when(sel & vrf.io.lanes(l).auxRead.req.ready) { state := sRdWait }
        }
      }
    }

    when(state === sRdWait) {
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else rdLane === l.U(lanesShift)
        vrf.io.lanes(l).auxRead.resp.ready := sel
        when(sel & vrf.io.lanes(l).auxRead.resp.valid) {
          val rdVal = vrf.io.lanes(l).auxRead.resp.bits.data
          when(fpSeqSub === 0.U(3)) { fpSeqVs1   := rdVal }
          when(fpSeqSub === 1.U(3)) { fpSeqVs2   := rdVal }
          when(fpSeqSub === 2.U(3)) { fpSeqVs2Hi := rdVal }
          when(fpSeqSub === 3.U(3)) { fpSeqVd    := rdVal }
          when(fpSeqSub === 4.U(3)) { fpSeqVs2Hi := rdVal }
          fpSeqSub := (fpSeqSub + 1.U(3)).asBits.bits(2, 0).asUInt
          state := sRdReq
        }
    }

    val baseElem = Wire(UInt(vlBits))
    baseElem := fpWord
    when(cSew === 1.U(2)) { baseElem := (fpWord.asBits.bits(vlBits - 3, 0) ## 0.B(2)).asUInt }
    when(cSew === 2.U(2)) { baseElem := (fpWord.asBits.bits(vlBits - 2, 0) ## 0.B(1)).asUInt }

    val actBits = (0 until 4).map { k =>
      val ek = (baseElem + k.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
      val inR = if k == 0 then true.B else if k == 1 then (cSew === 1.U(2)) | (cSew === 2.U(2)) else (cSew === 1.U(2))
      val inB = inR & (ek < disp.csr.vl) & (ek >= cVstartExt)
      val mBit = cVm | (fpMaskSnap >> ek.asBits.bits(vstartBits - 1, 0).asUInt).asBits.bit(0)
      inB & mBit
    }
    val elemAct4 = actBits.reverse.map(_.asBits).reduce(_ ## _).asUInt

    val bm0 = Wire(UInt(8))
    val bm1 = Wire(UInt(8))
    bm0 := 0.U(8); bm1 := 0.U(8)
    when(fpWidReg & (cSew === 1.U(2))) {
      bm0 := (actBits(1).?(0xf.B(4), 0.B(4)) ## actBits(0).?(0xf.B(4), 0.B(4))).asUInt
      bm1 := (actBits(3).?(0xf.B(4), 0.B(4)) ## actBits(2).?(0xf.B(4), 0.B(4))).asUInt
    }
    when(fpWidReg & (cSew === 2.U(2))) {
      bm0 := actBits(0).?(0xff.U(8), 0.U(8))
      bm1 := actBits(1).?(0xff.U(8), 0.U(8))
    }
    when(fpNarReg & (cSew === 1.U(2))) {
      bm0 := (actBits(3).?(3.B(2), 0.B(2)) ## actBits(2).?(3.B(2), 0.B(2)) ##
              actBits(1).?(3.B(2), 0.B(2)) ## actBits(0).?(3.B(2), 0.B(2))).asUInt
    }
    when(fpNarReg & (cSew === 2.U(2))) {
      bm0 := (actBits(1).?(0xf.B(4), 0.B(4)) ## actBits(0).?(0xf.B(4), 0.B(4))).asUInt
    }

    when(state === sExecReq) {
      val u = fp0.io
      u.req.valid := true.B
      u.req.bits.op := fpOpReg
      u.req.bits.sew := cSew
      u.req.bits.frm := disp.csr.frm
      u.req.bits.widening := fpWidReg
      u.req.bits.narrowing := fpNarReg
      u.req.bits.masked := !cVm
      u.req.bits.vs1 := fpScalarVfReg.?(fpScalarSplat, fpSeqVs1)
      u.req.bits.vs2 := fpSeqVs2
      u.req.bits.vs2Hi := fpSeqVs2Hi
      u.req.bits.vd := fpSeqVd
      u.req.bits.elemActive := elemAct4
      u.req.bits.byteMask := bm0
      u.req.bits.byteMaskHi := bm1
      when(u.req.valid & u.req.ready) { state := sExecWait }
    }

    val nextWord = (fpWord + 1.U(wordBits)).asBits.bits(wordBits - 1, 0).asUInt
    val nextWordExt = ((0.B(1) ## fpWord.asBits).asUInt + 1.U(wordBits + 1)).asBits.bits(wordBits, 0).asUInt
    val isLastWord = nextWordExt >= fpTotalWords

    when(state === sExecWait) {
      fp0.io.resp.ready := true.B
      when(fp0.io.resp.valid) {
        val r = fp0.io.resp.bits
        fpFlagsAcc := (fpFlagsAcc.asBits | r.fflags.asBits).asUInt
        fpSeqResLo := r.result
        fpSeqResHi := r.resultHi
        fpSeqBM0   := r.byteMask
        fpSeqBM1   := r.byteMaskHi
        when(fpWrMaskReg) {
          val bitPos = baseElem.asBits.bits(5, 0).asUInt
          val addEn = (cSew === 2.U(2)).?(
            ((0.B(62) ## elemAct4.asBits.bits(1, 0)).asUInt << bitPos).asBits.bits(63, 0).asUInt,
            ((0.B(63) ## elemAct4.asBits.bits(0, 0)).asUInt << bitPos).asBits.bits(63, 0).asUInt
          )
          val addVal = (cSew === 2.U(2)).?(
            ((0.B(62) ## (r.maskResult.asBits.bits(1, 0) & elemAct4.asBits.bits(1, 0))).asUInt << bitPos).asBits.bits(63, 0).asUInt,
            ((0.B(63) ## (r.maskResult.asBits.bits(0, 0) & elemAct4.asBits.bits(0, 0))).asUInt << bitPos).asBits.bits(63, 0).asUInt
          )
          fpMaskEnWord := (fpMaskEnWord.asBits | addEn.asBits).asUInt
          fpMaskWord   := (fpMaskWord.asBits | addVal.asBits).asUInt
          val endOfMaskWord = (cSew === 2.U(2)).?(bitPos === 62.U(6), bitPos === 63.U(6))
          when(endOfMaskWord | isLastWord) {
            fpMaskCurWord := (0.B(6) ## baseElem.asBits.bits(vlBits - 1, 6)).asUInt
            fpMaskFinal   := isLastWord
            fpMaskFlushSt := 0.U(2)
            state         := sMaskFlush
          }.otherwise {
            fpWord   := nextWord
            fpSeqSub := 0.U(3)
            state    := sRdReq
          }
        }.otherwise {
          state := sWr0
        }
      }
    }

    val (wr0Lane, wr0Addr) = wordToLaneAndAddr(cVd, fpWidReg.?(w2, fpWord), lanes, lanesShift, wordsShift, addrBits, wordBits)
    val (wr1Lane, wr1Addr) = wordToLaneAndAddr(cVd, w2p1, lanes, lanesShift, wordsShift, addrBits, wordBits)

    when(state === sWr0) {
      when(fpSeqBM0 === 0.U(8)) {
        state := sWr1
        when(!fpWidReg) {
          when(isLastWord) {
            initCommit(parameter, commitBuf, disp.tag, cVd)
            commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
            commitBuf.setVsDirty := true.B
            commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
            commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
            state := sCommit
          }.otherwise {
            fpWord := nextWord; fpSeqSub := 0.U(3); state := sRdReq
          }
        }
      }.otherwise {
        for l <- 0 until lanes do
          val sel = if lanes == 1 then true.B else wr0Lane === l.U(lanesShift)
          vrf.io.lanes(l).auxWrite.req.valid := sel
          vrf.io.lanes(l).auxWrite.req.bits.addr := wr0Addr
          vrf.io.lanes(l).auxWrite.req.bits.data := fpSeqResLo
          vrf.io.lanes(l).auxWrite.req.bits.byteMask := fpSeqBM0
          when(sel & vrf.io.lanes(l).auxWrite.req.ready) {
            when(fpWidReg) { state := sWr1 }
            .otherwise {
              when(isLastWord) {
                initCommit(parameter, commitBuf, disp.tag, cVd)
                commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
                commitBuf.setVsDirty := true.B
                commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
                commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
                state := sCommit
              }.otherwise {
                fpWord := nextWord; fpSeqSub := 0.U(3); state := sRdReq
              }
            }
          }
      }
    }

    when(state === sWr1) {
      when(fpSeqBM1 === 0.U(8)) {
        when(isLastWord) {
          initCommit(parameter, commitBuf, disp.tag, cVd)
          commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
          commitBuf.setVsDirty := true.B
          commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
          commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
          state := sCommit
        }.otherwise {
          fpWord := nextWord; fpSeqSub := 0.U(3); state := sRdReq
        }
      }.otherwise {
        for l <- 0 until lanes do
          val sel = if lanes == 1 then true.B else wr1Lane === l.U(lanesShift)
          vrf.io.lanes(l).auxWrite.req.valid := sel
          vrf.io.lanes(l).auxWrite.req.bits.addr := wr1Addr
          vrf.io.lanes(l).auxWrite.req.bits.data := fpSeqResHi
          vrf.io.lanes(l).auxWrite.req.bits.byteMask := fpSeqBM1
          when(sel & vrf.io.lanes(l).auxWrite.req.ready) {
            when(isLastWord) {
              initCommit(parameter, commitBuf, disp.tag, cVd)
              commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
              commitBuf.setVsDirty := true.B
              commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
              commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
              state := sCommit
            }.otherwise {
              fpWord := nextWord; fpSeqSub := 0.U(3); state := sRdReq
            }
          }
      }
    }

    val (mkLane, mkAddr) = wordToLaneAndAddr(cVd, fpMaskCurWord, lanes, lanesShift, wordsShift, addrBits, wordBits)
    when(state === sMaskFlush) {
      when(fpMaskEnWord === 0.U(64)) {
        when(fpMaskFinal) {
          initCommit(parameter, commitBuf, disp.tag, cVd)
          commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
          commitBuf.setVsDirty := true.B
          commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
          commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
          state := sCommit
        }.otherwise {
          fpMaskWord := 0.U(64); fpMaskEnWord := 0.U(64)
          fpWord := nextWord; fpSeqSub := 0.U(3); state := sRdReq
        }
      }.otherwise {
        when(fpMaskFlushSt === 0.U(2)) {
          for l <- 0 until lanes do
            val sel = if lanes == 1 then true.B else mkLane === l.U(lanesShift)
            vrf.io.lanes(l).auxRead.req.valid := sel
            vrf.io.lanes(l).auxRead.req.bits.addr := mkAddr
            when(sel & vrf.io.lanes(l).auxRead.req.ready) { fpMaskFlushSt := 1.U(2) }
        }
        when(fpMaskFlushSt === 1.U(2)) {
          for l <- 0 until lanes do
            val sel = if lanes == 1 then true.B else mkLane === l.U(lanesShift)
            vrf.io.lanes(l).auxRead.resp.ready := sel
            when(sel & vrf.io.lanes(l).auxRead.resp.valid) {
              fpMaskOldWord := vrf.io.lanes(l).auxRead.resp.bits.data
              fpMaskFlushSt := 2.U(2)
            }
        }
        when(fpMaskFlushSt === 2.U(2)) {
          val merged = ((fpMaskOldWord.asBits & ~fpMaskEnWord.asBits) | (fpMaskWord.asBits & fpMaskEnWord.asBits)).asUInt
          for l <- 0 until lanes do
            val sel = if lanes == 1 then true.B else mkLane === l.U(lanesShift)
            vrf.io.lanes(l).auxWrite.req.valid := sel
            vrf.io.lanes(l).auxWrite.req.bits.addr := mkAddr
            vrf.io.lanes(l).auxWrite.req.bits.data := merged
            vrf.io.lanes(l).auxWrite.req.bits.byteMask := 0xff.U(8)
            when(sel & vrf.io.lanes(l).auxWrite.req.ready) {
              fpMaskWord := 0.U(64); fpMaskEnWord := 0.U(64); fpMaskFlushSt := 0.U(2)
              when(fpMaskFinal) {
                initCommit(parameter, commitBuf, disp.tag, cVd)
                commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
                commitBuf.setVsDirty := true.B
                commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
                commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
                state := sCommit
              }.otherwise {
                fpWord := nextWord; fpSeqSub := 0.U(3); state := sRdReq
              }
            }
        }
      }
    }

  private def connectFpRedAndMisc(
      parameter: DitDahA1Parameter,
      vrf: Instance[DitDahA1VectorVrfIO, DitDahA1UnitProbe],
      fp0: Instance[DitDahA1VectorFpIO, DitDahA1UnitProbe],
      state: Reg[UInt], disp: Reg[VectorDispatch], commitBuf: Reg[VectorCommit],
      sRedInitReq: Const[UInt], sRedInitWait: Const[UInt], sRedStep: Const[UInt], sRedWait: Const[UInt],
      sMvSlide: Const[UInt], sMvSlideWait: Const[UInt], sCommit: Const[UInt],
      fpOpReg: Reg[UInt], fpKindReg: Reg[UInt], fpWidenRedReg: Reg[Bool],
      fpFlagsAcc: Reg[UInt], fpMaskSnap: Reg[UInt],
      fpElem: Reg[UInt], fpRedAcc: Reg[UInt], fpRedPhase: Reg[UInt],
      fpSlidePhase: Reg[UInt], fpTmp: Reg[UInt],
      fpScalarSplat: Referable[UInt], cVd: Referable[UInt], cVs1: Referable[UInt], cVs2: Referable[UInt],
      cVm: Referable[Bool], cSew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Unit =
    val lanes = parameter.vectorLanes
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val wordBits = vlBits

    def baseAddr0(reg: Referable[UInt])(using Block): Referable[UInt] =
      if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt

    when(state === sRedInitReq) {
      vrf.io.lanes(0).auxRead.req.valid := true.B
      vrf.io.lanes(0).auxRead.req.bits.addr := baseAddr0(cVs1)
      when(vrf.io.lanes(0).auxRead.req.ready) { state := sRedInitWait }
    }

    when(state === sRedInitWait) {
      vrf.io.lanes(0).auxRead.resp.ready := true.B
      when(vrf.io.lanes(0).auxRead.resp.valid) {
        fpRedAcc := vrf.io.lanes(0).auxRead.resp.bits.data
        fpRedPhase := 0.U(2)
        state := sRedStep
      }
    }

    val redWordIdx = (cSew === 2.U(2)).?((0.B(1) ## fpElem.asBits.bits(vlBits - 1, 1)).asUInt, fpElem)
    val (redLane, redAddr) = wordToLaneAndAddr(cVs2, redWordIdx, lanes, lanesShift, wordsShift, addrBits, wordBits)
    val redElemActive = cVm | (fpMaskSnap >> fpElem.asBits.bits(vstartBits - 1, 0).asUInt).asBits.bit(0)

    when(state === sRedStep) {
      when(fpElem >= disp.csr.vl) {
        vrf.io.lanes(0).auxWrite.req.valid := true.B
        vrf.io.lanes(0).auxWrite.req.bits.addr := baseAddr0(cVd)
        vrf.io.lanes(0).auxWrite.req.bits.data := fpRedAcc
        vrf.io.lanes(0).auxWrite.req.bits.byteMask := ((cSew === 2.U(2)) & !fpWidenRedReg).?(0x0f.U(8), 0xff.U(8))
        when(vrf.io.lanes(0).auxWrite.req.ready) {
          initCommit(parameter, commitBuf, disp.tag, cVd)
          commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
          commitBuf.setVsDirty := true.B
          commitBuf.fpFlags.foreach(_ := fpFlagsAcc)
          commitBuf.setFpDirty.foreach(_ := fpFlagsAcc =/= 0.U(5))
          state := sCommit
        }
      }.otherwise {
        when(!redElemActive) {
          fpElem := (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        }.otherwise {
          when(fpRedPhase === 0.U(2)) {
            for l <- 0 until lanes do
              val sel = if lanes == 1 then true.B else redLane === l.U(lanesShift)
              vrf.io.lanes(l).auxRead.req.valid := sel
              vrf.io.lanes(l).auxRead.req.bits.addr := redAddr
              when(sel & vrf.io.lanes(l).auxRead.req.ready) { fpRedPhase := 1.U(2) }
          }
          when(fpRedPhase === 1.U(2)) {
            for l <- 0 until lanes do
              val sel = if lanes == 1 then true.B else redLane === l.U(lanesShift)
              vrf.io.lanes(l).auxRead.resp.ready := sel
              when(sel & vrf.io.lanes(l).auxRead.resp.valid) {
                val rawW = vrf.io.lanes(l).auxRead.resp.bits.data
                val elem32 = fpElem.asBits.bit(0).?(rawW.asBits.bits(63, 32), rawW.asBits.bits(31, 0))
                fpTmp := (cSew === 2.U(2)).?((0.B(32) ## elem32).asUInt, rawW)
                fpRedPhase := 2.U(2)
              }
          }
          when(fpRedPhase === 2.U(2)) {
            val u = fp0.io
            u.req.valid := true.B
            u.req.bits.op := fpOpReg
            u.req.bits.sew := cSew
            u.req.bits.frm := disp.csr.frm
            u.req.bits.widening := fpWidenRedReg
            u.req.bits.narrowing := false.B
            u.req.bits.vs2 := fpRedAcc
            u.req.bits.vs1 := fpTmp
            u.req.bits.elemActive := 1.U(4)
            when(u.req.valid & u.req.ready) { state := sRedWait }
          }
        }
      }
    }

    when(state === sRedWait) {
      fp0.io.resp.ready := true.B
      when(fp0.io.resp.valid) {
        fpRedAcc := fp0.io.resp.bits.result
        fpFlagsAcc := (fpFlagsAcc.asBits | fp0.io.resp.bits.fflags.asBits).asUInt
        fpElem := (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        fpRedPhase := 0.U(2)
        state := sRedStep
      }
    }

    val isMvFS   = fpKindReg === VectorFpOp.KindMvFS.U(3)
    val isMvSF   = fpKindReg === VectorFpOp.KindMvSF.U(3)
    val isSlideU = fpKindReg === VectorFpOp.KindSlide1Up.U(3)
    val vlMinus1 = (disp.csr.vl - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
    val slideIsEdge = isSlideU.?(fpElem === 0.U(vlBits), fpElem === vlMinus1)
    val slideSrcElem = isSlideU.?(
      (fpElem === 0.U(vlBits)).?(0.U(vlBits), (fpElem - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt),
      (fpElem === vlMinus1).?(fpElem, (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt)
    )
    val slSrcWord = (cSew === 2.U(2)).?((0.B(1) ## slideSrcElem.asBits.bits(vlBits - 1, 1)).asUInt, slideSrcElem)
    val slDstWord = (cSew === 2.U(2)).?((0.B(1) ## fpElem.asBits.bits(vlBits - 1, 1)).asUInt, fpElem)
    val (slRdLane, slRdAddr) = wordToLaneAndAddr(cVs2, slSrcWord, lanes, lanesShift, wordsShift, addrBits, wordBits)
    val (slWrLane, slWrAddr) = wordToLaneAndAddr(cVd, slDstWord, lanes, lanesShift, wordsShift, addrBits, wordBits)
    val slActive = cVm | (fpMaskSnap >> fpElem.asBits.bits(vstartBits - 1, 0).asUInt).asBits.bit(0)

    when(state === sMvSlide) {
      when(isMvFS) {
        when(fpSlidePhase === 0.U(3)) {
          vrf.io.lanes(0).auxRead.req.valid := true.B
          vrf.io.lanes(0).auxRead.req.bits.addr := baseAddr0(cVs2)
          when(vrf.io.lanes(0).auxRead.req.ready) { fpSlidePhase := 1.U(3) }
        }
        when(fpSlidePhase === 1.U(3)) {
          vrf.io.lanes(0).auxRead.resp.ready := true.B
          when(vrf.io.lanes(0).auxRead.resp.valid) {
            val raw0 = vrf.io.lanes(0).auxRead.resp.bits.data
            val boxed = (cSew === 2.U(2)).?((BigInt("ffffffff", 16).B(32) ## raw0.asBits.bits(31, 0)).asUInt, raw0)
            initCommit(parameter, commitBuf, disp.tag, cVd)
            commitBuf.fpWrite.foreach(_ := true.B)
            commitBuf.scalarResult := boxed
            commitBuf.setFpDirty.foreach(_ := true.B)
            commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
            commitBuf.setVsDirty := disp.csr.vstart =/= 0.U(vstartBits)
            state := sCommit
          }
        }
      }.otherwise {
        when(isMvSF) {
          vrf.io.lanes(0).auxWrite.req.valid := true.B
          vrf.io.lanes(0).auxWrite.req.bits.addr := baseAddr0(cVd)
          vrf.io.lanes(0).auxWrite.req.bits.data := fpScalarSplat
          vrf.io.lanes(0).auxWrite.req.bits.byteMask := (cSew === 2.U(2)).?(0x0f.U(8), 0xff.U(8))
          when(vrf.io.lanes(0).auxWrite.req.ready) {
            initCommit(parameter, commitBuf, disp.tag, cVd)
            commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
            commitBuf.setVsDirty := true.B
            state := sCommit
          }
        }.otherwise {
          when(fpElem >= disp.csr.vl) {
            initCommit(parameter, commitBuf, disp.tag, cVd)
            commitBuf.writeVstart := true.B; commitBuf.nextVstart := 0.U(vstartBits)
            commitBuf.setVsDirty := true.B
            state := sCommit
          }.otherwise {
            when(fpSlidePhase === 0.U(3)) {
              for l <- 0 until lanes do
                val sel = if lanes == 1 then true.B else slRdLane === l.U(lanesShift)
                vrf.io.lanes(l).auxRead.req.valid := sel
                vrf.io.lanes(l).auxRead.req.bits.addr := slRdAddr
                when(sel & vrf.io.lanes(l).auxRead.req.ready) { fpSlidePhase := 1.U(3) }
            }
            when(fpSlidePhase === 1.U(3)) {
              for l <- 0 until lanes do
                val sel = if lanes == 1 then true.B else slRdLane === l.U(lanesShift)
                vrf.io.lanes(l).auxRead.resp.ready := sel
                when(sel & vrf.io.lanes(l).auxRead.resp.valid) {
                  val rawW = vrf.io.lanes(l).auxRead.resp.bits.data
                  val e32 = slideSrcElem.asBits.bit(0).?(rawW.asBits.bits(63, 32), rawW.asBits.bits(31, 0))
                  val srcVal = (cSew === 2.U(2)).?((e32 ## e32).asUInt, rawW)
                  fpTmp := slideIsEdge.?(fpScalarSplat, srcVal)
                  fpSlidePhase := 2.U(3)
                }
            }
            when(fpSlidePhase === 2.U(3)) {
              val u = fp0.io
              u.req.valid := true.B
              u.req.bits.op := VectorFpOp.MoveBits.U(6)
              u.req.bits.sew := cSew
              u.req.bits.frm := disp.csr.frm
              u.req.bits.vs1 := fpTmp
              u.req.bits.elemActive := 1.U(4)
              when(u.req.valid & u.req.ready) { state := sMvSlideWait }
            }
            when(fpSlidePhase === 3.U(3)) {
              val wrMask = slActive.?(
                (cSew === 2.U(2)).?(fpElem.asBits.bit(0).?(0xf0.U(8), 0x0f.U(8)), 0xff.U(8)),
                0.U(8)
              )
              for l <- 0 until lanes do
                val sel = if lanes == 1 then true.B else slWrLane === l.U(lanesShift)
                vrf.io.lanes(l).auxWrite.req.valid := sel
                vrf.io.lanes(l).auxWrite.req.bits.addr := slWrAddr
                vrf.io.lanes(l).auxWrite.req.bits.data := fpTmp
                vrf.io.lanes(l).auxWrite.req.bits.byteMask := wrMask
                when(sel & vrf.io.lanes(l).auxWrite.req.ready) {
                  fpElem := (fpElem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
                  fpSlidePhase := 0.U(3)
                }
            }
          }
        }
      }
    }

    when(state === sMvSlideWait) {
      fp0.io.resp.ready := true.B
      when(fp0.io.resp.valid) {
        fpTmp := fp0.io.resp.bits.result
        fpSlidePhase := 3.U(3)
        state := sMvSlide
      }
    }
