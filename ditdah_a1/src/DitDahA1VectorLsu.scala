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
object DitDahA1VectorLsu extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorLsuIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorLsu"

  private def regGroupAligned(reg: Referable[UInt], emulLog2: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val ok = Wire(Bool())
    ok := true.B
    when(emulLog2 === 1.U(2)) { ok := !reg.asBits.bit(0) }
    when(emulLog2 === 2.U(2)) { ok := reg.asBits.bits(1, 0) === 0.B(2) }
    when(emulLog2 === 3.U(2)) { ok := reg.asBits.bits(2, 0) === 0.B(3) }
    ok

  private def emulToRegs(emulLog2: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val regs = Wire(UInt(4))
    regs := 1.U(4)
    when(emulLog2 === 1.U(2)) { regs := 2.U(4) }
    when(emulLog2 === 2.U(2)) { regs := 4.U(4) }
    when(emulLog2 === 3.U(2)) { regs := 8.U(4) }
    regs

  private def mul4(a: Referable[UInt], b: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val a7 = (0.B(3) ## a.asBits).asUInt
    val p0 = b.asBits.bit(0).?(a7, 0.U(7))
    val p1 = b.asBits.bit(1).?((a7.asBits.bits(5, 0) ## 0.B(1)).asUInt, 0.U(7))
    val p2 = b.asBits.bit(2).?((a7.asBits.bits(4, 0) ## 0.B(2)).asUInt, 0.U(7))
    val p3 = b.asBits.bit(3).?((a7.asBits.bits(3, 0) ## 0.B(3)).asUInt, 0.U(7))
    ((p0 + p1).asBits.bits(6, 0).asUInt + (p2 + p3).asBits.bits(6, 0).asUInt).asBits.bits(6, 0).asUInt

  /** Decode all 58 base RVV 1.0 load/store opcodes (310 mnemonics including nf=1..7 segments).
    * Encodes data register-group stride log2(max(1, EMUL_data)) in indexEew for unit/strided
    * and in stride[1:0] for indexed requests (default 0 => stride 1).
    */
  def decodeLsu(
      parameter: DitDahA1Parameter,
      disp: Referable[VectorDispatch],
      v0Full: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[Bool], Referable[VectorLsuReq]) =
    val insn = disp.instruction.asBits
    val opcode = insn.bits(6, 0)
    val vd = insn.bits(11, 7).asUInt
    val f3 = insn.bits(14, 12)
    val vs2 = insn.bits(24, 20).asUInt
    val vm = insn.bit(25)
    val mop = insn.bits(27, 26).asUInt
    val mew = insn.bit(28)
    val nf = insn.bits(31, 29).asUInt

    val isLoad = opcode === 0x07.B(7)
    val isStore = opcode === 0x27.B(7)
    val f3Vec = (f3 === 0.B(3)) | (f3 === 5.B(3)) | (f3 === 6.B(3)) | (f3 === 7.B(3))
    val isLsuOp = (isLoad | isStore) & f3Vec

    val encEew = Wire(UInt(2))
    encEew := 0.U(2)
    when(f3 === 5.B(3)) { encEew := 1.U(2) }
    when(f3 === 6.B(3)) { encEew := 2.U(2) }
    when(f3 === 7.B(3)) { encEew := 3.U(2) }

    val isUnit = mop === 0.U(2)
    val isStrided = mop === 2.U(2)
    val isIndexed = mop.asBits.bit(0)
    val isUnitNormal = isUnit & (vs2 === 0.U(5))
    val isWholeReg = isUnit & (vs2 === 8.U(5))
    val isMaskMem = isUnit & (vs2 === 11.U(5))
    val isFof = isUnit & isLoad & (vs2 === 16.U(5))

    val vill = disp.csr.vtype.asBits.bit(63)
    val vsew = disp.csr.vtype.asBits.bits(4, 3).asUInt
    val vlmul = disp.csr.vtype.asBits.bits(2, 0).asUInt
    val sLmul = (vlmul.asBits.bit(2).?(3.B(2), 0.B(2)) ## vlmul.asBits).asSInt
    val sEncEew = (0.B(3) ## encEew.asBits).asSInt
    val sVsew = (0.B(3) ## vsew.asBits).asSInt
    val sEmulEnc = ((sLmul + sEncEew) - sVsew).asBits.bits(4, 0).asSInt
    val emulEncLegal = (sEmulEnc >= (-3).S(5)) & (sEmulEnc <= 3.S(5))

    val emulEncLog2 = (sEmulEnc <= 0.S(5)).?(0.U(2), sEmulEnc.asBits.bits(1, 0).asUInt)
    val emulLmulLog2 = (sLmul <= 0.S(5)).?(0.U(2), sLmul.asBits.bits(1, 0).asUInt)
    val dataEmulLog2 = isIndexed.?(emulLmulLog2, emulEncLog2)
    val dataEmulRegs = emulToRegs(dataEmulLog2)
    val idxEmulRegs = emulToRegs(emulEncLog2)
    val nfields = ((0.B(1) ## nf.asBits).asUInt + 1.U(4)).asBits.bits(3, 0).asUInt
    val totalDataRegs = mul4(dataEmulRegs, nfields)
    val segCountOk = totalDataRegs <= 8.U(7)
    val vdEnd = ((0.B(2) ## vd.asBits).asUInt + totalDataRegs).asBits.bits(6, 0).asUInt
    val vdNoWrap = vdEnd <= 32.U(7)
    val vdAligned = regGroupAligned(vd, dataEmulLog2)
    val vs2Aligned = regGroupAligned(vs2, emulEncLog2)
    val maskNoOverlap = isStore | vm | (vd =/= 0.U(5))

    val vs2End = ((0.B(2) ## vs2.asBits).asUInt + (0.B(3) ## idxEmulRegs.asBits).asUInt).asBits.bits(6, 0).asUInt
    val vdExt = (0.B(2) ## vd.asBits).asUInt
    val vs2Ext = (0.B(2) ## vs2.asBits).asUInt
    val idxOverlaps = (vdExt < vs2End) & (vs2Ext < vdEnd)
    val idxOverlapLegal = isStore | !idxOverlaps | (
      (nf === 0.U(3)) & (
        (vsew === encEew) |
        ((vsew < encEew) & (vd === vs2)) |
        ((vsew > encEew) & (dataEmulRegs > idxEmulRegs) & (vs2End === vdEnd))
      )
    )

    val wholeNfOk = (nf === 0.U(3)) | (nf === 1.U(3)) | (nf === 3.U(3)) | (nf === 7.U(3))
    val wholeAlignOk = (vd.asBits & (0.B(2) ## nf.asBits)).asUInt === 0.U(5)
    val wholeLegal = isWholeReg & !mew & wholeNfOk & vm & (!isStore | (encEew === 0.U(2))) & wholeAlignOk
    val maskLegal = isMaskMem & !vill & !mew & (nf === 0.U(3)) & vm & (encEew === 0.U(2))
    val normalLegal = (isUnitNormal | isFof | isStrided) & !vill & !mew & emulEncLegal &
      segCountOk & vdAligned & vdNoWrap & maskNoOverlap
    val indexedLegal = isIndexed & !vill & !mew & emulEncLegal &
      segCountOk & vdAligned & vs2Aligned & vdNoWrap & maskNoOverlap & idxOverlapLegal
    val legal = isLsuOp & (wholeLegal | maskLegal | normalLegal | indexedLegal)

    val req = Wire(new VectorLsuReq(parameter))
    req.tag := disp.tag
    req.isStore := isStore
    req.mode := mop
    req.fof := isFof
    req.wholeReg := isWholeReg
    req.maskMem := isMaskMem
    req.nf := nf
    req.dataEew := isIndexed.?(vsew, (isMaskMem | (isWholeReg & isStore)).?(0.U(2), encEew))
    req.indexEew := isIndexed.?(encEew, dataEmulLog2)
    req.masked := !vm & !isWholeReg & !isMaskMem
    req.ta := disp.csr.vtype.asBits.bit(6)
    req.ma := disp.csr.vtype.asBits.bit(7)
    req.vl := disp.csr.vl
    req.vstart := disp.csr.vstart
    req.vd := vd
    req.vs2 := vs2
    req.baseAddr := disp.scalar1
    req.stride := isStrided.?(disp.scalar2, (0.B(62) ## dataEmulLog2.asBits).asUInt)
    req.v0Mask := v0Full
    req.privilege := disp.privilege
    req.virtualMode.foreach(_ := disp.virtualMode.get)
    req.pointerMask.foreach(_ := disp.pointerMask.get)
    req.virtualPointers.foreach(_ := disp.virtualPointers.get)
    req.debugMode.foreach(_ := disp.debugMode.get)
    (isLsuOp, legal, req)

  private def computeEvl(parameter: DitDahA1Parameter, req: Referable[VectorLsuReq])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val vlBits = parameter.vectorVlBits
    val vlen = parameter.vectorVlen
    val maskSum = ((0.B(1) ## req.vl.asBits).asUInt + 7.U(vlBits + 1)).asBits.bits(vlBits, 3)
    val maskEvl = (0.B(2) ## maskSum).asUInt
    val perReg = Wire(UInt(vlBits))
    perReg := (vlen / 8).U(vlBits)
    when(req.dataEew === 1.U(2)) { perReg := (vlen / 16).U(vlBits) }
    when(req.dataEew === 2.U(2)) { perReg := (vlen / 32).U(vlBits) }
    when(req.dataEew === 3.U(2)) { perReg := (vlen / 64).U(vlBits) }
    val wholeEvl = Wire(UInt(vlBits))
    wholeEvl := perReg
    when(req.nf === 1.U(3)) { wholeEvl := (perReg.asBits.bits(vlBits - 2, 0) ## 0.B(1)).asUInt }
    when(req.nf === 3.U(3)) { wholeEvl := (perReg.asBits.bits(vlBits - 3, 0) ## 0.B(2)).asUInt }
    when(req.nf === 7.U(3)) { wholeEvl := (perReg.asBits.bits(vlBits - 4, 0) ## 0.B(3)).asUInt }
    val evl = Wire(UInt(vlBits))
    evl := req.vl
    when(req.maskMem) { evl := maskEvl }
    when(req.wholeReg) { evl := wholeEvl }
    evl

  private def eewByteMask(eew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val m = Wire(UInt(8))
    m := 0x01.U(8)
    when(eew === 1.U(2)) { m := 0x03.U(8) }
    when(eew === 2.U(2)) { m := 0x0f.U(8) }
    when(eew === 3.U(2)) { m := 0xff.U(8) }
    m

  private def shiftLeftEew64(value: Referable[UInt], eew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val out = Wire(UInt(64))
    out := value
    when(eew === 1.U(2)) { out := (value.asBits.bits(62, 0) ## 0.B(1)).asUInt }
    when(eew === 2.U(2)) { out := (value.asBits.bits(61, 0) ## 0.B(2)).asUInt }
    when(eew === 3.U(2)) { out := (value.asBits.bits(60, 0) ## 0.B(3)).asUInt }
    out

  private def zeroExtendEew64(raw: Referable[UInt], eew: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val out = Wire(UInt(64))
    out := raw
    when(eew === 0.U(2)) { out := (0.B(56) ## raw.asBits.bits(7, 0)).asUInt }
    when(eew === 1.U(2)) { out := (0.B(48) ## raw.asBits.bits(15, 0)).asUInt }
    when(eew === 2.U(2)) { out := (0.B(32) ## raw.asBits.bits(31, 0)).asUInt }
    out

  private def mulElemNfields64(elem64: Referable[UInt], nfields: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val t0 = nfields.asBits.bit(0).?(elem64, 0.U(64))
    val t1 = nfields.asBits.bit(1).?((elem64.asBits.bits(62, 0) ## 0.B(1)).asUInt, 0.U(64))
    val t2 = nfields.asBits.bit(2).?((elem64.asBits.bits(61, 0) ## 0.B(2)).asUInt, 0.U(64))
    val t3 = nfields.asBits.bit(3).?((elem64.asBits.bits(60, 0) ## 0.B(3)).asUInt, 0.U(64))
    ((t0 + t1).asBits.bits(63, 0).asUInt + (t2 + t3).asBits.bits(63, 0).asUInt).asBits.bits(63, 0).asUInt

  private def vrfLocation(
      parameter: DitDahA1Parameter,
      reg: Referable[UInt],
      elem: Referable[UInt],
      eew: Referable[UInt]
  )(using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt], Referable[UInt]) =
    val lanes = parameter.vectorLanes
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val elem64 = (0.B(64 - vlBits) ## elem.asBits).asUInt
    val byteOff = shiftLeftEew64(elem64, eew).asBits.bits(vlBits + 2, 0).asUInt
    val byteInWord = byteOff.asBits.bits(2, 0).asUInt
    val wordTotal = byteOff.asBits.bits(vlBits + 2, 3).asUInt
    val targetLane = if lanes == 1 then 0.U(1) else wordTotal.asBits.bits(lanesShift - 1, 0).asUInt
    val wordDivL = if lanes == 1 then wordTotal else wordTotal.asBits.bits(vlBits - 1, lanesShift).asUInt
    val baseAddr = if wordsShift == 0 then reg else (reg.asBits ## 0.B(wordsShift)).asUInt
    val targetAddr = (baseAddr + wordDivL.asBits.bits(addrBits - 1, 0).asUInt).asBits.bits(addrBits - 1, 0).asUInt
    (targetLane, targetAddr, byteInWord)

  private def insertByte64(word: Referable[UInt], byteVal: Referable[UInt], idx: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    val bytes = (0 until 8).map { b =>
      val cur = word.asBits.bits(8 * b + 7, 8 * b)
      (idx === b.U(3)).?(byteVal.asBits.bits(7, 0), cur)
    }
    bytes.reverse.reduce(_ ## _).asUInt

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorLsuIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lanes = parameter.vectorLanes
    val wordsShift = Integer.numberOfTrailingZeros(parameter.vectorWordsPerRegPerLane)
    val lanesShift = Integer.numberOfTrailingZeros(lanes)
    val addrBits = parameter.vectorLaneAddrBits
    val vlBits = parameter.vectorVlBits
    val vstartBits = parameter.vectorVstartBits
    val wideBytes = parameter.vectorMemBytes
    val wideBytesShift = Integer.numberOfTrailingZeros(wideBytes)
    val wideWords = wideBytes / 8
    val wideWordsShift = Integer.numberOfTrailingZeros(wideWords)
    val wideSubBits = math.max(1, wideWordsShift)
    val wideGroupBits = math.max(1, lanesShift - wideWordsShift)

    val pmp = Option.when(parameter.pmpEntries != 0)(DitDahA1Pmp.instantiate(parameter))
    pmp.foreach { unit =>
      unit.io.state :<= io.pmp.get
      unit.io.fetch := false.B
      unit.io.atomic := false.B
      unit.io.pageSize.foreach(_ := 0.U(3))
      unit.io.executeRead.foreach(_ := false.B)
      unit.io.management.foreach(_ := false.B)
    }

    val sIdle = 0.U(5)
    val sInitStride = 1.U(5)
    val sElemCheck = 2.U(5)
    val sWideXlatReq = 3.U(5)
    val sWideXlatResp = 4.U(5)
    val sWidePerm = 5.U(5)
    val sWideVrfRdReq = 6.U(5)
    val sWideVrfRdWait = 7.U(5)
    val sWideMemReq = 8.U(5)
    val sWideMemResp = 9.U(5)
    val sWideVrfWr = 10.U(5)
    val sIdxRdReq = 11.U(5)
    val sIdxRdWait = 12.U(5)
    val sFieldAddr = 13.U(5)
    val sSlowXlatReq = 14.U(5)
    val sSlowXlatResp = 15.U(5)
    val sSlowPerm = 16.U(5)
    val sSlowVrfRdReq = 17.U(5)
    val sSlowVrfRdWait = 18.U(5)
    val sSlowMemReq = 19.U(5)
    val sSlowMemResp = 20.U(5)
    val sSlowVrfWr = 21.U(5)
    val sResp = 22.U(5)

    val state = RegInit(sIdle)
    val flushed = RegInit(false.B)
    val vrfDrainCnt = RegInit(0.U(2))
    when(vrfDrainCnt =/= 0.U(2)) { vrfDrainCnt := (vrfDrainCnt - 1.U(2)).asBits.bits(1, 0).asUInt }
    val widePortOnline = RegInit(false.B)
    when(io.wideMem.request.ready) { widePortOnline := true.B }

    val reqBuf = Reg(new VectorLsuReq(parameter))
    val respBuf = Reg(new VectorLsuResp(parameter))
    val evlReg = RegInit(0.U(vlBits))
    val elem = RegInit(0.U(vlBits))
    val fieldIdx = RegInit(0.U(3))
    val completedAny = RegInit(false.B)

    val stridedBase = RegInit(0.U(64))
    val strideAcc = RegInit(0.U(64))
    val strideMulRem = RegInit(0.U(vstartBits))
    val lsuIdxVal = RegInit(0.U(64))

    val lsuVa = RegInit(0.U(64))
    val lsuPa = RegInit(0.U(64))
    val lsuPbmt = Option.when(parameter.enableSvpbmt)(RegInit(0.U(2)))
    val lsuData = RegInit(0.U(64))

    val isFrag = RegInit(false.B)
    val fragChecking = RegInit(false.B)
    val subByte = RegInit(0.U(3))
    val fragBaseRawVa = RegInit(0.U(64))

    val wideSubIdx = RegInit(0.U(wideSubBits))
    val wideBuf = Seq.fill(wideWords)(Reg(UInt(64)))
    val wideRdSent = Seq.fill(wideWords)(RegInit(false.B))
    val wideRdGot = Seq.fill(wideWords)(RegInit(false.B))
    val wideWrSent = Seq.fill(wideWords)(RegInit(false.B))

    val isUnit = reqBuf.mode === 0.U(2)
    val isStrided = reqBuf.mode === 2.U(2)
    val isIndexed = reqBuf.mode.asBits.bit(0)
    val effNf = (reqBuf.wholeReg | reqBuf.maskMem).?(0.U(3), reqBuf.nf)
    val effNfields = ((0.B(1) ## effNf.asBits).asUInt + 1.U(4)).asBits.bits(3, 0).asUInt
    val effDataEew = (reqBuf.maskMem | (reqBuf.wholeReg & reqBuf.isStore)).?(0.U(2), reqBuf.dataEew)
    val effMasked = reqBuf.masked & !reqBuf.wholeReg & !reqBuf.maskMem
    val emulLog2 = isIndexed.?(reqBuf.stride.asBits.bits(1, 0).asUInt, reqBuf.indexEew)
    val reqVstartExt = (0.B(vlBits - vstartBits) ## reqBuf.vstart.asBits).asUInt

    val fieldStep = Wire(UInt(5))
    fieldStep := (0.B(2) ## fieldIdx.asBits).asUInt
    when(emulLog2 === 1.U(2)) { fieldStep := (0.B(1) ## fieldIdx.asBits ## 0.B(1)).asUInt }
    when(emulLog2 === 2.U(2)) { fieldStep := (fieldIdx.asBits ## 0.B(2)).asUInt }
    val fieldReg = (reqBuf.vd + fieldStep).asBits.bits(4, 0).asUInt

    val (idxLane, idxLaneAddr, idxByteInWord) = vrfLocation(parameter, reqBuf.vs2, elem, reqBuf.indexEew)
    val (dataLane, dataLaneAddr, dataByteInWord) = vrfLocation(parameter, fieldReg, elem, effDataEew)

    val elemsPerWide = Wire(UInt(vlBits))
    elemsPerWide := wideBytes.U(vlBits)
    when(effDataEew === 1.U(2)) { elemsPerWide := (wideBytes / 2).U(vlBits) }
    when(effDataEew === 2.U(2)) { elemsPerWide := (wideBytes / 4).U(vlBits) }
    when(effDataEew === 3.U(2)) { elemsPerWide := (wideBytes / 8).U(vlBits) }

    val elem64 = (0.B(64 - vlBits) ## elem.asBits).asUInt
    val unitElemByteOff = shiftLeftEew64(elem64, effDataEew)
    val remElems = (evlReg - elem).asBits.bits(vlBits - 1, 0).asUInt
    val wideChunkFinal = remElems <= elemsPerWide
    val wideWordTotal = unitElemByteOff.asBits.bits(vlBits + 2, 3).asUInt
    val wideWordDivL = if lanes == 1 then wideWordTotal else wideWordTotal.asBits.bits(vlBits - 1, lanesShift).asUInt
    val wideBaseAddr = if wordsShift == 0 then reqBuf.vd else (reqBuf.vd.asBits ## 0.B(wordsShift)).asUInt
    val wideLaneAddr = (wideBaseAddr + wideWordDivL.asBits.bits(addrBits - 1, 0).asUInt).asBits.bits(addrBits - 1, 0).asUInt
    val wideGroupSel =
      if lanes == wideWords then 0.U(wideGroupBits)
      else wideWordTotal.asBits.bits(lanesShift - 1, wideWordsShift).asUInt
    val wideLaneSel = (0 until lanes).map { l =>
      if lanes == wideWords then true.B
      else wideGroupSel === (l / wideWords).U(wideGroupBits)
    }

    val slowSize = isFrag.?(0.U(3), (0.B(1) ## effDataEew.asBits).asUInt)
    val slowBaseMask = isFrag.?(0x01.U(8), eewByteMask(effDataEew))
    val slowStoreData = isFrag.?((lsuData >> (subByte.asBits ## 0.B(3)).asUInt).asBits.bits(63, 0).asUInt, lsuData)
    val slowMask = reqBuf.isStore.?(slowBaseMask, 0.U(8))
    val wideSubPa = (lsuPa + (0.B(61 - wideSubBits) ## wideSubIdx.asBits ## 0.B(3)).asUInt).asBits.bits(63, 0).asUInt

    // Helper: clear response buffer
    def initResp()(using Block): Unit =
      respBuf.tag := reqBuf.tag
      respBuf.fofTruncated := false.B
      respBuf.newVl := reqBuf.vl
      respBuf.nextVstart := 0.U(vstartBits)
      respBuf.setVsDirty := false.B
      respBuf.fault := false.B
      respBuf.cause := 0.U(64)
      respBuf.tval := 0.U(64)
      respBuf.guestValue.foreach(_ := 0.U(62))
      respBuf.implicitRead.foreach(_ := false.B)
      respBuf.gva.foreach(_ := false.B)

    def triggerFault(
        cause: Referable[UInt],
        tval: Referable[UInt],
        gVal: Option[Referable[UInt]] = None,
        impRd: Option[Referable[Bool]] = None
    )(using Block): Unit =
      initResp()
      fragChecking := false.B
      when(reqBuf.fof & (elem =/= 0.U(vlBits))) {
        respBuf.fofTruncated := true.B
        respBuf.newVl := elem
        respBuf.nextVstart := 0.U(vstartBits)
        respBuf.setVsDirty := true.B
      }.otherwise {
        respBuf.fault := true.B
        respBuf.cause := cause
        respBuf.tval := tval
        respBuf.nextVstart := elem.asBits.bits(vstartBits - 1, 0).asUInt
        respBuf.setVsDirty := (!reqBuf.isStore & completedAny) | (elem =/= reqVstartExt)
        gVal.foreach(v => respBuf.guestValue.foreach(_ := v))
        impRd.foreach(v => respBuf.implicitRead.foreach(_ := v))
        respBuf.gva.foreach(_ := reqBuf.virtualMode.get)
      }
      state := sResp

    def advanceFieldOrElem()(using Block): Unit =
      isFrag := false.B
      fragChecking := false.B
      subByte := 0.U(3)
      when(fieldIdx < effNf) {
        fieldIdx := (fieldIdx + 1.U(3)).asBits.bits(2, 0).asUInt
        state := sFieldAddr
      }.otherwise {
        fieldIdx := 0.U(3)
        elem := (elem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        when(isStrided) {
          stridedBase := (stridedBase + reqBuf.stride).asBits.bits(63, 0).asUInt
        }
        state := sElemCheck
      }

    // Default VRF port tie-offs (sIdle drains any stray read response safely)
    for l <- 0 until lanes do
      io.vrfRead(l).req.valid := false.B
      io.vrfRead(l).req.bits.addr := 0.U(addrBits)
      io.vrfRead(l).resp.ready := state === sIdle
      io.vrfWrite(l).req.valid := false.B
      io.vrfWrite(l).req.bits.addr := 0.U(addrBits)
      io.vrfWrite(l).req.bits.data := 0.U(64)
      io.vrfWrite(l).req.bits.byteMask := 0.U(8)

    // Wide memory port wiring
    val widePackedData = wideBuf.reverse.map(_.asBits).reduce(_ ## _).asUInt
    val wideFullMask = ((BigInt(1) << wideBytes) - 1).U(wideBytes)
    io.wideMem.request.valid := (state === sWideMemReq) & !flushed & !io.flush & (!reqBuf.isStore | io.storeAllowed)
    io.wideMem.request.bits.address := lsuPa
    io.wideMem.request.bits.data := widePackedData
    io.wideMem.request.bits.mask := reqBuf.isStore.?(wideFullMask, 0.U(wideBytes))
    io.wideMem.request.bits.write := reqBuf.isStore
    io.wideMem.request.bits.tag := 0.U(8)
    io.wideMem.request.bits.privileged := reqBuf.privilege =/= 0.U(2)
    io.wideMem.request.bits.pbmt.foreach(_ := lsuPbmt.get)
    io.wideMem.request.bits.debug.foreach(_ := reqBuf.debugMode.get)
    io.wideMem.response.ready := state === sWideMemResp

    // Slow memory port wiring
    io.slowMem.request.valid := (state === sSlowMemReq) & !flushed & !io.flush & (!reqBuf.isStore | io.storeAllowed)
    io.slowMem.request.bits.address := lsuPa
    io.slowMem.request.bits.data := slowStoreData
    io.slowMem.request.bits.size := slowSize
    io.slowMem.request.bits.mask := slowMask
    io.slowMem.request.bits.tag := 0.U(8)
    io.slowMem.request.bits.write := reqBuf.isStore
    io.slowMem.request.bits.fetch := false.B
    io.slowMem.request.bits.privileged := reqBuf.privilege =/= 0.U(2)
    io.slowMem.request.bits.atomic := false.B
    io.slowMem.request.bits.atomicOperation := 0.U(5)
    io.slowMem.request.bits.scEligible := false.B
    io.slowMem.request.bits.refillSize := 0.U(3)
    io.slowMem.request.bits.cacheOperation := 0.U(2)
    io.slowMem.request.bits.pbmt.foreach(_ := lsuPbmt.get)
    io.slowMem.request.bits.debug.foreach(_ := reqBuf.debugMode.get)
    io.slowMem.response.ready := state === sSlowMemResp

    // Translation port wiring (shared between wide fast path and element-exact slow path)
    io.translation.foreach { xlat =>
      xlat.request.valid := ((state === sSlowXlatReq) | (state === sWideXlatReq)) &
        !flushed & !io.flush & (!reqBuf.isStore | io.storeAllowed)
      xlat.request.bits.address := lsuVa
      xlat.request.bits.privilege := reqBuf.privilege
      xlat.request.bits.fetch := false.B
      xlat.request.bits.write := reqBuf.isStore
      xlat.request.bits.atomic := false.B
      xlat.request.bits.virtualMode.foreach(_ := reqBuf.virtualMode.get)
      xlat.request.bits.executeRead.foreach(_ := false.B)
      xlat.request.bits.management.foreach(_ := false.B)
      xlat.response.ready := (state === sSlowXlatResp) | (state === sWideXlatResp)
    }

    // PMP wiring (shared between sWidePerm and sSlowPerm)
    val inWidePerm = state === sWidePerm
    pmp.foreach { unit =>
      unit.io.address := inWidePerm.?(wideSubPa, lsuPa)
      unit.io.size := inWidePerm.?(3.U(3), slowSize)
      unit.io.write := reqBuf.isStore
      unit.io.privilege := reqBuf.privilege
    }

    val wideSubReq = Wire(new MemoryRequest(parameter))
    wideSubReq :<= io.slowMem.request.bits
    wideSubReq.address := wideSubPa
    wideSubReq.size := 3.U(3)
    wideSubReq.mask := reqBuf.isStore.?(0xff.U(8), 0.U(8))

    val lastElemAndField = (elem === (evlReg - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt) & (fieldIdx === effNf)
    io.faultFree := ((state === sResp) & !respBuf.fault) |
      ((state === sWideVrfWr) & wideChunkFinal) |
      ((state === sSlowVrfWr) & lastElemAndField)
    io.req.ready := (state === sIdle) & (vrfDrainCnt === 0.U(2))
    io.resp.valid := (state === sResp) & !flushed & !io.flush
    io.resp.bits :<= respBuf

    // -------------------------------------------------------------------------
    // Dispatch & Stride Initialization
    // -------------------------------------------------------------------------
    val incomingEvl = computeEvl(parameter, io.req.bits)
    val incomingVstartExt = (0.B(vlBits - vstartBits) ## io.req.bits.vstart.asBits).asUInt
    when(io.req.valid & io.req.ready & !io.flush) {
      reqBuf :<= io.req.bits
      flushed := false.B
      evlReg := incomingEvl
      elem := incomingVstartExt
      fieldIdx := 0.U(3)
      completedAny := false.B
      isFrag := false.B
      fragChecking := false.B
      subByte := 0.U(3)
      stridedBase := io.req.bits.baseAddr
      strideAcc := io.req.bits.stride
      strideMulRem := io.req.bits.vstart
      when((incomingEvl === 0.U(vlBits)) | (incomingVstartExt >= incomingEvl)) {
        respBuf.tag := io.req.bits.tag
        respBuf.fofTruncated := false.B
        respBuf.newVl := io.req.bits.vl
        respBuf.nextVstart := 0.U(vstartBits)
        respBuf.setVsDirty := io.req.bits.vstart =/= 0.U(vstartBits)
        respBuf.fault := false.B
        respBuf.cause := 0.U(64)
        respBuf.tval := 0.U(64)
        respBuf.guestValue.foreach(_ := 0.U(62))
        respBuf.implicitRead.foreach(_ := false.B)
        respBuf.gva.foreach(_ := false.B)
        state := sResp
      }.otherwise {
        when((io.req.bits.mode === 2.U(2)) & (io.req.bits.vstart =/= 0.U(vstartBits))) {
          state := sInitStride
        }.otherwise {
          state := sElemCheck
        }
      }
    }

    when(state === sInitStride) {
      when(strideMulRem.asBits.bit(0)) {
        stridedBase := (stridedBase + strideAcc).asBits.bits(63, 0).asUInt
      }
      strideAcc := (strideAcc.asBits.bits(62, 0) ## 0.B(1)).asUInt
      strideMulRem := (0.B(1) ## strideMulRem.asBits.bits(vstartBits - 1, 1)).asUInt
      when(strideMulRem.asBits.bits(vstartBits - 1, 1) === 0.B(vstartBits - 1)) {
        state := sElemCheck
      }
    }

    // -------------------------------------------------------------------------
    // Element Dispatch: Completion, Mask Suppression, Wide vs Element-Exact Routing
    // -------------------------------------------------------------------------
    when(state === sElemCheck) {
      when(elem >= evlReg) {
        initResp()
        respBuf.setVsDirty := (!reqBuf.isStore & completedAny) | (reqBuf.vstart =/= 0.U(vstartBits))
        state := sResp
      }.otherwise {
        val elemActive = !effMasked | (reqBuf.v0Mask >> elem.asBits.bits(vstartBits - 1, 0).asUInt).asBits.bit(0)
        when(!elemActive) {
          elem := (elem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
          when(isStrided) {
            stridedBase := (stridedBase + reqBuf.stride).asBits.bits(63, 0).asUInt
          }
        }.otherwise {
          val wideRawVa = (reqBuf.baseAddr + unitElemByteOff).asBits.bits(63, 0).asUInt
          val wideMaskedVa = DitDahA1Memory.maskedAddress(
            parameter, wideRawVa,
            reqBuf.pointerMask.getOrElse(false.B),
            reqBuf.virtualPointers.getOrElse(false.B)
          )
          val wideVrfAligned = unitElemByteOff.asBits.bits(wideBytesShift - 1, 0) === 0.B(wideBytesShift)
          val wideVaAligned = wideMaskedVa.asBits.bits(wideBytesShift - 1, 0) === 0.B(wideBytesShift)
          val wideEligible = widePortOnline & isUnit & (effNf === 0.U(3)) & !effMasked & !reqBuf.fof &
            wideVrfAligned & wideVaAligned & (remElems >= elemsPerWide)
          when(wideEligible) {
            lsuVa := wideMaskedVa
            wideSubIdx := 0.U(wideSubBits)
            if parameter.enableTranslation then
              state := sWideXlatReq
            else
              lsuPa := wideMaskedVa
              lsuPbmt.foreach(_ := 0.U(2))
              state := sWidePerm
          }.otherwise {
            fieldIdx := 0.U(3)
            when(isIndexed) { state := sIdxRdReq }
              .otherwise { state := sFieldAddr }
          }
        }
      }
    }

    // -------------------------------------------------------------------------
    // Wide Fast Path (Aligned, Non-Crossing, PMP/PMA/Non-Device Verified)
    // -------------------------------------------------------------------------
    if parameter.enableTranslation then
      when(state === sWideXlatReq) {
        when(io.translation.get.request.valid & io.translation.get.request.ready) {
          state := sWideXlatResp
        }
      }
      when(state === sWideXlatResp) {
        when(io.translation.get.response.valid) {
          when(flushed) {
            flushed := false.B
            state := sIdle
          }.otherwise {
            val r = io.translation.get.response.bits
            when(r.fault) {
              triggerFault(r.cause, lsuVa, gVal = r.guestValue, impRd = r.implicitRead)
            }.otherwise {
              lsuPa := r.address
              lsuPbmt.foreach(_ := r.pbmt.get)
              wideSubIdx := 0.U(wideSubBits)
              state := sWidePerm
            }
          }
        }
      }

    when(state === sWidePerm) {
      val upperOk = if parameter.physicalAddressBits < 64 then
        wideSubPa.asBits.bits(63, parameter.physicalAddressBits) === 0.B(64 - parameter.physicalAddressBits)
      else true.B
      val pmpOk = pmp.map(_.io.allowed).getOrElse(true.B)
      val pmaOk = DitDahA1Memory.permitted(parameter, wideSubReq)
      val isDev = DitDahA1Memory.device(parameter, wideSubPa, lsuPbmt.getOrElse(0.U(2)))
      when(!(upperOk & pmpOk & pmaOk & !isDev)) {
        // Fall back to element-exact slow path for precise fault or device semantics.
        fieldIdx := 0.U(3)
        state := sFieldAddr
      }.otherwise {
        if wideWords == 1 then
          when(reqBuf.isStore) {
            wideRdSent(0) := false.B; wideRdGot(0) := false.B
            state := sWideVrfRdReq
          }.otherwise {
            state := sWideMemReq
          }
        else
          when(wideSubIdx === (wideWords - 1).U(wideSubBits)) {
            when(reqBuf.isStore) {
              for w <- 0 until wideWords do
                wideRdSent(w) := false.B
                wideRdGot(w) := false.B
              state := sWideVrfRdReq
            }.otherwise {
              state := sWideMemReq
            }
          }.otherwise {
            wideSubIdx := (wideSubIdx + 1.U(wideSubBits)).asBits.bits(wideSubBits - 1, 0).asUInt
          }
      }
    }

    when(state === sWideVrfRdReq) {
      for l <- 0 until lanes do
        val w = l % wideWords
        val sel = wideLaneSel(l)
        io.vrfRead(l).req.valid := sel & !wideRdSent(w)
        io.vrfRead(l).req.bits.addr := wideLaneAddr
        when(sel & io.vrfRead(l).req.valid & io.vrfRead(l).req.ready) { wideRdSent(w) := true.B }
        io.vrfRead(l).resp.ready := sel
        when(sel & io.vrfRead(l).resp.valid) {
          wideBuf(w) := io.vrfRead(l).resp.bits.data
          wideRdGot(w) := true.B
        }
      val allSent = (0 until wideWords).map { w =>
        val laneFiring = (0 until lanes).filter(_ % wideWords == w)
          .map(l => wideLaneSel(l) & io.vrfRead(l).req.valid & io.vrfRead(l).req.ready).reduce(_ | _)
        wideRdSent(w) | laneFiring
      }.reduce(_ & _)
      when(allSent) { state := sWideVrfRdWait }
    }

    when(state === sWideVrfRdWait) {
      for l <- 0 until lanes do
        val w = l % wideWords
        val sel = wideLaneSel(l)
        io.vrfRead(l).resp.ready := sel
        when(sel & io.vrfRead(l).resp.valid) {
          wideBuf(w) := io.vrfRead(l).resp.bits.data
          wideRdGot(w) := true.B
        }
      val allGot = (0 until wideWords).map { w =>
        val laneResp = (0 until lanes).filter(_ % wideWords == w)
          .map(l => wideLaneSel(l) & io.vrfRead(l).resp.valid).reduce(_ | _)
        wideRdGot(w) | laneResp
      }.reduce(_ & _)
      when(allGot) {
        when(flushed) {
          flushed := false.B
          state := sIdle
        }.otherwise {
          state := sWideMemReq
        }
      }
    }

    when(state === sWideMemReq) {
      when(io.wideMem.request.valid & io.wideMem.request.ready) {
        state := sWideMemResp
      }
    }

    when(state === sWideMemResp) {
      when(io.wideMem.response.valid) {
        when(flushed) {
          flushed := false.B
          state := sIdle
        }.otherwise {
          val r = io.wideMem.response.bits
          when(r.fault) {
            triggerFault(reqBuf.isStore.?(7.U(64), 5.U(64)), lsuVa)
          }.otherwise {
            when(reqBuf.isStore) {
              completedAny := true.B
              elem := (elem + elemsPerWide).asBits.bits(vlBits - 1, 0).asUInt
              state := sElemCheck
            }.otherwise {
              for w <- 0 until wideWords do
                wideBuf(w) := r.data.asBits.bits(64 * w + 63, 64 * w).asUInt
                wideWrSent(w) := false.B
              state := sWideVrfWr
            }
          }
        }
      }
    }

    when(state === sWideVrfWr) {
      for l <- 0 until lanes do
        val w = l % wideWords
        val sel = wideLaneSel(l)
        io.vrfWrite(l).req.valid := sel & !wideWrSent(w)
        io.vrfWrite(l).req.bits.addr := wideLaneAddr
        io.vrfWrite(l).req.bits.data := wideBuf(w)
        io.vrfWrite(l).req.bits.byteMask := 0xff.U(8)
        when(sel & io.vrfWrite(l).req.valid & io.vrfWrite(l).req.ready) { wideWrSent(w) := true.B }
      val allWrDone = (0 until wideWords).map { w =>
        val laneFiring = (0 until lanes).filter(_ % wideWords == w)
          .map(l => wideLaneSel(l) & io.vrfWrite(l).req.valid & io.vrfWrite(l).req.ready).reduce(_ | _)
        wideWrSent(w) | laneFiring
      }.reduce(_ & _)
      when(allWrDone) {
        completedAny := true.B
        elem := (elem + elemsPerWide).asBits.bits(vlBits - 1, 0).asUInt
        state := sElemCheck
      }
    }

    // -------------------------------------------------------------------------
    // Element-Exact Slow Path (Unit, Strided, Indexed, Segment, FOF, Mask, Whole)
    // -------------------------------------------------------------------------
    when(state === sIdxRdReq) {
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else idxLane === l.U(lanesShift)
        io.vrfRead(l).req.valid := sel
        io.vrfRead(l).req.bits.addr := idxLaneAddr
        when(sel & io.vrfRead(l).req.ready) { state := sIdxRdWait }
    }

    when(state === sIdxRdWait) {
      val bitShift = (idxByteInWord.asBits ## 0.B(3)).asUInt
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else idxLane === l.U(lanesShift)
        io.vrfRead(l).resp.ready := sel
        when(sel & io.vrfRead(l).resp.valid) {
          when(flushed) {
            flushed := false.B
            state := sIdle
          }.otherwise {
            val shifted = (io.vrfRead(l).resp.bits.data >> bitShift).asBits.bits(63, 0).asUInt
            lsuIdxVal := zeroExtendEew64(shifted, reqBuf.indexEew)
            state := sFieldAddr
          }
        }
    }

    when(state === sFieldAddr) {
      val unitLinearIdx = (mulElemNfields64(elem64, effNfields) + (0.B(61) ## fieldIdx.asBits).asUInt).asBits.bits(63, 0).asUInt
      val unitByteOff = shiftLeftEew64(unitLinearIdx, effDataEew)
      val fieldByteOff = shiftLeftEew64((0.B(61) ## fieldIdx.asBits).asUInt, effDataEew)
      val rawVa = Wire(UInt(64))
      rawVa := (reqBuf.baseAddr + unitByteOff).asBits.bits(63, 0).asUInt
      when(isStrided) { rawVa := (stridedBase + fieldByteOff).asBits.bits(63, 0).asUInt }
      when(isIndexed) { rawVa := ((reqBuf.baseAddr + lsuIdxVal).asBits.bits(63, 0).asUInt + fieldByteOff).asBits.bits(63, 0).asUInt }
      val maskedVa = DitDahA1Memory.maskedAddress(
        parameter, rawVa,
        reqBuf.pointerMask.getOrElse(false.B),
        reqBuf.virtualPointers.getOrElse(false.B)
      )
      val misaligned = ((effDataEew === 1.U(2)) & maskedVa.asBits.bit(0)) |
        ((effDataEew === 2.U(2)) & (maskedVa.asBits.bits(1, 0) =/= 0.B(2))) |
        ((effDataEew === 3.U(2)) & (maskedVa.asBits.bits(2, 0) =/= 0.B(3)))
      lsuVa := maskedVa
      fragBaseRawVa := rawVa
      subByte := 0.U(3)
      when(misaligned) {
        if parameter.enableMisaligned then
          isFrag := true.B
          fragChecking := true.B
          lsuData := 0.U(64)
          when(reqBuf.isStore) {
            state := sSlowVrfRdReq
          }.otherwise {
            if parameter.enableTranslation then state := sSlowXlatReq
            else
              lsuPa := maskedVa
              lsuPbmt.foreach(_ := 0.U(2))
              state := sSlowPerm
          }
        else
          triggerFault(reqBuf.isStore.?(6.U(64), 4.U(64)), maskedVa)
      }.otherwise {
        isFrag := false.B
        fragChecking := false.B
        if parameter.enableTranslation then
          state := sSlowXlatReq
        else
          lsuPa := maskedVa
          lsuPbmt.foreach(_ := 0.U(2))
          state := sSlowPerm
      }
    }

    val lastSubByte = Wire(UInt(3))
    lastSubByte := 0.U(3)
    when(effDataEew === 1.U(2)) { lastSubByte := 1.U(3) }
    when(effDataEew === 2.U(2)) { lastSubByte := 3.U(3) }
    when(effDataEew === 3.U(2)) { lastSubByte := 7.U(3) }

    if parameter.enableTranslation then
      when(state === sSlowXlatReq) {
        when(io.translation.get.request.valid & io.translation.get.request.ready) {
          state := sSlowXlatResp
        }
      }
      when(state === sSlowXlatResp) {
        when(io.translation.get.response.valid) {
          when(flushed) {
            flushed := false.B
            state := sIdle
          }.otherwise {
            val r = io.translation.get.response.bits
            when(r.fault) {
              triggerFault(r.cause, lsuVa, gVal = r.guestValue, impRd = r.implicitRead)
            }.otherwise {
              lsuPa := r.address
              lsuPbmt.foreach(_ := r.pbmt.get)
              state := sSlowPerm
            }
          }
        }
      }

    when(state === sSlowPerm) {
      val upperOk = if parameter.physicalAddressBits < 64 then
        lsuPa.asBits.bits(63, parameter.physicalAddressBits) === 0.B(64 - parameter.physicalAddressBits)
      else true.B
      val pmpOk = pmp.map(_.io.allowed).getOrElse(true.B)
      val pmaOk = DitDahA1Memory.permitted(parameter, io.slowMem.request.bits)
      when(!(upperOk & pmpOk & pmaOk)) {
        triggerFault(reqBuf.isStore.?(7.U(64), 5.U(64)), lsuVa)
      }.otherwise {
        when(isFrag & fragChecking) {
          val nextSub = (subByte + 1.U(3)).asBits.bits(2, 0).asUInt
          val nextRawVa = (fragBaseRawVa + (0.B(61) ## nextSub.asBits).asUInt).asBits.bits(63, 0).asUInt
          val nextMaskedVa = DitDahA1Memory.maskedAddress(
            parameter, nextRawVa,
            reqBuf.pointerMask.getOrElse(false.B),
            reqBuf.virtualPointers.getOrElse(false.B)
          )
          when(subByte < lastSubByte) {
            subByte := nextSub
            lsuVa := nextMaskedVa
            if parameter.enableTranslation then state := sSlowXlatReq
            else
              lsuPa := nextMaskedVa
              lsuPbmt.foreach(_ := 0.U(2))
              state := sSlowPerm
          }.otherwise {
            val baseMaskedVa = DitDahA1Memory.maskedAddress(
              parameter, fragBaseRawVa,
              reqBuf.pointerMask.getOrElse(false.B),
              reqBuf.virtualPointers.getOrElse(false.B)
            )
            fragChecking := false.B
            subByte := 0.U(3)
            lsuVa := baseMaskedVa
            if parameter.enableTranslation then state := sSlowXlatReq
            else
              lsuPa := baseMaskedVa
              lsuPbmt.foreach(_ := 0.U(2))
              state := sSlowMemReq
          }
        }.otherwise {
          when(reqBuf.isStore & !isFrag) { state := sSlowVrfRdReq }
            .otherwise { state := sSlowMemReq }
        }
      }
    }

    when(state === sSlowVrfRdReq) {
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else dataLane === l.U(lanesShift)
        io.vrfRead(l).req.valid := sel
        io.vrfRead(l).req.bits.addr := dataLaneAddr
        when(sel & io.vrfRead(l).req.ready) { state := sSlowVrfRdWait }
    }

    when(state === sSlowVrfRdWait) {
      val bitShift = (dataByteInWord.asBits ## 0.B(3)).asUInt
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else dataLane === l.U(lanesShift)
        io.vrfRead(l).resp.ready := sel
        when(sel & io.vrfRead(l).resp.valid) {
          when(flushed) {
            flushed := false.B
            state := sIdle
          }.otherwise {
            lsuData := (io.vrfRead(l).resp.bits.data >> bitShift).asBits.bits(63, 0).asUInt
            when(isFrag) {
              if parameter.enableTranslation then state := sSlowXlatReq
              else
                lsuPa := lsuVa
                lsuPbmt.foreach(_ := 0.U(2))
                state := sSlowPerm
            }.otherwise {
              state := sSlowMemReq
            }
          }
        }
    }

    when(state === sSlowMemReq) {
      when(io.slowMem.request.valid & io.slowMem.request.ready) {
        state := sSlowMemResp
      }
    }

    when(state === sSlowMemResp) {
      when(io.slowMem.response.valid) {
        when(flushed) {
          flushed := false.B
          state := sIdle
        }.otherwise {
          val r = io.slowMem.response.bits
          when(r.fault) {
            triggerFault(reqBuf.isStore.?(7.U(64), 5.U(64)), lsuVa)
          }.otherwise {
            val nextSub = (subByte + 1.U(3)).asBits.bits(2, 0).asUInt
            val nextRawVa = (fragBaseRawVa + (0.B(61) ## nextSub.asBits).asUInt).asBits.bits(63, 0).asUInt
            val nextMaskedVa = DitDahA1Memory.maskedAddress(
              parameter, nextRawVa,
              reqBuf.pointerMask.getOrElse(false.B),
              reqBuf.virtualPointers.getOrElse(false.B)
            )
            when(reqBuf.isStore) {
              when(isFrag & (subByte < lastSubByte)) {
                subByte := nextSub
                lsuVa := nextMaskedVa
                if parameter.enableTranslation then state := sSlowXlatReq
                else
                  lsuPa := nextMaskedVa
                  lsuPbmt.foreach(_ := 0.U(2))
                  state := sSlowPerm
              }.otherwise {
                completedAny := true.B
                advanceFieldOrElem()
              }
            }.otherwise {
              when(isFrag) {
                lsuData := insertByte64(lsuData, r.data.asBits.bits(7, 0).asUInt, subByte)
                when(subByte < lastSubByte) {
                  subByte := nextSub
                  lsuVa := nextMaskedVa
                  if parameter.enableTranslation then state := sSlowXlatReq
                  else
                    lsuPa := nextMaskedVa
                    lsuPbmt.foreach(_ := 0.U(2))
                    state := sSlowPerm
                }.otherwise {
                  state := sSlowVrfWr
                }
              }.otherwise {
                lsuData := r.data
                state := sSlowVrfWr
              }
            }
          }
        }
      }
    }

    when(state === sSlowVrfWr) {
      val bitShift = (dataByteInWord.asBits ## 0.B(3)).asUInt
      val shiftedData = (lsuData << bitShift).asBits.bits(63, 0).asUInt
      val shiftedMask = (eewByteMask(effDataEew) << dataByteInWord).asBits.bits(7, 0).asUInt
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else dataLane === l.U(lanesShift)
        io.vrfWrite(l).req.valid := sel
        io.vrfWrite(l).req.bits.addr := dataLaneAddr
        io.vrfWrite(l).req.bits.data := shiftedData
        io.vrfWrite(l).req.bits.byteMask := shiftedMask
        when(sel & io.vrfWrite(l).req.ready) {
          completedAny := true.B
          advanceFieldOrElem()
        }
    }

    when(state === sResp) {
      when(io.resp.valid & io.resp.ready) { state := sIdle }
    }

    // Flush: cancel unissued work, safely drain any accepted translation/bus/VRF read responses.
    when(io.flush) {
      vrfDrainCnt := 2.U(2)
      val xlatRespValid = io.translation.map(_.response.valid).getOrElse(false.B)
      val idxRespArrived = (0 until lanes).map { l =>
        val sel = if lanes == 1 then true.B else idxLane === l.U(lanesShift)
        sel & io.vrfRead(l).resp.valid
      }.reduce(_ | _)
      val dataRespArrived = (0 until lanes).map { l =>
        val sel = if lanes == 1 then true.B else dataLane === l.U(lanesShift)
        sel & io.vrfRead(l).resp.valid
      }.reduce(_ | _)
      val wideRespArrived = (0 until wideWords).map { w =>
        val laneResp = (0 until lanes).filter(_ % wideWords == w)
          .map(l => wideLaneSel(l) & io.vrfRead(l).resp.valid).reduce(_ | _)
        wideRdGot(w) | laneResp
      }.reduce(_ & _)
      val mustDrain =
        (((state === sSlowXlatResp) | (state === sWideXlatResp)) & !xlatRespValid) |
        ((state === sSlowMemResp) & !io.slowMem.response.valid) |
        ((state === sWideMemResp) & !io.wideMem.response.valid) |
        ((state === sIdxRdWait) & !idxRespArrived) |
        ((state === sSlowVrfRdWait) & !dataRespArrived) |
        ((state === sWideVrfRdWait) & !wideRespArrived)
      when(mustDrain) {
        flushed := true.B
        state := state
      }.otherwise {
        flushed := false.B
        fragChecking := false.B
        state := sIdle
      }
    }
