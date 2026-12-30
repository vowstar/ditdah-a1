// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

private object DitDahA1VectorLsuVtlb:
  private def balOr(xs: Seq[Referable[Bool]])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if xs.size == 1 then xs.head else balOr(xs.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq)

  def wire(
      parameter: DitDahA1Parameter,
      io: Interface[DitDahA1VectorLsuIO],
      state: Referable[UInt],
      sSlowXlatReq: Referable[UInt],
      sWideXlatReq: Referable[UInt],
      sSlowXlatMiss: Referable[UInt],
      sWideXlatMiss: Referable[UInt],
      sSlowXlatResp: Referable[UInt],
      sWideXlatResp: Referable[UInt],
      reqBuf: Referable[VectorLsuReq],
      lsuVa: Referable[UInt],
      lsuPbmt: Option[Reg[UInt]],
      flushed: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): (
      Reg[Bool], Reg[UInt], Reg[UInt],
      Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool]
  ) =
    val pageHit = Reg(Bool())
    val pageAddress = Reg(UInt(64))
    val pagePbmt = Reg(UInt(2))
    pageHit := false.B
    pageAddress := 0.U(64)
    pagePbmt := 0.U(2)
    val prevPrivValid = RegInit(false.B)
    val prevPriv = RegInit(3.U(2))
    val prevVirt = Option.when(parameter.enableHypervisorMode)(RegInit(false.B))
    val prevDbg = Option.when(parameter.enableDebugMemory)(RegInit(false.B))
    val reqAcceptedForVtlb = io.req.valid & io.req.ready & !io.flush
    val privModeChanged = reqAcceptedForVtlb & prevPrivValid & (
      (io.req.bits.privilege =/= prevPriv) |
      prevVirt.map(_ =/= io.req.bits.virtualMode.get).getOrElse(false.B) |
      prevDbg.map(_ =/= io.req.bits.debugMode.get).getOrElse(false.B)
    )
    when(reqAcceptedForVtlb) {
      prevPrivValid := true.B
      prevPriv := io.req.bits.privilege
      prevVirt.foreach(_ := io.req.bits.virtualMode.get)
      prevDbg.foreach(_ := io.req.bits.debugMode.get)
    }
    // Cancelling work discards the live request, not cached translations.
    // The backend separately invalidates on context and protection changes.
    when(io.tlbInvalidate.getOrElse(false.B)) {
      prevPrivValid := false.B
    }
    val vtlbFlush = io.tlbInvalidate.getOrElse(false.B) | privModeChanged
    val anyVtlbValid = Wire(Bool()); anyVtlbValid := false.B
    val vtlbRoStoreHit = Wire(Bool()); vtlbRoStoreHit := false.B
    val vtlbCrossPrivHit = Wire(Bool()); vtlbCrossPrivHit := false.B
    // One translation can be outstanding. Invalidation ends its epoch until a fresh lookup.
    val epochLive = RegInit(false.B)
    when(reqAcceptedForVtlb) { epochLive := true.B }
    io.translation.foreach { xlat =>
      // Keep read and write translations separate. A store grant cannot
      // authorize a load, and alternating streams can share a page index.
      val entries = 16
      val valid = Seq.fill(entries)(RegInit(false.B))
      val tags = Seq.fill(entries)(Reg(UInt(49)))
      val pages = Seq.fill(entries)(Reg(UInt(52)))
      val writePerm = Seq.fill(entries)(RegInit(false.B))
      val priv = Seq.fill(entries)(Reg(UInt(2)))
      val virt = Option.when(parameter.enableHypervisorMode)(Seq.fill(entries)(Reg(Bool())))
      val dbg = Option.when(parameter.enableDebugMemory)(Seq.fill(entries)(Reg(Bool())))
      val types = lsuPbmt.map(_ => Seq.fill(entries)(Reg(UInt(2))))
      val index = reqBuf.isStore.asBits ## lsuVa.asBits.bits(14, 12)
      val tag = lsuVa.asBits.bits(63, 15).asUInt
      val hits = valid.indices.map { i =>
        valid(i) & (index === i.B(4)) & (tag === tags(i)) &
          (!reqBuf.isStore | writePerm(i)) &
          (priv(i) === reqBuf.privilege) &
          virt.map(_(i) === reqBuf.virtualMode.get).getOrElse(true.B) &
          dbg.map(_(i) === reqBuf.debugMode.get).getOrElse(true.B) &
          !vtlbFlush & !io.flush
      }
      val inXlatReq = (state === sSlowXlatReq) | (state === sWideXlatReq)
      val consumeHit = inXlatReq & pageHit & !vtlbFlush & !io.flush
      val slotValid = balOr(valid.indices.map(i => (index === i.B(4)) & valid(i)))
      val slotTagMatch = balOr(valid.indices.map(i => (index === i.B(4)) & (tags(i) === tag)))
      val slotWritePerm = balOr(valid.indices.map(i => (index === i.B(4)) & writePerm(i)))
      val slotPrivMatch = balOr(valid.indices.map(i => (index === i.B(4)) & (priv(i) === reqBuf.privilege)))
      val slotVirtMatch = virt.map(v =>
        balOr(valid.indices.map(i => (index === i.B(4)) & (v(i) === reqBuf.virtualMode.get)))
      ).getOrElse(true.B)
      anyVtlbValid := balOr(valid)
      vtlbRoStoreHit := consumeHit & (!slotValid | !slotTagMatch | (reqBuf.isStore & !slotWritePerm))
      vtlbCrossPrivHit := consumeHit & (!slotPrivMatch | !slotVirtMatch)
      pageHit := balOr(hits)
      val page = hits.indices.map(i => hits(i).?(pages(i).asBits, 0.B(52))).reduce(_ | _)
      pageAddress := (page ## lsuVa.asBits.bits(11, 0)).asUInt
      types.foreach(t => pagePbmt := hits.indices.map(i => hits(i).?(t(i).asBits, 0.B(2))).reduce(_ | _).asUInt)
      val refill = xlat.response.valid & xlat.response.ready & !xlat.response.bits.fault & !flushed & epochLive & !vtlbFlush & !io.flush
      when(consumeHit | (xlat.request.valid & xlat.request.ready)) { epochLive := true.B }
      for i <- valid.indices do
        when(refill & (index === i.B(4))) {
          valid(i) := true.B
          tags(i) := tag
          pages(i) := xlat.response.bits.address.asBits.bits(63, 12).asUInt
          writePerm(i) := reqBuf.isStore
          priv(i) := reqBuf.privilege
          virt.foreach(_(i) := reqBuf.virtualMode.get)
          dbg.foreach(_(i) := reqBuf.debugMode.get)
          types.foreach(_(i) := xlat.response.bits.pbmt.get)
        }
        when(vtlbFlush) { valid(i) := false.B }
      xlat.request.valid := ((state === sSlowXlatMiss) | (state === sWideXlatMiss)) &
        !flushed & !io.flush & !vtlbFlush & (!reqBuf.isStore | io.storeAllowed)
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
    when(vtlbFlush | io.flush) { epochLive := false.B }
    (pageHit, pageAddress, pagePbmt, vtlbFlush, anyVtlbValid, vtlbRoStoreHit, vtlbCrossPrivHit, epochLive)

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
    val emulEncGe1 = sEmulEnc >= 0.S(5)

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
    val idxOverlapLegal = !idxOverlaps | (isStore & (vsew === encEew)) | (!isStore &
      (nf === 0.U(3)) & (
        (vsew === encEew) |
        ((vsew < encEew) & (vd === vs2)) |
        ((vsew > encEew) & emulEncGe1 & (dataEmulRegs > idxEmulRegs) & (vs2End === vdEnd))
      )
    )

    val wholeNfOk = (nf === 0.U(3)) | (nf === 1.U(3)) | (nf === 3.U(3)) | (nf === 7.U(3))
    val wholeAlignOk = (vd.asBits & (0.B(2) ## nf.asBits)).asUInt === 0.U(5)
    val wholeLegal = isWholeReg & !mew & wholeNfOk & vm & (!isStore | (encEew === 0.U(2))) & wholeAlignOk
    val maskLegal = isMaskMem & !vill & !mew & (nf === 0.U(3)) & vm & (encEew === 0.U(2))
    val normalLegal = (isUnitNormal | isFof | isStrided) & !vill & !mew & emulEncLegal &
      segCountOk & vdAligned & vdNoWrap & maskNoOverlap
    val indexedLegal = isIndexed & !vill & !mew & emulEncLegal &
      segCountOk & vdAligned & vs2Aligned & vdNoWrap & maskNoOverlap & (vm | (vs2 =/= 0.U(5))) & idxOverlapLegal
    val legal = isLsuOp & (wholeLegal | maskLegal | normalLegal | indexedLegal)

    val req = Wire(new VectorLsuReq(parameter))
    req.tag := disp.tag
    req.retryStore.foreach(_ := disp.retryStore.get)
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

  private def pipelinedAddressSum(a: Referable[UInt], b: Referable[UInt])
      (using Arena, Context, Block, InstanceContext, ClockScope): Referable[UInt] =
    // Register byte sums and propagate bits before applying inter-byte carries.
    val chunks = (0 until 64 by 8).map { low =>
      val x = a.asBits.bits(low + 7, low)
      val y = b.asBits.bits(low + 7, low)
      val sum = Reg(UInt(9))
      val propagate = Reg(Bool())
      sum := x.asUInt + y.asUInt
      propagate := (x ^ y) === 255.B(8)
      (sum.asBits, propagate)
    }
    chunks.indices.reverse.map[Referable[Bits]] { index =>
      val lowSum = chunks(index)._1.bits(7, 0)
      if index == 0 then lowSum
      else
        val carry = (0 until index).map { from =>
          val generate = chunks(from)._1.bit(8)
          chunks.slice(from + 1, index).foldLeft(generate)((c, chunk) => c & chunk._2)
        }.reduce(_ | _)
        (lowSum.asUInt + carry.asBits.asUInt).asBits.bits(7, 0)
    }.reduce(_ ## _).asUInt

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
      unit.io.alignedAccess.foreach(_ := true.B)
      unit.io.executeRead.foreach(_ := false.B)
      unit.io.management.foreach(_ := false.B)
    }

    val gatherLines = parameter.vectorReadBursts && wideBytes == 64 && lanes == wideWords
    val fast512Burst = parameter.vectorReadBursts && parameter.vectorMemBits == 512 && parameter.vectorDlen == 512
    val stateBits = 6
    val sRecordFault = 36.U(stateBits)
    val sWidePageLookup = 39.U(stateBits)
    val sSlowPageLookup = 40.U(stateBits)
    val sWideXlatMiss = 37.U(stateBits)
    val sSlowXlatMiss = 38.U(stateBits)
    val sIdle = 0.U(stateBits)
    val sInitStride = 1.U(stateBits)
    val sElemCheck = 2.U(stateBits)
    val sWideXlatReq = 3.U(stateBits)
    val sWideXlatResp = 4.U(stateBits)
    val sWidePerm = 5.U(stateBits)
    val sWideVrfRdReq = 6.U(stateBits)
    val sWideVrfRdWait = 7.U(stateBits)
    val sWideMemReq = 8.U(stateBits)
    val sWideMemResp = 9.U(stateBits)
    val sWideVrfWr = 10.U(stateBits)
    val sIdxRdReq = 11.U(stateBits)
    val sIdxRdWait = 12.U(stateBits)
    val sFieldAddr = 13.U(stateBits)
    val sSlowXlatReq = 14.U(stateBits)
    val sSlowXlatResp = 15.U(stateBits)
    val sSlowPerm = 16.U(stateBits)
    val sSlowVrfRdReq = 17.U(stateBits)
    val sSlowVrfRdWait = 18.U(stateBits)
    val sSlowMemReq = 19.U(stateBits)
    val sSlowMemResp = 20.U(stateBits)
    val sSlowVrfWr = 21.U(stateBits)
    val sResp = 22.U(stateBits)
    val sSlowPermResult = 23.U(stateBits)
    val sWidePermResult = 24.U(stateBits)
    val sGroupWrite = 25.U(stateBits)
    val sFieldOffset = 26.U(stateBits)
    val sFieldCheck = 27.U(stateBits)
    val sElemRoute = 28.U(stateBits)
    val sInitStrideAdd = 29.U(stateBits)
    val sIndexedFieldSum = 30.U(stateBits)
    val sWidePrep = 31.U(stateBits)
    val sWideWriteStream = 41.U(stateBits)

    val state = RegInit(sIdle)
    case class Transition(next: Wire[UInt], fragSet: Wire[Bool], fragClear: Wire[Bool])
    val transitions = scala.collection.mutable.ArrayBuffer.empty[(Referable[Bits], Referable[Bool], Referable[Bool])]

    def step(current: Referable[UInt])(body: (Block, Transition) ?=> Unit)(using Block): Unit =
      val next = Wire(UInt(stateBits))
      val fragSet = Wire(Bool())
      val fragClear = Wire(Bool())
      next := current
      fragSet := false.B
      fragClear := false.B
      val active = state === current
      when(active) {
        given Transition = Transition(next, fragSet, fragClear)
        body
      }
      transitions += ((active.?(next.asBits, 0.B(stateBits)), fragSet, fragClear))

    def go(next: Referable[UInt])(using Block, Transition): Unit =
      summon[Transition].next := next

    def clearFragCheck()(using Block, Transition): Unit =
      summon[Transition].fragClear := true.B

    val flushed = RegInit(false.B)
    val vrfDrainCnt = RegInit(0.U(2))
    when(vrfDrainCnt =/= 0.U(2)) { vrfDrainCnt := (vrfDrainCnt - 1.U(2)).asBits.bits(1, 0).asUInt }
    val widePortOnline = if parameter.hasNativeVectorMemory then true.B else {
      val reg = RegInit(false.B)
      when(io.wideMem.request.ready) { reg := true.B }
      reg
    }

    val gather = Option.when(gatherLines)(RegInit(false.B))
    val gathering = gather.getOrElse(false.B)
    val stopGather = gather.map(_ => RegInit(false.B))
    val gatherMask = gather.map(_ => Reg(UInt(64)))
    val savedIndexPage = gather.map(_ => Reg(UInt(21)))
    val indexPage = gather.map(_ => Reg(UInt(21)))
    val indexPageValid = gather.map(_ => RegInit(false.B))
    val gatherLine = gather.map(_ => Reg(UInt(6)))
    val gatherBeats = gather.map(_ => RegInit(0.U(2)))
    val gatherBeatIdx = gather.map(_ => RegInit(0.U(2)))
    val gatherRdIdx = gather.map(_ => RegInit(0.U(3)))
    val gatherRecvIdx = gather.map(_ => RegInit(0.U(3)))
    val gatherDecValid = gather.map(_ => RegInit(false.B))
    val gatherDecBeat = gather.map(_ => RegInit(0.U(2)))
    val gatherBatchOk = gather.map(_ => RegInit(true.B))
    val gatherData = gather.map(_ => Seq.fill(4)(Seq.fill(wideWords)(Reg(UInt(64)))))
    val sGatherDecode = 32.U(6)
    val sGatherSelect = 33.U(6)
    val sGatherRequest = 34.U(6)
    val sGatherResponse = 35.U(6)
    val sGatherIdxRd = 42.U(stateBits)
    val reqBuf = Reg(new VectorLsuReq(parameter))
    val respBuf = Reg(new VectorLsuResp(parameter))
    val upperFaultAddress = RegInit(false.B)
    val evlReg = RegInit(0.U(vlBits))
    val elem = RegInit(0.U(vlBits))
    val fieldIdx = RegInit(0.U(3))
    val completedAny = RegInit(false.B)

    val stridedBase = RegInit(0.U(64))
    val sbSetInit = Wire(Bool()); sbSetInit := false.B
    val sbSetSum = Wire(Bool()); sbSetSum := false.B
    val sbSetBurst = Wire(Bool()); sbSetBurst := false.B
    val sbSetGroup = Wire(Bool()); sbSetGroup := false.B
    val sbBurstVal = Wire(UInt(64)); sbBurstVal := 0.U(64)
    val sbGroupVal = Wire(UInt(64)); sbGroupVal := 0.U(64)
    val strideAcc = RegInit(0.U(64))
    val strideMulRem = RegInit(0.U(vstartBits))
    val lsuIdxVal = RegInit(0.U(64))
    val fieldAddrBase = Reg(UInt(64))
    val fieldAddrIndex = Reg(UInt(vlBits + 3))

    val lsuVa = RegInit(0.U(64))
    val lsuPa = RegInit(0.U(64))
    val lsuPbmt = Option.when(parameter.enableSvpbmt)(RegInit(0.U(2)))
    val lsuData = RegInit(0.U(64))

    val fragment = Option.when(parameter.enableMisaligned)(RegInit(false.B))
    val isFrag = fragment.getOrElse(false.B)
    val fragChecking = RegInit(false.B)
    val subByte = RegInit(0.U(3))
    val fragBaseRawVa = RegInit(0.U(64))
    val writtenBytes = fragment.map(_ => RegInit(0.U(3)))
    val savedBytes = fragment.map(_ => RegInit(0.U(3)))
    val savedBase = fragment.map(_ => Reg(UInt(64)))
    val savedElem = fragment.map(_ => Reg(UInt(vlBits)))
    val savedEew = fragment.map(_ => Reg(UInt(2)))

    val wideSubIdx = RegInit(0.U(wideSubBits))
    val wideBasePa = Reg(UInt(64))
    val pmpDoubleWord = Reg(Bool())
    val wideBuf = Seq.fill(wideWords)(Reg(UInt(64)))
    val wideRdSent = Seq.fill(wideWords)(RegInit(false.B))
    val wideRdGot = Seq.fill(wideWords)(RegInit(false.B))
    val wideWrSent = Seq.fill(wideWords)(RegInit(false.B))

    val isUnit = reqBuf.mode === 0.U(2)
    val isStrided = reqBuf.mode === 2.U(2)
    val isIndexed = reqBuf.mode.asBits.bit(0)
    val effNf = (reqBuf.wholeReg | reqBuf.maskMem).?(0.U(3), reqBuf.nf)
    val singleUnitField = isUnit & (effNf === 0.U(3))
    val effNfields = Reg(UInt(4))
    val effDataEew = Reg(UInt(2))
    val effMasked = reqBuf.masked & !reqBuf.wholeReg & !reqBuf.maskMem
    val emulLog2 = isIndexed.?(reqBuf.stride.asBits.bits(1, 0).asUInt, reqBuf.indexEew)
    val reqVstartExt = (0.B(vlBits - vstartBits) ## reqBuf.vstart.asBits).asUInt
    val retryFragment = savedBytes.map { count =>
      reqBuf.retryStore.get & reqBuf.isStore & (effNf === 0.U) & (count =/= 0.U) &
        (elem === savedElem.get) & (elem === reqVstartExt) & (effDataEew === savedEew.get)
    }.getOrElse(false.B)

    val fieldStep = Wire(UInt(5))
    fieldStep := (0.B(2) ## fieldIdx.asBits).asUInt
    when(emulLog2 === 1.U(2)) { fieldStep := (0.B(1) ## fieldIdx.asBits ## 0.B(1)).asUInt }
    when(emulLog2 === 2.U(2)) { fieldStep := (fieldIdx.asBits ## 0.B(2)).asUInt }
    val fieldReg = (reqBuf.vd + fieldStep).asBits.bits(4, 0).asUInt

    val (idxLane, idxLaneAddr, idxByteInWord) = vrfLocation(parameter, reqBuf.vs2, elem, reqBuf.indexEew)
    val (dataLane, fieldAddr, dataByteInWord) = vrfLocation(parameter, fieldReg, elem, effDataEew)
    val dataLaneAddr = if parameter.hasNativeVectorMemory then
      val address = Reg(UInt(addrBits))
      address := fieldAddr
      address
    else fieldAddr
    val readLane = Reg(UInt(math.max(1, lanesShift)))
    val readByte = Reg(UInt(3))
    val readLaneSel = (0 until lanes).map { l =>
      if lanes == 1 then true.B else readLane === l.U(lanesShift)
    }
    val readVrfValid = (0 until lanes).map(l => readLaneSel(l) & io.vrfRead(l).resp.valid).reduce(_ | _)
    val readVrfWord = (0 until lanes).map { l =>
      readLaneSel(l).?(io.vrfRead(l).resp.bits.data.asBits, 0.B(64))
    }.reduce(_ | _)
    val readVrfData = (readVrfWord.asUInt >> (readByte.asBits ## 0.B(3)).asUInt).asBits.bits(63, 0).asUInt

    val elemsPerWide = Wire(UInt(vlBits))
    elemsPerWide := wideBytes.U(vlBits)
    when(effDataEew === 1.U(2)) { elemsPerWide := (wideBytes / 2).U(vlBits) }
    when(effDataEew === 2.U(2)) { elemsPerWide := (wideBytes / 4).U(vlBits) }
    when(effDataEew === 3.U(2)) { elemsPerWide := (wideBytes / 8).U(vlBits) }

    def balAnd(xs: Seq[Referable[Bool]])(using Block): Referable[Bool] =
      if xs.size == 1 then xs.head else balAnd(xs.grouped(2).map(g => if g.size == 2 then g(0) & g(1) else g(0)).toSeq)

    def balOr(xs: Seq[Referable[Bool]])(using Block): Referable[Bool] =
      if xs.size == 1 then xs.head else balOr(xs.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq)

    val stridedSum = pipelinedAddressSum(stridedBase, (state === sInitStride).?(strideAcc, reqBuf.stride))
    val elem64 = (0.B(64 - vlBits) ## elem.asBits).asUInt
    val unitElemByteOff = shiftLeftEew64(elem64, effDataEew)
    val remElems = (evlReg - elem).asBits.bits(vlBits - 1, 0).asUInt
    val wideChunkFinal = remElems <= elemsPerWide
    val wideWordTotal = unitElemByteOff.asBits.bits(vlBits + 2, 3).asUInt
    val wideWordDivL = if lanes == 1 then wideWordTotal else wideWordTotal.asBits.bits(vlBits - 1, lanesShift).asUInt
    val wideBaseAddr = if wordsShift == 0 then reqBuf.vd else (reqBuf.vd.asBits ## 0.B(wordsShift)).asUInt
    val wideLaneAddr = (wideBaseAddr + wideWordDivL.asBits.bits(addrBits - 1, 0).asUInt).asBits.bits(addrBits - 1, 0).asUInt
    val fastWrAddrReg = RegInit(0.U(addrBits))
    io.fastWrAddr := fastWrAddrReg
    val allWrReady = balAnd((0 until lanes).map(io.vrfWrite(_).req.ready))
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

    def triggerFault(
        gVal: Option[Referable[UInt]] = None,
        impRd: Option[Referable[Bool]] = None
    )(using Block, Transition): Unit =
      clearFragCheck()
      gVal.foreach(v => respBuf.guestValue.foreach(_ := v))
      impRd.foreach(v => respBuf.implicitRead.foreach(_ := v))
      go(sRecordFault)

    def advanceFieldOrElem()(using Block, Transition): Unit =
      fragment.foreach(_ := false.B)
      clearFragCheck()
      subByte := 0.U(3)
      when(fieldIdx < effNf) {
        fieldIdx := (fieldIdx + 1.U(3)).asBits.bits(2, 0).asUInt
        go(sFieldOffset)
      }.otherwise {
        fieldIdx := 0.U(3)
        elem := (elem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
        when(isStrided) {
          sbSetSum := true.B
        }
        go(sElemCheck)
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

    // Both transfer widths share the same translation and invalidation rules.
    val (pageHit, pageAddress, pagePbmt, vtlbFlush, anyVtlbValid, vtlbRoStoreHit, vtlbCrossPrivHit, epochLive) =
      DitDahA1VectorLsuVtlb.wire(
        parameter, io, state, sSlowXlatReq, sWideXlatReq, sSlowXlatMiss, sWideXlatMiss, sSlowXlatResp, sWideXlatResp,
        reqBuf, lsuVa, lsuPbmt, flushed
      )

    val vtlbExtFlush = io.flush | io.tlbInvalidate.getOrElse(false.B)
    val translationCurrent = !vtlbExtFlush & (!parameter.enableTranslation.B | epochLive)
    // Wide memory port wiring
    val widePackedData = wideBuf.reverse.map(_.asBits).reduce(_ ## _).asUInt
    val wideFullMask = ((BigInt(1) << wideBytes) - 1).U(wideBytes)
    val wideMask = Option.when(parameter.hasNativeVectorMemory)(Reg(UInt(wideBytes)))
    val windowOffset = reqBuf.baseAddr.asBits.bits(wideBytesShift-1, 0).asUInt
    // A non-burst port can fetch the two halves of a shifted row in order.
    // Restrict this path to complete elements within one uniform cacheable page.
    val splitRows = parameter.hasNativeVectorMemory && !parameter.vectorReadBursts && lanes == wideWords
    val supportsWindow = parameter.vectorReadBursts || splitRows
    val secondRead = Option.when(splitRows)(RegInit(false.B))
    val shiftedWindow = supportsWindow.B & singleUnitField & (windowOffset =/= 0.U(wideBytesShift))
    val secondWrite = Option.when(supportsWindow)(RegInit(false.B))
    val windowMask = Option.when(supportsWindow) {
      ((0.B(wideBytes) ## wideMask.get.asBits).asUInt << windowOffset).asBits.bits(2*wideBytes-1,0)
    }
    val secondMask = windowMask.map(_.bits(2*wideBytes-1,wideBytes)).getOrElse(0.B(wideBytes))
    val hasUpperBytes = if supportsWindow then
      val needed = Reg(Bool())
      needed := secondMask =/= 0.B(wideBytes)
      needed
    else false.B
    // A split store restarts at the first enabled element in the failing line.
    val upperFault = secondWrite.map { _ =>
      def firstSet(bits: Referable[Bits], size: Int): Referable[Bits] =
        if size == 2 then (!bits.bit(0)).asBits
        else
          val half = size/2
          val low = bits.bits(half-1,0)
          val high = bits.bits(size-1,half)
          val hasLow = low =/= 0.B(half)
          (!hasLow).asBits ## hasLow.?(firstSet(low,half), firstSet(high,half))
      val mask = Reg(Bits(wideBytes))
      val first = Reg(UInt(wideBytesShift))
      val byte = Reg(UInt(wideBytesShift+1))
      val start = Reg(UInt(vstartBits))
      val va = Reg(UInt(64))
      mask := secondMask
      first := firstSet(mask,wideBytes).asUInt
      byte := ((1.B(1) ## first.asBits).asUInt - windowOffset).asBits.bits(wideBytesShift,0).asUInt
      val nextLine = (lsuVa.asBits.bits(11,wideBytesShift).asUInt + 1.U(1)).asBits.bits(11-wideBytesShift,0)
      start := (elem + (byte >> effDataEew)).asBits.bits(vstartBits-1,0).asUInt
      va := (lsuVa.asBits.bits(63,12) ## nextLine ## first.asBits).asUInt
      (start,va)
    }
    val naturallyAligned = (0 to 3).map { e =>
      val aligned = if e == 0 then true.B else reqBuf.baseAddr.asBits.bits(e-1,0) === 0.B(e)
      (effDataEew === e.U(2)) & aligned
    }.reduce(_ | _)
    def alignWide(pa: Referable[UInt])(using Block): Referable[UInt] =
      if supportsWindow then (pa.asBits.bits(63,wideBytesShift) ## 0.B(wideBytesShift)).asUInt else pa
    val readBurst = Option.when(parameter.vectorReadBursts)(RegInit(false.B))
    val burstFault = readBurst.map(_ => RegInit(false.B))
    val strideBytes = (3 until wideBytesShift-1).map(1 << _).filter(_ => parameter.vectorReadBursts)
    val strideModes = strideBytes.map { bytes =>
      val enabled = RegInit(false.B)
      when(io.req.valid & io.req.ready) {
        val r = io.req.bits
        enabled := !r.isStore & (r.mode === 2.U(2)) & (r.dataEew === 2.U(2)) &
          (r.nf === 0.U(3)) & !r.masked & !r.pointerMask.getOrElse(false.B) & (r.stride === bytes.U(64))
      }
      enabled
    }
    val stridedBurst = Option.when(strideBytes.nonEmpty)(RegInit(false.B))
    val burstStride = stridedBurst.getOrElse(false.B)
    val strideLen = Wire(UInt(3))
    strideLen := 0.U(3)
    val laActive = Option.when(fast512Burst)(RegInit(false.B))
    val wideAllowed = translationCurrent & !flushed & (!reqBuf.isStore | io.storeAllowed)
    io.wideMem.request.valid := (state === sWideMemReq) & wideAllowed
    io.wideMem.request.bits.address := wideBasePa
    io.wideMem.request.bits.data := widePackedData
    io.wideMem.request.bits.mask := reqBuf.isStore.?(wideMask.getOrElse(wideFullMask), 0.U(wideBytes))
    secondWrite.foreach { upper =>
      val shift = (windowOffset.asBits ## 0.B(3)).asUInt
      val shifted = ((0.B(8*wideBytes) ## widePackedData.asBits).asUInt << shift).asBits
      when(shiftedWindow & (state === sWideMemReq) & reqBuf.isStore) {
        val next = (wideBasePa.asBits.bits(11,wideBytesShift).asUInt + 1.U(1)).asBits.bits(11-wideBytesShift,0)
        when(upper) {
          io.wideMem.request.bits.address := (wideBasePa.asBits.bits(63,12) ## next ## 0.B(wideBytesShift)).asUInt
        }
        io.wideMem.request.bits.mask := upper.?(secondMask,windowMask.get.bits(wideBytes-1,0)).asUInt
        io.wideMem.request.bits.data := upper.?(shifted.bits(16*wideBytes-1,8*wideBytes),shifted.bits(8*wideBytes-1,0)).asUInt
      }
    }
    secondRead.foreach { upper =>
      when(upper & (state === sWideMemReq)) {
        val next = (wideBasePa.asBits.bits(11,wideBytesShift).asUInt + 1.U(1)).asBits.bits(11-wideBytesShift,0)
        io.wideMem.request.bits.address := (wideBasePa.asBits.bits(63,12) ## next ## 0.B(wideBytesShift)).asUInt
      }
    }
    io.wideMem.request.bits.write := reqBuf.isStore
    io.wideMem.request.bits.writeLen.foreach(_ := 0.U(3))
    io.wideMem.writeBeat.foreach { p => p.valid := false.B; p.bits := 0.U(parameter.vectorMemBits) }
    io.storeBeatReq.foreach { p => p.valid := false.B; p.bits := 0.U(addrBits) }
    io.storeBeatResp.foreach(_.ready := false.B)
    io.enterWriteStream.foreach(_ := false.B)
    io.laBeatValid.foreach(_ := false.B)
    io.laBeatIdx.foreach(_ := 0.U(2))
    io.laBeatData.foreach(_ := 0.U(parameter.vectorMemBits))
    io.laDone.foreach(_ := false.B)
    io.laOk.foreach(_ := false.B)
    io.wideMem.request.bits.tag := 0.U(8)
    io.wideMem.request.bits.privileged := reqBuf.privilege =/= 0.U(2)
    io.wideMem.request.bits.pbmt.foreach(_ := lsuPbmt.get)
    io.wideMem.request.bits.debug.foreach(_ := reqBuf.debugMode.get)
    io.wideMem.response.ready := state === sWideMemResp

    // Slow memory port wiring
    io.slowMem.request.valid := (state === sSlowMemReq) & !flushed & translationCurrent & (!reqBuf.isStore | io.storeAllowed)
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
    def vectorAllowed(q: Referable[Bits]): Referable[Bool] =
      val entries = (0 until parameter.pmpEntries).map(i => (q.bit(2*i + 4), q.bit(2*i + 3)))
      def select(grants: Seq[(Referable[Bool], Referable[Bool])]): (Referable[Bool], Referable[Bool]) =
        if grants.size == 1 then grants.head
        else select(grants.grouped(2).map { pair =>
          val (a, x) = pair.head
          val (b, y) = pair.last
          (a | b, a.?(x, y))
        }.toSeq)
      val (hit, grant) = select(entries)
      q.bit(0) & (q.bit(2) & hit).?(grant, q.bit(1))
    val lineRefill = Option.when(parameter.enableDataBurstRefill)(RegInit(false.B))
    io.slowMem.request.bits.wide.foreach(_ := false.B)
    val refillEntries = lineRefill.flatMap(_ => pmp.flatMap(_.io.vectorEntries)).map { encoded =>
      val held = Reg(Bits(3 + 2 * parameter.pmpEntries))
      when(state === sSlowPermResult) { held := encoded }
      vectorAllowed(held)
    }
    io.slowMem.request.bits.refillSize := (lineRefill.getOrElse(false.B) & refillEntries.getOrElse(true.B)).?(6.U(3), 0.U(3))
    io.slowMem.request.bits.cacheOperation := 0.U(2)
    io.slowMem.request.bits.pbmt.foreach(_ := lsuPbmt.get)
    io.slowMem.request.bits.debug.foreach(_ := reqBuf.debugMode.get)
    io.slowMem.response.ready := state === sSlowMemResp

    val inWidePerm = state === sWidePerm
    val permReq = Wire(new MemoryRequest(parameter))
    permReq :<= io.slowMem.request.bits
    permReq.size := inWidePerm.?(3.U(3), slowSize)
    permReq.mask := (inWidePerm & reqBuf.isStore).?(0xff.U(8), slowMask)
    val (pmpOk, permOk) = wireVectorPmpAndPerm(
      parameter, io, pmp, lineRefill, refillEntries, permReq, inWidePerm,
      state, sSlowPerm, sSlowPermResult, sRecordFault,
      isFrag, fragChecking, subByte, effDataEew, lsuPa, lsuVa, fragBaseRawVa, lsuPbmt,
      pmpDoubleWord, reqBuf, translationCurrent
    )
    val pageBase = (lsuPa.asBits.bits(63, 12) ## 0.B(12)).asUInt
    val pageRegion = parameter.memoryRegions.filter(r => r.readable && r.dataCacheable && !r.device && r.size >= 4096)
      .map(r => (pageBase >= r.base.U(64)) & (pageBase <= (r.base + r.size - 4096).U(64)) &
        (!reqBuf.isStore | r.writable.B)).foldLeft[Referable[Bool]](false.B)(_ | _)
    // A sub-page NAPOT or NA4 region contains its encoded point. Either bound
    // of a TOR region is an encoded point, including the preceding entry.
    val splitsPage = io.pmp.map { config =>
      val wordBits = parameter.physicalAddressBits - 2
      balOr((0 until parameter.pmpEntries).map { i =>
        config.address.asBits.bits((i + 1) * wordBits - 1, i * wordBits + 10) ===
          lsuPa.asBits.bits(parameter.physicalAddressBits - 1, 12)
      })
    }.getOrElse(false.B)
    val uniformPage = pageRegion & !splitsPage & (lsuPbmt.getOrElse(0.U(2)) === 0.U(2))
    val checkedPage = Reg(UInt(52))
    val checkedValid = RegInit(false.B)
    val uniformChecked = Reg(Bool())
    uniformChecked := uniformPage
    when(((state === sWidePermResult) | (state === sSlowPermResult)) & permOk & uniformChecked & translationCurrent) {
      checkedValid := true.B
      checkedPage := lsuPa.asBits.bits(63, 12).asUInt
    }
    when(vtlbFlush | (io.req.valid & io.req.ready)) { checkedValid := false.B }
    val grantedPage = translationCurrent & checkedValid & (checkedPage === lsuPa.asBits.bits(63, 12).asUInt) &
      (lsuPbmt.getOrElse(0.U(2)) === 0.U(2))
    // Only a checked page can authorize fetching the rest of a line.
    io.wideMem.cancel.foreach(_ := io.flush | flushed)
    io.wideMem.request.bits.lineAllowed.foreach { allow =>
      // The checked page is readable RAM. For a store refill, also
      // require every writable PMP entry to grant reads. This leaves
      // the normal store path available on write-only permissions.
      val readForMerge = if parameter.hartCount == 1 &&
          parameter.dCacheWriteAllocate && parameter.dCacheMshrs > 1 then
        !io.pmp.map { p =>
          balOr((0 until parameter.pmpEntries).map { i =>
            val cfg = p.config.asBits
            cfg.bit(i * 8 + 1) & !cfg.bit(i * 8)
          })
        }.getOrElse(false.B)
      else false.B
      allow := (!reqBuf.isStore | readForMerge) & grantedPage &
        io.storeAllowed
      when(!reqBuf.isStore) {
        // Read data is otherwise unused. Bit zero grants same-page
        // read-ahead for a contiguous stream at the retirement head.
        if parameter.enableL1DPrefetch && parameter.dCacheMshrs > 1 then
          val stream = (state === sWideMemReq) & singleUnitField &
            !effMasked & !shiftedWindow & (remElems > elemsPerWide) &
            grantedPage & io.storeAllowed &
            !reqBuf.debugMode.getOrElse(false.B)
          io.wideMem.request.bits.data := stream.?(1.U(128), 0.U(128))
        val enables = secondRead.map(_.?(
          secondMask, windowMask.get.bits(wideBytes - 1, 0))
        ).getOrElse(wideMask.get.asBits)
        io.wideMem.request.bits.mask := (state === sWideMemReq).?(
          shiftedWindow.?(enables.asUInt, wideMask.get), wideFullMask)
      }
    }
    val lengths = Seq(2, 4, 8)
    def fitsVector(required: Referable[UInt]): Referable[Bool] =
      val limit = Reg(UInt(vlBits + 4))
      limit := ((0.B(4) ## evlReg.asBits).asUInt - required).asBits.bits(vlBits+3,0).asUInt
      !limit.asBits.bit(vlBits+3) & (elem <= limit.asBits.bits(vlBits-1,0).asUInt)
    val unitRoom = lengths.map(n => n -> fitsVector((elemsPerWide.asBits ## 0.B(Integer.numberOfTrailingZeros(n))).asUInt)).toMap
    val strideRoom = (for bytes <- strideBytes; n <- lengths yield
      (bytes, n) -> fitsVector((wideBytes/bytes*n).U(vlBits+4))).toMap
    val unitLength = Wire(UInt(3))
    unitLength := 0.U
    val fastIdleReadLen = Wire(UInt(3)); fastIdleReadLen := 0.U(3)
    val fastPendReadLen = Wire(UInt(3)); fastPendReadLen := 0.U(3)
    val gatherReadLen = Wire(UInt(3)); gatherReadLen := 0.U(3)
    val isSlowMemReqSt = state === sSlowMemReq
    val isWideMemReqSt = state === sWideMemReq
    val isGatherReqSt = state === sGatherRequest
    val isFastIdleSt = Wire(Bool()); isFastIdleSt := false.B
    val isFastPendSt = Wire(Bool()); isFastPendSt := false.B
    io.wideMem.request.bits.readLen.foreach { output =>
      val first = wideBasePa.asBits.bits(11, wideBytesShift).asUInt
      val unitLenRaw = Wire(UInt(3))
      unitLenRaw := 0.U(3)
      for n <- Seq(2, 4, 8) do
        val bytesFit = first <= (4096 / wideBytes - n).U(12 - wideBytesShift)
        when(bytesFit & unitRoom(n)) { unitLenRaw := (n - 1).U(3) }
      val wideNormalLen = (!effMasked & grantedPage).?(unitLenRaw, 0.U(3))
      val shiftLen = (0.B(2) ## hasUpperBytes.asBits).asUInt
      val wideLen = (isWideMemReqSt & !isFastPendSt & !reqBuf.isStore).?(shiftedWindow.?(shiftLen, wideNormalLen), 0.U(3))
      unitLength := wideLen
      output := (
        wideLen.asBits |
        isSlowMemReqSt.?(strideLen.asBits, 0.B(3)) |
        isFastIdleSt.?(fastIdleReadLen.asBits, 0.B(3)) |
        isFastPendSt.?(fastPendReadLen.asBits, 0.B(3)) |
        isGatherReqSt.?(gatherReadLen.asBits, 0.B(3))
      ).asUInt
    }

    for (bytes, mode) <- strideBytes.zip(strideModes) do
      val count = wideBytes / bytes
      val aligned = (elem.asBits.bits(Integer.numberOfTrailingZeros(count)-1, 0) === 0.B(Integer.numberOfTrailingZeros(count))) &
        (lsuPa.asBits.bits(wideBytesShift-1,0) === 0.B(wideBytesShift))
      when(mode & aligned) {
        for n <- Seq(2,4,8) do
          val within = lsuPa.asBits.bits(11,wideBytesShift).asUInt <= (4096/wideBytes-n).U(12-wideBytesShift)
          when(within & strideRoom((bytes,n))) { strideLen := (n-1).U(3) }
      }

    val blockPending = Option.when(parameter.hasNativeVectorMemory)(RegInit(false.B))
    val wideBeatFault = Option.when(parameter.hasNativeVectorMemory)(RegInit(false.B))
    val wideBeatFaultCaptured = wideBeatFault.map(_ => RegInit(false.B))
    val wideBeatFaultElem = wideBeatFault.map(_ => Reg(UInt(vlBits)))
    val wideBeatFaultVa = wideBeatFault.map(_ => Reg(UInt(64)))
    val wideBeatFaultEnd = wideBeatFault.map(_ => Reg(UInt(vlBits)))
    val wideLineBits = 12 - wideBytesShift
    val wideBeatFaultLineValid = wideBeatFault.map(_ => RegInit(false.B))
    val wideBeatFaultLine = wideBeatFault.map(_ => Reg(UInt(wideLineBits)))
    val wideBeatFaultActive = wideBeatFault.getOrElse(false.B)
    val wideBeatFaultDone = RegInit(false.B)
    val blockHit = Wire(Bool())
    val blockFill = Wire(Bool())
    blockHit := false.B
    blockFill := false.B
    blockPending.foreach { pending =>
      val valid = RegInit(false.B)
      val disabled = RegInit(false.B)
      val block = Reg(UInt(64 - wideBytesShift))
      val address = lsuPa.asBits.bits(63, wideBytesShift).asUInt
      val allowed = widePortOnline & !reqBuf.isStore & !isFrag & grantedPage & !disabled
      blockHit := allowed & valid & (block === address)
      blockFill := allowed & !blockHit
      when(state === sSlowMemReq) {
        io.slowMem.request.valid := !blockHit & !blockFill & !flushed & translationCurrent & (!reqBuf.isStore | io.storeAllowed)
        io.wideMem.request.valid := blockFill & !flushed & translationCurrent
        io.wideMem.request.bits.address := (address.asBits ## 0.B(wideBytesShift)).asUInt
        when(io.wideMem.request.valid & io.wideMem.request.ready) { pending := strideLen === 0.U(3) }
      }
      when((state === sSlowMemResp) & pending) {
        io.slowMem.response.ready := false.B
        io.wideMem.response.ready := true.B
        when(io.wideMem.response.valid) {
          pending := false.B
          block := address
          valid := translationCurrent & !io.wideMem.response.bits.fault
          // A failed speculative fill retries narrowly. Only the narrow response can fault this element.
          disabled := io.wideMem.response.bits.fault
          for w <- 0 until wideWords do
            wideBuf(w) := io.wideMem.response.bits.data.asBits.bits(64 * w + 63, 64 * w).asUInt
        }
      }
      when(io.wideMem.request.valid & io.wideMem.request.ready & (state === sWideMemReq)) { valid := false.B }
      when(gathering & (state === sWideVrfRdReq)) { valid := false.B }
      when(state === sGatherIdxRd) { valid := false.B }
      when((state === sWideMemResp) & io.wideMem.response.valid & io.wideMem.response.bits.fault) { disabled := true.B }
      if gatherLines then when((state === sGatherResponse) & io.wideMem.response.valid & io.wideMem.response.bits.fault) { disabled := true.B }
      when(vtlbFlush) { valid := false.B }
      when((io.req.valid & io.req.ready) | io.flush) { valid := false.B; disabled := false.B }
    }

    val lastElemAndField = (elem === (evlReg - 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt) & (fieldIdx === effNf)
    io.faultFree := ((state === sResp) & !respBuf.fault) |
      ((state === sWideVrfWr) & wideChunkFinal) |
      ((state === sSlowVrfWr) & lastElemAndField)
    io.req.ready := (state === sIdle) & (vrfDrainCnt === 0.U(2))
    val fastBurstActive = Option.when(fast512Burst)(RegInit(false.B))
    io.fastWrBurst := fastBurstActive.getOrElse(false.B)
    val fastSplitRem = Option.when(fast512Burst)(RegInit(false.B))
    val fastSplitLen = fastSplitRem.map(_ => RegInit(0.U(3)))
    val fastSplitBeat = fastSplitRem.map(_ => RegInit(0.U(4)))
    val fastSplitOff = fastSplitRem.map(_ => RegInit(0.U(4)))
    val laBeatCnt = Option.when(fast512Burst)(RegInit(0.U(2)))
    val fastRespBypass = if fast512Burst then
      (state === sWideMemResp) & fastBurstActive.get & !laActive.get & !fastSplitRem.get & !flushed & !io.flush &
        io.wideMem.response.valid & io.wideMem.response.ready &
        !io.wideMem.response.bits.fault & !burstFault.get & (reqBuf.isStore | io.wideMem.response.bits.last.get)
    else false.B
    io.resp.valid := ((state === sResp) & !flushed & !io.flush) | fastRespBypass
    step(sRecordFault) {
      val truncate = reqBuf.fof & (elem =/= 0.U)
      respBuf.fofTruncated := truncate
      respBuf.newVl := truncate.?(elem, reqBuf.vl)
      respBuf.fault := !truncate
      respBuf.nextVstart := truncate.?(0.U(vstartBits), elem.asBits.bits(vstartBits-1,0).asUInt)
      respBuf.setVsDirty := truncate | (!reqBuf.isStore & completedAny) | (elem =/= reqVstartExt)
      respBuf.gva.foreach(_ := !truncate & reqBuf.virtualMode.get)
      when(truncate) {
        respBuf.guestValue.foreach(_ := 0.U)
        respBuf.implicitRead.foreach(_ := false.B)
      }
      upperFault.foreach { upper =>
        when(upperFaultAddress) {
          respBuf.nextVstart := upper._1
          respBuf.setVsDirty := true.B
        }
      }
      go(sResp)
    }
    val faultCause = Reg(UInt(64))
    when((state =/= sResp) & (state =/= sRecordFault)) {
      faultCause := reqBuf.isStore.?(7.U(64), 5.U(64))
      when(state === sFieldCheck) { faultCause := reqBuf.isStore.?(6.U(64),4.U(64)) }
      io.translation.foreach { unit =>
        when((state === sWideXlatResp) | (state === sSlowXlatResp)) { faultCause := unit.response.bits.cause }
      }
    }
    val faultAddress = upperFault.map { value =>
      val address = Reg(UInt(64))
      when(state === sWideMemResp) { address := value._2 }
      upperFaultAddress.?(address,lsuVa)
    }.getOrElse(lsuVa)
    respBuf.cause := faultCause
    respBuf.tval := faultAddress
    io.resp.bits :<= respBuf
    io.resp.bits.setVsDirty := fastRespBypass.?(!reqBuf.isStore, respBuf.setVsDirty)
    io.resp.bits.fault := !fastRespBypass & respBuf.fault
    io.resp.bits.cause := (!fastRespBypass & respBuf.fault).?(faultCause, 0.U(64))
    io.resp.bits.tval := (!fastRespBypass & respBuf.fault).?(faultAddress, 0.U(64))

    // -------------------------------------------------------------------------
    // Dispatch & Stride Initialization
    // -------------------------------------------------------------------------
    val fastLdValid = Option.when(fast512Burst)(Seq.fill(2)(RegInit(false.B)))
    val fastLdVaPage = fastLdValid.map(_ => Seq.fill(2)(Reg(UInt(52))))
    val fastLdPaPage = fastLdValid.map(_ => Seq.fill(2)(Reg(UInt(52))))
    val fastLdPriv = fastLdValid.map(_ => Seq.fill(2)(Reg(UInt(2))))
    val fastLdVirt = Option.when(fast512Burst && parameter.enableHypervisorMode)(Seq.fill(2)(Reg(Bool())))
    val fastLdDbg = Option.when(fast512Burst && parameter.enableDebugMemory)(Seq.fill(2)(Reg(Bool())))
    val fastLdPbmt = Option.when(fast512Burst && parameter.enableSvpbmt)(Seq.fill(2)(Reg(UInt(2))))
    val fastLdRepl = Option.when(fast512Burst)(RegInit(false.B))
    val fastStValid = Option.when(fast512Burst)(Seq.fill(2)(RegInit(false.B)))
    val fastStVaPage = fastStValid.map(_ => Seq.fill(2)(Reg(UInt(52))))
    val fastStPaPage = fastStValid.map(_ => Seq.fill(2)(Reg(UInt(52))))
    val fastStPriv = fastStValid.map(_ => Seq.fill(2)(Reg(UInt(2))))
    val fastStVirt = Option.when(fast512Burst && parameter.enableHypervisorMode)(Seq.fill(2)(Reg(Bool())))
    val fastStDbg = Option.when(fast512Burst && parameter.enableDebugMemory)(Seq.fill(2)(Reg(Bool())))
    val fastStPbmt = Option.when(fast512Burst && parameter.enableSvpbmt)(Seq.fill(2)(Reg(UInt(2))))
    val fastStRepl = Option.when(fast512Burst)(RegInit(false.B))
    val fastPaDiff = Option.when(fast512Burst)(Seq.fill(2)(Seq.fill(2)(RegInit(true.B))))
    val fastLaunchPending = Option.when(fast512Burst)(RegInit(false.B))
    val fastLaunchLenReg = fastLaunchPending.map(_ => RegInit(0.U(3)))
    val wStreamCur = fastBurstActive.map(_ => RegInit(0.U(3)))
    val wStreamLast = fastBurstActive.map(_ => RegInit(0.U(3)))
    val wStreamNextReq = fastBurstActive.map(_ => RegInit(0.U(4)))
    val wStreamNextAddr = fastBurstActive.map(_ => Reg(UInt(addrBits)))
    val fastSplitAddr = fastBurstActive.map(_ => Reg(UInt(addrBits)))
    val fastPendingBeat1Addr = fastBurstActive.map(_ => Reg(UInt(addrBits)))
    val splitBeat1Sent = fastBurstActive.map(_ => RegInit(false.B))
    val wStreamEndBeat = fastBurstActive.map(_ => RegInit(0.U(4)))
    val wStreamPending = fastBurstActive.map(_ => RegInit(false.B))
    val splitRdSent = fastBurstActive.map(_ => RegInit(false.B))
    val splitRdGot = fastBurstActive.map(_ => RegInit(false.B))
    val fastSplitNxtPg = fastBurstActive.map(_ => Reg(UInt(52)))
    val fastSplitHitReady = fastBurstActive.map(_ => RegInit(false.B))
    val fastSplitHit = fastBurstActive.map(_ => RegInit(false.B))
    val fastSplitPa = fastBurstActive.map(_ => Reg(UInt(52)))
    val fastSplitPbmt = Option.when(fast512Burst && parameter.enableSvpbmt)(Reg(UInt(2)))
    val splitDraining = splitRdSent.map(s => s & !splitRdGot.get).getOrElse(false.B)
    io.req.ready := (state === sIdle) & (vrfDrainCnt === 0.U(2)) & !splitDraining
    if fast512Burst then
      when(fastBurstActive.get & fastSplitRem.get & !fastSplitHitReady.get & translationCurrent) {
        val np = fastSplitNxtPg.get
        val hits = (0 until 2).map { k =>
          val vld = reqBuf.isStore.?(fastStValid.get(k), fastLdValid.get(k))
          val vap = reqBuf.isStore.?(fastStVaPage.get(k), fastLdVaPage.get(k))
          val prv = reqBuf.isStore.?(fastStPriv.get(k), fastLdPriv.get(k))
          val vrt = fastStVirt.map(sv => reqBuf.isStore.?(sv(k), fastLdVirt.get(k)) === reqBuf.virtualMode.get).getOrElse(true.B)
          val dbg = fastStDbg.map(sd => reqBuf.isStore.?(sd(k), fastLdDbg.get(k)) === reqBuf.debugMode.get).getOrElse(true.B)
          vld & (vap === np) & (prv === reqBuf.privilege) & vrt & dbg
        }
        fastSplitHit.get := hits(0) | hits(1)
        val pa0 = reqBuf.isStore.?(fastStPaPage.get(0), fastLdPaPage.get(0))
        val pa1 = reqBuf.isStore.?(fastStPaPage.get(1), fastLdPaPage.get(1))
        fastSplitPa.get := hits(1).?(pa1, pa0)
        fastSplitPbmt.foreach { pb =>
          val pb0 = reqBuf.isStore.?(fastStPbmt.get(0), fastLdPbmt.get(0))
          val pb1 = reqBuf.isStore.?(fastStPbmt.get(1), fastLdPbmt.get(1))
          pb := hits(1).?(pb1, pb0)
        }
        fastSplitHitReady.get := true.B
      }
    splitRdSent.foreach { sent =>
      when(sent & !splitRdGot.get) {
        io.storeBeatResp.get.ready := true.B
        when(io.storeBeatResp.get.valid) {
          splitRdGot.get := true.B
          for w <- 0 until wideWords do
            wideBuf(w) := io.storeBeatResp.get.bits.asBits.bits(64 * w + 63, 64 * w).asUInt
        }
      }
    }

    val incomingEvl = computeEvl(parameter, io.req.bits)
    val incomingVstartExt = (0.B(vlBits - vstartBits) ## io.req.bits.vstart.asBits).asUInt
    val fastShapeGo = Wire(Bool()); fastShapeGo := false.B
    val fastLaunchGo = Wire(Bool()); fastLaunchGo := false.B
    val laCanGoWire = Wire(Bool()); laCanGoWire := false.B
    val fastLaunchLen = Wire(UInt(3)); fastLaunchLen := 0.U(3)
    val fastLaunchPa = Wire(UInt(64)); fastLaunchPa := 0.U(64)
    val fastLaunchPbmt = Wire(UInt(2)); fastLaunchPbmt := 0.U(2)
    val fastLaunchSplit = Wire(Bool()); fastLaunchSplit := false.B
    val fastLaunchSplitLen = Wire(UInt(3)); fastLaunchSplitLen := 0.U(3)
    val fastLaunchSplitBeat = Wire(UInt(4)); fastLaunchSplitBeat := 0.U(4)
    if fast512Burst then
      val in = io.req.bits
      val inVl = in.vl.asBits
      val e0Zero = inVl.bits(5, 0) === 0.B(6)
      val e1Zero = inVl.bits(4, 0) === 0.B(5)
      val e2Zero = inVl.bits(3, 0) === 0.B(4)
      val e3Zero = inVl.bits(2, 0) === 0.B(3)
      val inAlignZero = (in.dataEew === 0.U(2)).?(e0Zero, (in.dataEew === 1.U(2)).?(e1Zero, (in.dataEew === 2.U(2)).?(e2Zero, e3Zero)))
      def vlBeatsSlice(sh: Int): Referable[UInt] =
        val rem = vlBits - sh
        if rem >= 4 then inVl.bits(sh + 3, sh).asUInt
        else (0.B(4 - rem) ## inVl.bits(vlBits - 1, sh)).asUInt
      def vlHiZero(sh: Int): Referable[Bool] =
        if vlBits > sh + 4 then inVl.bits(vlBits - 1, sh + 4) === 0.B(vlBits - sh - 4) else true.B
      val beats4 = (in.dataEew === 0.U(2)).?(vlBeatsSlice(6),
        (in.dataEew === 1.U(2)).?(vlBeatsSlice(5),
          (in.dataEew === 2.U(2)).?(vlBeatsSlice(4), vlBeatsSlice(3))))
      val beatsHiOk = (in.dataEew === 0.U(2)).?(vlHiZero(6),
        (in.dataEew === 1.U(2)).?(vlHiZero(5),
          (in.dataEew === 2.U(2)).?(vlHiZero(4), vlHiZero(3))))
      val b4Lo = beats4.asBits.bits(2, 0).asUInt
      val b4Hi = beats4.asBits.bit(3)
      val beatsOk = inAlignZero & beatsHiOk & b4Hi.?(b4Lo === 0.U(3), b4Lo =/= 0.U(3))
      val len3 = b4Hi.?(7.U(3), (b4Lo - 1.U(3)).asBits.bits(2, 0).asUInt)
      val unitOk = (in.mode === 0.U(2)) & (in.nf === 0.U(3)) & !in.wholeReg & !in.maskMem & !in.fof &
        !in.masked & (in.vstart === 0.U(vstartBits)) & !in.pointerMask.getOrElse(false.B) &
        (in.baseAddr.asBits.bits(5, 0) === 0.B(6))
      val inPageHi = in.baseAddr.asBits.bits(11, 9)
      val inPageLo = in.baseAddr.asBits.bits(8, 6).asUInt
      val inRemLo = (~inPageLo.asBits).asUInt
      val fitsPage = (inPageHi =/= 7.B(3)) | (len3 <= inRemLo)
      val firstLen = fitsPage.?(len3, inRemLo)
      val inVaPage = in.baseAddr.asBits.bits(63, 12).asUInt
      val ldHits = (0 until 2).map { k =>
        fastLdValid.get(k) & (fastLdVaPage.get(k) === inVaPage) & (fastLdPriv.get(k) === in.privilege) &
          fastLdVirt.map(_(k) === in.virtualMode.get).getOrElse(true.B) &
          fastLdDbg.map(_(k) === in.debugMode.get).getOrElse(true.B)
      }
      val ldHit = ldHits(0) | ldHits(1)
      val ldHitPa = ldHits(1).?(fastLdPaPage.get(1), fastLdPaPage.get(0))
      val ldHitPbmt = if parameter.enableSvpbmt then ldHits(1).?(fastLdPbmt.get(1), fastLdPbmt.get(0)) else 0.U(2)
      val stHits = (0 until 2).map { k =>
        fastStValid.get(k) & (fastStVaPage.get(k) === inVaPage) & (fastStPriv.get(k) === in.privilege) &
          fastStVirt.map(_(k) === in.virtualMode.get).getOrElse(true.B) &
          fastStDbg.map(_(k) === in.debugMode.get).getOrElse(true.B)
      }
      val stHit = stHits(0) | stHits(1)
      val stHitPa = stHits(1).?(fastStPaPage.get(1), fastStPaPage.get(0))
      val stHitPbmt = if parameter.enableSvpbmt then stHits(1).?(fastStPbmt.get(1), fastStPbmt.get(0)) else 0.U(2)
      val refVaPage = io.laDisjointRef.get.asBits.bits(63, 12).asUInt
      val refStHits = (0 until 2).map { k =>
        fastStValid.get(k) & (fastStVaPage.get(k) === refVaPage) & (fastStPriv.get(k) === in.privilege) &
          fastStVirt.map(_(k) === in.virtualMode.get).getOrElse(true.B) &
          fastStDbg.map(_(k) === in.debugMode.get).getOrElse(true.B)
      }
      val refStHit = refStHits(0) | refStHits(1)
      val rL0 = (0.B(1) ## io.laDisjointRef.get.asBits.bits(11, 6)).asUInt
      val rE0 = (rL0 + (0.B(4) ## io.laDisjointLen.get.asBits).asUInt).asBits.bits(6, 0).asUInt
      val rL1 = (0.B(1) ## in.baseAddr.asBits.bits(11, 6)).asUInt
      val rE1 = (rL1 + 3.U(7)).asBits.bits(6, 0).asUInt
      val inPgDisjoint = (rE1 < rL0) | (rE0 < rL1)
      val paDiff = (refStHits(0) & ldHits(0) & fastPaDiff.get(0)(0)) |
        (refStHits(0) & ldHits(1) & fastPaDiff.get(0)(1)) |
        (refStHits(1) & ldHits(0) & fastPaDiff.get(1)(0)) |
        (refStHits(1) & ldHits(1) & fastPaDiff.get(1)(1))
      val laDisjointOk = refStHit & (paDiff | inPgDisjoint)
      val shapeOk = !io.flush & (state === sIdle) & (vrfDrainCnt === 0.U(2)) & !splitDraining & io.req.valid & !vtlbFlush &
        widePortOnline & unitOk & beatsOk &
        in.isStore.?(io.preReadValid.get & stHit, ldHit)
      val laCanGo = shapeOk & !in.isStore & fitsPage & (len3 <= 3.U(3)) & laDisjointOk
      val canFastStore = !io.laMode.get & shapeOk & in.isStore & io.storeAllowed
      val canFast = io.laMode.get.?(laCanGo, shapeOk & (!in.isStore | io.storeAllowed))
      val pa = (in.isStore.?(stHitPa, ldHitPa).asBits ## in.baseAddr.asBits.bits(11, 6) ## 0.B(6)).asUInt
      val pbmt = if parameter.enableSvpbmt then in.isStore.?(stHitPbmt, ldHitPbmt) else 0.U(2)
      fastShapeGo := shapeOk
      fastLaunchGo := canFast
      laCanGoWire := laCanGo
      fastLaunchLen := firstLen
      fastLaunchPa := pa
      fastLaunchPbmt := pbmt
      fastLaunchSplit := !fitsPage
      fastLaunchSplitLen := ((len3 - firstLen) - 1.U(3)).asBits.bits(2, 0).asUInt
      fastLaunchSplitBeat := ((0.B(1) ## firstLen.asBits).asUInt + 1.U(4)).asBits.bits(3, 0).asUInt
      isFastIdleSt := (state === sIdle)
      fastIdleReadLen := in.isStore.?(0.U(3), firstLen)
      when(state === sIdle) {
        io.wideMem.request.valid := canFast
        io.wideMem.request.bits.address := pa
        io.wideMem.request.bits.data := io.preReadData.get
        io.wideMem.request.bits.mask := in.isStore.?(wideFullMask, 0.U(wideBytes))
        io.wideMem.request.bits.write := in.isStore
        io.wideMem.request.bits.writeLen.get := in.isStore.?(firstLen, 0.U(3))
        io.wideMem.request.bits.privileged := in.privilege =/= 0.U(2)
        io.wideMem.request.bits.pbmt.foreach(_ := pbmt)
        io.wideMem.request.bits.debug.foreach(_ := in.debugMode.get)
      }
      when(canFastStore) {
        io.enterWriteStream.get := (firstLen =/= 0.U(3)) & io.wideMem.request.ready
      }
      isFastPendSt := isWideMemReqSt & fastLaunchPending.get
      when(isFastPendSt) {
        val rem3 = (~wideBasePa.asBits.bits(8, 6)).asUInt
        val clampHi = wideBasePa.asBits.bits(11, 9) === 7.B(3)
        val fastReadLen = (clampHi & (fastLaunchLenReg.get > rem3)).?(rem3, fastLaunchLenReg.get)
        fastPendReadLen := reqBuf.isStore.?(0.U(3), fastReadLen)
        io.wideMem.request.bits.writeLen.get := reqBuf.isStore.?(fastLaunchLenReg.get, 0.U(3))
      }
    val groupRead = Option.when(parameter.hasNativeVectorMemory && lanes >= 2 && wideBytes >= 16)(RegInit(false.B))
    step(sIdle) {
      elem := incomingVstartExt
      sbSetInit := true.B
      fastWrAddrReg := (if wordsShift == 0 then io.req.bits.vd else (io.req.bits.vd.asBits ## 0.B(wordsShift)).asUInt)
      strideAcc := io.req.bits.stride
      strideMulRem := io.req.bits.vstart
      if fast512Burst then
        lsuVa := io.req.bits.baseAddr
        lsuPa := fastLaunchPa
        wideBasePa := fastLaunchPa
        lsuPbmt.foreach(_ := fastLaunchPbmt)
      when(io.req.valid & io.req.ready & !io.flush) {
        respBuf.tag := io.req.bits.tag
        respBuf.fofTruncated := false.B
        respBuf.newVl := io.req.bits.vl
        respBuf.nextVstart := 0.U(vstartBits)
        respBuf.setVsDirty := false.B
        respBuf.fault := false.B
        upperFaultAddress := false.B
        respBuf.guestValue.foreach(_ := 0.U(62))
        respBuf.implicitRead.foreach(_ := false.B)
        respBuf.gva.foreach(_ := false.B)
        val incoming = io.req.bits
        groupRead.foreach(_ := false.B)
        gather.foreach(_ := false.B)
        stopGather.foreach(_ := false.B)
        indexPageValid.foreach(_ := false.B)
        wideBeatFault.foreach(_ := false.B)
        wideBeatFaultCaptured.foreach(_ := false.B)
        wideBeatFaultLineValid.foreach(_ := false.B)
        wideBeatFaultDone := false.B
        fastBurstActive.foreach(_ := false.B)
        fastSplitRem.foreach(_ := false.B)
        fastSplitHitReady.foreach(_ := false.B)
        fastSplitNxtPg.foreach { np =>
          val pg = incoming.baseAddr.asBits.bits(63, 12)
          np := (0 until 52 by 4).reverse.map { bit =>
            val c = if bit == 0 then true.B else pg.bits(bit - 1, 0) === ((BigInt(1) << bit) - 1).B(bit)
            (pg.bits(bit + 3, bit).asUInt + c.asBits.asUInt).asBits.bits(3, 0)
          }.reduce(_ ## _).asUInt
        }
        fastSplitOff.foreach(_ := 0.U(4))
        fastLaunchPending.foreach(_ := false.B)
        splitRdSent.foreach(_ := false.B)
        splitRdGot.foreach(_ := false.B)
        reqBuf :<= incoming
        val nfields = (0.B(1) ## incoming.nf.asBits).asUInt + 1.U(4)
        effNfields := (incoming.wholeReg | incoming.maskMem).?(1.U(4), nfields.asBits.bits(3, 0).asUInt)
        effDataEew := (incoming.maskMem | (incoming.wholeReg & incoming.isStore)).?(0.U(2), incoming.dataEew)
        flushed := false.B
        evlReg := incomingEvl
        fieldIdx := 0.U(3)
        completedAny := false.B
        fragment.foreach(_ := false.B)
        clearFragCheck()
        subByte := 0.U(3)
        writtenBytes.foreach(_ := 0.U(3))
        go(sElemCheck)
        if fast512Burst then
          for w <- 0 until wideWords do
            wideBuf(w) := io.preReadData.get.asBits.bits(64 * w + 63, 64 * w).asUInt
          when(io.laMode.get) {
            when(laCanGoWire) {
              laActive.get := true.B
              laBeatCnt.get := 0.U(2)
              readBurst.get := true.B
              burstFault.get := false.B
              fastBurstActive.get := false.B
              fastSplitRem.get := false.B
              stridedBurst.foreach(_ := false.B)
              fastLaunchPending.get := !io.wideMem.request.ready
              fastLaunchLenReg.get := fastLaunchLen
              go(io.wideMem.request.ready.?(sWideMemResp, sWideMemReq))
            }.otherwise {
              io.laDone.get := true.B
              io.laOk.get := false.B
              go(sIdle)
            }
          }
          when(!io.laMode.get & fastShapeGo) {
            wideMask.get := wideFullMask
            fastBurstActive.get := true.B
            fastSplitRem.get := fastLaunchSplit
            fastSplitLen.get := fastLaunchSplitLen
            fastSplitBeat.get := fastLaunchSplitBeat
            val inBaseAddr = if wordsShift == 0 then incoming.vd else (incoming.vd.asBits ## 0.B(wordsShift)).asUInt
            val splitA = (inBaseAddr + (0.B(addrBits - 4) ## fastLaunchSplitBeat.asBits).asUInt).asBits.bits(addrBits - 1, 0).asUInt
            fastSplitAddr.get := splitA
            fastPendingBeat1Addr.get := (inBaseAddr + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
            splitBeat1Sent.get := false.B
            fastSplitOff.get := 0.U(4)
            burstFault.get := false.B
            wideWrSent.foreach(_ := false.B)
            stridedBurst.foreach(_ := false.B)
            when(fastLaunchGo & io.wideMem.request.ready) {
              when(!incoming.isStore) {
                readBurst.get := true.B
                go(sWideMemResp)
              }.otherwise {
                readBurst.get := false.B
                when(fastLaunchLen === 0.U(3)) {
                  go(sWideMemResp)
                }.otherwise {
                  wStreamCur.get := 1.U(3)
                  wStreamLast.get := fastLaunchLen
                  wStreamNextReq.get := 2.U(4)
                  wStreamNextAddr.get := (inBaseAddr + 2.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
                  wStreamEndBeat.get := (0.B(1) ## fastLaunchLen.asBits).asUInt
                  wStreamPending.get := true.B
                  go(sWideWriteStream)
                }
              }
            }.otherwise {
              fastLaunchPending.get := true.B
              fastLaunchLenReg.get := fastLaunchLen
              go(sWideMemReq)
            }
          }
        if gatherLines then
          val fastGatherIdle = !io.laMode.getOrElse(false.B) & !incoming.isStore & !incoming.masked & (incoming.mode === 1.U(2)) &
            !incoming.wholeReg & !incoming.maskMem & (incoming.nf === 0.U(3)) &
            (incoming.dataEew === 2.U(2)) & (incoming.indexEew === 2.U(2)) &
            (incoming.vstart === 0.U(vstartBits)) & (incoming.vl >= 16.U(vlBits)) &
            (incoming.baseAddr.asBits.bits(5, 0) === 0.B(6)) & widePortOnline & !incoming.pointerMask.getOrElse(false.B)
          when(fastGatherIdle) {
            gather.get := true.B
            gatherBeats.get := (incoming.vl >= 64.U(vlBits)).?(3.U(2), (incoming.vl >= 32.U(vlBits)).?(1.U(2), 0.U(2)))
            gatherBeatIdx.get := 0.U(2)
            gatherRdIdx.get := 0.U(3)
            gatherRecvIdx.get := 0.U(3)
            gatherDecValid.get := false.B
            gatherBatchOk.get := true.B
            gatherMask.get := 0.U(64)
            wideRdSent.foreach(_ := false.B)
            wideRdGot.foreach(_ := false.B)
            go(sGatherIdxRd)
          }
      }
    }

    step(sInitStride) { go(sInitStrideAdd) }

    step(sInitStrideAdd) {
      when(strideMulRem.asBits.bit(0)) {
        sbSetSum := true.B
      }
      strideAcc := (strideAcc.asBits.bits(62, 0) ## 0.B(1)).asUInt
      strideMulRem := (0.B(1) ## strideMulRem.asBits.bits(vstartBits - 1, 1)).asUInt
      when(strideMulRem.asBits.bits(vstartBits - 1, 1) === 0.B(vstartBits - 1)) {
        go(sElemCheck)
      }.otherwise {
        go(sInitStride)
      }
    }

    // -------------------------------------------------------------------------
    // Element Dispatch: Completion, Mask Suppression, Wide vs Element-Exact Routing
    // -------------------------------------------------------------------------
    val elemDone = Reg(Bool())
    val elemActive = Reg(Bool())
    val wideEligible = Reg(Bool())
    val wideRawVa = pipelinedAddressSum(reqBuf.baseAddr, unitElemByteOff)
    val wideMaskedVa = DitDahA1Memory.maskedAddress(
      parameter, wideRawVa,
      reqBuf.pointerMask.getOrElse(false.B),
      reqBuf.virtualPointers.getOrElse(false.B)
    )
    val rowMask = wideMask.map(_ => Reg(Bits(wideBytes)))
    val rowRemaining = wideMask.map(_ => Reg(UInt(vlBits)))
    step(sElemCheck) {
      elemDone := elem >= evlReg
      elemActive := !effMasked | (reqBuf.v0Mask >> elem.asBits.bits(vstartBits - 1, 0).asUInt).asBits.bit(0)
      val wideVrfAligned = unitElemByteOff.asBits.bits(wideBytesShift - 1, 0) === 0.B(wideBytesShift)
      val wideVaAligned = reqBuf.baseAddr.asBits.bits(wideBytesShift - 1, 0) === 0.B(wideBytesShift)
      val full = !effMasked & (remElems >= elemsPerWide)
      // The first active element still performs translation. Only a
      // uniform page may complete a fault-only-first load as a row.
      val fofRow = parameter.vectorCacheRows.B & !effMasked & naturallyAligned
      wideEligible := widePortOnline & singleUnitField &
        (!reqBuf.fof | fofRow) & !retryFragment & !wideBeatFaultActive &
        wideVrfAligned & (wideVaAligned | (shiftedWindow &
          (naturallyAligned | (parameter.vectorReadBursts && parameter.enableMisaligned).B))) &
        (full | parameter.hasNativeVectorMemory.B)
      wideBeatFaultDone := wideBeatFaultActive & ((elem >= evlReg) | (elem >= wideBeatFaultEnd.getOrElse(0.U(vlBits))))
      rowMask.foreach { mask =>
        mask := (reqBuf.v0Mask >> elem.asBits.bits(vstartBits-1,0).asUInt).asBits.bits(wideBytes-1,0)
        rowRemaining.get := remElems
      }
      go(sElemRoute)
    }

    // The first row has no previous page grant to reuse.
    def beginWide()(using Block, Transition): Unit =
      if wideWords == 1 then go(sWidePerm)
      else if parameter.vectorCacheRows then
        go((elem === 0.U(vlBits)).?(sWidePerm, sWidePrep))
      else go(sWidePrep)
    step(sElemRoute) {
      wideMask.foreach { mask =>
        val elements = rowMask.get
        val enabled = (0 until wideBytes).map(i => ((rowRemaining.get > i.U(vlBits)) & (!effMasked | elements.bit(i))).asBits)
        val bySize = (0 to 3).map { eew =>
          (0 until wideBytes).reverse.map(byte => enabled(byte >> eew)).reduce[Referable[Bits]](_ ## _)
        }
        mask := bySize.indices.map(i => (effDataEew === i.U(2)).?(bySize(i), 0.B(wideBytes))).reduce(_ | _).asUInt
      }
      when(wideBeatFaultDone & wideBeatFaultCaptured.getOrElse(false.B)) {
        wideBeatFault.foreach(_ := false.B)
        wideBeatFaultCaptured.foreach(_ := false.B)
        wideBeatFaultLineValid.foreach(_ := false.B)
        elem := wideBeatFaultElem.getOrElse(elem)
        lsuVa := wideBeatFaultVa.getOrElse(lsuVa)
        triggerFault()
      }.otherwise {
      when(wideBeatFaultDone) {
        wideBeatFault.foreach(_ := false.B)
        wideBeatFaultLineValid.foreach(_ := false.B)
      }
      when(elemDone) {
        respBuf.setVsDirty := (!reqBuf.isStore & completedAny) | (reqBuf.vstart =/= 0.U(vstartBits))
        go(sResp)
      }.otherwise {
        when(isStrided & (strideMulRem =/= 0.U(vstartBits))) {
          go(sInitStride)
        }.otherwise {
          when(!elemActive) {
            elem := (elem + 1.U(vlBits)).asBits.bits(vlBits - 1, 0).asUInt
            when(isStrided) {
              sbSetSum := true.B
            }
            go(sElemCheck)
          }.otherwise {
            when(wideEligible) {
              lsuVa := wideMaskedVa
              pmpDoubleWord := true.B
              if parameter.enableTranslation then
                go(sWidePageLookup)
              else
                lsuPa := alignWide(wideMaskedVa)
                wideBasePa := alignWide(wideMaskedVa)
                lsuPbmt.foreach(_ := 0.U(2))
                wideSubIdx := 0.U(wideSubBits)
                beginWide()
            }.otherwise {
              fieldIdx := 0.U(3)
              when(isIndexed) { go(sIdxRdReq) }.otherwise {
                go(singleUnitField.?(sFieldCheck, sFieldOffset))
                // Consecutive elements can reuse the checked mapping. Keep
                // element-at-a-time completion and fault-only-first truncation.
                if parameter.hasNativeVectorMemory then
                  val samePage = wideMaskedVa.asBits.bits(63, 12) === lsuVa.asBits.bits(63, 12)
                  when(singleUnitField & !reqBuf.isStore & naturallyAligned & !isFrag &
                      !wideBeatFaultActive & !reqBuf.pointerMask.getOrElse(false.B) & grantedPage & samePage) {
                    lsuVa := wideMaskedVa
                    lsuPa := (lsuPa.asBits.bits(63, 12) ## wideMaskedVa.asBits.bits(11, 0)).asUInt
                    go(sSlowMemReq)
                  }
              }
            }
          }
        }
      }
      }
    }

    // -------------------------------------------------------------------------
    // Wide Fast Path (Aligned, Non-Crossing, PMP/PMA/Non-Device Verified)
    // -------------------------------------------------------------------------
    if parameter.enableTranslation then
      step(sWidePageLookup) { go(sWideXlatReq) }
      step(sWideXlatReq) {
        val validHit = pageHit & !vtlbFlush
        when(validHit & (!reqBuf.isStore | io.storeAllowed)) {
          lsuPa := alignWide(pageAddress)
          wideBasePa := alignWide(pageAddress)
          lsuPbmt.foreach(_ := pagePbmt)
          wideSubIdx := 0.U(wideSubBits)
          beginWide()
        }
        when(!validHit) { go(sWideXlatMiss) }
      }
      step(sWideXlatMiss) {
        when(io.translation.get.request.valid & io.translation.get.request.ready) {
          go(sWideXlatResp)
        }
      }
      step(sWideXlatResp) {
        when(io.translation.get.response.valid) {
          when(flushed) {
            flushed := false.B
            clearFragCheck()
            go(sIdle)
          }.otherwise {
            val r = io.translation.get.response.bits
            when(!translationCurrent) {
              go(sWidePageLookup)
            }.otherwise {
              when(r.fault) {
                triggerFault(r.guestValue, r.implicitRead)
              }.otherwise {
                lsuPa := alignWide(r.address)
                wideBasePa := alignWide(r.address)
                lsuPbmt.foreach(_ := r.pbmt.get)
                wideSubIdx := 0.U(wideSubBits)
                beginWide()
              }
            }
          }
        }
      }

    def wideFallback()(using Block, Transition): Unit =
      fieldIdx := 0.U(3)
      go(sFieldCheck)

    def transferWide()(using Block, Transition): Unit =
      secondRead.foreach(_ := false.B)
      secondWrite.foreach(_ := false.B)
      when(reqBuf.isStore) {
        for w <- 0 until wideWords do
          wideRdSent(w) := false.B
          wideRdGot(w) := false.B
        go(sWideVrfRdReq)
      }.otherwise {
        go(sWideMemReq)
      }
      if supportsWindow then
        val lastLine = wideBasePa.asBits.bits(11,wideBytesShift) === (4096/wideBytes-1).B(12-wideBytesShift)
        when(shiftedWindow & ((!uniformChecked & !grantedPage) |
            ((secondMask =/= 0.B(wideBytes)) & (lastLine | (reqBuf.isStore & !naturallyAligned))))) { wideFallback() }

    val nextWideBlock = pipelinedAddressSum(wideBasePa, wideBytes.U(64))
    val pageEnd = wideBasePa.asBits.bits(11, wideBytesShift) === ((4096 / wideBytes) - 1).B(12 - wideBytesShift)
    val nextFull = remElems >= (elemsPerWide.asBits ## 0.B(1)).asUInt
    val continueWide = singleUnitField & !shiftedWindow & !effMasked & nextFull & grantedPage & !pageEnd
    val prefetchStore = Option.when(parameter.hasNativeVectorMemory && lanes == wideWords)(RegInit(false.B))
    when((io.req.valid & io.req.ready) | io.flush) {
      prefetchStore.foreach(_ := false.B)
      secondRead.foreach(_ := false.B)
      secondWrite.foreach(_ := false.B)
    }
    val lastLineReady = Reg(Bool())
    val followingLineReady = Reg(Bool())
    lastLineReady := wideChunkFinal
    followingLineReady := continueWide
    def advanceWide()(using Block, Transition): Unit =
      completedAny := true.B
      elem := lastLineReady.?(evlReg, (elem + elemsPerWide).asBits.bits(vlBits - 1, 0).asUInt)
      go(sElemCheck)
      if parameter.hasNativeVectorMemory then
        when(followingLineReady & translationCurrent) {
          lsuPa := nextWideBlock
          wideBasePa := nextWideBlock
          lsuVa := (lsuVa.asBits.bits(63, 12) ## nextWideBlock.asBits.bits(11, 0)).asUInt
          wideMask.get := wideFullMask
          transferWide()
        }
        when(lastLineReady) {
          respBuf.setVsDirty := !reqBuf.isStore | (reqBuf.vstart =/= 0.U(vstartBits))
          go(sResp)
        }
    if wideWords > 1 then
      step(sWidePrep) {
        when(grantedPage) { transferWide() }.otherwise { go(sWidePerm) }
      }

    step(sWidePerm) {
      val uniform = if parameter.vectorCacheRows then uniformPage
        else uniformChecked
      if wideWords == 1 then go(sWidePermResult)
      else
        when((wideSubIdx =/= 0.U(wideSubBits)) & !permOk) {
          wideFallback()
        }.otherwise {
          when(uniform | (wideSubIdx === (wideWords - 1).U(wideSubBits))) {
            go(sWidePermResult)
          }
        }
        when(!uniform & (wideSubIdx =/= (wideWords - 1).U(wideSubBits))) {
          val next = (wideSubIdx + 1.U(wideSubBits)).asBits.bits(wideSubBits - 1, 0)
          val offset = (next ## 0.B(3)).asUInt
          val lowAddress = wideBasePa.asBits.bits(wideBytesShift - 1, 0).asUInt + offset
          val highAddress = lowAddress.asBits.bit(wideBytesShift).?(
            nextWideBlock.asBits.bits(63, wideBytesShift), wideBasePa.asBits.bits(63, wideBytesShift)
          )
          wideSubIdx := next.asUInt
          lsuPa := (highAddress ## lowAddress.asBits.bits(wideBytesShift - 1, 0)).asUInt
        }
    }

    step(sWidePermResult) {
      when(!translationCurrent | !permOk | (reqBuf.fof & !uniformChecked) |
          !DitDahA1Memory.dataCacheable(parameter, wideBasePa, wideBytes)) {
        wideFallback()
      }.otherwise {
        if fast512Burst then
          when(translationCurrent & uniformChecked & !reqBuf.pointerMask.getOrElse(false.B)) {
            when(!reqBuf.isStore) {
              val vaP = lsuVa.asBits.bits(63, 12).asUInt
              val hit0 = fastLdValid.get(0) & (fastLdVaPage.get(0) === vaP) & (fastLdPriv.get(0) === reqBuf.privilege) &
                fastLdVirt.map(_(0) === reqBuf.virtualMode.get).getOrElse(true.B) &
                fastLdDbg.map(_(0) === reqBuf.debugMode.get).getOrElse(true.B)
              val hit1 = fastLdValid.get(1) & (fastLdVaPage.get(1) === vaP) & (fastLdPriv.get(1) === reqBuf.privilege) &
                fastLdVirt.map(_(1) === reqBuf.virtualMode.get).getOrElse(true.B) &
                fastLdDbg.map(_(1) === reqBuf.debugMode.get).getOrElse(true.B)
              val wr1 = hit1 | (!hit0 & fastLdRepl.get)
              for k <- 0 until 2 do
                when(wr1 === (k == 1).B) {
                  val newPa = lsuPa.asBits.bits(63, 12).asUInt
                  fastLdValid.get(k) := true.B
                  fastLdVaPage.get(k) := vaP
                  fastLdPaPage.get(k) := newPa
                  for s <- 0 until 2 do fastPaDiff.get(s)(k) := fastStPaPage.get(s) =/= newPa
                  fastLdPriv.get(k) := reqBuf.privilege
                  fastLdVirt.foreach(_(k) := reqBuf.virtualMode.get)
                  fastLdDbg.foreach(_(k) := reqBuf.debugMode.get)
                  fastLdPbmt.foreach(_(k) := lsuPbmt.get)
                }
              when(!hit0 & !hit1) { fastLdRepl.get := !fastLdRepl.get }
            }.otherwise {
              val vaP = lsuVa.asBits.bits(63, 12).asUInt
              val hit0 = fastStValid.get(0) & (fastStVaPage.get(0) === vaP) & (fastStPriv.get(0) === reqBuf.privilege) &
                fastStVirt.map(_(0) === reqBuf.virtualMode.get).getOrElse(true.B) &
                fastStDbg.map(_(0) === reqBuf.debugMode.get).getOrElse(true.B)
              val hit1 = fastStValid.get(1) & (fastStVaPage.get(1) === vaP) & (fastStPriv.get(1) === reqBuf.privilege) &
                fastStVirt.map(_(1) === reqBuf.virtualMode.get).getOrElse(true.B) &
                fastStDbg.map(_(1) === reqBuf.debugMode.get).getOrElse(true.B)
              val wr1 = hit1 | (!hit0 & fastStRepl.get)
              for k <- 0 until 2 do
                when(wr1 === (k == 1).B) {
                  val newPa = lsuPa.asBits.bits(63, 12).asUInt
                  fastStValid.get(k) := true.B
                  fastStVaPage.get(k) := vaP
                  fastStPaPage.get(k) := newPa
                  for j <- 0 until 2 do fastPaDiff.get(k)(j) := newPa =/= fastLdPaPage.get(j)
                  fastStPriv.get(k) := reqBuf.privilege
                  fastStVirt.foreach(_(k) := reqBuf.virtualMode.get)
                  fastStDbg.foreach(_(k) := reqBuf.debugMode.get)
                  fastStPbmt.foreach(_(k) := lsuPbmt.get)
                }
              when(!hit0 & !hit1) { fastStRepl.get := !fastStRepl.get }
            }
          }
        transferWide()
      }
    }

    step(sWideVrfRdReq) {
      val gatherIdxAddr = gatherBeatIdx.map(b =>
        (idxLaneAddr + (0.B(addrBits - 2) ## b.asBits).asUInt).asBits.bits(addrBits - 1, 0).asUInt
      ).getOrElse(idxLaneAddr)
      for l <- 0 until lanes do
        val w = l % wideWords
        val sel = wideLaneSel(l)
        io.vrfRead(l).req.valid := sel & !wideRdSent(w)
        io.vrfRead(l).req.bits.addr := gathering.?(gatherIdxAddr, wideLaneAddr)
        when(sel & io.vrfRead(l).req.ready) { wideRdSent(w) := true.B }
        io.vrfRead(l).resp.ready := sel
        when(sel & io.vrfRead(l).resp.valid) {
          wideBuf(w) := io.vrfRead(l).resp.bits.data
          wideRdGot(w) := true.B
        }
      val allSent = (0 until wideWords).map { w =>
        val laneFiring = (0 until lanes).filter(_ % wideWords == w)
          .map(l => wideLaneSel(l) & io.vrfRead(l).req.ready).reduce(_ | _)
        wideRdSent(w) | laneFiring
      }.reduce(_ & _)
      when(allSent) { go(sWideVrfRdWait) }
    }

    step(sWideVrfRdWait) {
      for l <- 0 until lanes do
        val w = l % wideWords
        val sel = wideLaneSel(l)
        io.vrfRead(l).resp.ready := sel
        when(sel & io.vrfRead(l).resp.valid) {
          wideBuf(w) := io.vrfRead(l).resp.bits.data
          wideRdGot(w) := true.B
        }
      val allGot = if parameter.vectorCacheRows && lanes == wideWords then
        (0 until lanes).map { l =>
          wideRdGot(l) | io.vrfRead(l).resp.valid
        }.reduce(_ & _)
      else wideRdGot.reduce[Referable[Bool]](_ & _)
      when(allGot) {
        when(flushed) {
          flushed := false.B
          go(sIdle)
        }.otherwise {
          go(sWideMemReq)
          gather.foreach { active => when(active) { go(sGatherDecode) } }
        }
      }
    }

    step(sWideMemReq) {
      prefetchStore.foreach { prefetch =>
        prefetch := reqBuf.isStore & continueWide & !fastLaunchPending.getOrElse(false.B)
        wideRdSent.foreach(_ := false.B)
        wideRdGot.foreach(_ := false.B)
      }
      readBurst.foreach { active =>
        stridedBurst.foreach(_ := false.B)
        active := fastLaunchPending.getOrElse(false.B).?(!reqBuf.isStore, unitLength =/= 0.U(3))
        burstFault.get := false.B
        wideWrSent.foreach(_ := false.B)
      }
      if fast512Burst then
        val wantSplitB1 = fastLaunchPending.get & reqBuf.isStore & (fastLaunchLenReg.get =/= 0.U(3)) &
          wideAllowed & !splitBeat1Sent.get
        when(wantSplitB1) {
          io.storeBeatReq.get.valid := true.B
          io.storeBeatReq.get.bits := fastPendingBeat1Addr.get
          when(io.storeBeatReq.get.ready) { splitBeat1Sent.get := true.B }
        }
      when(!translationCurrent) {
        secondRead.foreach(_ := false.B)
        // Keep the first unissued element. Accepted store data reads still need draining.
        fastLaunchPending.foreach(_ := false.B)
        fastBurstActive.foreach(_ := false.B)
        fastSplitRem.foreach(_ := false.B)
        readBurst.foreach(_ := false.B)
        prefetchStore.foreach(_ := false.B)
        secondWrite.foreach { upper =>
          when(upper) {
            elem := (0.B(vlBits - vstartBits) ## upperFault.get._1.asBits).asUInt
            completedAny := true.B
            upper := false.B
          }
        }
        go(sElemCheck)
        if fast512Burst then
          when(splitBeat1Sent.get) {
            io.storeBeatResp.get.ready := true.B
            when(io.storeBeatResp.get.valid) { splitBeat1Sent.get := false.B }
              .otherwise { go(sWideMemReq) }
          }
          when(laActive.get) {
            laActive.get := false.B
            io.laDone.get := true.B
            io.laOk.get := false.B
            go(sIdle)
          }
      }
      when(wideAllowed & io.wideMem.request.ready) {
        if fast512Burst then
          when(fastLaunchPending.get) {
            fastLaunchPending.get := false.B
            when(reqBuf.isStore & (fastLaunchLenReg.get =/= 0.U(3))) {
              val b1Sent = splitBeat1Sent.get | io.storeBeatReq.get.ready
              val beat1Idx = (fastSplitOff.get + 1.U(4)).asBits.bits(3, 0).asUInt
              val beat2Idx = (fastSplitOff.get + 2.U(4)).asBits.bits(3, 0).asUInt
              wStreamCur.get := 1.U(3)
              wStreamLast.get := fastLaunchLenReg.get
              wStreamNextReq.get := b1Sent.?(beat2Idx, beat1Idx)
              wStreamNextAddr.get := b1Sent.?((fastPendingBeat1Addr.get + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt, fastPendingBeat1Addr.get)
              wStreamEndBeat.get := (fastSplitOff.get + (0.B(1) ## fastLaunchLenReg.get.asBits).asUInt).asBits.bits(3, 0).asUInt
              wStreamPending.get := b1Sent
              splitBeat1Sent.get := false.B
              go(sWideWriteStream)
            }.otherwise {
              go(sWideMemResp)
            }
          }.otherwise {
            go(sWideMemResp)
          }
        else go(sWideMemResp)
      }
    }

    if fast512Burst then
      step(sWideWriteStream) {
        val wb = io.wideMem.writeBeat.get
        val reqP = io.storeBeatReq.get
        val respP = io.storeBeatResp.get
        wb.valid := respP.valid
        wb.bits := respP.bits
        respP.ready := wb.ready
        val wbFire = wb.valid & wb.ready
        val needMore = wStreamNextReq.get <= wStreamEndBeat.get
        val canReq = needMore & (!wStreamPending.get | wbFire)
        reqP.valid := canReq
        reqP.bits := wStreamNextAddr.get
        val reqFire = canReq & reqP.ready
        when(reqFire) {
          wStreamNextReq.get := (wStreamNextReq.get + 1.U(4)).asBits.bits(3, 0).asUInt
          wStreamNextAddr.get := (wStreamNextAddr.get + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
          wStreamPending.get := true.B
        }.otherwise {
          when(respP.valid & respP.ready) { wStreamPending.get := false.B }
        }
        when(wbFire) {
          when(wStreamCur.get === wStreamLast.get) {
            go(sWideMemResp)
          }.otherwise {
            wStreamCur.get := (wStreamCur.get + 1.U(3)).asBits.bits(2, 0).asUInt
          }
        }
      }

    val storeRowReady = Wire(Bool())
    storeRowReady := true.B
    step(sWideMemResp) {
      if fast512Burst then
        when(fastBurstActive.get & reqBuf.isStore & fastSplitRem.get & !(flushed | io.flush)) {
          val reqP = io.storeBeatReq.get
          val respP = io.storeBeatResp.get
          val splitHit = fastSplitHitReady.get & fastSplitHit.get & translationCurrent
          val splitMiss = !translationCurrent | (fastSplitHitReady.get & !fastSplitHit.get)
          when(splitHit & !splitRdSent.get) {
            reqP.valid := true.B
            reqP.bits := fastSplitAddr.get
            when(reqP.ready) { splitRdSent.get := true.B }
          }
          val splitReadyNow = (splitMiss & !splitDraining) | (splitHit & (splitRdGot.get | (splitRdSent.get & respP.valid)))
          storeRowReady := splitReadyNow
          io.wideMem.response.ready := splitReadyNow
        }
      // Read the next store's VRF row while the current line awaits its bus response.
      prefetchStore.foreach { prefetch =>
        when(prefetch & reqBuf.isStore) {
          val cancel = flushed | io.flush
          val ready = (0 until lanes).map { l =>
            val port = io.vrfRead(l)
            port.req.valid := !cancel & !wideRdSent(l)
            port.req.bits.addr := (wideLaneAddr + 1.U).asBits.bits(addrBits-1,0).asUInt
            port.resp.ready := true.B
            when(!cancel & port.req.ready) { wideRdSent(l) := true.B }
            when(port.resp.valid) {
              wideRdGot(l) := true.B
              wideBuf(l) := port.resp.bits.data
            }
            wideRdGot(l) | cancel
          }
          storeRowReady := ready.reduce(_ & _)
          io.wideMem.response.ready := storeRowReady
        }
      }
      when(io.wideMem.response.valid & storeRowReady & !readBurst.getOrElse(false.B) & (!shiftedWindow | reqBuf.isStore | splitRows.B)) {
        when(flushed | io.flush) {
          flushed := false.B
          fastBurstActive.foreach(_ := false.B)
          go(sIdle)
        }.otherwise {
          val r = io.wideMem.response.bits
          when(r.fault) {
            secondRead.foreach(_ := false.B)
            fastBurstActive.foreach(_ := false.B)
            fastSplitRem.foreach(_ := false.B)
            if parameter.hasNativeVectorMemory then
              when(reqBuf.isStore) { triggerFault() }
                .otherwise {
                  wideBeatFault.get := true.B
                  wideBeatFaultCaptured.get := false.B
                  wideBeatFaultLineValid.get := secondRead.getOrElse(false.B)
                  secondRead.foreach { _ =>
                    wideBeatFaultLine.get := (wideBasePa.asBits.bits(11, wideBytesShift).asUInt + 1.U(1))
                      .asBits.bits(wideLineBits - 1, 0).asUInt
                  }
                  wideBeatFaultEnd.get := wideChunkFinal.?(evlReg, (elem + elemsPerWide).asBits.bits(vlBits - 1, 0).asUInt)
                  wideFallback()
                }
            else triggerFault()
            secondWrite.foreach { upper =>
              when(shiftedWindow & reqBuf.isStore & upper) {
                upperFaultAddress := true.B
              }
            }
          }.otherwise {
            when(reqBuf.isStore) {
              if fast512Burst then
                when(fastBurstActive.get) {
                  when(fastSplitRem.get) {
                    val b4 = fastSplitBeat.get.asBits
                    def shiftBeat(sh: Int): Referable[UInt] =
                      val raw = b4 ## 0.B(sh)
                      if 4 + sh >= vlBits then raw.bits(vlBits - 1, 0).asUInt
                      else (0.B(vlBits - 4 - sh) ## raw).asUInt
                    val splitEl = (effDataEew === 0.U(2)).?(shiftBeat(6),
                      (effDataEew === 1.U(2)).?(shiftBeat(5),
                        (effDataEew === 2.U(2)).?(shiftBeat(4), shiftBeat(3))))
                    elem := splitEl
                    completedAny := true.B
                    fastSplitRem.get := false.B
                    when(fastSplitHitReady.get & fastSplitHit.get & translationCurrent) {
                      lsuVa := (fastSplitNxtPg.get.asBits ## 0.B(12)).asUInt
                      lsuPa := (fastSplitPa.get.asBits ## 0.B(12)).asUInt
                      wideBasePa := (fastSplitPa.get.asBits ## 0.B(12)).asUInt
                      lsuPbmt.foreach(_ := fastSplitPbmt.get)
                      fastSplitOff.get := fastSplitBeat.get
                      fastLaunchPending.get := true.B
                      fastLaunchLenReg.get := fastSplitLen.get
                      fastPendingBeat1Addr.get := (fastSplitAddr.get + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
                      splitBeat1Sent.get := false.B
                      splitRdSent.get := false.B
                      splitRdGot.get := false.B
                      go(sWideMemReq)
                    }.otherwise {
                      fastBurstActive.get := false.B
                      go(sElemCheck)
                    }
                  }.otherwise {
                    respBuf.setVsDirty := false.B
                    fastBurstActive.get := false.B
                    go(io.resp.ready.?(sIdle, sResp))
                  }
                }.otherwise {
                  advanceWide()
                  prefetchStore.foreach { prefetch => when(prefetch & translationCurrent) { go(sWideMemReq) } }
                  secondWrite.foreach { upper =>
                    when(shiftedWindow & hasUpperBytes & !upper) {
                      upper := true.B
                      elem := elem
                      completedAny := completedAny
                      go(sWideMemReq)
                    }
                  }
                }
              else
                advanceWide()
                prefetchStore.foreach { prefetch => when(prefetch & translationCurrent) { go(sWideMemReq) } }
                secondWrite.foreach { upper =>
                  when(shiftedWindow & hasUpperBytes & !upper) {
                    upper := true.B
                    elem := elem
                    completedAny := completedAny
                    go(sWideMemReq)
                  }
                }
            }.otherwise {
              for w <- 0 until wideWords do
                wideBuf(w) := r.data.asBits.bits(64 * w + 63, 64 * w).asUInt
                wideWrSent(w) := false.B
              go(sWideVrfWr)
              secondRead.foreach { upper =>
                when(shiftedWindow) {
                  when(!upper & hasUpperBytes) {
                    upper := true.B
                    go(sWideMemReq)
                  }.otherwise {
                    val low = upper.?(widePackedData.asBits, r.data.asBits)
                    val joined = (r.data.asBits ## low).asUInt >> (windowOffset.asBits ## 0.B(3)).asUInt
                    for w <- 0 until wideWords do
                      wideBuf(w) := joined.asBits.bits(64*w+63,64*w).asUInt
                    upper := false.B
                  }
                }
              }
            }
          }
        }
      }
      readBurst.foreach { active =>
        when(shiftedWindow & !reqBuf.isStore & io.wideMem.response.valid) {
          val r = io.wideMem.response.bits
          when(r.fault) { burstFault.get := true.B }
          when(r.last.get) {
            active := false.B
            when(flushed | io.flush) { flushed := false.B; go(sIdle) }
              .otherwise {
                when(burstFault.get | r.fault) {
                  wideBeatFault.foreach(_ := true.B)
                  wideBeatFaultCaptured.foreach(_ := false.B)
                  wideBeatFaultLineValid.foreach(_ := !burstFault.get & r.fault & active)
                  wideBeatFaultLine.foreach(_ := (lsuPa.asBits.bits(11, wideBytesShift).asUInt + 1.U(wideLineBits)).asBits.bits(wideLineBits - 1, 0).asUInt)
                  wideBeatFaultEnd.foreach(_ := wideChunkFinal.?(evlReg, (elem + elemsPerWide).asBits.bits(vlBits - 1, 0).asUInt))
                  wideFallback()
                }.otherwise {
                  val low = active.?(widePackedData.asBits,r.data.asBits)
                  val shifted = ((r.data.asBits ## low).asUInt >> (windowOffset.asBits ## 0.B(3)).asUInt).asBits
                  for w <- 0 until wideWords do
                    wideBuf(w) := shifted.bits(64*w+63,64*w).asUInt
                    wideWrSent(w) := false.B
                  go(sWideVrfWr)
                }
              }
          }.otherwise {
            for w <- 0 until wideWords do wideBuf(w) := r.data.asBits.bits(64*w+63,64*w).asUInt
          }
        }
        if fast512Burst then
          when(active & !shiftedWindow & laActive.get) {
            val response = io.wideMem.response
            for l <- 0 until lanes do io.vrfWrite(l).req.valid := false.B
            response.ready := true.B
            when(response.valid) {
              val bad = flushed | io.flush | burstFault.get | response.bits.fault
              io.laBeatValid.get := !bad
              io.laBeatIdx.get := laBeatCnt.get
              io.laBeatData.get := response.bits.data
              laBeatCnt.get := (laBeatCnt.get + 1.U(2)).asBits.bits(1, 0).asUInt
              when(response.bits.fault) { burstFault.get := true.B }
              when(response.bits.last.get) {
                active := false.B
                laActive.get := false.B
                flushed := false.B
                io.laDone.get := true.B
                io.laOk.get := !bad
                go(sIdle)
              }
            }
          }
        when(active & !shiftedWindow & !laActive.getOrElse(false.B)) {
          val response = io.wideMem.response
          val discard = flushed | io.flush | burstFault.get | response.bits.fault
          val ready = (0 until lanes).map { l =>
            val w = l % wideWords
            val port = io.vrfWrite(l).req
            val groups = strideBytes.zip(strideModes).map { (bytes, mode) =>
              val group = wideBytes / (2*bytes)
              mode & (dataLane === (l & ~(group-1)).U(lanesShift))
            }
            val compactLane = groups.foldLeft[Referable[Bool]](false.B)(_ | _)
            val selected = burstStride.?(compactLane, wideLaneSel(l)) & !wideWrSent(w)
            port.valid := response.valid & !discard & selected
            port.bits.addr := wideLaneAddr
            port.bits.data := response.bits.data.asBits.bits(64*w + 63, 64*w).asUInt
            for (bytes, mode) <- strideBytes.zip(strideModes) do
              val index = 2 * (l % (wideBytes / (2*bytes))) * bytes * 8
              val bits = response.bits.data.asBits
              when(burstStride & mode) {
                port.bits.data := (bits.bits(index+bytes*8+31,index+bytes*8) ## bits.bits(index+31,index)).asUInt
              }
            port.bits.byteMask := 255.U(8)
            when(response.valid & !discard & selected & port.ready) { wideWrSent(w) := true.B }
            !selected | port.ready
          }
          val acceptBeat = discard | allWrReady | balAnd(ready)
          response.ready := acceptBeat
          when(response.valid & acceptBeat) {
            val last = response.bits.last.get
            wideWrSent.foreach(_ := false.B)
            when(!discard) {
              completedAny := true.B
              fastWrAddrReg := (fastWrAddrReg + 1.U(addrBits)).asBits.bits(addrBits - 1, 0).asUInt
              elem := (elem + elemsPerWide).asBits.bits(vlBits - 1, 0).asUInt
              val next = (lsuPa.asBits.bits(11, wideBytesShift).asUInt + 1.U(1)).asBits.bits(11 - wideBytesShift, 0)
              for (bytes, mode) <- strideBytes.zip(strideModes) do
                when(burstStride & mode) { elem := (elem + (wideBytes/bytes).U(vlBits)).asBits.bits(vlBits-1,0).asUInt }
              stridedBurst.foreach { streaming =>
                val nextPage = fieldAddrBase.asBits.bits(63,12).asUInt
                when(streaming) {
                  val page = (next === 0.B(12-wideBytesShift)).?(nextPage.asBits,lsuVa.asBits.bits(63,12))
                  sbSetBurst := true.B
                  sbBurstVal := (page ## next ## 0.B(wideBytesShift)).asUInt
                }
              }
              lsuPa := (lsuPa.asBits.bits(63, 12) ## next ## 0.B(wideBytesShift)).asUInt
              lsuVa := (lsuVa.asBits.bits(63, 12) ## next ## 0.B(wideBytesShift)).asUInt
            }
            when(response.bits.fault) {
              when(!burstFault.get) {
                val strideStep = Wire(UInt(vlBits))
                strideStep := elemsPerWide
                for (bytes, mode) <- strideBytes.zip(strideModes) do
                  when(burstStride & mode) { strideStep := (wideBytes / bytes).U(vlBits) }
                wideBeatFault.foreach(_ := true.B)
                wideBeatFaultCaptured.foreach(_ := false.B)
                wideBeatFaultLineValid.foreach(_ := false.B)
                wideBeatFaultEnd.foreach(_ := (remElems <= strideStep).?(evlReg, (elem + strideStep).asBits.bits(vlBits - 1, 0).asUInt))
              }
              burstFault.get := true.B
            }
            when(last) {
              active := false.B
              when(flushed | io.flush) { flushed := false.B; fastBurstActive.foreach(_ := false.B); go(sIdle) }
                .otherwise {
                  when(burstFault.get | response.bits.fault) {
                    fastBurstActive.foreach(_ := false.B)
                    fastSplitRem.foreach(_ := false.B)
                    wideFallback()
                    when(burstStride) { go(sElemCheck) }
                  }.otherwise {
                    if fast512Burst then
                      when(fastBurstActive.get) {
                        when(fastSplitRem.get) {
                          fastSplitRem.get := false.B
                          when(fastSplitHitReady.get & fastSplitHit.get & translationCurrent) {
                            lsuVa := (fastSplitNxtPg.get.asBits ## 0.B(12)).asUInt
                            lsuPa := (fastSplitPa.get.asBits ## 0.B(12)).asUInt
                            wideBasePa := (fastSplitPa.get.asBits ## 0.B(12)).asUInt
                            lsuPbmt.foreach(_ := fastSplitPbmt.get)
                            fastLaunchPending.get := true.B
                            fastLaunchLenReg.get := fastSplitLen.get
                            go(sWideMemReq)
                          }.otherwise {
                            fastBurstActive.get := false.B
                            go(sElemCheck)
                          }
                        }.otherwise {
                          respBuf.setVsDirty := true.B
                          fastBurstActive.get := false.B
                          go(io.resp.ready.?(sIdle, sResp))
                        }
                      }.otherwise { go(sElemCheck) }
                    else go(sElemCheck)
                  }
                }
            }
          }
        }
      }
    }

    step(sWideVrfWr) {
      for l <- 0 until lanes do
        val w = l % wideWords
        val sel = wideLaneSel(l)
        val gWord = gatherData.map { gd =>
          val b = gatherBeatIdx.get
          val lo = b.asBits.bit(0).?(gd(1)(w), gd(0)(w))
          val hi = b.asBits.bit(0).?(gd(3)(w), gd(2)(w))
          b.asBits.bit(1).?(hi, lo)
        }
        io.vrfWrite(l).req.valid := sel & !wideWrSent(w)
        io.vrfWrite(l).req.bits.addr := wideLaneAddr
        io.vrfWrite(l).req.bits.data := gWord.map(gw => gathering.?(gw, wideBuf(w))).getOrElse(wideBuf(w))
        io.vrfWrite(l).req.bits.byteMask := wideMask.map(_.asBits.bits(8*w + 7, 8*w).asUInt).getOrElse(0xff.U(8))
        when(sel & io.vrfWrite(l).req.ready) { wideWrSent(w) := true.B }
      val allWrDone = (0 until wideWords).map { w =>
        val laneFiring = (0 until lanes).filter(_ % wideWords == w)
          .map(l => wideLaneSel(l) & io.vrfWrite(l).req.ready).reduce(_ | _)
        wideWrSent(w) | laneFiring
      }.reduce(_ & _)
      when(allWrDone) {
        advanceWide()
        // Launch the next full row as the last VRF lane accepts this one.
        if parameter.vectorCacheRows then
          when(followingLineReady & translationCurrent & !io.flush &
              !flushed & !lastLineReady) {
            io.wideMem.request.valid := true.B
            io.wideMem.request.bits.address := nextWideBlock
            io.wideMem.request.bits.mask := wideFullMask
            when(io.wideMem.request.ready) { go(sWideMemResp) }
          }
        gather.foreach { active =>
          when(active) {
            when(gatherBeatIdx.get < gatherBeats.get) {
              gatherBeatIdx.get := (gatherBeatIdx.get + 1.U(2)).asBits.bits(1, 0).asUInt
              wideWrSent.foreach(_ := false.B)
              go(sWideVrfWr)
            }.otherwise {
              active := false.B
              go(sElemCheck)
              when(remElems >= (2*wideBytes/4).U(vlBits)) {
                active := true.B
                gatherBeats.get := (remElems >= 80.U(vlBits)).?(3.U(2), (remElems >= 48.U(vlBits)).?(1.U(2), 0.U(2)))
                gatherBeatIdx.get := 0.U(2)
                gatherRdIdx.get := 0.U(3)
                gatherRecvIdx.get := 0.U(3)
                gatherDecValid.get := false.B
                gatherBatchOk.get := true.B
                gatherMask.get := 0.U(64)
                wideRdSent.foreach(_ := false.B)
                wideRdGot.foreach(_ := false.B)
                groupRead.foreach(_ := false.B)
                go(sGatherIdxRd)
              }
              when(remElems === elemsPerWide) {
                respBuf.setVsDirty := true.B
                go(sResp)
              }
            }
          }
        }
      }
    }

    // -------------------------------------------------------------------------
    // Element-Exact Slow Path (Unit, Strided, Indexed, Segment, FOF, Mask, Whole)
    // -------------------------------------------------------------------------
    val groupCandidate = !reqBuf.isStore & !effMasked & (effNf === 0.U(3)) &
      (effDataEew === 2.U(2)) & (elem.asBits.bits(1, 0) === 0.B(2)) & (remElems >= 4.U(vlBits))
    val groupIndices = groupRead.map(_ => Seq.fill(4)(Reg(UInt(32))))
    val indicesTogether = groupRead.map(_ => Reg(Bool()))
    val firstSent = groupRead.map(_ => RegInit(false.B))
    val secondSent = groupRead.map(_ => RegInit(false.B))
    step(sIdxRdReq) {
      readLane := idxLane
      readByte := idxByteInWord
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else idxLane === l.U(lanesShift)
        io.vrfRead(l).req.valid := sel & !firstSent.getOrElse(false.B)
        io.vrfRead(l).req.bits.addr := idxLaneAddr
        if groupRead.isEmpty then when(sel & io.vrfRead(l).req.ready) { go(sIdxRdWait) }
      groupRead.foreach { pair =>
        val first = (0 until lanes).map(l => (idxLane === l.U(lanesShift)) & io.vrfRead(l).req.ready).reduce(_ | _)
        val extra = groupCandidate & (reqBuf.mode === 1.U(2)) & (reqBuf.indexEew === 2.U(2))
        val second = (1 until lanes by 2).map { l =>
          val hit = idxLane === (l-1).U(lanesShift)
          when(hit & extra) { io.vrfRead(l).req.valid := !secondSent.get }
          hit & io.vrfRead(l).req.ready
        }.reduce(_ | _)
        when(first) { firstSent.get := true.B }
        when(extra & second) { secondSent.get := true.B }
        when((firstSent.get | first) & (!extra | secondSent.get | second)) {
          pair := extra
          firstSent.get := false.B
          secondSent.get := false.B
          go(sIdxRdWait)
        }
      }
      gather.foreach { active =>
        when(!stopGather.get & !reqBuf.isStore & !effMasked & (reqBuf.mode === 1.U(2)) &
            (effNf === 0.U(3)) & (effDataEew === 2.U(2)) & (reqBuf.indexEew === 2.U(2)) &
            (elem.asBits.bits(3,0) === 0.B(4)) & (remElems >= 16.U(vlBits)) &
            (reqBuf.baseAddr.asBits.bits(5,0) === 0.B(6)) & widePortOnline & !reqBuf.pointerMask.getOrElse(false.B)) {
          active := true.B
          gatherBeats.get := (remElems >= 64.U(vlBits)).?(3.U(2), (remElems >= 32.U(vlBits)).?(1.U(2), 0.U(2)))
          gatherBeatIdx.get := 0.U(2)
          gatherRdIdx.get := 0.U(3)
          gatherRecvIdx.get := 0.U(3)
          gatherDecValid.get := false.B
          gatherBatchOk.get := true.B
          gatherMask.get := 0.U(64)
          groupRead.get := false.B
          firstSent.get := false.B
          secondSent.get := false.B
          for l <- 0 until lanes do
            io.vrfRead(l).req.valid := false.B
            wideRdSent(l) := false.B
            wideRdGot(l) := false.B
          go(sGatherIdxRd)
        }
      }
    }

    val secondIndexReady = groupRead.map { pair =>
      !pair | (1 until lanes by 2).map(l => readLaneSel(l-1) & io.vrfRead(l).resp.valid).reduce(_ | _)
    }.getOrElse(true.B)
    val indexOperandsReady = readVrfValid & secondIndexReady
    step(sIdxRdWait) {
      for l <- 0 until lanes do io.vrfRead(l).resp.ready := readLaneSel(l) & secondIndexReady
      groupRead.foreach { pair =>
        val second = (1 until lanes by 2).map { l =>
          val select = pair & readLaneSel(l-1)
          when(select) { io.vrfRead(l).resp.ready := readVrfValid }
          select.?(io.vrfRead(l).resp.bits.data.asBits, 0.B(64))
        }.reduce(_ | _)
        val indices = Seq(readVrfWord.bits(31, 0), readVrfWord.bits(63, 32), second.bits(31, 0), second.bits(63, 32))
        for i <- indices.indices do groupIndices.get(i) := indices(i).asUInt
      }
      when(indexOperandsReady) {
        when(flushed) {
          flushed := false.B
          go(sIdle)
        }.otherwise {
          lsuIdxVal := zeroExtendEew64(readVrfData, reqBuf.indexEew)
          go(sFieldOffset)
        }
      }
    }

    step(sFieldOffset) {
      groupRead.foreach { pair =>
        val high = groupIndices.get.map(_.asBits.bits(31, wideBytesShift))
        indicesTogether.get := pair & high.tail.map(_ === high.head).reduce(_ & _)
      }
      val unitLinearIdx = (mulElemNfields64(elem64, effNfields) + (0.B(61) ## fieldIdx.asBits).asUInt).asBits.bits(vlBits + 2, 0).asUInt
      val fieldIndex = (0.B(vlBits) ## fieldIdx.asBits).asUInt
      fieldAddrIndex := (isStrided | isIndexed).?(fieldIndex, unitLinearIdx)
      fieldAddrBase := isStrided.?(stridedBase, reqBuf.baseAddr)
      go(sFieldAddr)
      gather.foreach { active =>
        when(active & translationCurrent & indexPageValid.get & (indexPage.get === savedIndexPage.get)) { go(sGatherSelect) }
      }
    }

    val indexedBase = pipelinedAddressSum(reqBuf.baseAddr, lsuIdxVal)
    step(sFieldAddr) {
      when(isIndexed) {
        fieldAddrBase := indexedBase
        go(sIndexedFieldSum)
        if parameter.hasNativeVectorMemory then
          val samePage = indexedBase.asBits.bits(63, 12) === lsuVa.asBits.bits(63, 12)
          when(!reqBuf.isStore & (effNf === 0.U(3)) & (effDataEew === 2.U(2)) &
              !reqBuf.pointerMask.getOrElse(false.B) & grantedPage & samePage &
              (indexedBase.asBits.bits(1, 0) === 0.B(2))) {
            lsuVa := indexedBase
            lsuPa := (lsuPa.asBits.bits(63, 12) ## indexedBase.asBits.bits(11, 0)).asUInt
            go(sSlowMemReq)
          }
      }.otherwise {
        go(sFieldCheck)
      }
    }

    val fieldIndex = (0.B(61 - vlBits) ## fieldAddrIndex.asBits).asUInt
    val fieldVa = pipelinedAddressSum(fieldAddrBase, shiftLeftEew64(fieldIndex, effDataEew))
    step(sIndexedFieldSum) { go(sFieldCheck) }

    step(sFieldCheck) {
      val rawVa = singleUnitField.?(wideRawVa, fieldVa)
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
      writtenBytes.foreach { count =>
        count := (retryFragment & (rawVa === savedBase.get)).?(savedBytes.get, 0.U(3))
      }
      pmpDoubleWord := !misaligned & (effDataEew === 3.U(2))
      subByte := 0.U(3)
      when(misaligned) {
        if parameter.enableMisaligned then
          fragment.get := true.B
          summon[Transition].fragSet := true.B
          lsuData := 0.U(64)
          when(reqBuf.isStore) {
            go(sSlowVrfRdReq)
          }.otherwise {
            if parameter.enableTranslation then go(sSlowPageLookup)
            else
              lsuPa := maskedVa
              lsuPbmt.foreach(_ := 0.U(2))
              go(sSlowPerm)
          }
        else
          triggerFault()
      }.otherwise {
        fragment.foreach(_ := false.B)
        clearFragCheck()
        if parameter.enableTranslation then
          go(sSlowPageLookup)
        else
          lsuPa := maskedVa
          lsuPbmt.foreach(_ := 0.U(2))
          go(sSlowPerm)
      }
    }

    val lastSubByte = Wire(UInt(3))
    lastSubByte := 0.U(3)
    when(effDataEew === 1.U(2)) { lastSubByte := 1.U(3) }
    when(effDataEew === 2.U(2)) { lastSubByte := 3.U(3) }
    when(effDataEew === 3.U(2)) { lastSubByte := 7.U(3) }

    if parameter.enableTranslation then
      step(sSlowPageLookup) { go(sSlowXlatReq) }
      step(sSlowXlatReq) {
        val validHit = pageHit & !vtlbFlush
        when(validHit & (!reqBuf.isStore | io.storeAllowed)) {
          lsuPa := pageAddress
          lsuPbmt.foreach(_ := pagePbmt)
          go(sSlowPerm)
        }
        when(!validHit) { go(sSlowXlatMiss) }
      }
      step(sSlowXlatMiss) {
        when(io.translation.get.request.valid & io.translation.get.request.ready) {
          go(sSlowXlatResp)
        }
      }
      step(sSlowXlatResp) {
        when(io.translation.get.response.valid) {
          when(flushed) {
            flushed := false.B
            clearFragCheck()
            go(sIdle)
          }.otherwise {
            val r = io.translation.get.response.bits
            when(!translationCurrent) {
              go(sSlowPageLookup)
            }.otherwise {
              when(r.fault) {
                triggerFault(r.guestValue, r.implicitRead)
              }.otherwise {
                lsuPa := r.address
                lsuPbmt.foreach(_ := r.pbmt.get)
                go(sSlowPerm)
              }
            }
          }
        }
      }

    val nextSubByte = (subByte + 1.U(3)).asBits.bits(2, 0).asUInt
    val nextFragRawVa = pipelinedAddressSum(fragBaseRawVa, (0.B(61) ## nextSubByte.asBits).asUInt)
    val firstFragRawVa = writtenBytes.map(n => pipelinedAddressSum(fragBaseRawVa, (0.B(61) ## n.asBits).asUInt))
      .getOrElse(fragBaseRawVa)
    val nextFragVa = DitDahA1Memory.maskedAddress(
      parameter, nextFragRawVa,
      reqBuf.pointerMask.getOrElse(false.B),
      reqBuf.virtualPointers.getOrElse(false.B)
    )

    step(sSlowPerm) {
      indexPageValid.foreach(_ := false.B)
      go(sSlowPermResult)
    }
    indexPageValid.foreach { valid =>
      when(vtlbFlush | (!gathering & (state === sFieldAddr))) { valid := false.B }
    }

    step(sSlowPermResult) {
      when(!translationCurrent) {
        go(sSlowPageLookup)
      }.otherwise {
        when(!permOk) {
          triggerFault()
        }.otherwise {
          when(isFrag & fragChecking) {
            when(subByte < lastSubByte) {
              subByte := nextSubByte
              lsuVa := nextFragVa
              if parameter.enableTranslation then go(sSlowPageLookup)
              else
                lsuPa := nextFragVa
                lsuPbmt.foreach(_ := 0.U(2))
                go(sSlowPerm)
            }.otherwise {
              val firstByte = writtenBytes.getOrElse(0.U(3))
              val baseMaskedVa = DitDahA1Memory.maskedAddress(
                parameter, firstFragRawVa,
                reqBuf.pointerMask.getOrElse(false.B),
                reqBuf.virtualPointers.getOrElse(false.B)
              )
              clearFragCheck()
              subByte := firstByte
              lsuVa := baseMaskedVa
              if parameter.enableTranslation then go(sSlowPageLookup)
              else
                lsuPa := baseMaskedVa
                lsuPbmt.foreach(_ := 0.U(2))
                go(sSlowMemReq)
            }
          }.otherwise {
            when(reqBuf.isStore & !isFrag) { go(sSlowVrfRdReq) }
              .otherwise { go(sSlowMemReq) }
          }
        }
      }
    }

    step(sSlowVrfRdReq) {
      readLane := dataLane
      readByte := dataByteInWord
      for l <- 0 until lanes do
        val sel = if lanes == 1 then true.B else dataLane === l.U(lanesShift)
        io.vrfRead(l).req.valid := sel
        io.vrfRead(l).req.bits.addr := dataLaneAddr
        when(sel & io.vrfRead(l).req.ready) { go(sSlowVrfRdWait) }
    }

    step(sSlowVrfRdWait) {
      for l <- 0 until lanes do io.vrfRead(l).resp.ready := readLaneSel(l)
      when(readVrfValid) {
        when(flushed) {
          flushed := false.B
          clearFragCheck()
          go(sIdle)
        }.otherwise {
          lsuData := readVrfData
          when(isFrag) {
            if parameter.enableTranslation then go(sSlowPageLookup)
            else
              lsuPa := lsuVa
              lsuPbmt.foreach(_ := 0.U(2))
              go(sSlowPerm)
          }.otherwise {
            go(sSlowMemReq)
          }
        }
      }
    }

    val groupData = groupRead.map(_ => Seq.fill(2)(Reg(UInt(64))))
    val groupFits = Wire(Bool())
    groupFits := false.B
    groupRead.foreach { _ =>
      val width = wideBytesShift + 3
      val base = (0.B(3) ## lsuPa.asBits.bits(wideBytesShift-1, 0)).asUInt
      val stride = reqBuf.stride.asBits.bits(width-1, 0).asUInt
      val smallStride = (reqBuf.stride < wideBytes.U(64)) | (reqBuf.stride >= ((BigInt(1) << 64) - wideBytes).U(64))
      val previousOffset = Reg(UInt(wideBytesShift))
      previousOffset := lsuPa.asBits.bits(wideBytesShift-1, 0).asUInt
      val offsets = (0 until 4).map { i =>
        val linear = if i == 0 then base else base + stride * i.U(2)
        val indexed = base + groupIndices.get(i).asBits.bits(wideBytesShift-1, 0).asUInt -
          groupIndices.get.head.asBits.bits(wideBytesShift-1, 0).asUInt
        val offset = Reg(Bits(width))
        offset := isIndexed.?(indexed.asBits.bits(width-1, 0), linear.asBits.bits(width-1, 0))
        offset.asBits
      }
      groupFits := groupCandidate & (previousOffset === lsuPa.asBits.bits(wideBytesShift-1, 0).asUInt) &
        ((isStrided & smallStride) | (isIndexed & indicesTogether.get)) &
        offsets.map(off => (off.bits(width-1, wideBytesShift) === 0.B(3)) & (off.bits(1, 0) === 0.B(2))).reduce(_ & _)
      val words = offsets.map { off =>
        val index = off.bits(wideBytesShift-1, 2)
        (0 until wideBytes / 4).map(i => (index === i.B(wideBytesShift-2)).?(
          wideBuf(i/2).asBits.bits(32*(i%2)+31, 32*(i%2)), 0.B(32))).reduce(_ | _)
      }
      when((state === sSlowMemReq) & blockHit & groupFits) {
        for i <- 0 until 2 do
          groupData.get(i) := (words(2*i+1) ## words(2*i)).asUInt
          wideWrSent(i) := false.B
      }
      val nextBase = pipelinedAddressSum(stridedBase, (reqBuf.stride.asBits.bits(61, 0) ## 0.B(2)).asUInt)
      val nextOffset = Reg(UInt(14))
      nextOffset := ((0.B(2) ## lsuPa.asBits.bits(11, 0)).asUInt +
        (reqBuf.stride.asBits.bits(11, 0) ## 0.B(2)).asUInt).asBits.bits(13, 0).asUInt
      step(sGroupWrite) {
        val accepted = (0 until lanes).map { l =>
          val sel = dataLane === (l & ~1).U(lanesShift)
          val part = l % 2
          val port = io.vrfWrite(l).req
          port.valid := sel & !wideWrSent(part)
          port.bits.addr := dataLaneAddr
          port.bits.data := groupData.get(part)
          port.bits.byteMask := 255.U(8)
          when(sel & port.ready) { wideWrSent(part) := true.B }
          !sel | wideWrSent(part) | port.ready
        }
        when(allWrReady | balAnd(accepted)) {
          completedAny := true.B
          elem := (elem + 4.U(vlBits)).asBits.bits(vlBits-1, 0).asUInt
          when(isStrided) { sbSetGroup := true.B; sbGroupVal := nextBase }
          go(sElemCheck)
          when((remElems > 4.U(vlBits)) & isIndexed) { go(sIdxRdReq) }
          when((remElems >= 8.U(vlBits)) & isStrided & grantedPage & (nextOffset.asBits.bits(13, 12) === 0.B(2))) {
            lsuPa := (lsuPa.asBits.bits(63, 12) ## nextOffset.asBits.bits(11, 0)).asUInt
            lsuVa := (lsuVa.asBits.bits(63, 12) ## nextOffset.asBits.bits(11, 0)).asUInt
            go(sSlowMemReq)
          }
        }
      }
    }
    // Coalesce up to 4 beats (64 elements) sharing a 4 KiB page before issuing burst reads.
    gather.foreach { active =>
      val slotLinesB = Seq.fill(4)(Seq.fill(16)(Reg(UInt(6))))
      val slotWordsB = Seq.fill(4)(Seq.fill(16)(Reg(UInt(4))))
      val mask = gatherMask.get
      val line = gatherLine.get
      val fault = RegInit(false.B)
      val indices = (0 until 16).map(i => wideBuf(i/2).asBits.bits(32*(i%2)+31,32*(i%2)))
      step(sGatherIdxRd) {
        val nBeats = ((0.B(1) ## gatherBeats.get.asBits).asUInt + 1.U(3)).asBits.bits(2, 0).asUInt
        val outFlight = (gatherRdIdx.get - gatherRecvIdx.get).asBits.bits(2, 0).asUInt
        val wantRd = (gatherRdIdx.get < nBeats) & (outFlight < 2.U(3)) & !flushed & !io.flush
        val rdAddr = (idxLaneAddr + (0.B(addrBits - 2) ## gatherRdIdx.get.asBits.bits(1, 0)).asUInt).asBits.bits(addrBits - 1, 0).asUInt
        val wantRecv = gatherRecvIdx.get < gatherRdIdx.get
        for l <- 0 until lanes do
          val w = l % wideWords
          val sel = wideLaneSel(l)
          io.vrfRead(l).req.valid := wantRd & sel & !wideRdSent(w)
          io.vrfRead(l).req.bits.addr := rdAddr
          io.vrfRead(l).resp.ready := wantRecv & sel & !wideRdGot(w)
        val allSent = wantRd & (0 until wideWords).map { w =>
          val firing = (0 until lanes).filter(_ % wideWords == w)
            .map(l => wideLaneSel(l) & io.vrfRead(l).req.ready).reduce(_ | _)
          wideRdSent(w) | firing
        }.reduce(_ & _)
        val allGot = wantRecv & (0 until wideWords).map { w =>
          val arriving = (0 until lanes).filter(_ % wideWords == w)
            .map(l => wideLaneSel(l) & io.vrfRead(l).resp.valid).reduce(_ | _)
          wideRdGot(w) | arriving
        }.reduce(_ & _)
        when(allSent) {
          gatherRdIdx.get := (gatherRdIdx.get + 1.U(3)).asBits.bits(2, 0).asUInt
          wideRdSent.foreach(_ := false.B)
        }.otherwise {
          when(wantRd) {
            for l <- 0 until lanes do
              val w = l % wideWords
              when(wideLaneSel(l) & io.vrfRead(l).req.valid & io.vrfRead(l).req.ready) { wideRdSent(w) := true.B }
          }
        }
        when(allGot) {
          for l <- 0 until lanes do
            val w = l % wideWords
            when(wideLaneSel(l) & !wideRdGot(w) & io.vrfRead(l).resp.valid) {
              wideBuf(w) := io.vrfRead(l).resp.bits.data
            }
          gatherDecValid.get := true.B
          gatherDecBeat.get := gatherRecvIdx.get.asBits.bits(1, 0).asUInt
          gatherRecvIdx.get := (gatherRecvIdx.get + 1.U(3)).asBits.bits(2, 0).asUInt
          wideRdGot.foreach(_ := false.B)
        }.otherwise {
          gatherDecValid.get := false.B
          when(wantRecv) {
            for l <- 0 until lanes do
              val w = l % wideWords
              when(wideLaneSel(l) & !wideRdGot(w) & io.vrfRead(l).resp.valid) {
                wideBuf(w) := io.vrfRead(l).resp.bits.data
                wideRdGot(w) := true.B
              }
          }
        }
        when(gatherDecValid.get) {
          val addresses = indices.map(i => reqBuf.baseAddr.asBits.bits(11, 6).asUInt + i.bits(11, 6).asUInt)
          val samePage = indices.tail.map(_.bits(31, 12) === indices.head.bits(31, 12)).reduce(_ & _) &
            addresses.tail.map(_.asBits.bit(6) === addresses.head.asBits.bit(6)).reduce(_ & _)
          val aligned = indices.map(_.bits(1, 0) === 0.B(2)).reduce(_ & _)
          val curPage = (indices.head.bits(31, 12) ## addresses.head.asBits.bit(6).asBits).asUInt
          val beatLineMask = addresses.map(a => (1.U(64) << a.asBits.bits(5, 0).asUInt).asBits.bits(63, 0)).reduce(_ | _).asUInt
          val isFirst = gatherDecBeat.get === 0.U(2)
          val okNow = samePage & aligned & (isFirst | (gatherBatchOk.get & (curPage === indexPage.get)))
          gatherBatchOk.get := okNow
          for b <- 0 until 4 do
            when(gatherDecBeat.get === b.U(2)) {
              for i <- indices.indices do
                slotLinesB(b)(i) := addresses(i).asBits.bits(5, 0).asUInt
                slotWordsB(b)(i) := indices(i).bits(5, 2).asUInt
            }
          when(isFirst) {
            indexPage.get := curPage
            lsuIdxVal := (0.B(32) ## indices.head).asUInt
            mask := beatLineMask
          }.otherwise {
            mask := (mask.asBits | beatLineMask.asBits).asUInt
          }
          when(gatherDecBeat.get === gatherBeats.get) {
            when(flushed | io.flush) {
              flushed := false.B
              active := false.B
              go(sIdle)
            }.otherwise {
              when(!okNow) {
                active := false.B
                groupRead.foreach(_ := false.B)
                go(sFieldOffset)
              }.otherwise {
                val basePage = reqBuf.baseAddr.asBits.bits(63, 12).asUInt
                val gHits = (0 until 2).map { k =>
                  fastLdValid.get(k) & translationCurrent & (curPage === 0.U(21)) &
                    (fastLdVaPage.get(k) === basePage) & (fastLdPriv.get(k) === reqBuf.privilege) &
                    fastLdVirt.map(_(k) === reqBuf.virtualMode.get).getOrElse(true.B) &
                    fastLdDbg.map(_(k) === reqBuf.debugMode.get).getOrElse(true.B)
                }
                val gHit = gHits(0) | gHits(1)
                val gHitPa = gHits(1).?(fastLdPaPage.get(1), fastLdPaPage.get(0))
                val gHitPbmt = if parameter.enableSvpbmt then gHits(1).?(fastLdPbmt.get(1), fastLdPbmt.get(0)) else 0.U(2)
                when(gHit) {
                  lsuVa := reqBuf.baseAddr
                  lsuPa := (gHitPa.asBits ## 0.B(12)).asUInt
                  lsuPbmt.foreach(_ := gHitPbmt)
                  savedIndexPage.get := curPage
                  indexPageValid.get := true.B
                  go(sGatherSelect)
                }.otherwise {
                  go(sFieldOffset)
                }
              }
            }
          }
        }
        when((flushed | io.flush) & (gatherRecvIdx.get === gatherRdIdx.get) & !gatherDecValid.get) {
          flushed := false.B
          active := false.B
          go(sIdle)
        }
      }
      step(sGatherDecode) {
        val addresses = indices.map(i => reqBuf.baseAddr.asBits.bits(11,6).asUInt + i.bits(11,6).asUInt)
        val samePage = indices.tail.map(_.bits(31,12) === indices.head.bits(31,12)).reduce(_ & _) &
          addresses.tail.map(_.asBits.bit(6) === addresses.head.asBits.bit(6)).reduce(_ & _)
        val aligned = indices.map(_.bits(1,0) === 0.B(2)).reduce(_ & _)
        val curPage = (indices.head.bits(31,12) ## addresses.head.asBits.bit(6).asBits).asUInt
        val beatLineMask = addresses.map(a => (1.U(64) << a.asBits.bits(5,0).asUInt).asBits.bits(63,0)).reduce(_ | _).asUInt
        val isFirst = gatherBeatIdx.get === 0.U(2)
        val okNow = samePage & aligned & (isFirst | (gatherBatchOk.get & (curPage === indexPage.get)))
        gatherBatchOk.get := okNow
        for b <- 0 until 4 do
          when(gatherBeatIdx.get === b.U(2)) {
            for i <- indices.indices do
              slotLinesB(b)(i) := addresses(i).asBits.bits(5,0).asUInt
              slotWordsB(b)(i) := indices(i).bits(5,2).asUInt
          }
        when(isFirst) {
          indexPage.get := curPage
          lsuIdxVal := (0.B(32) ## indices.head).asUInt
          mask := beatLineMask
        }.otherwise {
          mask := (mask.asBits | beatLineMask.asBits).asUInt
        }
        when(!okNow) {
          active := false.B
          go(sFieldOffset)
        }.otherwise {
          when(gatherBeatIdx.get < gatherBeats.get) {
            gatherBeatIdx.get := (gatherBeatIdx.get + 1.U(2)).asBits.bits(1,0).asUInt
            wideRdSent.foreach(_ := false.B)
            wideRdGot.foreach(_ := false.B)
            go(sWideVrfRdReq)
          }.otherwise {
            go(sFieldOffset)
          }
        }
      }
      step(sGatherSelect) {
        val groups = (0 until 8).map(i => mask.asBits.bits(8*i+7,8*i))
        val selected = groups.indices.map { i =>
          (groups(i) =/= 0.B(8)) & (if i == 0 then true.B else mask.asBits.bits(8*i-1,0) === 0.B(8*i))
        }
        val first = groups.indices.map(i => selected(i).?(groups(i),0.B(8))).reduce(_ | _)
        val high = selected.indices.map(i => selected(i).?(i.B(3),0.B(3))).reduce(_ | _)
        val low = (0 until 8).map(i =>
          (first.bit(i) & (if i == 0 then true.B else first.bits(i-1,0) === 0.B(i))).?(i.B(3),0.B(3))).reduce(_ | _)
        line := (high ## low).asUInt
        fault := false.B
        go(sGatherRequest)
      }
      step(sGatherRequest) {
        val remaining = (mask >> line).asBits
        val req = io.wideMem.request
        req.valid := !flushed & translationCurrent & indexPageValid.get
        when(!translationCurrent | !indexPageValid.get) {
          active := false.B
          go(sElemCheck)
        }
        req.bits.address := (lsuPa.asBits.bits(63,12) ## line.asBits ## 0.B(6)).asUInt
        req.bits.write := false.B
        req.bits.mask := 0.U(wideBytes)
        for n <- 2 to 8 do
          when(remaining.bits(n-1,0) === ((1 << n)-1).B(n)) { gatherReadLen := (n-1).U(3) }
        when(req.valid & req.ready) { go(sGatherResponse) }
      }
      step(sGatherResponse) {
        val r = io.wideMem.response
        r.ready := true.B
        when(r.valid) {
          val rest = mask.asBits & ~(1.U(64) << line).asBits.bits(63,0)
          mask := rest.asUInt
          line := (line+1.U(1)).asBits.bits(5,0).asUInt
          // Drain this burst, then let narrow accesses determine the architectural fault.
          when(r.bits.fault) { fault := true.B }
          for b <- 0 until 4; w <- 0 until wideWords do
            val pair = (2*w to 2*w+1).map { i =>
              val word = (0 until 16).map(n => (slotWordsB(b)(i) === n.U(4)).?(
                r.bits.data.asBits.bits(32*n+31,32*n),0.B(32))).reduce(_ | _)
              (slotLinesB(b)(i) === line).?(word,gatherData.get(b)(w).asBits.bits(32*(i%2)+31,32*(i%2)))
            }
            gatherData.get(b)(w) := (pair(1) ## pair(0)).asUInt
          when(r.bits.last.get) {
            when(flushed | io.flush) { flushed := false.B; active := false.B; go(sIdle) }
              .otherwise {
                when(fault | r.bits.fault | !translationCurrent) {
                  active := false.B
                  stopGather.get := true.B
                  go(sElemCheck)
                }.otherwise {
                  when(rest === 0.B(64)) {
                    gatherBeatIdx.get := 0.U(2)
                    wideWrSent.foreach(_ := false.B)
                    wideMask.get := wideFullMask
                    go(sWideVrfWr)
                  }.otherwise {
                    val following = (line + 1.U(1)).asBits.bits(5,0).asUInt
                    go((rest.asUInt >> following).asBits.bit(0).?(sGatherRequest,sGatherSelect))
                  }
                }
              }
          }
        }
      }
    }
    step(sSlowMemReq) {
      if parameter.enableTranslation then when(!translationCurrent) { go(sSlowPageLookup) }
      stridedBurst.foreach { streaming =>
        streaming := strideLen =/= 0.U
        readBurst.get := strideLen =/= 0.U
        burstFault.get := false.B
        when(strideLen =/= 0.U) { wideWrSent.foreach(_ := false.B) }
      }
      blockPending.foreach { _ =>
        when(blockHit) {
          val word = if wideWords == 1 then wideBuf.head.asBits else
            val sel = lsuPa.asBits.bits(wideBytesShift - 1, 3)
            (0 until wideWords).map(w => (sel === w.B(wideWordsShift)).?(wideBuf(w).asBits, 0.B(64))).reduce(_ | _)
          lsuData := (word.asUInt >> (lsuPa.asBits.bits(2, 0) ## 0.B(3)).asUInt).asBits.bits(63, 0).asUInt
          go(groupFits.?(sGroupWrite, sSlowVrfWr))
        }
        when(io.wideMem.request.valid & io.wideMem.request.ready) {
          go(sSlowMemResp)
          stridedBurst.foreach { streaming =>
            when(strideLen =/= 0.U(3)) {
              val page = lsuVa.asBits.bits(63,12)
              var ones = (0 until 52).map(page.bit)
              var step = 1
              while step < 52 do
                val prev = ones
                ones = (0 until 52).map(k => if k >= step then prev(k) & prev(k - step) else prev(k))
                step <<= 1
              val nextPage = (0 until 52).reverse.map(k =>
                (if k == 0 then !page.bit(0) else page.bit(k) ^ ones(k - 1)).asBits
              ).reduce(_ ## _)
              // Save the page carry before the contiguous read responses arrive.
              fieldAddrBase := (nextPage ## 0.B(12)).asUInt
              go(sWideMemResp)
            }
          }
        }
      }
      when(io.slowMem.request.valid & io.slowMem.request.ready) {
        wideBeatFault.foreach { pendingFault =>
          val lineMatch = !wideBeatFaultLineValid.get | (lsuPa.asBits.bits(11, wideBytesShift).asUInt === wideBeatFaultLine.get)
          // A speculative row fault cannot identify the failing element
          // of an FOF load. Let the individual replay responses decide.
          when(pendingFault & !reqBuf.fof &
              !wideBeatFaultCaptured.get & lineMatch) {
            wideBeatFaultCaptured.get := true.B
            wideBeatFaultElem.get := elem
            wideBeatFaultVa.get := lsuVa
          }
        }
        go(sSlowMemResp)
      }
      if fast512Burst then
        when(grantedPage & !reqBuf.isStore & !reqBuf.pointerMask.getOrElse(false.B)) {
          val vaP = lsuVa.asBits.bits(63, 12).asUInt
          val hit0 = fastLdValid.get(0) & (fastLdVaPage.get(0) === vaP) & (fastLdPriv.get(0) === reqBuf.privilege) &
            fastLdVirt.map(_(0) === reqBuf.virtualMode.get).getOrElse(true.B) &
            fastLdDbg.map(_(0) === reqBuf.debugMode.get).getOrElse(true.B)
          val hit1 = fastLdValid.get(1) & (fastLdVaPage.get(1) === vaP) & (fastLdPriv.get(1) === reqBuf.privilege) &
            fastLdVirt.map(_(1) === reqBuf.virtualMode.get).getOrElse(true.B) &
            fastLdDbg.map(_(1) === reqBuf.debugMode.get).getOrElse(true.B)
          val wr1 = hit1 | (!hit0 & fastLdRepl.get)
          for k <- 0 until 2 do
            when(wr1 === (k == 1).B) {
              val newPa = lsuPa.asBits.bits(63, 12).asUInt
              fastLdValid.get(k) := true.B
              fastLdVaPage.get(k) := vaP
              fastLdPaPage.get(k) := newPa
              for s <- 0 until 2 do fastPaDiff.get(s)(k) := fastStPaPage.get(s) =/= newPa
              fastLdPriv.get(k) := reqBuf.privilege
              fastLdVirt.foreach(_(k) := reqBuf.virtualMode.get)
              fastLdDbg.foreach(_(k) := reqBuf.debugMode.get)
              fastLdPbmt.foreach(_(k) := lsuPbmt.get)
            }
          when(!hit0 & !hit1) { fastLdRepl.get := !fastLdRepl.get }
        }
      gather.foreach { active =>
        when(active) {
          when(translationCurrent) { active := grantedPage }
          when(grantedPage) {
            savedIndexPage.get := indexPage.get
            indexPageValid.get := true.B
            io.slowMem.request.valid := false.B
            io.wideMem.request.valid := false.B
            go(sGatherSelect)
          }
        }
      }
    }

    step(sSlowMemResp) {
      blockPending.foreach { pending =>
        when(pending & io.wideMem.response.valid) {
          when(flushed) { flushed := false.B; go(sIdle) }.otherwise { go(sSlowMemReq) }
        }
      }
      when(io.slowMem.response.valid & io.slowMem.response.ready) {
        when(flushed) {
          flushed := false.B
          go(sIdle)
        }.otherwise {
          val r = io.slowMem.response.bits
          when(r.fault) {
            triggerFault()
          }.otherwise {
            when(reqBuf.isStore) {
              when(isFrag & (subByte < lastSubByte)) {
                writtenBytes.foreach(_ := nextSubByte)
                subByte := nextSubByte
                lsuVa := nextFragVa
                if parameter.enableTranslation then go(sSlowPageLookup)
                else
                  lsuPa := nextFragVa
                  lsuPbmt.foreach(_ := 0.U(2))
                  go(sSlowPerm)
              }.otherwise {
                writtenBytes.foreach(_ := 0.U(3))
                completedAny := true.B
                advanceFieldOrElem()
              }
            }.otherwise {
              when(isFrag) {
                lsuData := insertByte64(lsuData, r.data.asBits.bits(7, 0).asUInt, subByte)
                when(subByte < lastSubByte) {
                  subByte := nextSubByte
                  lsuVa := nextFragVa
                  if parameter.enableTranslation then go(sSlowPageLookup)
                  else
                    lsuPa := nextFragVa
                    lsuPbmt.foreach(_ := 0.U(2))
                    go(sSlowPerm)
                }.otherwise {
                  go(sSlowVrfWr)
                }
              }.otherwise {
                lsuData := r.data
                go(sSlowVrfWr)
              }
            }
          }
        }
      }
    }

    step(sSlowVrfWr) {
      val bitShift = (dataByteInWord.asBits ## 0.B(3)).asUInt
      val shiftedData = (lsuData << bitShift).asBits.bits(63, 0).asUInt
      val shiftedMask = (eewByteMask(effDataEew) << dataByteInWord).asBits.bits(7, 0).asUInt
      val slowWrHits = (0 until lanes).map { l =>
        val sel = if lanes == 1 then true.B else dataLane === l.U(lanesShift)
        io.vrfWrite(l).req.valid := sel
        io.vrfWrite(l).req.bits.addr := dataLaneAddr
        io.vrfWrite(l).req.bits.data := shiftedData
        io.vrfWrite(l).req.bits.byteMask := shiftedMask
        sel & io.vrfWrite(l).req.ready
      }
      when(allWrReady | slowWrHits.reduce(_ | _)) {
        completedAny := true.B
        advanceFieldOrElem()
        if parameter.hasNativeVectorMemory then
          when(!wideBeatFaultActive & isIndexed & !effMasked & (effNf === 0.U(3)) & (remElems > 1.U(vlBits))) { go(sIdxRdReq) }
      }
    }

    step(sResp) {
      savedBytes.foreach { count =>
        when(io.resp.valid & io.resp.ready & respBuf.fault & reqBuf.isStore) {
          count := writtenBytes.get
          savedBase.get := fragBaseRawVa
          savedElem.get := elem
          savedEew.get := effDataEew
        }
      }
      when(io.resp.valid & io.resp.ready) {
        groupRead.foreach(_ := false.B)
        go(sIdle)
      }
    }

    def treeOr[T](xs: Seq[T])(op: (T, T) => T): T =
      var cur = xs
      while cur.size > 1 do
        cur = cur.grouped(2).map(g => if g.size == 2 then op(g(0), g(1)) else g(0)).toSeq
      cur.head
    when(sbSetInit | sbSetSum | sbSetBurst | sbSetGroup) {
      stridedBase := sbSetInit.?(io.req.bits.baseAddr,
        sbSetBurst.?(sbBurstVal, sbSetGroup.?(sbGroupVal, stridedSum)))
    }
    state := treeOr(transitions.map(_._1).toSeq)(_ | _).asUInt
    val setFragCheck = treeOr(transitions.map(_._2).toSeq)(_ | _)
    val resetFragCheck = treeOr(transitions.map(_._3).toSeq)(_ | _)
    fragChecking := setFragCheck | (fragChecking & !resetFragCheck)

    wireFlushAndFormal(
      parameter, io, fast512Burst, gatherLines,
      state, sIdle, sWideWriteStream, sGatherIdxRd, sGatherResponse, sSlowXlatResp, sWideXlatResp,
      sSlowMemResp, sWideMemResp, sWideVrfWr, sResp,
      groupRead, firstSent, secondSent, wideBeatFault, wideBeatFaultCaptured, wideBeatFaultLineValid,
      wideBeatFaultDone, vrfDrainCnt, wStreamCur, wStreamLast, blockPending, readBurst,
      flushed, fragChecking, laActive, fastRespBypass, reqBuf, respBuf,
      fastLdValid, fastStValid, fastBurstActive, fastSplitRem, fastSplitHitReady, fastSplitHit,
      fastLaunchPending, splitBeat1Sent, splitRdSent, splitRdGot, splitDraining,
      vtlbFlush, anyVtlbValid, pageHit, vtlbRoStoreHit, vtlbCrossPrivHit, epochLive, fastLaunchGo,
      elemActive, wideBasePa
    )

  private def vectorPmpAllowed(parameter: DitDahA1Parameter, q: Referable[Bits])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val entries = (0 until parameter.pmpEntries).map(i => (q.bit(2 * i + 4), q.bit(2 * i + 3)))
    def select(grants: Seq[(Referable[Bool], Referable[Bool])]): (Referable[Bool], Referable[Bool]) =
      if grants.size == 1 then grants.head
      else select(grants.grouped(2).map { pair =>
        val (a, x) = pair.head
        val (b, y) = pair.last
        (a | b, a.?(x, y))
      }.toSeq)
    val (hit, grant) = select(entries)
    q.bit(0) & (q.bit(2) & hit).?(grant, q.bit(1))

  private def wireVectorPmpAndPerm(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1VectorLsuIO],
    pmp: Option[Instance[DitDahA1PmpIO, DitDahA1UnitProbe]],
    lineRefill: Option[Reg[Bool]],
    refillEntries: Option[Referable[Bool]],
    permReq: Wire[MemoryRequest],
    inWidePerm: Referable[Bool],
    state: Reg[UInt],
    sSlowPerm: Referable[UInt],
    sSlowPermResult: Referable[UInt],
    sRecordFault: Referable[UInt],
    isFrag: Referable[Bool],
    fragChecking: Reg[Bool],
    subByte: Reg[UInt],
    effDataEew: Reg[UInt],
    lsuPa: Reg[UInt],
    lsuVa: Reg[UInt],
    fragBaseRawVa: Reg[UInt],
    lsuPbmt: Option[Reg[UInt]],
    pmpDoubleWord: Reg[Bool],
    reqBuf: Reg[VectorLsuReq],
    translationCurrent: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bool], Referable[Bool]) =
    val fragCrossesPage =
      ((effDataEew === 1.U(2)) & (lsuPa.asBits.bits(11, 0) === 0xfff.B(12))) |
        ((effDataEew === 2.U(2)) & (lsuPa.asBits.bits(11, 2) === 0x3ff.B(10)) & (lsuPa.asBits.bits(1, 0) =/= 0.B(2))) |
        ((effDataEew === 3.U(2)) & (lsuPa.asBits.bits(11, 3) === 0x1ff.B(9)) & (lsuPa.asBits.bits(2, 0) =/= 0.B(3)))
    val fragPage0WordSpan = (effDataEew === 3.U(2)) & (lsuPa.asBits.bits(11, 2) === 0x3fe.B(10))
    val fragPage1DoubleWord = (effDataEew === 3.U(2)) & (subByte <= 3.U(3))
    val elemPmpSize = (0.B(1) ## effDataEew.asBits).asUInt
    val fragPmpSize = (subByte === 0.U(3)).?(
      fragCrossesPage.?(fragPage0WordSpan.?(2.U(3), 0.U(3)), elemPmpSize),
      (lsuPa.asBits.bits(11, 0) === 0.B(12)).?(fragPage1DoubleWord.?(3.U(3), 0.U(3)), 0.U(3))
    )
    pmp.foreach { unit =>
      val pa = lsuPa.asBits
      val alignedAddr = (pa.bits(63, 3) ## (!pmpDoubleWord & pa.bit(2)).asBits ## 0.B(2)).asUInt
      val alignedSize = (0.B(1) ## pmpDoubleWord.asBits ## pmpDoubleWord.asBits).asUInt
      val useFragSpan = !inWidePerm & isFrag
      unit.io.address := useFragSpan.?(lsuPa, alignedAddr)
      unit.io.size := useFragSpan.?(fragPmpSize, alignedSize)
      unit.io.alignedAccess.foreach(_ := !useFragSpan)
      unit.io.write := reqBuf.isStore
      unit.io.privilege := reqBuf.privilege
    }
    lineRefill.foreach { grant =>
      val base = (lsuPa.asBits.bits(63, 6) ## 0.B(6)).asUInt
      when(state === sSlowPermResult) {
        pmp.foreach { unit =>
          unit.io.address := base
          unit.io.size := 6.U(3)
          unit.io.alignedAccess.foreach(_ := true.B)
          unit.io.write := false.B
        }
        grant := !reqBuf.isStore & !isFrag & (lsuPbmt.getOrElse(0.U(2)) === 0.U(2)) &
          DitDahA1Memory.dataCacheable(parameter, base, 64) & (if refillEntries.isDefined then true.B else pmp.map(_.io.allowed).getOrElse(true.B))
      }
    }
    val pmpOk = pmp.flatMap(_.io.vectorEntries).map { encoded =>
      val q = Reg(Bits(3 + 2 * parameter.pmpEntries))
      q := encoded
      vectorPmpAllowed(parameter, q)
    }.getOrElse {
      val q = Reg(Bool())
      q := pmp.map(_.io.allowed).getOrElse(true.B)
      q
    }
    val upperOk = if parameter.physicalAddressBits < 64 then
      permReq.address.asBits.bits(63, parameter.physicalAddressBits) === 0.B(64 - parameter.physicalAddressBits)
    else true.B
    val pmaOk = DitDahA1Memory.permitted(parameter, permReq)
    val isDev = DitDahA1Memory.device(parameter, permReq.address, lsuPbmt.getOrElse(0.U(2)))
    val localPermOk = Reg(Bool())
    localPermOk := upperOk & pmaOk & !(inWidePerm & (isDev | (lsuPbmt.getOrElse(0.U(2)) =/= 0.U(2)) |
      !DitDahA1Memory.dataCacheable(parameter, permReq.address, 8)))
    val permOk = pmpOk & localPermOk
    pmp.foreach { unit =>
      val maskedBaseVa = DitDahA1Memory.maskedAddress(
        parameter, fragBaseRawVa,
        reqBuf.pointerMask.getOrElse(false.B),
        reqBuf.virtualPointers.getOrElse(false.B)
      )
      DitDahA1VectorFormal.vectorLsuPmp(
        parameter, io, unit.io.address, unit.io.size,
        unit.io.alignedAccess.getOrElse(false.B), unit.io.allowed,
        pmpOk, permOk, state, sSlowPerm, sSlowPermResult, sRecordFault,
        isFrag, fragChecking, subByte, effDataEew, lsuPa, lsuVa, maskedBaseVa,
        fragCrossesPage, fragPage0WordSpan, fragPage1DoubleWord,
        reqBuf.isStore, reqBuf.privilege, translationCurrent
      )
    }
    (pmpOk, permOk)

  private def wireFlushAndFormal(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1VectorLsuIO],
    fast512Burst: Boolean,
    gatherLines: Boolean,
    state: Reg[UInt],
    sIdle: Referable[UInt],
    sWideWriteStream: Referable[UInt],
    sGatherIdxRd: Referable[UInt],
    sGatherResponse: Referable[UInt],
    sSlowXlatResp: Referable[UInt],
    sWideXlatResp: Referable[UInt],
    sSlowMemResp: Referable[UInt],
    sWideMemResp: Referable[UInt],
    sWideVrfWr: Referable[UInt],
    sResp: Referable[UInt],
    groupRead: Option[Reg[Bool]],
    firstSent: Option[Reg[Bool]],
    secondSent: Option[Reg[Bool]],
    wideBeatFault: Option[Reg[Bool]],
    wideBeatFaultCaptured: Option[Reg[Bool]],
    wideBeatFaultLineValid: Option[Reg[Bool]],
    wideBeatFaultDone: Reg[Bool],
    vrfDrainCnt: Reg[UInt],
    wStreamCur: Option[Reg[UInt]],
    wStreamLast: Option[Reg[UInt]],
    blockPending: Option[Reg[Bool]],
    readBurst: Option[Reg[Bool]],
    flushed: Reg[Bool],
    fragChecking: Reg[Bool],
    laActive: Option[Reg[Bool]],
    fastRespBypass: Referable[Bool],
    reqBuf: Reg[VectorLsuReq],
    respBuf: Reg[VectorLsuResp],
    fastLdValid: Option[Seq[Reg[Bool]]],
    fastStValid: Option[Seq[Reg[Bool]]],
    fastBurstActive: Option[Reg[Bool]],
    fastSplitRem: Option[Reg[Bool]],
    fastSplitHitReady: Option[Reg[Bool]],
    fastSplitHit: Option[Reg[Bool]],
    fastLaunchPending: Option[Reg[Bool]],
    splitBeat1Sent: Option[Reg[Bool]],
    splitRdSent: Option[Reg[Bool]],
    splitRdGot: Option[Reg[Bool]],
    splitDraining: Referable[Bool],
    vtlbFlush: Referable[Bool],
    anyVtlbValid: Referable[Bool],
    vtlbPageHit: Referable[Bool],
    vtlbRoStoreHit: Referable[Bool],
    vtlbCrossPrivHit: Referable[Bool],
    vtlbRefillOk: Referable[Bool],
    fastLaunchGo: Referable[Bool],
    elemActive: Referable[Bool],
    wideBasePa: Referable[UInt]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val wStreamLastFire = if fast512Burst then
      (state === sWideWriteStream) & io.wideMem.writeBeat.get.valid & io.wideMem.writeBeat.get.ready &
        (wStreamCur.get === wStreamLast.get)
    else false.B
    when(vtlbFlush) {
      fastLdValid.foreach(_.foreach(_ := false.B))
      fastStValid.foreach(_.foreach(_ := false.B))
      fastSplitHitReady.foreach(_ := false.B)
      fastSplitHit.foreach(_ := false.B)
    }
    when(io.flush) {
      fastLdValid.foreach(_.foreach(_ := false.B))
      fastStValid.foreach(_.foreach(_ := false.B))
      fastBurstActive.foreach(_ := false.B)
      fastSplitRem.foreach(_ := false.B)
      fastSplitHitReady.foreach(_ := false.B)
      fastLaunchPending.foreach(_ := false.B)
      splitBeat1Sent.foreach(_ := false.B)
      splitRdSent.foreach(_ := false.B)
      splitRdGot.foreach(_ := false.B)
      groupRead.foreach(_ := false.B)
      firstSent.foreach(_ := false.B)
      secondSent.foreach(_ := false.B)
      wideBeatFault.foreach(_ := false.B)
      wideBeatFaultCaptured.foreach(_ := false.B)
      wideBeatFaultLineValid.foreach(_ := false.B)
      wideBeatFaultDone := false.B
      vrfDrainCnt := 2.U(2)
      val xlatRespValid = io.translation.map(_.response.valid).getOrElse(false.B)
      val gatherDrains = if gatherLines then
        (state === sGatherResponse) & (!io.wideMem.response.valid | !io.wideMem.response.bits.last.get)
      else false.B
      val mustDrain = gatherDrains |
        (if fast512Burst then (state === sWideWriteStream) else false.B) |
        (((state === sSlowXlatResp) | (state === sWideXlatResp)) & !xlatRespValid) |
        ((state === sSlowMemResp) & !blockPending.getOrElse(false.B).?(io.wideMem.response.valid, io.slowMem.response.valid)) |
        ((state === sWideMemResp) & (!io.wideMem.response.valid | !io.wideMem.response.ready |
          (readBurst.getOrElse(false.B) & !io.wideMem.response.bits.last.getOrElse(true.B))))
      when(mustDrain) {
        flushed := true.B
        state := wStreamLastFire.?(sWideMemResp, state)
      }.otherwise {
        flushed := false.B
        fragChecking := false.B
        laActive.foreach(_ := false.B)
        state := sIdle
      }
    }

    val anyFastTlbValid = fastLdValid.map(_.foldLeft[Referable[Bool]](false.B)(_ | _)).getOrElse(false.B) |
      fastStValid.map(_.foldLeft[Referable[Bool]](false.B)(_ | _)).getOrElse(false.B)
    val anyFastSplitValid = fastSplitHitReady.getOrElse(false.B) | fastSplitHit.getOrElse(false.B)
    DitDahA1VectorFormal.vectorLsu(
      parameter, io, fast512Burst, fastRespBypass, vrfDrainCnt,
      state === sWideVrfWr, state === sResp, state === sWideMemResp, state === sGatherIdxRd,
      wStreamLastFire, reqBuf.isStore, respBuf.setVsDirty, groupRead.getOrElse(false.B),
      anyFastTlbValid, splitDraining,
      vtlbFlush, anyVtlbValid, vtlbPageHit, vtlbRoStoreHit, vtlbCrossPrivHit, vtlbRefillOk,
      fastLaunchGo, anyFastSplitValid,
      state, reqBuf, elemActive, flushed, wideBeatFault, wideBasePa
    )
