// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

object DitDahA1Alu:
  // Given a candidate sum, each propagate bit fixes its own carry
  // input. Check all carries in parallel, including zero at bit 0.
  def directMiss(pc: Referable[UInt], offset: Referable[UInt],
      length: Referable[UInt], predicted: Referable[Bool],
      target: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val prop = pc.asBits ^ offset.asBits
    val gen = pc.asBits & offset.asBits
    val carry = gen | (prop & ~target.asBits)
    val sum = prop ^ (carry.bits(62, 0) ## 0.B(1))
    predicted.?(sum =/= target.asBits, offset =/= length)

  def resolvedTaken(in: Referable[IssuedPacket])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    import DitDahA1Isa.*
    val op = in.decoded.operation
    val fn = in.decoded.functionCode.map(_.asBits.bits(2, 0)).getOrElse(in.decoded.instruction.instruction.asBits.bits(14, 12))
    val a = in.operand1
    val b = in.operand2
    val equal = a === b
    val less = a < b
    val signedLess = (a.asBits.bit(63) ^ b.asBits.bit(63)).?(a.asBits.bit(63), less)
    val condition = fn.bit(2).?(fn.bit(1).?(less, signedLess), equal) ^ fn.bit(0)
    (op === Jal.U(operationBits)) | (op === Jalr.U(operationBits)) |
      ((op === Beq.U(operationBits)) & equal) | ((op === Branch.U(operationBits)) & condition)

  def apply(parameter: DitDahA1Parameter, in: Referable[IssuedPacket])(using Arena, Context, Block, InstanceContext): (Referable[UInt], Referable[UInt], Referable[UInt]) =
    import DitDahA1Isa.*
    val d = in.decoded
    val insn = d.instruction
    val op = d.operation
    val a = in.operand1
    val b = in.operand2
    val imm = d.immediate
    val encoding = insn.instruction.asBits
    val function = d.functionCode.map(_.asBits).getOrElse(encoding.bits(30, 30) ## encoding.bits(14, 12))
    val funct3 = function.bits(2, 0)
    val aluOp = (op === AluImmediate.U(operationBits)) | (op === AluRegister.U(operationBits))
    val word = (op === AluWordImmediate.U(operationBits)) | (op === AluWordRegister.U(operationBits))
    val register = (op === AluRegister.U(operationBits)) | (op === AluWordRegister.U(operationBits))
    val rhs = register.?(b, imm)
    val pcImm = (insn.pc + imm).asBits.bits(63, 0).asUInt
    val bm = DitDahA1BitManip.decodeAndSpecial(parameter, in)

    // Shared 64-bit adder for add/addi/addw/addiw/sub/subw, Load/Store/Jalr address, and Zba.
    val isSub = register & (funct3 === 0.B(3)) & function.bit(3) & !bm.zbaAdd
    val addBase = bm.zbaUw.?(0.B(32) ## a.asBits.bits(31, 0), a.asBits)
    val addLhs = bm.zbaSh3.?(addBase.bits(60, 0) ## 0.B(3),
      bm.zbaSh2.?(addBase.bits(61, 0) ## 0.B(2),
      bm.zbaSh1.?(addBase.bits(62, 0) ## 0.B(1), addBase))).asUInt
    val addB = (op === Add.U(operationBits)).?(b, rhs)
    val addRhs = isSub.?(~addB.asBits, addB.asBits).asUInt
    val mainAdd = (addLhs + addRhs + isSub.asBits.asUInt).asBits.bits(63, 0).asUInt

    // Shared 64-bit comparator for slt/slti/sltu/sltiu and Zbb min/minu/max/maxu.
    val isMinMax = bm.isMin | bm.isMinu | bm.isMax | bm.isMaxu
    val isSignedCmp = !(bm.isMinu | bm.isMaxu) & (bm.isMin | bm.isMax | !funct3.bit(0))
    val cmpA = ((a.asBits.bit(63) ^ isSignedCmp).asBits ## a.asBits.bits(62, 0)).asUInt
    val cmpB = ((rhs.asBits.bit(63) ^ isSignedCmp).asBits ## rhs.asBits.bits(62, 0)).asUInt
    val lessThan = cmpA < cmpB
    val minMaxVal = ((bm.isMin | bm.isMinu) === lessThan).?(a, b)

    // Shared 64-bit left and right shifters serving RV64I shifts, Zba slli.uw, Zbb rotates, and Zbs bext.
    val isRotWord = bm.isRolw | bm.isRorw | bm.isRoriw
    val isRot64 = bm.isRol | bm.isRor | bm.isRori
    val isRotLeft = bm.isRol | bm.isRolw
    val isRotRight = bm.isRor | bm.isRori | bm.isRorw | bm.isRoriw
    val compressed = parameter.enableC.B & (insn.length === 2.U(3))
    val rawShamt6 = register.?(b.asBits.bits(5, 0), compressed.?(imm.asBits.bits(5, 0), encoding.bits(25, 20))).asUInt
    val shamt6 = (word | isRotWord).?((0.B(1) ## rawShamt6.asBits.bits(4, 0)).asUInt, rawShamt6)
    val comp6 = (0.U(6) - rawShamt6).asBits.bits(5, 0).asUInt
    val compShift = isRotWord.?((0.B(1) ## comp6.asBits.bits(4, 0)).asUInt, comp6)

    val leftAmt = isRotRight.?(compShift, shamt6)
    val leftIn = (bm.isSlliUw | isRotWord).?((0.B(32) ## a.asBits.bits(31, 0)).asUInt, a)
    val leftShifted = (leftIn << leftAmt).asBits.bits(63, 0).asUInt

    val rightAmt = isRotLeft.?(compShift, shamt6)
    val isArithRight = (aluOp | word) & (funct3 === 5.B(3)) & function.bit(3) & !(isRot64 | isRotWord | bm.isBext)
    val rightWordSrc = (isArithRight & a.asBits.bit(31)).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## a.asBits.bits(31, 0)
    val rightIn = (word | isRotWord).?(rightWordSrc.asUInt, a)
    val rightShifted = isArithRight.?((rightIn.asBits.asSInt >> rightAmt).asBits.asUInt, rightIn >> rightAmt)
    val rotOut = (leftShifted.asBits | rightShifted.asBits).asUInt

    // Shared single-bit mask decoder and bitwise unit (and/or/xor/andn/orn/xnor/bclr/bset/binv).
    val singleBit = (1.U(64) << rawShamt6).asBits.bits(63, 0)
    val isSingleBitOp = bm.isBclr | bm.isBset | bm.isBinv
    val invBitB = bm.isAndn | bm.isOrn | bm.isXnor | bm.isBclr
    val bitSrcB = isSingleBitOp.?(singleBit, rhs.asBits)
    val bitEffB = invBitB.?(~bitSrcB, bitSrcB)
    val resXor = (a.asBits ^ bitEffB).asUInt
    val resOr = (a.asBits | bitEffB).asUInt
    val resAnd = (a.asBits & bitEffB).asUInt

    val bmOverride = bm.zbaAdd | bm.isSlliUw | isMinMax | isRot64 | isRotWord | bm.isBext | bm.isBclr | bm.isBset | bm.isBinv | bm.specialHit
    val selAdd = bm.zbaAdd | (!bmOverride & (funct3 === 0.B(3)))
    val selLsh = bm.isSlliUw | (!bmOverride & (funct3 === 1.B(3)))
    val selSlt = !bmOverride & ((funct3 === 2.B(3)) | (funct3 === 3.B(3)))
    val selXor = bm.isBinv | (!bmOverride & (funct3 === 4.B(3)))
    val selRsh = !bmOverride & (funct3 === 5.B(3))
    val selOr  = bm.isBset | (!bmOverride & (funct3 === 6.B(3)))
    val selAnd = bm.isBclr | (!bmOverride & (funct3 === 7.B(3)))
    val selRot = isRot64 | isRotWord
    val alu = (
      selAdd.?(mainAdd.asBits, 0.B(64)) |
      selLsh.?(leftShifted.asBits, 0.B(64)) |
      selSlt.?(0.B(63) ## lessThan.asBits, 0.B(64)) |
      selXor.?(resXor.asBits, 0.B(64)) |
      selRsh.?(rightShifted.asBits, 0.B(64)) |
      selOr.?(resOr.asBits, 0.B(64)) |
      selAnd.?(resAnd.asBits, 0.B(64)) |
      isMinMax.?(minMaxVal.asBits, 0.B(64)) |
      selRot.?(rotOut.asBits, 0.B(64)) |
      bm.isBext.?(0.B(63) ## rightShifted.asBits.bit(0).asBits, 0.B(64)) |
      bm.specialHit.?(bm.specialVal.asBits, 0.B(64))
    ).asUInt

    val sextWord = word | isRotWord
    val aluFinal = sextWord.?((alu.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## alu.asBits.bits(31, 0)).asUInt, alu)

    val value = Wire(UInt(64))
    value := 0.U(64)
    when(op === Lui.U(operationBits)) { value := imm }
    when(op === Auipc.U(operationBits)) { value := pcImm }
    when((op === Addi.U(operationBits)) | (op === Add.U(operationBits))) { value := mainAdd }
    when(aluOp | word) { value := aluFinal }
    (value, mainAdd, pcImm)

  def result(parameter: DitDahA1Parameter, in: Referable[IssuedPacket], out: Referable[ResultPacket])(using Arena, Context, Block, InstanceContext):
      (Referable[UInt], Referable[UInt], Referable[UInt]) =
    val (value, addImm, pcImm) = apply(parameter, in)
    val sequential = (in.decoded.instruction.pc + in.decoded.instruction.length).asBits.bits(63, 0).asUInt
    for field <- Seq("pc", "tag", "instruction", "length", "cause", "tval") do
      out.instruction.asRecord.field[UInt](field) := in.decoded.instruction.asRecord.field[UInt](field)
    out.instruction.predictedTaken := in.decoded.instruction.predictedTaken
    out.instruction.fault := in.decoded.instruction.fault
    out.instruction.guestValue.foreach(_ := in.decoded.instruction.guestValue.get)
    out.instruction.implicitRead.foreach(_ := in.decoded.instruction.implicitRead.get)
    out.instruction.gva.foreach(_ := in.decoded.instruction.gva.get)
    out.rd := in.decoded.rd
    out.rdWrite := in.decoded.writesRd
    out.value := value
    out.fpWrite.foreach(_ := in.decoded.fpWrite.get)
    out.fpFlags.foreach(_ := 0.U)
    out.vector.foreach(_ := false.B)
    out.triggerDebug.foreach(_ := false.B)
    out.triggerMask.foreach(_ := 0.U(parameter.triggerCount))
    out.branchTaken.foreach(_ := false.B)
    out.vectorCsrUpdate.foreach { u =>
      u.valid := false.B
      u.writeVtypeVl := false.B
      u.nextVl := 0.U(parameter.vectorVlBits)
      u.nextVtype := 0.U(64)
      u.writeVstart := false.B
      u.nextVstart := 0.U(parameter.vectorVstartBits)
      u.setVxsat := false.B
      u.setVsDirty := false.B
    }
    out.nextPc := sequential
    for name <- Seq("load", "store", "atomic", "unsignedLoad", "csrWrite", "mret", "sret", "fenceI", "sfenceVma", "wfi") do
      out.asRecord.field[Bool](name) := false.B
    for name <- Seq("memorySize", "address", "storeData", "csrAddress", "csrData") do
      out.asRecord.field[UInt](name) := 0.U
    (addImm, pcImm, sequential)

  def lane1ControlAndMemory(parameter: DitDahA1Parameter, active: Referable[Bool], pkt1: Referable[IssuedPacket],
      out1: Referable[ResultPacket], addImm1: Referable[UInt])(using Arena, Context, Block, InstanceContext):
      (Referable[Bool], Referable[Bool], Referable[Bool], Referable[Bool], Referable[UInt], Referable[UInt]) =
    import DitDahA1Isa.*
    val op1 = pkt1.decoded.operation
    val isBeq1 = op1 === Beq.U(operationBits)
    val isBr1 = op1 === Branch.U(operationBits)
    val isJal1 = op1 === Jal.U(operationBits)
    val isJalr1 = parameter.enableC.B & (op1 === Jalr.U(operationBits))
    val isCond1 = isBeq1 | isBr1
    val isCtrl1 = active & (isCond1 | isJal1 | isJalr1) & !out1.instruction.fault
    val fn1 = if parameter.enableC then pkt1.decoded.functionCode.get.asBits.bits(2, 0).asUInt else pkt1.decoded.instruction.instruction.asBits.bits(14, 12).asUInt
    val isLd1 = active & ((op1 === Ld.U(operationBits)) | (op1 === Lw.U(operationBits)) | (op1 === Lwu.U(operationBits)) | (op1 === Load.U(operationBits)))
    val isSt1 = active & ((op1 === Sd.U(operationBits)) | (op1 === Sw.U(operationBits)) | (op1 === Store.U(operationBits)))
    out1.load := isLd1
    out1.store := isSt1
    out1.memorySize := ((op1 === Lw.U(operationBits)) | (op1 === Lwu.U(operationBits)) | (op1 === Sw.U(operationBits))).?(2.U(3), 3.U(3))
    when((op1 === Load.U(operationBits)) | (op1 === Store.U(operationBits))) { out1.memorySize := fn1.asBits.bits(1, 0).asUInt }
    out1.unsignedLoad := (op1 === Lwu.U(operationBits)) | ((op1 === Load.U(operationBits)) & fn1.asBits.bit(2))
    out1.address := addImm1
    out1.storeData := pkt1.operand2
    val a1 = pkt1.operand1; val b1 = pkt1.operand2
    val eq1 = a1 === b1
    val ltU1 = a1 < b1
    val ltS1 = (a1.asBits.bit(63) =/= b1.asBits.bit(63)).?(a1.asBits.bit(63), ltU1)
    val brTaken1 = isBeq1.?(eq1, (fn1 === 0.U(3)).?(eq1, (fn1 === 1.U(3)).?(!eq1,
      (fn1 === 4.U(3)).?(ltS1, (fn1 === 5.U(3)).?(!ltS1, (fn1 === 6.U(3)).?(ltU1, !ltU1))))))
    val t1 = isJal1 | isJalr1 | (isCond1 & brTaken1)
    val seqPc1 = (pkt1.decoded.instruction.pc + pkt1.decoded.instruction.length).asBits.bits(63, 0).asUInt
    val jalrTgt1 = (addImm1.asBits.bits(63, 1) ## 0.B(1)).asUInt
    val tgt1 = isJalr1.?(jalrTgt1, (pkt1.decoded.instruction.pc + pkt1.decoded.immediate).asBits.bits(63, 0).asUInt)
    val npc1 = t1.?(tgt1, seqPc1)
    when(isCtrl1) {
      out1.nextPc := npc1
      out1.branchTaken.foreach(_ := t1)
      when(isJal1 | isJalr1) { out1.value := seqPc1 }
    }
    val predT1 = if parameter.enableBranchPrediction then pkt1.decoded.instruction.predictedTaken else false.B
    val predPc1 = if parameter.branchPredictorEntries != 0 then
      predT1.?(pkt1.decoded.instruction.predictedPc.get, seqPc1)
      else (pkt1.decoded.instruction.pc + predT1.?(pkt1.decoded.immediate, pkt1.decoded.instruction.length)).asBits.bits(63, 0).asUInt
    val jP1 = pkt1.operand1.asBits ^ pkt1.decoded.immediate.asBits
    val jG1 = pkt1.operand1.asBits & pkt1.decoded.immediate.asBits
    val pK1 = predPc1.asBits
    val jCout1 = (jG1.bits(62, 1) | (jP1.bits(62, 1) & ~pK1.bits(62, 1))) ## jG1.bits(0, 0)
    val jalrMatch1 = !pK1.bit(0) & ((jP1.bits(63, 1) ^ jCout1) === pK1.bits(63, 1))
    val insn = pkt1.decoded.instruction
    val direct = if parameter.branchPredictorEntries != 0 then
      directMiss(insn.pc, pkt1.decoded.immediate, insn.length, predT1,
        insn.predictedPc.get)
    else !predT1 & (pkt1.decoded.immediate =/= insn.length)
    val mis1 = isCond1.?(t1 =/= predT1, isJalr1.?(!jalrMatch1, direct))
    (isCtrl1, mis1, isCond1, t1, npc1, pkt1.decoded.instruction.pc)

  def lateEval(parameter: DitDahA1Parameter, op: Referable[UInt], insnWord: Referable[UInt], pc: Referable[UInt],
      len: Referable[UInt], imm: Referable[UInt], fnCode: Option[Referable[UInt]], exCtrl: Referable[UInt],
      a: Referable[UInt], b: Referable[UInt],
      predTaken: Referable[Bool], predPc: Referable[UInt])(using Arena, Context, Block, InstanceContext):
      (Referable[UInt], Referable[Bool], Referable[Bool], Referable[UInt]) =
    import DitDahA1Isa.*
    val fake = Wire(new IssuedPacket(parameter))
    fake.operand3.foreach(_ := 0.U(parameter.floatingPointBits))
    fake.operand1 := a
    fake.operand2 := b
    fake.decoded.floating.foreach(_ := false.B)
    fake.decoded.fpWrite.foreach(_ := false.B)
    fake.decoded.vector.foreach(_ := false.B)
    fake.decoded.functionCode.foreach(_ := fnCode.get)
    fake.decoded.instruction.guestValue.foreach(_ := 0.U(62))
    fake.decoded.instruction.implicitRead.foreach(_ := false.B)
    fake.decoded.instruction.gva.foreach(_ := false.B)
    fake.decoded.instruction.pc := pc
    fake.decoded.instruction.tag := 0.U(8)
    fake.decoded.instruction.predictedTaken := predTaken
    fake.decoded.instruction.predictedPc.foreach(_ := predPc)
    fake.decoded.instruction.predictedHistory.foreach(_ := 0.U(64))
    fake.decoded.instruction.rasSp.foreach(_ := 0.U(4))
    fake.decoded.instruction.rasCnt.foreach(_ := 0.U(5))
    fake.decoded.instruction.instruction := insnWord
    fake.decoded.instruction.length := len
    fake.decoded.instruction.fault := false.B
    fake.decoded.instruction.cause := 0.U(64)
    fake.decoded.instruction.tval := 0.U(64)
    fake.decoded.operation := op
    fake.decoded.rs1 := insnWord.asBits.bits(19, 15).asUInt
    fake.decoded.rs2 := insnWord.asBits.bits(24, 20).asUInt
    fake.decoded.usesRs1 := true.B
    fake.decoded.usesRs2 := true.B
    fake.decoded.writesRd := true.B
    fake.decoded.serializing := false.B
    fake.decoded.rd := insnWord.asBits.bits(11, 7).asUInt
    fake.decoded.immediate := imm
    fake.decoded.exCtrl := exCtrl
    val (aluVal, _, _) = apply(parameter, fake)
    val fn = fnCode.map(_.asBits.bits(2, 0).asUInt).getOrElse(insnWord.asBits.bits(14, 12).asUInt)
    val eq = a === b
    val ltU = a < b
    val ltS = (a.asBits.bit(63) =/= b.asBits.bit(63)).?(a.asBits.bit(63), ltU)
    val brTaken = (op === Beq.U(operationBits)).?(eq,
      (fn === 0.U(3)).?(eq, (fn === 1.U(3)).?(!eq,
      (fn === 4.U(3)).?(ltS, (fn === 5.U(3)).?(!ltS, (fn === 6.U(3)).?(ltU, !ltU))))))
    val seqPc = (pc + len).asBits.bits(63, 0).asUInt
    val tgt = (pc + imm).asBits.bits(63, 0).asUInt
    val nextPc = brTaken.?(tgt, seqPc)
    val mispred = if parameter.branchPredictorEntries != 0 then
      val miss = directMiss(pc, imm, len, predTaken, predPc)
      brTaken.?(miss, predTaken & (predPc =/= seqPc))
    else (brTaken =/= predTaken) & (imm =/= len)
    (aluVal, brTaken, mispred, nextPc)

class DitDahA1ExecuteIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val debugMode = Option.when(parameter.enableJtag)(Flipped(Bool()))
  val input = Flipped(new Decoupled(new IssuedPacket(parameter)))
  val output = Aligned(new Decoupled(new ResultPacket(parameter)))
  val conditionalRedirect = Aligned(Bool())
  val jumpTarget = Aligned(UInt(64))
  val fpEnabled = Option.when(parameter.floatingPointBits != 0)(Flipped(Bool()))
  val roundingMode = Option.when(parameter.floatingPointBits != 0)(Flipped(UInt(3)))
  val vectorEnabled = Option.when(parameter.enableVector)(Flipped(Bool()))
  val csrAddress = Aligned(UInt(12))
  val csrValue = Flipped(UInt(64))
  val csrLegal = Flipped(Bool())
  val privilege = Flipped(UInt(2))
  val virtualMode = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val csrVirtual = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val wfiVirtual = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val sretVirtual = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val sfenceVirtual = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val guestAccessLegal = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val wfiLegal = Flipped(Bool())
  val zeroLegal = Option.when(parameter.enableZicboz)(Flipped(Bool()))
  val zeroVirtual = Option.when(parameter.enableHypervisorMode && parameter.enableZicboz)(Flipped(Bool()))
  val cleanLegal = Option.when(parameter.enableZicbom)(Flipped(Bool()))
  val cleanVirtual = Option.when(parameter.enableHypervisorMode && parameter.enableZicbom)(Flipped(Bool()))
  val invalidateLegal = Option.when(parameter.enableZicbom)(Flipped(Bool()))
  val invalidateVirtual = Option.when(parameter.enableHypervisorMode && parameter.enableZicbom)(Flipped(Bool()))
  val sretLegal = Flipped(Bool())
  val sfenceLegal = Flipped(Bool())

@generator
object DitDahA1Execute extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1ExecuteIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Execute"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1ExecuteIO]]
    import DitDahA1Isa.*
    val in = io.input.bits
    val d = in.decoded
    val insn = d.instruction
    val op = d.operation
    val machine = if parameter.enableUserMode then io.privilege === 3.U(2) else true.B
    val wfiLegal = if parameter.enableUserMode then io.wfiLegal else true.B
    val out = io.output.bits
    val a = in.operand1
    val b = in.operand2
    val encoding = insn.instruction.asBits
    val function = d.functionCode.map(_.asBits).getOrElse(encoding.bits(30, 30) ## encoding.bits(14, 12))
    val funct3 = function.bits(2, 0)
    val (addImm, pcImm, sequential) = DitDahA1Alu.result(parameter, in, out)
    io.input.ready := io.output.ready
    io.output.valid := io.input.valid
    io.csrAddress := insn.instruction.asBits.bits(31, 20).asUInt
    out.load := (op === Ld.U(operationBits)) | (op === Lw.U(operationBits)) | (op === Lwu.U(operationBits)) | (op === Load.U(operationBits)) | (op === AmoaddD.U(operationBits))
    out.store := (op === Sd.U(operationBits)) | (op === Sw.U(operationBits)) | (op === Store.U(operationBits)) | (op === AmoaddD.U(operationBits))
    out.atomic := (op === AmoaddD.U(operationBits)) | (op === Atomic.U(operationBits))
    when(op === Atomic.U(operationBits)) {
      out.load := encoding.bits(31, 27) =/= 3.B(5)
      out.store := encoding.bits(31, 27) =/= 2.B(5)
    }
    val wordMemory = (op === Lw.U(operationBits)) | (op === Lwu.U(operationBits)) | (op === Sw.U(operationBits))
    out.memorySize := wordMemory.?(2.U(3), 3.U(3))
    when((op === Load.U(operationBits)) | (op === Store.U(operationBits)) | (op === Atomic.U(operationBits))) { out.memorySize := funct3.bits(1, 0).asUInt }
    out.unsignedLoad := (op === Lwu.U(operationBits)) | ((op === Load.U(operationBits)) & funct3.bit(2))
    out.address := addImm
    val guestAccess = parameter.enableHypervisorMode.B & (encoding.bits(6, 0) === 0x73.B(7)) &
      ((op === Load.U(operationBits)) | (op === Store.U(operationBits)))
    when(guestAccess) {
      out.memorySize := encoding.bits(27, 26).asUInt
      out.unsignedLoad := encoding.bit(20)
      out.address := a
    }
    out.storeData := b
    val zero = parameter.enableZicboz.B & (op === Fence.U(operationBits)) &
      ((encoding & BigInt("fff07fff", 16).B(32)) === 0x0040200f.B(32))
    val management = parameter.enableZicbom.B & (op === Fence.U(operationBits)) &
      ((encoding & BigInt("ffc07fff", 16).B(32)) === 0x0000200f.B(32)) & (encoding.bits(21, 20) =/= 3.B(2))
    val managementLegal = (encoding.bits(21, 20) === 0.B(2)).?(io.invalidateLegal.getOrElse(true.B), io.cleanLegal.getOrElse(true.B))
    when(zero | management) { out.store := true.B; out.address := a; out.storeData := 0.U(64) }
    out.csrAddress := io.csrAddress
    val csr = (op === Csrrw.U(operationBits)) | (op === Csrrs.U(operationBits)) | (op === Csr.U(operationBits))
    val csrAction = (op === Csrrw.U(operationBits)).?(1.B(2), (op === Csrrs.U(operationBits)).?(2.B(2), funct3.bits(1, 0)))
    val csrSource = ((op === Csr.U(operationBits)) & funct3.bit(2)).?(d.rs1, a)
    out.csrWrite := csr & ((csrAction === 1.B(2)) | (d.rs1 =/= 0.U(5)))
    out.csrData := csrSource
    out.mret := op === Mret.U(operationBits)
    out.sret := op === Sret.U(operationBits)
    out.fenceI := op === FenceI.U(operationBits)
    val translationFence = encoding & BigInt("fe007fff", 16).B(32)
    val hfenceVvma = parameter.enableHypervisorMode.B & ((translationFence === 0x22000073.B(32)) |
      (parameter.enableSvinval.B & (translationFence === 0x26000073.B(32))))
    val hfenceGvma = parameter.enableHypervisorMode.B & ((translationFence === 0x62000073.B(32)) |
      (parameter.enableSvinval.B & (translationFence === 0x66000073.B(32))))
    val hfence = hfenceVvma | hfenceGvma
    val fenceLegal = hfence.?(!io.virtualMode.getOrElse(false.B) &
      hfenceVvma.?(machine | (io.privilege === 1.U(2)), io.sfenceLegal), io.sfenceLegal)
    out.sfenceVma := (parameter.enableTranslation || parameter.enableSvinval).B & (op === Fence.U(operationBits)) &
      ((translationFence === 0x12000073.B(32)) | (parameter.enableSvinval.B & (translationFence === 0x16000073.B(32))) | hfence)
    val invalidateOrder = parameter.enableSvinval.B & (op === Fence.U(operationBits)) &
      ((encoding === 0x18000073.B(32)) | (encoding === 0x18100073.B(32)))
    if parameter.preciseTranslationMaintenance then when(out.sfenceVma) { out.address := a }
    out.wfi := (op === Wfi.U(operationBits)) & (encoding === 0x10500073.B(32))
    val jump = (op === Jal.U(operationBits)) | (op === Jalr.U(operationBits))
    when(jump | csr) { out.value := jump.?(sequential, io.csrValue) }
    val taken = DitDahA1Alu.resolvedTaken(in)
    val target = (op === Jalr.U(operationBits)).?((addImm.asBits.bits(63, 1) ## 0.B(1)).asUInt, pcImm)
    io.jumpTarget := target
    when(taken) { out.nextPc := target }
    out.branchTaken.foreach(_ := taken)
    val predictedTaken = if parameter.enableBranchPrediction then insn.predictedTaken else false.B
    io.conditionalRedirect := (if parameter.branchPredictorEntries == 0 then
      (taken ^ predictedTaken) & (d.immediate =/= insn.length)
    else
      val miss = DitDahA1Alu.directMiss(insn.pc, d.immediate,
        insn.length, predictedTaken, insn.predictedPc.get)
      taken.?(miss,
        predictedTaken & (insn.predictedPc.get =/= sequential)))
    val fpIllegal = if parameter.floatingPointBits == 0 then false.B else
      val function = encoding.bits(31, 27)
      val rounded = (encoding.bits(6, 0) =/= 0x53.B(7)) | Seq(0, 1, 2, 3, 8, 11, 24, 26).map(f => function === f.B(5)).reduce(_ | _)
      d.floating.get & (!io.fpEnabled.get | ((op === Arithmetic.U(operationBits)) & rounded &
        (funct3 === 7.B(3)) & (io.roundingMode.get > 4.U(3))))
    val vecIllegal = if !parameter.enableVector then false.B else d.vector.get & !io.vectorEnabled.get
    when(!insn.fault) {
      val returnLegal = if parameter.enableJtag then
        (encoding === 0x7b200073L.B(32)).?(io.debugMode.get, machine) else machine
      when((op === Illegal.U(operationBits)) | fpIllegal | vecIllegal | (guestAccess & !io.guestAccessLegal.getOrElse(false.B)) | (out.sfenceVma & !fenceLegal) |
        (invalidateOrder & !machine & (io.privilege =/= 1.U(2))) | ((op === Mret.U(operationBits)) & !returnLegal) |
        (out.wfi & !wfiLegal) | (zero & !io.zeroLegal.getOrElse(true.B)) |
        (management & !managementLegal) |
        ((op === Sret.U(operationBits)) & !io.sretLegal) |
        (csr & (!io.csrLegal | (out.csrWrite & (io.csrAddress.asBits.bits(11, 10) === 3.B(2)))))) {
        out.instruction.fault := true.B
        out.instruction.cause := 2.U(64)
        out.instruction.tval := insn.instruction
        out.instruction.gva.foreach(_ := false.B)
        if parameter.enableHypervisorMode then
          val virtualTrap = (csr & io.csrVirtual.get & !(out.csrWrite & (io.csrAddress.asBits.bits(11, 10) === 3.B(2)))) |
            (out.wfi & io.wfiVirtual.get) | (out.sret & io.sretVirtual.get) |
            (out.sfenceVma & (hfence.?(io.virtualMode.get, io.sfenceVirtual.get))) |
            (zero & io.zeroVirtual.getOrElse(false.B)) | (management & (encoding.bits(21, 20) === 0.B(2)).?(
              io.invalidateVirtual.getOrElse(false.B), io.cleanVirtual.getOrElse(false.B))) |
            (invalidateOrder & io.virtualMode.get & (io.privilege === 0.U(2))) | (guestAccess & io.virtualMode.get)
          when(virtualTrap) { out.instruction.cause := 22.U(64) }
      }
      when(op === Ecall.U(operationBits)) {
        val breakpoint = (encoding === 0x00100073L.B(32)) | (parameter.enableC.B & (encoding === 0x9002.B(32)))
        out.instruction.fault := true.B
        out.instruction.cause := breakpoint.?(3.U(64), machine.?(11.U(64),
          (parameter.enableSupervisorMode.B & (io.privilege === 1.U(2))).?(io.virtualMode.getOrElse(false.B).?(10.U(64), 9.U(64)), 8.U(64))))
        out.instruction.tval := breakpoint.?(insn.pc, 0.U(64))
        out.instruction.gva.foreach(_ := breakpoint & io.virtualMode.get)
      }
      when(taken & (if parameter.enableC then target.asBits.bit(0) else target.asBits.bits(1, 0) =/= 0.B(2))) {
        out.instruction.fault := true.B
        out.instruction.cause := 0.U(64)
        out.instruction.tval := target
        out.instruction.gva.foreach(_ := io.virtualMode.get)
      }
    }
