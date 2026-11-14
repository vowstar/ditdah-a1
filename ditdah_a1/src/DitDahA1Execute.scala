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
    val addImm = (a + imm).asBits.bits(63, 0).asUInt
    val pcImm = (insn.pc + imm).asBits.bits(63, 0).asUInt
    val value = Wire(UInt(64))
    value := 0.U(64)
    when(op === Lui.U(operationBits)) { value := imm }
    when(op === Auipc.U(operationBits)) { value := pcImm }
    when(op === Addi.U(operationBits)) { value := addImm }
    when(op === Add.U(operationBits)) { value := (a + b).asBits.bits(63, 0).asUInt }
    val word = (op === AluWordImmediate.U(operationBits)) | (op === AluWordRegister.U(operationBits))
    val register = (op === AluRegister.U(operationBits)) | (op === AluWordRegister.U(operationBits))
    val rhs = register.?(b, imm)
    val left = word.?((a.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## a.asBits.bits(31, 0)).asUInt, a)
    val shift = word.?((0.B(1) ## rhs.asBits.bits(4, 0)).asUInt, rhs.asBits.bits(5, 0).asUInt)
    val lessSigned = left.asBits.asSInt < rhs.asBits.asSInt
    val alu = Wire(UInt(64))
    alu := (register & function.bit(3)).?((left - rhs).asBits.bits(63, 0).asUInt, (left + rhs).asBits.bits(63, 0).asUInt)
    when(funct3 === 1.B(3)) { alu := (left << shift).asBits.bits(63, 0).asUInt }
    when(funct3 === 2.B(3)) { alu := lessSigned.asBits.asUInt }
    when(funct3 === 3.B(3)) { alu := (left < rhs).asBits.asUInt }
    when(funct3 === 4.B(3)) { alu := (left.asBits ^ rhs.asBits).asUInt }
    when(funct3 === 5.B(3)) {
      val logicalLeft = word.?((0.B(32) ## a.asBits.bits(31, 0)).asUInt, a)
      alu := function.bit(3).?((left.asBits.asSInt >> shift).asBits.asUInt, logicalLeft >> shift)
    }
    when(funct3 === 6.B(3)) { alu := (left.asBits | rhs.asBits).asUInt }
    when(funct3 === 7.B(3)) { alu := (left.asBits & rhs.asBits).asUInt }
    when((op === AluImmediate.U(operationBits)) | (op === AluRegister.U(operationBits)) | word) {
      value := word.?((alu.asBits.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## alu.asBits.bits(31, 0)).asUInt, alu)
    }
    val computed = if DitDahA1BitManip.encodings(parameter).nonEmpty then DitDahA1BitManip.result(parameter, in, value) else value
    (computed, addImm, pcImm)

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
    out.nextPc := sequential
    for name <- Seq("load", "store", "atomic", "unsignedLoad", "csrWrite", "mret", "sret", "fenceI", "sfenceVma", "wfi") do
      out.asRecord.field[Bool](name) := false.B
    for name <- Seq("memorySize", "address", "storeData", "csrAddress", "csrData") do
      out.asRecord.field[UInt](name) := 0.U
    (addImm, pcImm, sequential)

class DitDahA1ExecuteIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val debugMode = Option.when(parameter.enableJtag)(Flipped(Bool()))
  val input = Flipped(new Decoupled(new IssuedPacket(parameter)))
  val output = Aligned(new Decoupled(new ResultPacket(parameter)))
  val fpEnabled = Option.when(parameter.floatingPointBits != 0)(Flipped(Bool()))
  val roundingMode = Option.when(parameter.floatingPointBits != 0)(Flipped(UInt(3)))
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
    when(csr) { out.value := io.csrValue }
    val jump = (op === Jal.U(operationBits)) | (op === Jalr.U(operationBits))
    val branchCondition = Wire(Bool())
    branchCondition := a === b
    when(funct3.bits(2, 1) === 2.B(2)) { branchCondition := a.asBits.asSInt < b.asBits.asSInt }
    when(funct3.bits(2, 1) === 3.B(2)) { branchCondition := a < b }
    val taken = jump | ((op === Beq.U(operationBits)) & (a === b)) | ((op === Branch.U(operationBits)) & (branchCondition ^ funct3.bit(0)))
    val target = (op === Jalr.U(operationBits)).?((addImm.asBits.bits(63, 1) ## 0.B(1)).asUInt, pcImm)
    when(taken) { out.nextPc := target }
    when(jump) { out.value := sequential }
    val fpIllegal = if parameter.floatingPointBits == 0 then false.B else
      val function = encoding.bits(31, 27)
      val rounded = (encoding.bits(6, 0) =/= 0x53.B(7)) | Seq(0, 1, 2, 3, 8, 11, 24, 26).map(f => function === f.B(5)).reduce(_ | _)
      d.floating.get & (!io.fpEnabled.get | ((op === Arithmetic.U(operationBits)) & rounded &
        (funct3 === 7.B(3)) & (io.roundingMode.get > 4.U(3))))
    when(!insn.fault) {
      val returnLegal = if parameter.enableJtag then
        (encoding === 0x7b200073L.B(32)).?(io.debugMode.get, machine) else machine
      when((op === Illegal.U(operationBits)) | fpIllegal | (guestAccess & !io.guestAccessLegal.getOrElse(false.B)) | (out.sfenceVma & !fenceLegal) |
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
