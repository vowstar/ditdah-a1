// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class VecRobEntry extends Bundle:
  val pc = Aligned(UInt(64))
  val instruction = Aligned(UInt(32))
  val tag = Aligned(UInt(8))
  val isCompressed = Aligned(Bool())
  val predictedTaken = Aligned(Bool())
  val rd = Aligned(UInt(5))
  val rdWrite = Aligned(Bool())
  val value = Aligned(UInt(64))
  val nextPc = Aligned(UInt(64))
  val vector = Aligned(Bool())
  val vsetWrite = Aligned(Bool())
  val vsetVill = Aligned(Bool())
  val vsetVtypeLo = Aligned(UInt(8))

@generator
object DitDahA1Backend extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1BackendIO, DitDahA1Probe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Backend"
  private def vecRobShape(qDepth: Int): (Int, Int, Int) =
    if qDepth >= 4 then (16, 4, 5) else (1, 1, 1)
  private def packVecRob(pkt: Referable[ResultPacket])
      (using Arena, Context, Block, InstanceContext): Referable[VecRobEntry] =
    val e = Wire(new VecRobEntry)
    e.pc := pkt.instruction.pc
    e.instruction := pkt.instruction.instruction
    e.tag := pkt.instruction.tag
    e.isCompressed := pkt.instruction.length === 2.U(3)
    e.predictedTaken := pkt.instruction.predictedTaken
    e.rd := pkt.rd
    e.rdWrite := pkt.rdWrite
    e.value := pkt.value
    e.nextPc := pkt.nextPc
    e.vector := pkt.vector.get
    e.vsetWrite := pkt.vectorCsrUpdate.get.writeVtypeVl
    e.vsetVill := pkt.vectorCsrUpdate.get.nextVtype.asBits.bit(63)
    e.vsetVtypeLo := pkt.vectorCsrUpdate.get.nextVtype.asBits.bits(7, 0).asUInt
    e
  private def unpackVecRob(parameter: DitDahA1Parameter, e: Referable[VecRobEntry])
      (using Arena, Context, Block, InstanceContext): Referable[ResultPacket] =
    val p = Wire(new ResultPacket(parameter))
    p.fpWrite.foreach(_ := false.B)
    p.fpFlags.foreach(_ := 0.U(5))
    p.vector.foreach(_ := e.vector)
    p.triggerDebug.foreach(_ := false.B)
    p.triggerMask.foreach(_ := 0.U(parameter.triggerCount))
    p.vectorCsrUpdate.foreach { u =>
      u.valid := e.vsetWrite
      u.writeVtypeVl := e.vsetWrite
      u.nextVl := e.value.asBits.bits(parameter.vectorVlBits - 1, 0).asUInt
      u.nextVtype := (e.vsetVill.asBits ## 0.B(55) ## e.vsetVtypeLo.asBits).asUInt
      u.writeVstart := e.vsetWrite
      u.nextVstart := 0.U(parameter.vectorVstartBits)
      u.setVxsat := false.B
      u.setVsDirty := e.vsetWrite
    }
    p.instruction.guestValue.foreach(_ := 0.U(62))
    p.instruction.implicitRead.foreach(_ := false.B)
    p.instruction.gva.foreach(_ := false.B)
    p.instruction.pc := e.pc
    p.instruction.tag := e.tag
    p.instruction.predictedTaken := e.predictedTaken
    p.instruction.instruction := e.instruction
    p.instruction.length := e.isCompressed.?(2.U(3), 4.U(3))
    p.instruction.fault := false.B
    p.instruction.cause := 0.U(64)
    p.instruction.tval := 0.U(64)
    p.rd := e.rd
    p.rdWrite := e.rdWrite
    p.value := e.value
    p.nextPc := e.nextPc
    p.load := false.B
    p.store := false.B
    p.atomic := false.B
    p.memorySize := 0.U(3)
    p.unsignedLoad := false.B
    p.address := 0.U(64)
    p.storeData := 0.U(64)
    p.csrWrite := false.B
    p.csrAddress := 0.U(12)
    p.csrData := 0.U(64)
    p.mret := false.B
    p.sret := false.B
    p.fenceI := false.B
    p.sfenceVma := false.B
    p.wfi := false.B
    p
  private def retrySplitStore(csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      retiring: Referable[ResultPacket], retired: Referable[Bool], issuedPacket: Referable[IssuedPacket],
      takeInterrupt: Referable[Bool], enterDebug: Referable[Bool])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Referable[Bool] =
    val pending = RegInit(false.B)
    val returned = RegInit(false.B)
    val faultPc = Reg(UInt(64))
    val faultInsn = Reg(UInt(32))
    val faultPrivilege = Reg(UInt(2))
    val faultVirtual = Reg(Bool())
    val epcBank = Reg(UInt(2))
    val nested = Reg(UInt(64))
    val outer = nested === 0.U(64)
    val virtualMode = csr.io.virtualMode.getOrElse(false.B)
    val instruction = retiring.instruction
    when(retired) { returned := false.B }
    when(csr.io.trap) {
      val storeFault = Seq(7, 15, 23).map(cause => instruction.cause === cause.U(64)).reduce(_ | _)
      val store = retired & instruction.fault & retiring.vector.get & storeFault &
        (instruction.instruction.asBits.bits(6, 0) === 0x27.B(7))
      when(pending & (csr.io.trapEpcBank.get === epcBank)) { nested := (nested + 1.U(64)).asBits.bits(63, 0).asUInt }
      when(store | (takeInterrupt & returned & (csr.io.trapPc === faultPc))) {
        pending := true.B
        epcBank := csr.io.trapEpcBank.get
        nested := 0.U(64)
      }
      returned := false.B
      when(store) {
        faultPc := instruction.pc
        faultInsn := instruction.instruction
        faultPrivilege := csr.io.dataPrivilege
        faultVirtual := csr.io.dataVirtualMode.getOrElse(false.B)
      }
    }
    val returnBank = csr.io.mret.?(3.U(2), virtualMode.?(2.U(2), 1.U(2)))
    when((csr.io.mret | csr.io.sret) & pending & (returnBank === epcBank)) {
      when(outer) {
        returned := csr.io.returnPc === faultPc
        pending := false.B
      }.otherwise { nested := (nested - 1.U(64)).asBits.bits(63, 0).asUInt }
    }
    val writesEpc = Seq(0x141, 0x241, 0x341).map(a => csr.io.writeAddress === a.U(12)).reduce(_ | _)
    val writeBank = (virtualMode & (csr.io.writeAddress === 0x141.U(12))).?(2.U(2),
      csr.io.writeAddress.asBits.bits(9, 8).asUInt)
    val writesRoot = Seq(0x180, 0x280, 0x680).map(a => csr.io.writeAddress === a.U(12)).reduce(_ | _)
    when(enterDebug | (csr.io.write & (writesRoot | (writesEpc & outer & (writeBank === epcBank) & (csr.io.writeData =/= faultPc))))) {
      pending := false.B
      returned := false.B
    }
    val next = issuedPacket.decoded.instruction
    returned & (next.pc === faultPc) & (next.instruction === faultInsn) &
      (csr.io.dataPrivilege === faultPrivilege) & (csr.io.dataVirtualMode.getOrElse(false.B) === faultVirtual)

  private def connectIssueStage(parameter: DitDahA1Parameter, enableLate: Boolean,
      decodedCount: Referable[UInt], decodedPackets: Referable[Vec[DecodedPacket]],
      issues: Seq[Instance[DitDahA1IssueIO, DitDahA1UnitProbe]], gpr: Instance[DitDahA1GprIO, DitDahA1UnitProbe],
      destinations: Seq[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])],
      floatingOperands: Option[Seq[Referable[UInt]]],
      older: Referable[Bool], allowSerialOverlap: Referable[Bool], available: Referable[Bool],
      forceSingle: Referable[Bool], robScalarOnly: Referable[Bool],
      flushYounger: Referable[Bool], sleeping: Referable[Bool], stepping: Referable[Bool], debugging: Referable[Bool],
      triggersActive: Referable[Bool])
      (using Arena, Context, Block, InstanceContext) =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    def resolve(address: Referable[UInt], original: Referable[UInt]) =
      val value = Wire(UInt(64))
      val blocked = Wire(Bool())
      value := original
      blocked := false.B
      for (valid, rd, ready, data) <- destinations do
        when(valid & (rd =/= 0.U(5)) & (address === rd)) { value := data; blocked := !ready }
      (value, blocked)
    val prefix = Wire(Vec(width, Bool()))
    val simple = (0 until width).map { lane =>
      import DitDahA1Isa.*
      !decodedPackets(lane).instruction.fault & !decodedPackets(lane).serializing &
        !decodedPackets(lane).vector.getOrElse(false.B) &
        Seq(Lui, Auipc, Addi, Add, AluImmediate, AluRegister,
          AluWordImmediate, AluWordRegister).map(op => decodedPackets(lane).operation === op.U(operationBits)).reduce(_ | _)
    }
    val lane0Mem = !decodedPackets(0).serializing & !decodedPackets(0).floating.getOrElse(false.B) & !decodedPackets(0).instruction.fault &
      Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load, DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
        .map(op => decodedPackets(0).operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
    val lane0TgtBits = (decodedPackets(0).instruction.pc.asBits.bits(1, 0).asUInt + decodedPackets(0).immediate.asBits.bits(1, 0).asUInt).asBits
    val lane0Aligned = if parameter.enableC then !lane0TgtBits.bit(0) else lane0TgtBits.bits(1, 0) === 0.B(2)
    val lane0Ctrl = !decodedPackets(0).serializing & !decodedPackets(0).floating.getOrElse(false.B) & !decodedPackets(0).instruction.fault & lane0Aligned &
      ((decodedPackets(0).operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
       (decodedPackets(0).operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)) |
       (decodedPackets(0).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)))
    val lane0Mul = isMulDecoded(parameter, decodedPackets(0))
    val groupedHead = robScalarOnly.?(simple(0) | lane0Ctrl, simple(0) | lane0Mem | lane0Ctrl | lane0Mul) & !forceSingle
    val issueL1Late = Wire(Bool()); issueL1Late := false.B
    val issueL1LateKind = Wire(UInt(2)); issueL1LateKind := 0.U(2)
    val issueL1LateSrc1 = Wire(Bool()); issueL1LateSrc1 := false.B
    val issueL1LateSrc2 = Wire(Bool()); issueL1LateSrc2 := false.B
    val issueL2Late = Wire(Bool()); issueL2Late := false.B
    val issueL2LateProd1 = Wire(Bool()); issueL2LateProd1 := false.B
    val issueL2LateKind = Wire(UInt(2)); issueL2LateKind := 0.U(2)
    val issueL2LateSrc1 = Wire(Bool()); issueL2LateSrc1 := false.B
    val issueL2LateSrc2 = Wire(Bool()); issueL2LateSrc2 := false.B
    val lane0TakenCtrl = lane0Ctrl & ((decodedPackets(0).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)) | decodedPackets(0).instruction.predictedTaken)
    val lane1Mem = if width >= 2 then
      !decodedPackets(1).serializing & !decodedPackets(1).floating.getOrElse(false.B) & !decodedPackets(1).instruction.fault &
        Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load, DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
          .map(op => decodedPackets(1).operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
    else false.B
    val lane1Ctrl = if width >= 2 then
      !decodedPackets(1).serializing & !decodedPackets(1).floating.getOrElse(false.B) & !decodedPackets(1).instruction.fault &
        ((decodedPackets(1).operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
         (decodedPackets(1).operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)) |
         (decodedPackets(1).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)))
    else false.B
    val lane1TakenCtrl = if width >= 2 then lane1Ctrl & ((decodedPackets(1).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)) | decodedPackets(1).instruction.predictedTaken) else false.B
    val lane1Mul = if width >= 2 then isMulDecoded(parameter, decodedPackets(1)) else false.B
    val l0ConstOk = simple(0) & decodedPackets(0).writesRd & (decodedPackets(0).rd =/= 0.U(5)) &
      ((decodedPackets(0).operation === DitDahA1Isa.Lui.U(DitDahA1Isa.operationBits)) |
       (decodedPackets(0).operation === DitDahA1Isa.Auipc.U(DitDahA1Isa.operationBits)))
    val l0ConstVal = (decodedPackets(0).operation === DitDahA1Isa.Lui.U(DitDahA1Isa.operationBits)).?(
      decodedPackets(0).immediate,
      (decodedPackets(0).instruction.pc + decodedPackets(0).immediate).asBits.bits(63, 0).asUInt)
    val l1ConstOk = if width >= 2 then
      simple(1) & decodedPackets(1).writesRd & (decodedPackets(1).rd =/= 0.U(5)) &
        ((decodedPackets(1).operation === DitDahA1Isa.Lui.U(DitDahA1Isa.operationBits)) |
         (decodedPackets(1).operation === DitDahA1Isa.Auipc.U(DitDahA1Isa.operationBits)))
    else false.B
    val l1ConstVal = if width >= 2 then
      (decodedPackets(1).operation === DitDahA1Isa.Lui.U(DitDahA1Isa.operationBits)).?(
        decodedPackets(1).immediate,
        (decodedPackets(1).instruction.pc + decodedPackets(1).immediate).asBits.bits(63, 0).asUInt)
    else 0.U(64)
    val dependencies = (0 until width).map { lane =>
      val unit = issues(lane)
      val packet = decodedPackets(lane)
      unit.io.input.bits :<= packet
      gpr.io.raddr1(lane) := unit.io.raddr1
      gpr.io.raddr2(lane) := unit.io.raddr2
      val (operand1, blocked1) = resolve(unit.io.raddr1, gpr.io.rdata1(lane))
      val (operand2, blocked2) = resolve(unit.io.raddr2, gpr.io.rdata2(lane))
      val blocked = blocked1 | blocked2 | (packet.serializing & older & !(if lane == 0 then allowSerialOverlap else false.B))
      def conflictWith(prev: Int): Referable[Bool] =
        val writer = decodedPackets(prev)
        writer.writesRd & (writer.rd =/= 0.U(5)) &
          ((packet.usesRs1 & (writer.rd === packet.rs1)) | (packet.usesRs2 & (writer.rd === packet.rs2)) |
            (packet.writesRd & (writer.rd === packet.rd)))
      val conflict = (0 until lane).map(conflictWith).foldLeft[Referable[Bool]](false.B)(_ | _)
      val constFwd = if lane == 1 then
        val h1 = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val h2 = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        l0ConstOk & simple(1) & !blocked & (h1 | h2)
      else if lane == 2 then
        val h1a = packet.usesRs1 & (packet.rs1 === decodedPackets(1).rd)
        val h1b = packet.usesRs2 & (packet.rs2 === decodedPackets(1).rd)
        val f1 = l1ConstOk & !conflictWith(0) & simple(2) & !blocked & (h1a | h1b)
        val h0a = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val h0b = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        val f0 = l0ConstOk & !conflictWith(1) & !(decodedPackets(1).writesRd & (decodedPackets(1).rd === decodedPackets(0).rd)) &
          simple(2) & !blocked & (h0a | h0b)
        f1 | f0
      else false.B
      val fwdVal = if lane == 2 then
        val h1a = packet.usesRs1 & (packet.rs1 === decodedPackets(1).rd)
        val h1b = packet.usesRs2 & (packet.rs2 === decodedPackets(1).rd)
        (l1ConstOk & (h1a | h1b)).?(l1ConstVal, l0ConstVal)
      else l0ConstVal
      val fwdMatch1 = if lane == 1 then constFwd & packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        else if lane == 2 then constFwd & packet.usesRs1 & ((l1ConstOk & (packet.rs1 === decodedPackets(1).rd)) | (l0ConstOk & (packet.rs1 === decodedPackets(0).rd)))
        else false.B
      val fwdMatch2 = if lane == 1 then constFwd & packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        else if lane == 2 then constFwd & packet.usesRs2 & ((l1ConstOk & (packet.rs2 === decodedPackets(1).rd)) | (l0ConstOk & (packet.rs2 === decodedPackets(0).rd)))
        else false.B
      unit.io.rdata1 := fwdMatch1.?(fwdVal, operand1)
      unit.io.rdata2 := fwdMatch2.?(fwdVal, operand2)
      if parameter.floatingPointBits != 0 then
        unit.io.rdata3.get := (if lane == 0 then floatingOperands.get(2) else 0.U(parameter.floatingPointBits))
        if lane == 0 then
          when(packet.floating.get) {
            when((packet.operation === DitDahA1Isa.Arithmetic.U(5)) & !packet.usesRs1) { unit.io.rdata1 := floatingOperands.get(0) }
            unit.io.rdata2 := floatingOperands.get(1)
          }
          if parameter.enableVector then
            when(packet.vector.get) { unit.io.rdata3.get := floatingOperands.get(0) }
      val brTgtBits = (packet.instruction.pc.asBits.bits(1, 0).asUInt + packet.immediate.asBits.bits(1, 0).asUInt).asBits
      val isBrCand = !packet.instruction.fault & !packet.serializing &
        (if parameter.enableC then !brTgtBits.bit(0) else brTgtBits.bits(1, 0) === 0.B(2)) &
        ((packet.operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
         (packet.operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)) |
         (packet.operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)))
      val isMemCand = !packet.instruction.fault & !packet.serializing & !packet.floating.getOrElse(false.B) &
        Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load, DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
          .map(op => packet.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      val isStCand = isMemCand & Seq(DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
        .map(op => packet.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      val branchLane = if lane == 1 then !lane0TakenCtrl & isBrCand else if lane == 2 then !lane0TakenCtrl & !lane1TakenCtrl & isBrCand else false.B
      val memLane = !robScalarOnly & (if lane == 1 then !lane0Mem & isMemCand else if lane == 2 then !lane0Mem & !lane1Mem & isMemCand else false.B)
      val mulLane = !robScalarOnly & (if lane == 1 then !lane0Mul & isMulDecoded(parameter, packet) else if lane == 2 then !lane0Mul & !lane1Mul & isMulDecoded(parameter, packet) else false.B)
      val allowLate = if enableLate && lane == 1 then
        val w0 = simple(0) & decodedPackets(0).writesRd & (decodedPackets(0).rd =/= 0.U(5))
        val hit1 = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val hit2 = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        val raw0 = hit1 | hit2
        val isBr1 = branchLane & (packet.operation =/= DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits))
        val okAlu = simple(1) & raw0
        val okBr = isBr1 & raw0
        val okSt = memLane & isStCand & !hit1 & hit2
        val ok = w0 & (okAlu | okBr | okSt) & !blocked & !robScalarOnly & !constFwd
        issueL1Late := ok
        issueL1LateKind := okSt.?(2.U(2), okBr.?(1.U(2), 0.U(2)))
        issueL1LateSrc1 := hit1
        issueL1LateSrc2 := hit2
        ok
      else if enableLate && lane == 2 then
        val isBr2 = branchLane & (packet.operation =/= DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits))
        val isSt2 = memLane & isStCand
        val w1 = simple(1) & decodedPackets(1).writesRd & (decodedPackets(1).rd =/= 0.U(5)) & !issueL1Late
        val h1a = packet.usesRs1 & (packet.rs1 === decodedPackets(1).rd)
        val h1b = packet.usesRs2 & (packet.rs2 === decodedPackets(1).rd)
        val ok1 = w1 & !conflictWith(0) & ((simple(2) & (h1a | h1b)) | (isBr2 & (h1a | h1b)) | (isSt2 & !h1a & h1b)) & !blocked
        val w0 = simple(0) & decodedPackets(0).writesRd & (decodedPackets(0).rd =/= 0.U(5)) & !issueL1Late &
          !(decodedPackets(1).writesRd & (decodedPackets(1).rd === decodedPackets(0).rd))
        val h0a = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val h0b = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        val ok0 = w0 & !conflictWith(1) & ((simple(2) & (h0a | h0b)) | (isBr2 & (h0a | h0b)) | (isSt2 & !h0a & h0b)) & !blocked
        val ok = (ok1 | ok0) & !robScalarOnly & !constFwd
        issueL2Late := ok
        issueL2LateProd1 := ok1
        issueL2LateKind := isSt2.?(2.U(2), isBr2.?(1.U(2), 0.U(2)))
        issueL2LateSrc1 := ok1.?(h1a, h0a)
        issueL2LateSrc2 := ok1.?(h1b, h0b)
        ok
      else false.B
      val prevStop =
        if lane == 1 then (if parameter.enableHwTrace then lane0Ctrl else false.B)
        else if lane >= 2 then (if parameter.enableHwTrace then lane1Ctrl else lane1TakenCtrl) | (issueL1Late & (issueL1LateKind === 1.U(2)))
        else false.B
      prefix(lane) := (lane.U < decodedCount) & !blocked &
        (if lane == 0 then true.B else prefix(lane - 1) & groupedHead &
          (((simple(lane) | branchLane | memLane | mulLane) & (!conflict | constFwd)) | allowLate) & !prevStop & !stepping & !debugging & !triggersActive)
      unit.io.input.valid := prefix(lane) & !flushYounger & !sleeping
      unit.io.output.ready := available
      blocked
    }
    val stalled = dependencies.head
    val issueCount = Wire(UInt(countBits))
    issueCount := available.?((0 until width).map(lane => prefix(lane).?(1.U(countBits), 0.U(countBits))).reduce(_ + _)
      .asBits.bits(countBits - 1, 0).asUInt, 0.U(countBits))
    (prefix, stalled, issueCount, issueL1Late, issueL1LateKind, issueL1LateSrc1, issueL1LateSrc2,
      issueL2Late, issueL2LateProd1, issueL2LateKind, issueL2LateSrc1, issueL2LateSrc2)
  private def connectFpuAndMulDiv(parameter: DitDahA1Parameter,
      fpu: Option[Instance[DitDahA1FpuIO, DitDahA1NoProbe]],
      mulDiv: Option[Instance[DitDahA1MulDivIO, DitDahA1UnitProbe]],
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      execute: Instance[DitDahA1ExecuteIO, DitDahA1UnitProbe],
      issuedValid: Referable[Bool], issuedPackets: Referable[Vec[IssuedPacket]],
      isFloating: Referable[Bool], isDiv: Referable[Bool],
      executePending: Option[Reg[Bool]], resultMulPending: Option[Reg[Bool]],
      executed: Referable[Bool], execHasMul: Referable[Bool],
      execLane1Mul: Referable[Bool], execLane2Mul: Referable[Bool],
      resultAdvance: Referable[Bool], redirect: Referable[Bool], lateRedirect: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Unit =
    val width = parameter.issueWidth
    val issuedPacket = issuedPackets(0)
    fpu.foreach { resource =>
      val encoding = issuedPacket.decoded.instruction.instruction.asBits
      resource.io.input.bits.instruction := encoding.asUInt
      resource.io.input.bits.a := issuedPacket.operand1
      resource.io.input.bits.b := issuedPacket.operand2
      resource.io.input.bits.c := issuedPacket.operand3.get
      resource.io.input.bits.roundingMode := (encoding.bits(14, 12) === 7.B(3)).?(csr.io.roundingMode.get, encoding.bits(14, 12).asUInt)
      resource.io.input.valid := issuedValid & isFloating & !executePending.get & !redirect & !lateRedirect
      resource.io.output.ready := !issuedValid | (isFloating & execute.io.output.ready)
      when(resource.io.input.valid & resource.io.input.ready) { executePending.get := true.B }
      when(resource.io.output.valid & resource.io.output.ready) { executePending.get := false.B }
    }
    mulDiv.foreach { resource =>
      resource.io.input.bits :<= issuedPacket
      if width >= 2 then when(execLane1Mul) { resource.io.input.bits :<= issuedPackets(1) }
      if width >= 3 then when(execLane2Mul) { resource.io.input.bits :<= issuedPackets(2) }
      val mulFire = executed & execHasMul
      val divFire = issuedValid & isDiv & !executePending.get & !redirect & !lateRedirect
      resource.io.input.valid := mulFire | divFire
      resource.io.output.ready := resultMulPending.get.?(resultAdvance | redirect, !issuedValid | (isDiv & execute.io.output.ready))
      when(divFire & resource.io.input.ready) { executePending.get := true.B }
      when(!resultMulPending.get & resource.io.output.valid & resource.io.output.ready) { executePending.get := false.B }
    }
  private def evalDirectVset(parameter: DitDahA1Parameter, insnBits: Referable[Bits],
      scalar1: Referable[UInt], scalar2: Referable[UInt],
      curVl: Referable[UInt], curVtype: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt], Referable[UInt]) =
    val vlBits = parameter.vectorVlBits
    val op7 = insnBits.bits(6, 0)
    val rd = insnBits.bits(11, 7).asUInt
    val f3 = insnBits.bits(14, 12)
    val rs1 = insnBits.bits(19, 15).asUInt
    val isOpV = op7 === 0x57.B(7)
    val isVsetvli = isOpV & (f3 === 7.B(3)) & !insnBits.bit(31)
    val isVsetivli = isOpV & (f3 === 7.B(3)) & (insnBits.bits(31, 30) === 3.B(2))
    val isVsetvl = isOpV & (f3 === 7.B(3)) & (insnBits.bits(31, 25) === 0x40.B(7))
    val isVset = isVsetvli | isVsetivli | isVsetvl
    val rawVtype = isVsetvl.?(scalar2,
      isVsetivli.?((0.B(54) ## insnBits.bits(29, 20)).asUInt, (0.B(53) ## insnBits.bits(30, 20)).asUInt))
    val (newRatioOk, newVlmax) = DitDahA1VectorTop.computeVlmax(
      parameter.vectorVlen, rawVtype.asBits.bits(5, 3).asUInt, rawVtype.asBits.bits(2, 0).asUInt, vlBits)
    val (_, oldVlmax) = DitDahA1VectorTop.computeVlmax(
      parameter.vectorVlen, curVtype.asBits.bits(5, 3).asUInt, curVtype.asBits.bits(2, 0).asUInt, vlBits)
    val vtypeReservedZero = rawVtype.asBits.bits(63, 8) === 0.B(56)
    val avlVal = isVsetivli.?((0.B(59) ## rs1.asBits).asUInt, scalar1)
    val avlHiZero = avlVal.asBits.bits(63, vlBits) === 0.B(64 - vlBits)
    val avlLo = avlVal.asBits.bits(vlBits - 1, 0).asUInt
    val keepVlMode = !isVsetivli & (rs1 === 0.U(5)) & (rd === 0.U(5))
    val setMaxMode = !isVsetivli & (rs1 === 0.U(5)) & (rd =/= 0.U(5))
    val vsetLegal = vtypeReservedZero & newRatioOk & (!keepVlMode | (!curVtype.asBits.bit(63) & (newVlmax === oldVlmax)))
    val minAvl = (avlHiZero & (avlLo < newVlmax)).?(avlLo, newVlmax)
    val finalVl = vsetLegal.?(keepVlMode.?(curVl, setMaxMode.?(newVlmax, minAvl)), 0.U(vlBits))
    val nextVtype = vsetLegal.?((0.B(56) ## rawVtype.asBits.bits(7, 0)).asUInt, (1.B(1) ## 0.B(63)).asUInt)
    (isVset, finalVl, nextVtype)

  private def mergeVecCommit(parameter: DitDahA1Parameter, orig: Referable[ResultPacket], c: Referable[VectorCommit])
      (using Arena, Context, Block, InstanceContext): Referable[ResultPacket] =
    val out = Wire(new ResultPacket(parameter))
    out :<= orig
    out.vector.get := true.B
    out.rd := c.rd
    out.rdWrite := c.rdWrite
    out.value := c.scalarResult
    out.fpWrite.foreach(_ := c.fpWrite.get)
    out.fpFlags.foreach(_ := c.fpFlags.get)
    out.instruction.fault := c.fault
    out.instruction.cause := c.cause
    out.instruction.tval := c.tval
    out.instruction.guestValue.foreach(_ := c.guestValue.get)
    out.instruction.implicitRead.foreach(_ := c.implicitRead.get)
    out.instruction.gva.foreach(_ := c.gva.get)
    val u = out.vectorCsrUpdate.get
    u.valid := c.writeVtypeVl | c.writeVstart | c.setVxsat | c.setVsDirty
    u.writeVtypeVl := c.writeVtypeVl
    u.nextVl := c.nextVl
    u.nextVtype := c.nextVtype
    u.writeVstart := c.writeVstart
    u.nextVstart := c.nextVstart
    u.setVxsat := c.setVxsat
    u.setVsDirty := c.setVsDirty
    out

  private def connectVector(parameter: DitDahA1Parameter,
      vector: Option[Instance[DitDahA1VectorTopIO, DitDahA1UnitProbe]],
      vp: VectorPipeRegs,
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      execute: Instance[DitDahA1ExecuteIO, DitDahA1UnitProbe],
      execution: Referable[Vec[ResultPacket]],
      issuedValid: Referable[Bool], issuedCount: Referable[UInt], execCountRaw: Referable[UInt],
      issuedPacket: Referable[IssuedPacket],
      isVector: Referable[Bool], retryStore: Referable[Bool],
      resultValid: Referable[Bool], memoryValid: Referable[Bool],
      commitValid: Referable[Bool], commitPacket: Referable[ResultPacket], commitSafeScalar: Referable[Bool], retired: Referable[Bool],
      extraValid: Referable[Bool],
      redirect: Referable[Bool], lateRedirect: Referable[Bool],
      interruptEligible: Referable[Bool], stepping: Referable[Bool], debugging: Referable[Bool],
      triggersActive: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): (
        Referable[Bool], Referable[Bool], Referable[Bool], Referable[UInt], Referable[Vec[ResultPacket]],
        Referable[Bool], Referable[Bool], Referable[Bool], Referable[UInt],
        Seq[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])]) =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    val vecEnqueueOut = Wire(Bool()); vecEnqueueOut := false.B
    val vecCanPipeOut = Wire(Bool()); vecCanPipeOut := false.B
    val vecCommitConsumeOut = Wire(Bool()); vecCommitConsumeOut := false.B
    val vecCommitCountOut = Wire(UInt(countBits)); vecCommitCountOut := 0.U(countBits)
    val vecCommitResultsOut = Wire(Vec(width, new ResultPacket(parameter)))
    for lane <- 0 until width do vecCommitResultsOut(lane) :<= execute.io.output.bits
    val robScalarCanEnqueueOut = Wire(Bool()); robScalarCanEnqueueOut := false.B
    val robScalarEnqueueOut = Wire(Bool()); robScalarEnqueueOut := false.B
    val isVsetDirectOut = Wire(Bool()); isVsetDirectOut := false.B
    val vsetValOut = Wire(UInt(64)); vsetValOut := 0.U(64)
    val robDestsBuf = scala.collection.mutable.ArrayBuffer.empty[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])]
    vector.foreach { v =>
      val fl = vp.vecFlushReg.get
      val sa = vp.vecStoreAllowedReg.get
      val qHead = vp.vecQHead.get
      val qTail = vp.vecQTail.get
      val qCount = vp.vecQCount.get
      val qSerial = vp.vecQSerial.get
      val qEntries = vp.vecQEntries.get
      val robIsVec = vp.robIsVec.get
      val robTag = vp.robTag.get
      val vecTagNext = vp.vecTagNext.get
      val vecInFlight = vp.vecInFlight.get
      val specValid = vp.specValid.get
      val specVl = vp.specVl.get
      val specVtype = vp.specVtype.get
      val commitIsVecDisp = vp.commitIsVecDisp.get
      val memoryIsVecDisp = vp.memoryIsVecDisp.get

      val qDepth = parameter.vectorQueueEntries
      val qIdxBits = parameter.vectorQueueIdBits
      val qCntBits = 32 - Integer.numberOfLeadingZeros(qDepth)
      val (robDepth, robIdxBits, robCntBits) = vecRobShape(qDepth)
      val robEmpty = qCount === 0.U(robCntBits)
      val robFull = qCount === robDepth.U(robCntBits)
      val vecFull = vecInFlight === qDepth.U(qCntBits)

      val insnBits = issuedPacket.decoded.instruction.instruction.asBits
      val op7 = insnBits.bits(6, 0)
      val rdBits = insnBits.bits(11, 7).asUInt
      val f3 = insnBits.bits(14, 12)
      val f6 = insnBits.bits(31, 26)
      val vs2 = insnBits.bits(24, 20)
      val mop = insnBits.bits(27, 26)
      val isFofLoad = (op7 === 0x07.B(7)) & (mop === 0.B(2)) & (vs2 === 16.B(5))
      val isScalarIntRdOp = (op7 === 0x57.B(7)) & (f3 === 2.B(3)) & (f6 === 0x10.B(6))
      val isScalarFpRdOp = (op7 === 0x57.B(7)) & (f3 === 1.B(3)) & (f6 === 0x10.B(6))

      val vview = csr.io.vector.get.view
      val curVl = specValid.?(specVl, vview.vl)
      val curVtype = specValid.?(specVtype, vview.vtype)
      val (isVsetDecoded, vsetFinalVl, vsetNextVtype) = evalDirectVset(
        parameter, insnBits, issuedPacket.operand1, issuedPacket.operand2, curVl, curVtype)
      val isVsetDirect = isVsetDecoded & vview.vectorEnabled & (vview.vstart === 0.U)
      isVsetDirectOut := isVector & isVsetDirect
      vsetValOut := (0.B(64 - parameter.vectorVlBits) ## vsetFinalVl.asBits).asUInt
      val isOtherVset = (op7 === 0x57.B(7)) & (f3 === 7.B(3)) & !isVsetDirect
      val vecCanPipeAfter = !isOtherVset & !isFofLoad & !isScalarFpRdOp & (vview.vstart === 0.U)
      vecCanPipeOut := vecCanPipeAfter

      val commitIsDirectVset = commitPacket.vector.get & !commitIsVecDisp &
        commitPacket.vectorCsrUpdate.get.writeVtypeVl & !commitPacket.instruction.fault
      fl := redirect | (retired & commitPacket.csrWrite)
      sa := !resultValid & !memoryValid & !extraValid &
        !(commitValid & !commitSafeScalar & !commitIsDirectVset & (!commitPacket.vector.get | commitPacket.instruction.fault)) &
        !redirect & (!interruptEligible | !robEmpty) & (!stepping | !robEmpty)
      v.io.flush := fl
      v.io.storeAllowed := sa

      val commitSlotReady = !resultValid & !memoryValid & !extraValid &
        (!commitValid | (retired & !commitPacket.instruction.fault))

      val headIsVec = robIsVec.ref(qHead)
      val headVecMatch = v.io.commit.valid & !fl & (robTag.ref(qHead) === v.io.commit.bits.tag)
      val headDone = headIsVec.?(headVecMatch, true.B)
      val robConsume = !robEmpty & headDone & !redirect & !lateRedirect & commitSlotReady
      val commitConsume = robConsume & headIsVec
      val headEntry = qEntries.ref(qHead)
      val headPkt = unpackVecRob(parameter, headEntry)
      val headCleanCoRetire = headIsVec.?(
        !v.io.commit.bits.fault & !v.io.commit.bits.writeVtypeVl & !v.io.commit.bits.fpWrite.getOrElse(false.B),
        !headEntry.vector
      ) & !interruptEligible & !stepping & !debugging
      val idx1 = if robDepth > 1 then (qHead + 1.U(robIdxBits)).asBits.bits(robIdxBits - 1, 0).asUInt else qHead
      val idx2 = if robDepth > 1 then (qHead + 2.U(robIdxBits)).asBits.bits(robIdxBits - 1, 0).asUInt else qHead
      val pop1 = if robDepth > 1 && width >= 2 then
        headCleanCoRetire & (qCount > 1.U(robCntBits)) & !robIsVec.ref(idx1) & !qEntries.ref(idx1).vector
      else false.B
      val pop2 = if robDepth > 1 && width >= 3 then
        pop1 & (qCount > 2.U(robCntBits)) & !robIsVec.ref(idx2) & !qEntries.ref(idx2).vector
      else false.B
      val robConsumeCount =
        if width >= 3 then robConsume.?(pop2.?(3.U(countBits), pop1.?(2.U(countBits), 1.U(countBits))), 0.U(countBits))
        else if width == 2 then robConsume.?(pop1.?(2.U(countBits), 1.U(countBits)), 0.U(countBits))
        else robConsume.?(1.U(countBits), 0.U(countBits))
      vecCommitConsumeOut := robConsume
      vecCommitCountOut := robConsumeCount

      val headMerged = mergeVecCommit(parameter, headPkt, v.io.commit.bits)
      vecCommitResultsOut(0) :<= headIsVec.?(headMerged, headPkt)
      if width >= 2 then vecCommitResultsOut(1) :<= unpackVecRob(parameter, qEntries.ref(idx1))
      if width >= 3 then vecCommitResultsOut(2) :<= unpackVecRob(parameter, qEntries.ref(idx2))

      v.io.commit.ready := commitConsume & !redirect & !fl

      val pipeClearForEnqueue = !redirect & !lateRedirect & !robFull & !qSerial &
        !resultValid & !memoryValid & !extraValid &
        !(commitValid & !commitSafeScalar & !commitIsDirectVset & (!commitPacket.vector.get | commitPacket.instruction.fault)) &
        (!interruptEligible | robEmpty) &
        (!stepping | robEmpty) & (!debugging | robEmpty)
      v.io.dispatch.valid := issuedValid & isVector & !isVsetDirect & pipeClearForEnqueue & !vecFull & !fl
      v.io.dispatch.bits.tag := vecTagNext
      v.io.dispatch.bits.instruction := issuedPacket.decoded.instruction.instruction
      v.io.dispatch.bits.pc := issuedPacket.decoded.instruction.pc
      v.io.dispatch.bits.retryStore.foreach(_ := retryStore)
      v.io.dispatch.bits.scalar1 := issuedPacket.operand1
      v.io.dispatch.bits.scalar2 := issuedPacket.operand2
      v.io.dispatch.bits.fpScalar.foreach(_ := issuedPacket.operand3.get)
      v.io.dispatch.bits.csr :<= vview
      v.io.dispatch.bits.csr.vl := curVl
      v.io.dispatch.bits.csr.vtype := curVtype
      v.io.dispatch.bits.privilege := csr.io.dataPrivilege
      v.io.dispatch.bits.virtualMode.foreach(_ := csr.io.dataVirtualMode.get)
      v.io.dispatch.bits.pointerMask.foreach(_ := csr.io.pointerMask.get)
      v.io.dispatch.bits.virtualPointers.foreach(_ := csr.io.dataVirtualMode.getOrElse(false.B).?(
        csr.io.translationState.get.vsatp.getOrElse(0.U(64)), csr.io.translationState.get.satp).asBits.bits(63, 60) =/= 0.B(4))
      v.io.dispatch.bits.debugMode.foreach(_ := debugging)
      val vecDispEnqueue = v.io.dispatch.valid & v.io.dispatch.ready
      when(vecDispEnqueue) {
        if qDepth > 1 then vecTagNext := (vecTagNext + 1.U(qIdxBits)).asBits.bits(qIdxBits - 1, 0).asUInt
      }
      val vsetEnqueue = issuedValid & isVector & isVsetDirect & pipeClearForEnqueue
      val issuedCntWide = if robCntBits > countBits then (0.B(robCntBits - countBits) ## issuedCount.asBits).asUInt
        else issuedCount.asBits.bits(robCntBits - 1, 0).asUInt
      val robHasSpaceScalar = if robDepth > 1 then (qCount + issuedCntWide) <= robDepth.U(robCntBits) else !robFull
      val robScalarCanEnqueue = (robDepth > 1).B & !robEmpty & !redirect & !lateRedirect &
        robHasSpaceScalar & !qSerial & !resultValid & !memoryValid & !extraValid & !interruptEligible & !stepping & !debugging & !triggersActive
      val robScalarEnqueue = robScalarCanEnqueue & issuedValid & !isVector & execute.io.output.valid
      robScalarCanEnqueueOut := robScalarCanEnqueue
      robScalarEnqueueOut := robScalarEnqueue
      val vecEnqueue = vecDispEnqueue | vsetEnqueue
      vecEnqueueOut := vecEnqueue
      val anyEnqueue = vecEnqueue | robScalarEnqueue

      val vsetPkt = Wire(new ResultPacket(parameter))
      vsetPkt :<= execute.io.output.bits
      vsetPkt.vector.get := true.B
      vsetPkt.rd := rdBits
      vsetPkt.rdWrite := rdBits =/= 0.U(5)
      vsetPkt.value := vsetValOut
      vsetPkt.vectorCsrUpdate.get.valid := true.B
      vsetPkt.vectorCsrUpdate.get.writeVtypeVl := true.B
      vsetPkt.vectorCsrUpdate.get.nextVl := vsetFinalVl
      vsetPkt.vectorCsrUpdate.get.nextVtype := vsetNextVtype
      vsetPkt.vectorCsrUpdate.get.writeVstart := true.B
      vsetPkt.vectorCsrUpdate.get.nextVstart := 0.U(parameter.vectorVstartBits)
      vsetPkt.vectorCsrUpdate.get.setVxsat := false.B
      vsetPkt.vectorCsrUpdate.get.setVsDirty := true.B

      val execCntWide = if robCntBits > countBits then (0.B(robCntBits - countBits) ## execCountRaw.asBits).asUInt
        else execCountRaw.asBits.bits(robCntBits - 1, 0).asUInt
      val enqCnt = vecEnqueue.?(1.U(robCntBits), robScalarEnqueue.?(execCntWide, 0.U(robCntBits)))
      val popCnt = if robCntBits > countBits then (0.B(robCntBits - countBits) ## robConsumeCount.asBits).asUInt
        else robConsumeCount.asBits.bits(robCntBits - 1, 0).asUInt
      when(robConsume) {
        if robDepth > 1 then qHead := (qHead + popCnt.asBits.bits(robIdxBits - 1, 0).asUInt).asBits.bits(robIdxBits - 1, 0).asUInt
      }
      when(anyEnqueue) {
        val entry = Wire(new ResultPacket(parameter))
        entry :<= execution(0)
        when(vecDispEnqueue) {
          entry :<= execute.io.output.bits
          entry.vector.get := true.B
          entry.rd := rdBits
          entry.rdWrite := isScalarIntRdOp & (rdBits =/= 0.U(5))
        }
        when(vsetEnqueue) { entry :<= vsetPkt }
        qEntries.ref(qTail) :<= packVecRob(entry)
        robIsVec.ref(qTail) := vecDispEnqueue
        robTag.ref(qTail) := vecTagNext
        if robDepth > 1 && width >= 2 then
          val t1 = (qTail + 1.U(robIdxBits)).asBits.bits(robIdxBits - 1, 0).asUInt
          when(robScalarEnqueue & (execCountRaw > 1.U(countBits))) {
            qEntries.ref(t1) :<= packVecRob(execution(1))
            robIsVec.ref(t1) := false.B
          }
        if robDepth > 1 && width >= 3 then
          val t2 = (qTail + 2.U(robIdxBits)).asBits.bits(robIdxBits - 1, 0).asUInt
          when(robScalarEnqueue & (execCountRaw > 2.U(countBits))) {
            qEntries.ref(t2) :<= packVecRob(execution(2))
            robIsVec.ref(t2) := false.B
          }
        if robDepth > 1 then qTail := (qTail + enqCnt.asBits.bits(robIdxBits - 1, 0).asUInt).asBits.bits(robIdxBits - 1, 0).asUInt
        when(vecDispEnqueue & !vecCanPipeAfter) { qSerial := true.B }
      }
      when(vsetEnqueue) {
        specValid := true.B
        specVl := vsetFinalVl
        specVtype := vsetNextVtype
      }
      val nextCount = ((qCount + enqCnt) - popCnt).asBits.bits(robCntBits - 1, 0).asUInt
      qCount := nextCount
      val nextVecInFlight = ((vecInFlight + vecDispEnqueue.?(1.U(qCntBits), 0.U(qCntBits))) - commitConsume.?(1.U(qCntBits), 0.U(qCntBits))).asBits.bits(qCntBits - 1, 0).asUInt
      vecInFlight := nextVecInFlight
      when(nextVecInFlight === 0.U(qCntBits)) { qSerial := false.B }
      when(!vsetEnqueue & !robConsume & (nextCount === 0.U(robCntBits)) & (!commitValid | retired) & !memoryValid & !resultValid) {
        specValid := false.B
      }
      when(fl) {
        vecTagNext := 0.U(qIdxBits)
      }
      when(redirect) {
        qHead := 0.U(robIdxBits)
        qTail := 0.U(robIdxBits)
        qCount := 0.U(robCntBits)
        vecTagNext := 0.U(qIdxBits)
        vecInFlight := 0.U(qCntBits)
        qSerial := false.B
        specValid := false.B
      }

      // Age-ordered GPR forwarding / hazard entries from vecRob (oldest qHead -> newest)
      for age <- 0 until robDepth do
        val idx = if robDepth == 1 then 0.U(1) else (qHead + age.U(robIdxBits)).asBits.bits(robIdxBits - 1, 0).asUInt
        val eValid = age.U(robCntBits) < qCount
        val eEntry = qEntries.ref(idx)
        val eIsVec = robIsVec.ref(idx)
        val eHit = (age == 0).B & eIsVec & headVecMatch
        val eVal = eHit.?(v.io.commit.bits.scalarResult, eEntry.value)
        val eReady = (!eIsVec | eHit) & !(eHit & v.io.commit.bits.fault)
        robDestsBuf += ((eValid & eEntry.rdWrite, eEntry.rd, eReady, eVal))
    }
    (vecEnqueueOut, vecCanPipeOut, vecCommitConsumeOut, vecCommitCountOut, vecCommitResultsOut,
      robScalarCanEnqueueOut, robScalarEnqueueOut, isVsetDirectOut, vsetValOut, robDestsBuf.toSeq)
  private def computeEarlyLoad(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe], gpr: Instance[DitDahA1GprIO, DitDahA1UnitProbe],
      concurrent: Boolean, enableLate: Boolean,
      decodedCount: Referable[UInt], decodedPackets: Referable[Vec[DecodedPacket]],
      issuedValid: Referable[Bool], issuedCount: Referable[UInt], issuedPackets: Referable[Vec[IssuedPacket]],
      resultValid: Referable[Bool], resultCount: Referable[UInt], resultPackets: Referable[Vec[ResultPacket]],
      resultPacket: Referable[ResultPacket], resultActiveMem: Referable[ResultPacket],
      memoryOperation: Referable[Bool], resultLane1Mem: Referable[Bool], resultLane2Mem: Referable[Bool],
      resultMulPending: Option[Reg[Bool]], resultMulLane: Option[Reg[UInt]],
      resLateValid: Option[Reg[Bool]], resLateLane: Option[Reg[UInt]],
      memoryValid: Referable[Bool], memoryCount: Referable[UInt], memoryPackets: Referable[Vec[ResultPacket]],
      memoryPacket: Referable[ResultPacket], memoryActiveMem: Referable[ResultPacket],
      memoryPending: Referable[Bool], memoryLane1Mem: Referable[Bool], memoryLane2Mem: Referable[Bool],
      extraValid: Referable[Bool], extraCount: Option[Reg[UInt]], extraPackets: Option[Reg[Vec[ResultPacket]]],
      extraPending: Option[Reg[Bool]], extraLane1Mem: Referable[Bool], extraLane2Mem: Referable[Bool],
      commitCount: Referable[UInt], commitPackets: Referable[Vec[ResultPacket]],
      issEarlyValid: Option[Reg[Bool]], issEarlyLane: Option[Reg[UInt]], issEarlyAddr: Option[Reg[UInt]],
      execLane1Late: Referable[Bool], execLane2Late: Referable[Bool],
      available: Referable[Bool], sleeping: Referable[Bool], debugging: Referable[Bool], stepping: Referable[Bool],
      triggersActive: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt], Referable[UInt]) =
    val width = parameter.issueWidth
    val noOlderStoreDff = !(issuedValid & (0 until width).map { l =>
      val op = issuedPackets(l).decoded.operation
      (l.U < issuedCount) & (issuedPackets(l).decoded.serializing | Seq(DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store, DitDahA1Isa.AmoaddD, DitDahA1Isa.Atomic)
        .map(s => op === s.U(DitDahA1Isa.operationBits)).reduce(_ | _))
    }.reduce(_ | _)) &
      !(resultValid & (resultActiveMem.store | resultActiveMem.atomic | resultPacket.fenceI | (resultPacket.instruction.instruction.asBits.bits(6, 0) === 0x0f.B(7)))) &
      !(memoryValid & (memoryActiveMem.store | memoryActiveMem.atomic | memoryPacket.fenceI | (memoryPacket.instruction.instruction.asBits.bits(6, 0) === 0x0f.B(7)))) &
      !(if concurrent then extraValid & (extraPackets.get(0).store | extraPackets.get(0).atomic | extraPackets.get(0).fenceI | (extraPackets.get(0).instruction.instruction.asBits.bits(6, 0) === 0x0f.B(7)) |
        (if width >= 2 then extraLane1Mem & (extraPackets.get(1).store | extraPackets.get(1).atomic) else false.B) |
        (if width >= 3 then extraLane2Mem & (extraPackets.get(2).store | extraPackets.get(2).atomic) else false.B)) else false.B)
    val earlyExFast = (0 until width).map { l =>
      val ip = issuedPackets(l)
      val d = ip.decoded
      val op = d.operation
      val insn = d.instruction.instruction.asBits
      val f3 = insn.bits(14, 12)
      val f7 = insn.bits(31, 25)
      val isAddi = (op === DitDahA1Isa.Addi.U(DitDahA1Isa.operationBits)) | ((op === DitDahA1Isa.AluWordImmediate.U(DitDahA1Isa.operationBits)) & (f3 === 0.B(3)))
      val isAdd = (op === DitDahA1Isa.Add.U(DitDahA1Isa.operationBits)) | ((op === DitDahA1Isa.AluWordRegister.U(DitDahA1Isa.operationBits)) & (f3 === 0.B(3)) & (f7 === 0.B(7)))
      val isShAdd = (op === DitDahA1Isa.AluRegister.U(DitDahA1Isa.operationBits)) & (f7 === 0x10.B(7)) & ((f3 === 2.B(3)) | (f3 === 4.B(3)) | (f3 === 6.B(3)))
      val isLui = op === DitDahA1Isa.Lui.U(DitDahA1Isa.operationBits)
      val isAuipc = op === DitDahA1Isa.Auipc.U(DitDahA1Isa.operationBits)
      val isEarlyLd = issEarlyValid.map(v => v & (issEarlyLane.get === l.U(2))).getOrElse(false.B)
      val isExecLate = if l == 1 then execLane1Late else if l == 2 then execLane2Late else false.B
      val fastOk = !isExecLate & (isAddi | isAdd | isShAdd | isLui | isAuipc | isEarlyLd)
      val op1Low = ip.operand1.asBits.bits(15, 0)
      val op2Low = ip.operand2.asBits.bits(15, 0)
      val immLow = d.immediate.asBits.bits(15, 0)
      val pcLow = d.instruction.pc.asBits.bits(15, 0)
      val shOp1 = (f3 === 2.B(3)).?((op1Low.bits(14, 0) ## 0.B(1)).asUInt,
        (f3 === 4.B(3)).?((op1Low.bits(13, 0) ## 0.B(2)).asUInt, (op1Low.bits(12, 0) ## 0.B(3)).asUInt))
      val addA = isAuipc.?(pcLow.asUInt, isShAdd.?(shOp1, op1Low.asUInt))
      val addB = (isAddi | isAuipc).?(immLow.asUInt, op2Low.asUInt)
      val fastSum = (addA + addB).asBits.bits(15, 0).asUInt
      val earlyResp16 = io.earlyLoad.map { e =>
        val sh = (issEarlyAddr.get.asBits.bits(2, 0) ## 0.B(3)).asUInt
        (e.respData >> sh).asBits.bits(15, 0).asUInt
      }.getOrElse(0.U(16))
      val fastVal = isEarlyLd.?(earlyResp16, isLui.?(immLow.asUInt, fastSum))
      ((l.U < issuedCount) & d.writesRd & fastOk, d.rd, fastVal, fastOk)
    }
    val earlyDffDests = (0 until width).map { l =>
      ((l.U < commitCount) & commitPackets(l).rdWrite, commitPackets(l).rd, commitPackets(l).value.asBits.bits(15, 0).asUInt)
    } ++ (0 until width).map { l =>
      ((l.U < memoryCount) & memoryPackets(l).rdWrite, memoryPackets(l).rd, memoryPackets(l).value.asBits.bits(15, 0).asUInt)
    } ++ (if !concurrent then Seq.empty else (0 until width).map { l =>
      ((l.U < extraCount.get) & extraPackets.get(l).rdWrite, extraPackets.get(l).rd, extraPackets.get(l).value.asBits.bits(15, 0).asUInt)
    }) ++ (0 until width).map { l =>
      ((l.U < resultCount) & resultPackets(l).rdWrite, resultPackets(l).rd, resultPackets(l).value.asBits.bits(15, 0).asUInt)
    } ++ earlyExFast.map { case (v, rd, v16, _) => (v, rd, v16) }
    val earlyLiveDests = (0 until width).map { l =>
      ((l.U < issuedCount) & issuedPackets(l).decoded.writesRd & !earlyExFast(l)._4, issuedPackets(l).decoded.rd)
    } ++ (0 until width).map { l =>
      val isResLate = if enableLate then resLateValid.get & (resLateLane.get === l.U(2)) else false.B
      val isResMul = resultMulPending.getOrElse(false.B) & (resultMulLane.getOrElse(0.U(2)) === l.U(2))
      val isResMem = if l == 0 then memoryOperation & !resultLane1Mem & !resultLane2Mem else if l == 1 then resultLane1Mem else if l == 2 then resultLane2Mem else false.B
      ((l.U < resultCount) & resultPackets(l).rdWrite & (isResLate | isResMul | isResMem), resultPackets(l).rd)
    } ++ (0 until width).map { l =>
      val isMemL = if l == 0 then !memoryLane1Mem & !memoryLane2Mem else if l == 1 then memoryLane1Mem else if l == 2 then memoryLane2Mem else false.B
      ((l.U < memoryCount) & memoryPackets(l).rdWrite & isMemL & memoryPending, memoryPackets(l).rd)
    } ++ (if !concurrent then Seq.empty else (0 until width).map { l =>
      val isExtL = if l == 0 then !extraLane1Mem & !extraLane2Mem else if l == 1 then extraLane1Mem else if l == 2 then extraLane2Mem else false.B
      ((l.U < extraCount.get) & extraPackets.get(l).rdWrite & isExtL & extraPending.get, extraPackets.get(l).rd)
    })
    driveEarlyLoadIssue(parameter, io, csr, gpr, decodedCount, decodedPackets,
      earlyDffDests, earlyLiveDests, available, sleeping, debugging, stepping, noOlderStoreDff, triggersActive)
  private def applyEarlyLoadEx(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      issEarlyValid: Option[Reg[Bool]], issEarlyLane: Option[Reg[UInt]], issEarlyAddr: Option[Reg[UInt]],
      execution: Referable[Vec[ResultPacket]], lane0Mispred: Referable[Bool], lane1Mispred: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Unit =
    io.earlyLoad.foreach { e =>
      val width = parameter.issueWidth
      val indexBits = Integer.numberOfTrailingZeros(parameter.dCacheBytes) - 6
      val tagBits = parameter.physicalAddressBits - indexBits - 6
      val ep = Wire(new ResultPacket(parameter))
      ep :<= execution(0)
      if width >= 2 then when(issEarlyLane.get === 1.U(2)) { ep :<= execution(1) }
      if width >= 3 then when(issEarlyLane.get === 2.U(2)) { ep :<= execution(2) }
      val addr = ep.address
      val aligned = (ep.memorySize === 0.U(3)) |
        ((ep.memorySize === 1.U(3)) & !addr.asBits.bit(0)) |
        ((ep.memorySize === 2.U(3)) & (addr.asBits.bits(1, 0) === 0.B(2))) |
        ((ep.memorySize === 3.U(3)) & (addr.asBits.bits(2, 0) === 0.B(3)))
      val cacheable = DitDahA1Memory.dataCacheable(parameter, (addr.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8)
      val upperZero = if parameter.physicalAddressBits < 64 then addr.asBits.bits(63, parameter.physicalAddressBits) === 0.B(64 - parameter.physicalAddressBits) else true.B
      val wordMatch = addr.asBits.bits(indexBits + 5, 3).asUInt === issEarlyAddr.get.asBits.bits(indexBits + 5, 3).asUInt
      val tagMatch = addr.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt === e.respTag.asBits.bits(tagBits - 1, 0).asUInt
      val killed = ((issEarlyLane.get >= 1.U(2)) & lane0Mispred) | ((issEarlyLane.get === 2.U(2)) & lane1Mispred)
      val hit = issEarlyValid.get & e.respValid & e.respWordValid & wordMatch & tagMatch & aligned & cacheable & upperZero &
        !killed & !ep.instruction.fault & !ep.store & !ep.atomic
      val shift = (addr.asBits.bits(2, 0) ## 0.B(3)).asUInt
      val shifted = (e.respData >> shift).asBits.bits(63, 0).asUInt
      val earlyVal = Wire(UInt(64))
      earlyVal := shifted
      for size <- 0 to 2 do
        val bits = 8 << size
        val low = shifted.asBits.bits(bits - 1, 0)
        val high = (!ep.unsignedLoad & low.bit(bits - 1)).?(((BigInt(1) << (64 - bits)) - 1).B(64 - bits), 0.B(64 - bits))
        when(ep.memorySize === size.U(3)) { earlyVal := (high ## low).asUInt }
      for lane <- 0 until width do
        when(hit & (issEarlyLane.get === lane.U(2))) {
          execution(lane).value := earlyVal
          execution(lane).load := false.B
        }
    }
  private def driveEarlyLoadIssue(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      gpr: Instance[DitDahA1GprIO, DitDahA1UnitProbe],
      decodedCount: Referable[UInt], decodedPackets: Referable[Vec[DecodedPacket]],
      dffDests: Seq[(Referable[Bool], Referable[UInt], Referable[UInt])],
      liveDests: Seq[(Referable[Bool], Referable[UInt])],
      available: Referable[Bool], sleeping: Referable[Bool], debugging: Referable[Bool], stepping: Referable[Bool],
      noOlderStore: Referable[Bool], triggersActive: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt], Referable[UInt]) =
    val width = parameter.issueWidth
    val fired = Wire(Bool()); fired := false.B
    val firedLane = Wire(UInt(2)); firedLane := 0.U(2)
    io.earlyLoad.foreach { e =>
      val pmpAnyLocked: Referable[Bool] = if parameter.pmpEntries == 0 then false.B else
        (0 until parameter.pmpEntries).map(i => csr.io.pmp.get.config.asBits.bit(i * 8 + 7) | (csr.io.pmp.get.config.asBits.bits(i * 8 + 4, i * 8 + 3) =/= 0.B(2))).reduce(_ | _)
      val bareMMode = (csr.io.dataPrivilege === 3.U(2)) & !pmpAnyLocked & !debugging & !stepping & !triggersActive & noOlderStore & !sleeping
      val isStoreOp = (0 until width).map { l =>
        val p = decodedPackets(l)
        p.serializing | Seq(DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store, DitDahA1Isa.AmoaddD, DitDahA1Isa.Atomic)
          .map(op => p.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      }
      val isOrdLoad = (0 until width).map { lane =>
        val p = decodedPackets(lane)
        val liveHit = liveDests.map { case (v, rd) => v & (rd =/= 0.U(5)) & (rd === p.rs1) }.foldLeft[Referable[Bool]](false.B)(_ | _)
        val olderStoreInGrp = (0 until lane).map(isStoreOp).foldLeft[Referable[Bool]](false.B)(_ | _)
        val olderWrInGrp = (0 until lane).map(j => decodedPackets(j).writesRd & (decodedPackets(j).rd =/= 0.U(5)) & (decodedPackets(j).rd === p.rs1)).foldLeft[Referable[Bool]](false.B)(_ | _)
        (lane.U < decodedCount) & bareMMode & !liveHit & !olderStoreInGrp & !olderWrInGrp &
          !p.serializing & !p.floating.getOrElse(false.B) & !p.instruction.fault &
          Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load)
            .map(op => p.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      }
      val candValid = isOrdLoad.reduce(_ | _)
      val candLane = Wire(UInt(2)); candLane := 0.U(2)
      val candAddr = Wire(UInt(16)); candAddr := 0.U(16)
      for lane <- (0 until width).reverse do
        val p = decodedPackets(lane)
        val base16 = Wire(UInt(16))
        base16 := gpr.io.rdata1(lane).asBits.bits(15, 0).asUInt
        for (valid, rd, data16) <- dffDests do
          when(valid & (rd =/= 0.U(5)) & (p.rs1 === rd)) { base16 := data16 }
        when(isOrdLoad(lane)) {
          candLane := lane.U(2)
          candAddr := (base16 + p.immediate.asBits.bits(15, 0).asUInt).asBits.bits(15, 0).asUInt
        }
      e.reqValid := candValid & available
      e.reqAddr := candAddr
      fired := candValid & available & e.reqReady
      firedLane := candLane
    }
    (fired, firedLane, io.earlyLoad.map(_.reqAddr).getOrElse(0.U(16)))
  private def computeIndependentFma(parameter: DitDahA1Parameter, next: Referable[DecodedPacket],
      extraValid: Referable[Bool], memoryPending: Referable[Bool],
      issuedCount: Referable[UInt], issuedPacket: Referable[IssuedPacket],
      resultCount: Referable[UInt], resultPacket: Referable[ResultPacket],
      memoryCount: Referable[UInt], memoryPacket: Referable[ResultPacket],
      commitCount: Referable[UInt], commitPacket: Referable[ResultPacket])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val countBits = parameter.issueCountBits
    if parameter.floatingPointBits != 0 then
      val precision = next.instruction.instruction.asBits.bit(25)
      def matchingFma(word: Referable[UInt]) =
        (word.asBits & (if parameter.floatingPointBits == 64 then 0x04000073L else 0x06000073L).B(32)) === 0x00000043L.B(32) &
          (word.asBits.bit(25) === precision)
      val third = next.instruction.instruction.asBits.bits(31, 27).asUInt
      def compatible(count: Referable[UInt], packet: Referable[FetchPacket], rd: Referable[UInt]) =
        (count === 0.U(countBits)) | ((count === 1.U(countBits)) & !packet.fault &
          matchingFma(packet.instruction) & (rd =/= next.rs1) & (rd =/= next.rs2) & (rd =/= third))
      next.fpWrite.get & matchingFma(next.instruction.instruction) & !extraValid & !memoryPending &
        compatible(issuedCount, issuedPacket.decoded.instruction, issuedPacket.decoded.rd) &
        compatible(resultCount, resultPacket.instruction, resultPacket.rd) &
        compatible(memoryCount, memoryPacket.instruction, memoryPacket.rd) &
        compatible(commitCount, commitPacket.instruction, commitPacket.rd)
    else false.B
  private def connectPredictionUpdate(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      redirect: Referable[Bool], resultAdvance: Referable[Bool], lateBrActive: Referable[Bool],
      lateBrPc: Referable[UInt], lateBrNextPc: Referable[UInt], lateBrTaken: Referable[Bool],
      lateBrMispred: Referable[Bool], resLatePredHist: Option[Reg[UInt]],
      executed: Referable[Bool], issuedPackets: Referable[Vec[IssuedPacket]], execution0: Referable[ResultPacket],
      resolved: Referable[Bool], conditional: Referable[Bool], mismatch: Referable[Bool],
      resolved1: Referable[Bool], conditional1: Referable[Bool], mismatch1: Referable[Bool],
      taken1: Referable[Bool], nextPc1: Referable[UInt], branchPc1: Referable[UInt],
      resolved2: Referable[Bool], conditional2: Referable[Bool], mismatch2: Referable[Bool],
      taken2: Referable[Bool], nextPc2: Referable[UInt], branchPc2: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Unit =
    val width = parameter.issueWidth
    val issuedPacket = issuedPackets(0)
    io.prediction.foreach { update =>
      update.clear := redirect
      val uLate = resultAdvance & lateBrActive
      val u0 = resolved & (conditional | (issuedPacket.decoded.operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)))
      val u1 = resolved1 & conditional1 & !(resolved & mismatch)
      val u2 = resolved2 & conditional2 & !(resolved & mismatch) & !(resolved1 & mismatch1)
      val m0 = u0 & mismatch
      val m1 = u1 & mismatch1
      val m2 = u2 & mismatch2
      val pick0 = m0 | (!m1 & !m2 & u0)
      val pick1 = !pick0 & (m1 | (!m2 & u1))
      val exPc = pick0.?(issuedPacket.decoded.instruction.pc, pick1.?(branchPc1, branchPc2))
      val exNext = pick0.?(execution0.nextPc, pick1.?(nextPc1, nextPc2))
      val exCond = pick0.?(conditional, true.B)
      val exTaken = pick0.?(execution0.nextPc =/= (issuedPacket.decoded.instruction.pc + issuedPacket.decoded.instruction.length).asBits.bits(63, 0).asUInt, pick1.?(taken1, taken2))
      val exMispred = pick0.?(mismatch, pick1.?(mismatch1, mismatch2))
      val h1 = if width >= 2 then issuedPackets(1).decoded.instruction.predictedHistory.get else 0.U(20)
      val h2 = if width >= 3 then issuedPackets(2).decoded.instruction.predictedHistory.get else 0.U(20)
      val exHist = pick0.?(issuedPacket.decoded.instruction.predictedHistory.get, pick1.?(h1, h2))
      update.valid := uLate | (executed & (u0 | u1 | u2))
      update.pc := uLate.?(lateBrPc, exPc)
      update.nextPc := uLate.?(lateBrNextPc, exNext)
      update.conditional := uLate.?(true.B, exCond)
      update.taken := uLate.?(lateBrTaken, exTaken)
      update.mispredicted := uLate.?(lateBrMispred, exMispred)
      update.history := uLate.?(resLatePredHist.getOrElse(0.U(20)), exHist)
    }
  private def isMulDecoded(parameter: DitDahA1Parameter, d: Referable[DecodedPacket])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val fn = if parameter.enableC then d.functionCode.get.asBits.bits(2, 0) else d.instruction.instruction.asBits.bits(14, 12)
    parameter.enableM.B & (d.operation === DitDahA1Isa.Arithmetic.U(DitDahA1Isa.operationBits)) &
      !d.floating.getOrElse(false.B) & !d.vector.getOrElse(false.B) & !d.instruction.fault & !fn.bit(2)
  private def connectExecuteAndLsu(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      execute: Instance[DitDahA1ExecuteIO, DitDahA1UnitProbe], csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      lsu: Instance[DitDahA1LsuIO, DitDahA1UnitProbe], gpr: Instance[DitDahA1GprIO, DitDahA1UnitProbe],
      mulDiv: Option[Instance[DitDahA1MulDivIO, DitDahA1UnitProbe]], fpu: Option[Instance[DitDahA1FpuIO, DitDahA1NoProbe]],
      vector: Option[Instance[DitDahA1VectorTopIO, DitDahA1UnitProbe]],
      issuedPacket: Referable[IssuedPacket], commitCsr: Referable[Bool], commitPacket: Referable[ResultPacket])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    if parameter.pmpEntries != 0 then
      io.pmp.get :<= csr.io.pmp.get
      lsu.io.pmp.get :<= csr.io.pmp.get
      vector.foreach(_.io.pmp.get :<= csr.io.pmp.get)
    gpr.io.clock := io.clock
    gpr.io.reset := io.reset
    csr.io.clock := io.clock
    csr.io.reset := io.reset
    csr.io.hartId := io.hartId
    csr.io.timeValue.foreach(_ := io.timeValue.get)
    if parameter.enableInterrupts then csr.io.interrupts.get :<= io.interrupts.get
    csr.io.supervisorExternal.foreach(_ := io.supervisorExternal.get)
    csr.io.setSupervisorSoftware.foreach(_ := io.setSupervisorSoftware.get)
    lsu.io.clock := io.clock
    io.reservation.foreach(_ :<>= lsu.io.reservation.get)
    lsu.io.reset := io.reset
    mulDiv.foreach { resource => resource.io.clock := io.clock; resource.io.reset := io.reset }
    fpu.foreach { resource => resource.io.clock := io.clock; resource.io.reset := io.reset }
    vector.foreach { resource => resource.io.clock := io.clock; resource.io.reset := io.reset }
    execute.io.fpEnabled.foreach(_ := csr.io.fpEnabled.get)
    execute.io.roundingMode.foreach(_ := csr.io.roundingMode.get)
    execute.io.vectorEnabled.foreach(_ := csr.io.vector.get.view.vectorEnabled)
    execute.io.input.bits :<= issuedPacket
    execute.io.csrValue := csr.io.readData
    execute.io.csrLegal := csr.io.legal
    execute.io.privilege := csr.io.privilege
    execute.io.virtualMode.foreach(_ := csr.io.virtualMode.get)
    execute.io.csrVirtual.foreach(_ := csr.io.virtualInstruction.get)
    execute.io.wfiVirtual.foreach(_ := csr.io.wfiVirtual.get)
    execute.io.sretVirtual.foreach(_ := csr.io.sretVirtual.get)
    execute.io.sfenceVirtual.foreach(_ := csr.io.sfenceVirtual.get)
    execute.io.guestAccessLegal.foreach(_ := csr.io.guestAccessLegal.get)
    execute.io.wfiLegal := csr.io.wfiLegal
    execute.io.zeroLegal.foreach(_ := csr.io.zeroLegal.get)
    execute.io.zeroVirtual.foreach(_ := csr.io.zeroVirtual.get)
    execute.io.cleanLegal.foreach(_ := csr.io.cleanLegal.get)
    execute.io.cleanVirtual.foreach(_ := csr.io.cleanVirtual.get)
    execute.io.invalidateLegal.foreach(_ := csr.io.invalidateLegal.get)
    execute.io.invalidateVirtual.foreach(_ := csr.io.invalidateVirtual.get)
    execute.io.sretLegal := csr.io.sretLegal
    execute.io.sfenceLegal := csr.io.sfenceLegal
    if parameter.enableTranslation then
      io.translationState.get :<= csr.io.translationState.get
      if !parameter.enableVector then
        io.translation.get :<>= lsu.io.translation.get
      else
        val xBusy = RegInit(false.B)
        val xOwner = RegInit(false.B) // false: lsu, true: vector
        val lsuX = lsu.io.translation.get
        val vecX = vector.get.io.translation.get
        val downX = io.translation.get
        val pickVec = !lsuX.request.valid & vecX.request.valid
        downX.request.valid := !xBusy & (lsuX.request.valid | vecX.request.valid)
        downX.request.bits :<= lsuX.request.bits
        when(pickVec) { downX.request.bits :<= vecX.request.bits }
        lsuX.request.ready := !xBusy & lsuX.request.valid & downX.request.ready
        vecX.request.ready := !xBusy & pickVec & downX.request.ready
        when(downX.request.valid & downX.request.ready) { xBusy := true.B; xOwner := pickVec }
        lsuX.response.valid := xBusy & !xOwner & downX.response.valid
        lsuX.response.bits :<= downX.response.bits
        vecX.response.valid := xBusy & xOwner & downX.response.valid
        vecX.response.bits :<= downX.response.bits
        downX.response.ready := xBusy & xOwner.?(vecX.response.ready, lsuX.response.ready)
        when(downX.response.valid & downX.response.ready) { xBusy := false.B }
      lsu.io.bare.foreach(_ := (csr.io.dataPrivilege === 3.U(2)) | (csr.io.translationState.get.satp.asBits.bits(63, 60) === 0.B(4)))
    io.privilege := csr.io.privilege
    io.virtualMode.foreach(_ := csr.io.virtualMode.get)
    val guestAccess = parameter.enableHypervisorMode.B & (lsu.io.input.bits.load | lsu.io.input.bits.store) &
      (lsu.io.input.bits.instruction.instruction.asBits.bits(6, 0) === 0x73.B(7))
    lsu.io.privilege := guestAccess.?(csr.io.guestPrivilege.getOrElse(0.U(2)), csr.io.dataPrivilege)
    lsu.io.virtualMode.foreach(_ := guestAccess | csr.io.dataVirtualMode.get)
    lsu.io.pointerMask.foreach(_ := guestAccess.?(csr.io.guestPointerMask.getOrElse(false.B), csr.io.pointerMask.get))
    lsu.io.virtualPointers.foreach(_ := (guestAccess | csr.io.dataVirtualMode.getOrElse(false.B)).?(
      csr.io.translationState.get.vsatp.getOrElse(0.U(64)), csr.io.translationState.get.satp).asBits.bits(63, 60) =/= 0.B(4))
    csr.io.readAddress := commitCsr.?(commitPacket.csrAddress, execute.io.csrAddress)
  private def connectCommitStage(parameter: DitDahA1Parameter, commit: Instance[DitDahA1CommitIO, DitDahA1UnitProbe],
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe], lsu: Instance[DitDahA1LsuIO, DitDahA1UnitProbe],
      commitCount: Referable[UInt], commitValid: Referable[Bool], commitPackets: Referable[Vec[ResultPacket]],
      commitCsr: Referable[Bool], decodedPacket0: Referable[DecodedPacket],
      takeInterrupt: Referable[Bool], debugging: Referable[Bool], stepping: Referable[Bool],
      stopDispatch: Referable[Bool], enterDebug: Referable[Bool], haltReq: Referable[Bool],
      traceStall: Referable[Bool], postTriggerDebug: Referable[Bool],
      resumePc: Option[Reg[UInt]], debugBreakPending: Option[Reg[Bool]],
      debugTriggerPending: Option[Reg[Bool]], stepIssued: Option[Reg[Bool]])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope) =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    val commitPacket = commitPackets(0)
    val waitStall = Wire(Bool())
    val waitFault = Wire(Bool())
    waitStall := false.B
    waitFault := false.B
    if parameter.enableZawrs then
      val elapsed = RegInit(0.U(6))
      val encoding = commitPacket.instruction.instruction
      val waiting = commitValid & !commitPacket.instruction.fault &
        ((encoding === 0x00d00073.U(32)) | (encoding === 0x01d00073.U(32))) &
        lsu.io.reservationValid.get & !csr.io.wakeup.getOrElse(false.B) &
        !debugging & !stepping & !stopDispatch & !takeInterrupt
      val expired = elapsed === 63.U(6)
      waitStall := waiting & !expired
      waitFault := waiting & expired & (encoding === 0x00d00073.U(32)) & csr.io.waitTimeout.get
      elapsed := waitStall.?((elapsed + 1.U(6)).asBits.bits(5, 0).asUInt, 0.U(6))
    commit.io.input.valid := commitValid & !takeInterrupt & !waitStall & !traceStall
    commit.io.input.bits :<= commitPacket
    when(waitFault) {
      commit.io.input.bits.instruction.fault := true.B
      commit.io.input.bits.instruction.cause := csr.io.waitVirtual.getOrElse(false.B).?(22.U(64), 2.U(64))
      commit.io.input.bits.instruction.tval := commitPacket.instruction.instruction
      commit.io.input.bits.instruction.gva.foreach(_ := false.B)
    }
    when(commitCsr & !commitPacket.instruction.fault) {
      commit.io.input.bits.value := csr.io.readData
      val rmwBits = csr.io.rmwReadData.getOrElse(csr.io.readData).asBits
      val action = commitPacket.instruction.instruction.asBits.bits(13, 12)
      when(action === 2.B(2)) { commit.io.input.bits.csrData := (rmwBits | commitPacket.csrData.asBits).asUInt }
      when(action === 3.B(2)) { commit.io.input.bits.csrData := (rmwBits & (commitPacket.csrData.asBits ^ BigInt("ffffffffffffffff", 16).B(64))).asUInt }
    }
    commit.io.output.ready := true.B
    commit.io.trapVector := csr.io.trapVector
    commit.io.returnPc := csr.io.returnPc
    val retire = commit.io.output
    val retired = retire.valid & retire.ready
    val retireCount = retired.?(retire.bits.instruction.fault.?(1.U(countBits), commitCount), 0.U(countBits))
    csr.io.retiredCount.foreach(_ := (retired & !retire.bits.instruction.fault).?(commitCount, 0.U(countBits)))
    val retirement = Wire(Vec(width, new ResultPacket(parameter)))
    retirement(0) :<= retire.bits
    for lane <- 1 until width do
      retirement(lane) :<= commitPackets(lane)
      retirement(lane).rdWrite := commitPackets(lane).rdWrite & (commitPackets(lane).rd =/= 0.U(5))
    val breakpoint = retired & retire.bits.instruction.fault & (retire.bits.instruction.cause === 3.U(64))
    val triggerFireCommit = if parameter.triggerCount > 0 then
      retired & !debugging & retire.bits.instruction.fault & (retire.bits.instruction.cause === 3.U(64)) &
        (retire.bits.triggerMask.get =/= 0.U(parameter.triggerCount))
    else false.B
    val debugTriggerBreak = parameter.enableJtag.B & (if parameter.triggerCount > 0 then triggerFireCommit & retire.bits.triggerDebug.get else false.B)
    val debugBreak = parameter.enableJtag.B & breakpoint & !triggerFireCommit & !debugging & csr.io.debug.map(_.ebreak).getOrElse(false.B)
    val debugReturn = parameter.enableJtag.B & retired & retire.bits.mret & !retire.bits.instruction.fault &
      (retire.bits.instruction.instruction === 0x7b200073L.U(32))
    csr.io.debug.foreach { debug =>
      debug.enter := enterDebug
      debug.pc := resumePc.get
      if parameter.triggerCount > 0 then
        debug.cause := debugTriggerPending.get.?(2.U(3), debugBreakPending.get.?(1.U(3), haltReq.?(3.U(3), 4.U(3))))
      else
        debug.cause := debugBreakPending.get.?(1.U(3), haltReq.?(3.U(3), 4.U(3)))
      debug.dret := debugReturn
      when(debugBreak) { debugBreakPending.get := true.B }
      when(enterDebug) { debugBreakPending.get := false.B }
      debugTriggerPending.foreach { pending =>
        when(debugTriggerBreak | postTriggerDebug) { pending := true.B }
        when(enterDebug) { pending := false.B }
      }
      when(debugging) { stepIssued.get := false.B }
    }
    val floatingOperands = Option.when(parameter.floatingPointBits != 0) {
      val write = retired & !retire.bits.instruction.fault & retire.bits.fpWrite.get
      csr.io.fpDirty.get := write | (retired & !retire.bits.instruction.fault & (retire.bits.fpFlags.get =/= 0.U(5)))
      csr.io.fpFlags.get := retire.bits.fpFlags.get
      DitDahA1RegisterFile(parameter.floatingPointBits, false,
        Seq(decodedPacket0.rs1, decodedPacket0.rs2, decodedPacket0.instruction.instruction.asBits.bits(31, 27).asUInt),
        Seq((write, retire.bits.rd, retire.bits.value)))
    }
    (retire, retired, retireCount, retirement, breakpoint, triggerFireCommit, debugTriggerBreak, debugBreak, debugReturn, floatingOperands)
  private def connectDecodeAndFetchQueues(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      decodes: Seq[Instance[DitDahA1DecodeIO, DitDahA1UnitProbe]],
      instructionCount: Reg[UInt], instructionPackets: Reg[Vec[FetchPacket]],
      decodedCount: Reg[UInt], decodedPackets: Reg[Vec[DecodedPacket]],
      issueCount: Referable[UInt], redirect: Referable[Bool], flushYounger: Referable[Bool],
      sleeping: Referable[Bool], stopDispatch: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Unit =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    val icCap = 2 * width
    val icBits = 32 - Integer.numberOfLeadingZeros(icCap)
    val decodedFree = width.U(countBits) - (decodedCount - issueCount)
    val decodedFreeWide = (0.B(icBits - countBits) ## decodedFree.asBits).asUInt
    val decodeCount = (!flushYounger & !sleeping & !stopDispatch).?((instructionCount <= decodedFreeWide).?(instructionCount.asBits.bits(countBits - 1, 0).asUInt, decodedFree), 0.U(countBits))
      .asBits.bits(countBits - 1, 0).asUInt
    val decodedInput = Wire(Vec(width, new DecodedPacket(parameter)))
    for lane <- 0 until width do
      decodes(lane).io.input.bits :<= instructionPackets(lane)
      decodes(lane).io.input.valid := (lane.U(icBits) < instructionCount) & !flushYounger & !sleeping
      decodes(lane).io.output.ready := lane.U < decodeCount
      decodedInput(lane) :<= decodes(lane).io.output.bits
    io.instruction.ready := !flushYounger & !sleeping & !stopDispatch & (instructionCount <= width.U(icBits))
    val received = io.instruction.valid & io.instruction.ready
    val remaining = (decodedCount - issueCount).asBits.bits(countBits - 1, 0).asUInt
    val total = (remaining + decodeCount).asBits.bits(countBits - 1, 0).asUInt
    when(!redirect) {
      decodedCount := total
      for lane <- 0 until width do
        for s <- 0 until width do
          if lane + s < width then
            when((lane.U < remaining) & (issueCount === s.U(countBits))) {
              decodedPackets(lane) :<= decodedPackets(lane + s)
            }
        for k <- 0 until width do
          if lane >= k then
            when((lane.U >= remaining) & (lane.U < total) & (remaining === (lane - k).U(countBits))) {
              decodedPackets(lane) :<= decodedInput(k)
            }
    }
    val decodeCountWide = (0.B(icBits - countBits) ## decodeCount.asBits).asUInt
    val icRemaining = (instructionCount - decodeCountWide).asBits.bits(icBits - 1, 0).asUInt
    val icAdded = received.?(0.B(icBits - countBits) ## io.instruction.bits.count.asBits, 0.B(icBits)).asUInt
    val icTotal = (icRemaining + icAdded).asBits.bits(icBits - 1, 0).asUInt
    when(!redirect) {
      instructionCount := icTotal
      for lane <- 0 until icCap do
        for s <- 0 to width do
          if lane + s < icCap then
            when((lane.U(icBits) < icRemaining) & (decodeCount === s.U(countBits))) {
              instructionPackets(lane) :<= instructionPackets(lane + s)
            }
        for k <- 0 until width do
          if lane >= k then
            when((lane.U(icBits) >= icRemaining) & (lane.U(icBits) < icTotal) & (icRemaining === (lane - k).U(icBits))) {
              instructionPackets(lane) :<= io.instruction.bits.packets(k)
            }
    }
  private def connectRetireAndCsr(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      gpr: Instance[DitDahA1GprIO, DitDahA1UnitProbe], csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      lsu: Instance[DitDahA1LsuIO, DitDahA1UnitProbe],
      vector: Option[Instance[DitDahA1VectorTopIO, DitDahA1UnitProbe]],
      retire: Referable[Decoupled[ResultPacket]], retired: Referable[Bool], retireCount: Referable[UInt],
      retirement: Referable[Vec[ResultPacket]], debugging: Referable[Bool], debugBreak: Referable[Bool],
      debugTriggerBreak: Referable[Bool], debugReturn: Referable[Bool], enterWfi: Referable[Bool], enterDebug: Referable[Bool],
      takeInterrupt: Referable[Bool], interruptCause: Referable[UInt], issued: Referable[Bool],
      stepping: Referable[Bool], sleeping: Referable[Bool],
      resumePc: Option[Reg[UInt]], stepIssued: Option[Reg[Bool]], sleep: Option[Reg[Bool]])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    for lane <- 0 until parameter.issueWidth do
      gpr.io.we(lane) := (lane.U < retireCount) & retirement(lane).rdWrite
      gpr.io.waddr(lane) := retirement(lane).rd
      gpr.io.wdata(lane) := retirement(lane).value
    csr.io.write := retired & retire.bits.csrWrite
    csr.io.writeAddress := retire.bits.csrAddress
    csr.io.writeData := retire.bits.csrData
    csr.io.vector.foreach { port =>
      val u = retire.bits.vectorCsrUpdate.get
      port.update :<= u
      port.update.valid := retired & u.valid
    }
    csr.io.trap := retired & retire.bits.instruction.fault & !debugging & !debugBreak & !debugTriggerBreak
    csr.io.trapPc := retire.bits.instruction.pc
    csr.io.trapCause := retire.bits.instruction.cause
    csr.io.trapValue := retire.bits.instruction.tval
    csr.io.trapGuestValue.foreach(_ := retire.bits.instruction.guestValue.get)
    csr.io.trapImplicitRead.foreach(_ := retire.bits.instruction.implicitRead.get)
    csr.io.trapGva.foreach(_ := retire.bits.instruction.gva.get)
    csr.io.mret := retired & retire.bits.mret & !debugReturn
    csr.io.sret := retired & retire.bits.sret
    if parameter.enableInterrupts || parameter.enableJtag then
      for lane <- 0 until parameter.issueWidth do
        when(retired & !debugging & (retireCount === (lane + 1).U)) { resumePc.get := (debugBreak | debugTriggerBreak).?(retire.bits.instruction.pc, retirement(lane).nextPc) }
      when(debugReturn) { resumePc.get := retire.bits.nextPc }
    if parameter.enableJtag then
      when((issued | takeInterrupt) & stepping) { stepIssued.get := true.B }
    if parameter.enableInterrupts then
      sleep.get := (sleep.get | enterWfi) & !csr.io.wakeup.get & !csr.io.trap
      when(enterDebug) { sleep.get := false.B }
      when(takeInterrupt) {
        resumePc.get := csr.io.trapVector
        io.redirectPc := csr.io.trapVector
        csr.io.trap := true.B
        csr.io.trapPc := resumePc.get
        csr.io.trapCause := interruptCause
        csr.io.trapValue := 0.U(64)
        csr.io.trapGuestValue.foreach(_ := 0.U(62))
        csr.io.trapImplicitRead.foreach(_ := false.B)
        csr.io.trapGva.foreach(_ := false.B)
      }
    io.status.trap := csr.io.trap
    io.status.busy := true.B
    io.status.sleep := sleeping
    vector.foreach { v =>
      io.wideMem match
        case Some(port) => port :<>= v.io.wideMem
        case None =>
          v.io.wideMem.request.ready := false.B
          v.io.wideMem.response.valid := false.B
          v.io.wideMem.response.bits.data := 0.U(parameter.vectorMemBits)
          v.io.wideMem.response.bits.fault := false.B
          v.io.wideMem.response.bits.tag := 0.U(8)
    }
    if !parameter.enableVector then io.data :<>= lsu.io.memory
    else DitDahA1MemoryArbiter.arbitrate(parameter, Seq(lsu.io.memory, vector.get.io.slowMem), io.data)
  private def connectTranslationMaintenance(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      retire: Referable[Decoupled[ResultPacket]], retired: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[Bool]) =
    val pmpUpdate = if parameter.pmpEntries == 0 then false.B else
      retire.bits.csrWrite & (((retire.bits.csrAddress >= 0x3a0.U(12)) & (retire.bits.csrAddress <= 0x3ae.U(12))) |
        ((retire.bits.csrAddress >= 0x3b0.U(12)) & (retire.bits.csrAddress <= 0x3ef.U(12))))
    val guestRootUpdate = parameter.enableHypervisorMode.B & retire.bits.csrWrite &
      Seq(0x180, 0x280, 0x680).map(address => retire.bits.csrAddress === address.U(12)).reduce(_ | _)
    val translationUpdate = if parameter.enableTranslation then
      retire.bits.sfenceVma | guestRootUpdate | (retire.bits.csrWrite & (retire.bits.csrAddress === 0x180.U(12))) else false.B
    val satpUpdate = retire.bits.csrWrite & (retire.bits.csrAddress === 0x180.U(12))
    val invalidateSatp = if parameter.asidBits == 0 then satpUpdate
      else if parameter.virtualAddressBits == 48 && !parameter.enableHypervisorMode then
        val word = retire.bits.csrData.asBits
        val rootFits = if parameter.physicalAddressBits == 56 then true.B else
          word.bits(43, parameter.physicalAddressBits - 12) === 0.B(56 - parameter.physicalAddressBits)
        val accepted = (word.bits(63, 60) === 0.B(4)) | ((word.bits(63, 61) === 4.B(3)) & rootFits)
        satpUpdate & accepted & (io.translationState.get.satp.asBits.bit(60) ^ word.bit(60))
      else false.B
    io.invalidateTranslation.foreach(_ := retired & (pmpUpdate | guestRootUpdate |
      (parameter.enableHypervisorMode.B & retire.bits.sfenceVma) |
      (if parameter.preciseTranslationMaintenance then invalidateSatp else translationUpdate)))
    io.translationMaintenance.foreach { maintenance =>
      maintenance.valid := retired & !retire.bits.instruction.fault & (retire.bits.sfenceVma | (parameter.asidBits != 0).B & satpUpdate)
      maintenance.fence := retire.bits.sfenceVma
      maintenance.addressValid := retire.bits.instruction.instruction.asBits.bits(19, 15) =/= 0.B(5)
      maintenance.address := retire.bits.address
      maintenance.asidValid := retire.bits.instruction.instruction.asBits.bits(24, 20) =/= 0.B(5)
      maintenance.asid := (if parameter.asidBits == 0 then 0.U(1) else retire.bits.storeData.asBits.bits(parameter.asidBits - 1, 0).asUInt)
    }
    (pmpUpdate, translationUpdate)
  private def connectDvProbe(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      probe: ProbeInterface[DitDahA1Probe], csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      vector: Option[Instance[DitDahA1VectorTopIO, DitDahA1UnitProbe]],
      commitIsVecDisp: Option[Reg[Bool]],
      debugging: Referable[Bool], debugBreak: Referable[Bool], debugTriggerBreak: Referable[Bool], takeInterrupt: Referable[Bool],
      retired: Referable[Bool], redirect: Referable[Bool],
      retireCount: Referable[UInt], issueCount: Referable[UInt],
      counts: Seq[Referable[UInt]], decodedValid: Referable[Bool], stalled: Referable[Bool],
      retirement: Referable[Vec[ResultPacket]], resumePc: Option[Reg[UInt]], interruptCause: Referable[UInt])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope, DitDahA1Layers): Unit =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    layer("DV"):
      val traceCount = Wire(UInt(countBits))
      traceCount := (debugging | debugBreak | debugTriggerBreak).?(0.U(countBits), takeInterrupt.?(1.U(countBits), retireCount))
      val traceValid = traceCount =/= 0.U
      val traceIssueCount = Wire(UInt(countBits))
      traceIssueCount := issueCount
      val traceOrder = RegInit(0.U(64))
      when(traceValid) { traceOrder := (traceOrder + traceCount).asBits.bits(63, 0).asUInt }
      val tracePc = Wire(Vec(width, UInt(64)))
      val traceInstruction = Wire(Vec(width, UInt(32)))
      val traceFetchTag = Wire(Vec(width, UInt(8)))
      val traceNextPc = Wire(Vec(width, UInt(64)))
      val traceRd = Wire(Vec(width, UInt(5)))
      val traceRdWrite = Wire(Vec(width, Bool()))
      val traceValue = Wire(Vec(width, UInt(64)))
      val traceTrap = Wire(Vec(width, Bool()))
      val traceCause = Wire(Vec(width, UInt(64)))
      val traceTval = Wire(Vec(width, UInt(64)))
      val occupancyBits = parameter.pipelineOccupancyBits
      val pipelineOccupancy = Wire(UInt(occupancyBits))
      val pipelineStall = Wire(Bool())
      pipelineOccupancy := counts.map(count => (0.U(occupancyBits) + count)).reduce(_ + _).asBits.bits(occupancyBits - 1, 0).asUInt
      pipelineStall := decodedValid & stalled
      for lane <- 0 until width do
        val packet = retirement(lane)
        tracePc(lane) := packet.instruction.pc
        traceInstruction(lane) := packet.instruction.instruction
        traceFetchTag(lane) := packet.instruction.tag
        traceNextPc(lane) := packet.nextPc
        traceRd(lane) := packet.rd
        traceRdWrite(lane) := packet.rdWrite
        traceValue(lane) := packet.rdWrite.?(packet.value, 0.U(64))
        traceTrap(lane) := packet.instruction.fault
        traceCause(lane) := packet.instruction.cause
        traceTval(lane) := packet.instruction.tval
      if parameter.enableInterrupts then
        when(takeInterrupt) {
          tracePc(0) := resumePc.get
          traceInstruction(0) := 0.U(32)
          traceFetchTag(0) := 0.U(8)
          traceNextPc(0) := csr.io.trapVector
          traceRd(0) := 0.U(5)
          traceRdWrite(0) := false.B
          traceValue(0) := 0.U(64)
          traceTrap(0) := true.B
          traceCause(0) := interruptCause
          traceTval(0) := 0.U(64)
        }
      probe.valid <== traceValid
      probe.count <== traceCount
      probe.issueCount <== traceIssueCount
      probe.order <== traceOrder
      probe.pc <== tracePc.asBits.asUInt
      probe.instruction <== traceInstruction.asBits.asUInt
      probe.fetchTag <== traceFetchTag.asBits.asUInt
      probe.nextPc <== traceNextPc.asBits.asUInt
      probe.rd <== traceRd.asBits.asUInt
      probe.rdWrite <== traceRdWrite.asBits.asUInt
      probe.value <== traceValue.asBits.asUInt
      probe.trap <== traceTrap.asBits.asUInt
      probe.cause <== traceCause.asBits.asUInt
      probe.tval <== traceTval.asBits.asUInt
      probe.pipelineOccupancy <== pipelineOccupancy
      probe.pipelineStall <== pipelineStall
      if parameter.enableVector then
        val traceFpWrite = Wire(Vec(width, Bool()))
        val traceFpValue = Wire(Vec(width, UInt(64)))
        val traceFpFlags = Wire(Vec(width, UInt(5)))
        for lane <- 0 until width do
          val packet = retirement(lane)
          val fpw = packet.fpWrite.getOrElse(false.B)
          traceFpWrite(lane) := fpw
          traceFpValue(lane) := fpw.?(packet.value, 0.U(64))
          traceFpFlags(lane) := packet.fpFlags.getOrElse(0.U(5))
        if parameter.enableInterrupts then
          when(takeInterrupt) {
            traceFpWrite(0) := false.B
            traceFpValue(0) := 0.U(64)
            traceFpFlags(0) := 0.U(5)
          }
        val vview = csr.io.vector.get.view
        probe.priv.get <== csr.io.privilege
        probe.fpWrite.get <== traceFpWrite.asBits.asUInt
        probe.fpValue.get <== traceFpValue.asBits.asUInt
        probe.fpFlags.get <== traceFpFlags.asBits.asUInt
        probe.vecVs.get <== vview.vsState
        probe.vecFs.get <== vview.fsState
        probe.vecVl.get <== (0.B(64 - parameter.vectorVlBits) ## vview.vl.asBits).asUInt
        probe.vecVtype.get <== vview.vtype
        probe.vecVstart.get <== (0.B(64 - parameter.vectorVstartBits) ## vview.vstart.asBits).asUInt
        probe.vecVxrm.get <== vview.vxrm
        probe.vecVxsat.get <== vview.vxsat
        probe.vecFflags.get <== vview.fflags
        probe.dataMemFire.get <== (io.data.request.valid & io.data.request.ready)
        probe.dataMemWrite.get <== io.data.request.bits.write
        probe.dataMemAddr.get <== io.data.request.bits.address
        probe.dataMemMask.get <== io.data.request.bits.mask
        probe.dataMemData.get <== io.data.request.bits.data
        vector.get.io.vrfWriteTrace.foreach { tr =>
          val qDepth = parameter.vectorQueueEntries
          val qIdxBits = parameter.vectorQueueIdBits
          val lanes = parameter.vectorLanes.max(1)
          val addrW = lanes * parameter.vectorLaneAddrBits
          val maskW = lanes * 8
          val dataW = lanes * 64
          val traceHeadTag = RegInit(0.U(qIdxBits))
          val vecRetireClean = retired & retirement(0).vector.get & commitIsVecDisp.get & !retirement(0).instruction.fault & !takeInterrupt
          val vecTraceFlush = redirect | vector.get.io.flush
          when(vecTraceFlush) {
            traceHeadTag := 0.U(qIdxBits)
          }.otherwise {
            when(vecRetireClean) {
              if qDepth > 1 then traceHeadTag := (traceHeadTag + 1.U(qIdxBits)).asBits.bits(qIdxBits - 1, 0).asUInt
            }
          }
          val priFire = tr.writeValid =/= 0.U(lanes)
          val auxFire = tr.auxWriteValid =/= 0.U(lanes)
          val in0Fire = priFire | auxFire
          val in1Fire = priFire & auxFire
          val in0Tag = priFire.?(tr.writeTag, tr.auxWriteTag)
          val in0Valid = priFire.?(tr.writeValid, tr.auxWriteValid)
          val in0Addr = priFire.?(tr.writeAddr, tr.auxWriteAddr)
          val in0Mask = priFire.?(tr.writeMask, tr.auxWriteMask)
          val in0Data = priFire.?(tr.writeData, tr.auxWriteData)
          val in1Tag = tr.auxWriteTag
          val in1Valid = tr.auxWriteValid
          val in1Addr = tr.auxWriteAddr
          val in1Mask = tr.auxWriteMask
          val in1Data = tr.auxWriteData
          val qOcc = Seq.fill(32)(RegInit(false.B))
          val qTag = Reg(Vec(32, UInt(qIdxBits)))
          val qValid = Reg(Vec(32, UInt(lanes)))
          val qAddr = Reg(Vec(32, UInt(addrW)))
          val qMask = Reg(Vec(32, UInt(maskW)))
          val qData = Reg(Vec(32, UInt(dataW)))
          val qT = RegInit(0.U(5))
          val qT1 = (qT + 1.U(5)).asBits.bits(4, 0).asUInt
          val p0Found = Wire(Bool()); p0Found := false.B
          val p0Idx = Wire(UInt(5)); p0Idx := 0.U(5)
          for off <- 31 to 0 by -1 do
            val idx = (qT + off.U(5)).asBits.bits(4, 0).asUInt
            val occ = (0 until 32).map(j => (idx === j.U(5)) & qOcc(j)).reduce(_ | _)
            when(occ & (qTag.ref(idx) === traceHeadTag)) {
              p0Found := true.B
              p0Idx := idx
            }
          val p1Found = Wire(Bool()); p1Found := false.B
          val p1Idx = Wire(UInt(5)); p1Idx := 0.U(5)
          for off <- 31 to 0 by -1 do
            val idx = (qT + off.U(5)).asBits.bits(4, 0).asUInt
            val occ = (0 until 32).map(j => (idx === j.U(5)) & qOcc(j)).reduce(_ | _)
            when(occ & (qTag.ref(idx) === traceHeadTag) & (idx =/= p0Idx)) {
              p1Found := true.B
              p1Idx := idx
            }
          val bypass0 = !p0Found & in0Fire & (in0Tag === traceHeadTag)
          val bypass1FromIn0 = p0Found & !p1Found & in0Fire & (in0Tag === traceHeadTag)
          val bypass1FromIn1 = !p1Found & (bypass0 | (!p0Found & !bypass0)) & in1Fire & (in1Tag === traceHeadTag)
          val push0 = in0Fire & !bypass0 & !bypass1FromIn0
          val push1 = in1Fire & !bypass1FromIn1
          val pushCnt = (push0 & push1).?(2.U(5), (push0 | push1).?(1.U(5), 0.U(5)))
          when(vecTraceFlush) {
            qT := 0.U(5)
            for j <- 0 until 32 do qOcc(j) := false.B
          }.otherwise {
            for j <- 0 until 32 do
              when((p0Found & (p0Idx === j.U(5))) | (p1Found & (p1Idx === j.U(5)))) { qOcc(j) := false.B }
            when(push0) {
              for j <- 0 until 32 do when(qT === j.U(5)) { qOcc(j) := true.B }
              qTag.ref(qT) := in0Tag
              qValid.ref(qT) := in0Valid
              qAddr.ref(qT) := in0Addr
              qMask.ref(qT) := in0Mask
              qData.ref(qT) := in0Data
            }
            when(push1) {
              val t1 = push0.?(qT1, qT)
              for j <- 0 until 32 do when(t1 === j.U(5)) { qOcc(j) := true.B }
              qTag.ref(t1) := in1Tag
              qValid.ref(t1) := in1Valid
              qAddr.ref(t1) := in1Addr
              qMask.ref(t1) := in1Mask
              qData.ref(t1) := in1Data
            }
            qT := (qT + pushCnt).asBits.bits(4, 0).asUInt
          }
          probe.vecVrfWriteValid.get <== p0Found.?(qValid.ref(p0Idx), bypass0.?(in0Valid, 0.U(lanes)))
          probe.vecVrfWriteAddr.get <== p0Found.?(qAddr.ref(p0Idx), in0Addr)
          probe.vecVrfWriteMask.get <== p0Found.?(qMask.ref(p0Idx), in0Mask)
          probe.vecVrfWriteData.get <== p0Found.?(qData.ref(p0Idx), in0Data)
          probe.vecVrfAuxWriteValid.get <== p1Found.?(qValid.ref(p1Idx), bypass1FromIn1.?(in1Valid, bypass1FromIn0.?(in0Valid, 0.U(lanes))))
          probe.vecVrfAuxWriteAddr.get <== p1Found.?(qAddr.ref(p1Idx), bypass1FromIn1.?(in1Addr, in0Addr))
          probe.vecVrfAuxWriteMask.get <== p1Found.?(qMask.ref(p1Idx), bypass1FromIn1.?(in1Mask, in0Mask))
          probe.vecVrfAuxWriteData.get <== p1Found.?(qData.ref(p1Idx), bypass1FromIn1.?(in1Data, in0Data))
        }
  private def buildDestinations(parameter: DitDahA1Parameter, concurrent: Boolean, enableLate: Boolean,
      commitCount: Referable[UInt], commitPackets: Referable[Vec[ResultPacket]],
      memoryCount: Referable[UInt], memoryPackets: Referable[Vec[ResultPacket]],
      memoryLane1Mem: Referable[Bool], memoryLane2Mem: Referable[Bool],
      memoryPending: Referable[Bool], memoryCompletion: Referable[Bool], completion: Referable[ResultPacket],
      lsu: Instance[DitDahA1LsuIO, DitDahA1UnitProbe],
      extraCount: Option[Reg[UInt]], extraPackets: Option[Reg[Vec[ResultPacket]]],
      extraLane1Mem: Referable[Bool], extraLane2Mem: Referable[Bool], extraPending: Option[Reg[Bool]],
      resultCount: Referable[UInt], resultOutPackets: Referable[Vec[ResultPacket]],
      memoryOperation: Referable[Bool], resultLane1Mem: Referable[Bool], resultLane2Mem: Referable[Bool],
      issuedCount: Referable[UInt], issuedPackets: Referable[Vec[IssuedPacket]],
      execute: Instance[DitDahA1ExecuteIO, DitDahA1UnitProbe], execution: Referable[Vec[ResultPacket]],
      execLane0Mul: Referable[Bool], execLane1Mul: Referable[Bool], execLane2Mul: Referable[Bool],
      execLane1Late: Referable[Bool], execLane2Late: Referable[Bool],
      isVector: Referable[Bool], isVsetDirect: Referable[Bool], vsetVal: Referable[UInt],
      robDests: Seq[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])])
      (using Arena, Context, Block, InstanceContext): Seq[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])] =
    val width = parameter.issueWidth
    (0 until width).map { lane =>
      val packet = commitPackets(lane)
      ((lane.U < commitCount) & packet.rdWrite, packet.rd, !packet.instruction.fault, packet.value)
    } ++ (0 until width).map { lane =>
      val packet = memoryPackets(lane)
      val isMemLane = if lane == 0 then !memoryLane1Mem & !memoryLane2Mem else if lane == 1 then memoryLane1Mem else if lane == 2 then memoryLane2Mem else false.B
      val laneReady = (!isMemLane | (if concurrent then !memoryPending | lsu.io.output.valid else !memoryCompletion | (memoryPending & lsu.io.output.valid))) &
        !(isMemLane.?(completion.instruction.fault, packet.instruction.fault))
      val laneVal = isMemLane.?(completion.value, packet.value)
      ((lane.U < memoryCount) & packet.rdWrite, packet.rd, laneReady, laneVal)
    } ++ (if !concurrent then Seq.empty else (0 until width).map { lane =>
      val packet = extraPackets.get(lane)
      val isMemLane = if lane == 0 then !extraLane1Mem & !extraLane2Mem else if lane == 1 then extraLane1Mem else if lane == 2 then extraLane2Mem else false.B
      ((lane.U < extraCount.get) & packet.rdWrite, packet.rd, (!isMemLane | !extraPending.get) & !packet.instruction.fault, packet.value)
    }) ++ (0 until width).map { lane =>
      val packet = resultOutPackets(lane)
      val isMemLane = if lane == 0 then memoryOperation & !resultLane1Mem & !resultLane2Mem else if lane == 1 then resultLane1Mem else if lane == 2 then resultLane2Mem else false.B
      ((lane.U < resultCount) & packet.rdWrite, packet.rd, !isMemLane & !packet.instruction.fault, packet.value)
    } ++ robDests ++ (0 until width).map { lane =>
      val packet = issuedPackets(lane).decoded
      val isExecMulLane = if lane == 0 then execLane0Mul else if lane == 1 then execLane1Mul else if lane == 2 then execLane2Mul else false.B
      val isExecLateLane = if lane == 1 then execLane1Late else if lane == 2 then execLane2Late else false.B
      if lane == 0 && parameter.enableVector then
        val insn = packet.instruction.instruction.asBits
        val isScalarIntRd = isVector & (insn.bits(6, 0) === 0x57.B(7)) & (insn.bits(14, 12) === 2.B(3)) & (insn.bits(31, 26) === 0x10.B(6))
        val rdV = isVector.?(insn.bits(11, 7).asUInt, packet.rd)
        val wrV = (lane.U < issuedCount) & (isVector.?(isVsetDirect | isScalarIntRd, packet.writesRd))
        val rdyV = isVector.?(isVsetDirect,
          execute.io.output.valid & !execution(lane).instruction.fault & !execution(lane).load & !execution(lane).store & !isExecMulLane & !isExecLateLane)
        val valV = isVsetDirect.?(vsetVal, execution(lane).value)
        (wrV, rdV, rdyV, valV)
      else
        ((lane.U < issuedCount) & packet.writesRd, packet.rd,
          execute.io.output.valid & !execution(lane).instruction.fault & !execution(lane).load & !execution(lane).store & !isExecMulLane & !isExecLateLane, execution(lane).value)
    }
  private def updatePipelineState(parameter: DitDahA1Parameter, concurrent: Boolean, enableLate: Boolean,
      width: Int, countBits: Int,
      instructionCount: Reg[UInt], decodedCount: Reg[UInt],
      issuedCount: Reg[UInt], issuedPackets: Reg[Vec[IssuedPacket]],
      resultCount: Reg[UInt], resultPackets: Reg[Vec[ResultPacket]], resultOutPackets: Referable[Vec[ResultPacket]],
      resultMulPending: Option[Reg[Bool]], resultMulLane: Option[Reg[UInt]],
      issLateValid: Option[Reg[Bool]], issLateLane: Option[Reg[UInt]], issLateProd1: Option[Reg[Bool]],
      issLateKind: Option[Reg[UInt]], issLateSrc1: Option[Reg[Bool]], issLateSrc2: Option[Reg[Bool]],
      resLateValid: Option[Reg[Bool]], resLateLane: Option[Reg[UInt]], resLateProd1: Option[Reg[Bool]],
      resLateKind: Option[Reg[UInt]], resLateSrc1: Option[Reg[Bool]], resLateSrc2: Option[Reg[Bool]],
      resLateOp: Option[Reg[UInt]], resLateImm: Option[Reg[UInt]], resLateOp1: Option[Reg[UInt]],
      resLateOp2: Option[Reg[UInt]], resLatePredPc: Option[Reg[UInt]], resLatePredHist: Option[Reg[UInt]],
      issEarlyValid: Option[Reg[Bool]], issEarlyLane: Option[Reg[UInt]], issEarlyAddr: Option[Reg[UInt]],
      memoryCount: Reg[UInt], memoryPackets: Reg[Vec[ResultPacket]], memoryPending: Reg[Bool],
      memorySplitFault: Option[Reg[Bool]],
      extraCount: Option[Reg[UInt]], extraPackets: Option[Reg[Vec[ResultPacket]]], extraPending: Option[Reg[Bool]],
      commitCount: Reg[UInt], commitPackets: Reg[Vec[ResultPacket]],
      issues: Seq[Instance[DitDahA1IssueIO, DitDahA1UnitProbe]],
      lsu: Instance[DitDahA1LsuIO, DitDahA1UnitProbe],
      execution: Referable[Vec[ResultPacket]], completion: Referable[ResultPacket],
      headCompletion: Referable[ResultPacket], tailCompletion: Option[Referable[ResultPacket]],
      retired: Referable[Bool], memoryAdvance: Referable[Bool], laneMemFault: Referable[Bool],
      memoryLane1Mem: Referable[Bool], memoryLane2Mem: Referable[Bool], memoryFault: Referable[Bool],
      extraValid: Referable[Bool], extraLane1Mem: Referable[Bool], extraLane2Mem: Referable[Bool],
      vecCommitConsume: Referable[Bool], vecCommitCount: Referable[UInt], vecCommitResults: Referable[Vec[ResultPacket]], interruptEligible: Referable[Bool],
      resultAdvance: Referable[Bool], appendToExtra: Referable[Bool], memoryOperation: Referable[Bool],
      executed: Referable[Bool], executedCount: Referable[UInt], execDirectFire: Referable[Bool],
      execDirectSimple: Referable[Bool], execDirectCommit: Referable[Bool], execAppendToExtra: Referable[Bool], execSimpleAppend: Referable[Bool],
      execHasMul: Referable[Bool], execLane1Mul: Referable[Bool], execLane2Mul: Referable[Bool],
      lane0Mispred: Referable[Bool], lane1Mispred: Referable[Bool],
      vecEnqueue: Referable[Bool], robScalarEnqueue: Referable[Bool], issued: Referable[Bool], issueCount: Referable[UInt],
      earlyLoadFired: Referable[Bool], earlyLoadLane: Referable[UInt], earlyLoadAddr: Referable[UInt],
      issueL1Late: Referable[Bool], issueL1LateKind: Referable[UInt], issueL1LateSrc1: Referable[Bool], issueL1LateSrc2: Referable[Bool],
      issueL2Late: Referable[Bool], issueL2LateProd1: Referable[Bool], issueL2LateKind: Referable[UInt], issueL2LateSrc1: Referable[Bool], issueL2LateSrc2: Referable[Bool],
      resultValid: Referable[Bool], earlyRedirect: Referable[Bool], lateRedirect: Referable[Bool], redirect: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Unit =
    when(retired) { commitCount := 0.U }
    when(memoryAdvance) {
      when(laneMemFault) {
        commitCount := (if width >= 3 then memoryLane2Mem.?(2.U(countBits), 1.U(countBits)) else 1.U(countBits))
        commitPackets(0) :<= memoryPackets(0)
        if width >= 3 then commitPackets(1) :<= memoryPackets(1)
        memoryCount := 1.U
        memoryPackets(0) :<= completion
        memoryPending := false.B
        memorySplitFault.foreach(_ := true.B)
        if concurrent then { extraCount.get := 0.U; extraPending.get := false.B }
      }.otherwise {
        commitCount := memoryCount
        commitPackets :<= memoryPackets
        commitPackets(0) :<= (memoryLane1Mem | memoryLane2Mem).?(memoryPackets(0), completion)
        if width >= 2 then when(memoryLane1Mem) { commitPackets(1) :<= completion }
        if width >= 3 then when(memoryLane2Mem) { commitPackets(2) :<= completion }
        memoryCount := 0.U
        memorySplitFault.foreach(_ := false.B)
        if concurrent then
          memoryPending := false.B
          when(extraValid & !memoryFault) {
            memoryCount := extraCount.get; memoryPackets :<= extraPackets.get
            memoryPending := extraPending.get
          }
          extraCount.get := 0.U; extraPending.get := false.B
      }
    }
    if parameter.enableVector then
      when(vecCommitConsume) {
        when(interruptEligible) {
          memoryCount := 1.U(countBits)
          memoryPackets(0) :<= vecCommitResults(0)
        }.otherwise {
          commitCount := vecCommitCount
          commitPackets :<= vecCommitResults
        }
      }
    when(resultAdvance) {
      resultCount := 0.U
      resultMulPending.foreach(_ := false.B)
      resLateValid.foreach(_ := false.B)
      if concurrent then
        when(appendToExtra) { extraCount.get := resultCount; extraPackets.get :<= resultOutPackets; extraPending.get := memoryOperation }
          .otherwise { memoryCount := resultCount; memoryPackets :<= resultOutPackets }
      else { memoryCount := resultCount; memoryPackets :<= resultOutPackets }
    }
    when(executed & !robScalarEnqueue) {
      when(execDirectCommit) {
        resultCount := 0.U
        commitCount := executedCount
        commitPackets :<= execution
      }.otherwise {
        when(execDirectFire | execDirectSimple) {
          resultCount := 0.U
          if concurrent then
            when(execDirectFire.?(execAppendToExtra, execSimpleAppend & (!memoryAdvance | laneMemFault))) {
              extraCount.get := executedCount; extraPackets.get :<= execution; extraPending.get := execDirectFire
            }.otherwise { memoryCount := executedCount; memoryPackets :<= execution }
          else { memoryCount := executedCount; memoryPackets :<= execution }
        }.otherwise {
          resultPackets :<= execution; resultCount := executedCount
          resultMulPending.foreach(_ := execHasMul)
          resultMulLane.foreach(_ := execLane2Mul.?(2.U(2), execLane1Mul.?(1.U(2), 0.U(2))))
          if enableLate then
            val keepLate = issLateValid.get & !lane0Mispred & !execution(0).instruction.fault & !(lane1Mispred & (issLateLane.get === 2.U(2)))
            val lp = Wire(new IssuedPacket(parameter))
            lp :<= issuedPackets(1)
            if width >= 3 then when(issLateLane.get === 2.U(2)) { lp :<= issuedPackets(2) }
            resLateValid.get := keepLate
            resLateLane.get := issLateLane.get
            resLateProd1.get := issLateProd1.get
            resLateKind.get := issLateKind.get
            resLateSrc1.get := issLateSrc1.get
            resLateSrc2.get := issLateSrc2.get
            resLateOp.get := lp.decoded.operation
            resLateImm.get := lp.decoded.immediate
            resLateOp1.get := lp.operand1
            resLateOp2.get := lp.operand2
            resLatePredPc.get := lp.decoded.instruction.predictedPc.getOrElse(0.U(64))
            resLatePredHist.get := lp.decoded.instruction.predictedHistory.getOrElse(0.U(20))
        }
      }
      issuedCount := 0.U
      issLateValid.foreach(_ := false.B)
      issEarlyValid.foreach(_ := false.B)
    }
    when((issuedCount =/= 0.U) & !executed) { issEarlyValid.foreach(_ := false.B) }
    if parameter.enableVector then
      when(vecEnqueue | robScalarEnqueue) {
        issuedCount := 0.U
        issLateValid.foreach(_ := false.B)
        issEarlyValid.foreach(_ := false.B)
      }
    when(issued) {
      issuedCount := issueCount
      for lane <- 0 until width do issuedPackets(lane) :<= issues(lane).io.output.bits
      issEarlyValid.foreach(_ := earlyLoadFired & (earlyLoadLane < issueCount))
      issEarlyLane.foreach(_ := earlyLoadLane)
      issEarlyAddr.foreach(_ := earlyLoadAddr)
      if enableLate then
        val takeL1 = (issueCount > 1.U) & issueL1Late
        val takeL2 = if width >= 3 then (issueCount > 2.U) & issueL2Late else false.B
        issLateValid.get := takeL1 | takeL2
        issLateLane.get := takeL2.?(2.U(2), 1.U(2))
        issLateProd1.get := takeL2 & issueL2LateProd1
        issLateKind.get := takeL2.?(issueL2LateKind, issueL1LateKind)
        issLateSrc1.get := takeL2.?(issueL2LateSrc1, issueL1LateSrc1)
        issLateSrc2.get := takeL2.?(issueL2LateSrc2, issueL1LateSrc2)
    }
    when(lsu.io.input.valid & lsu.io.input.ready & !(resultValid.?(appendToExtra, execAppendToExtra))) { memoryPending := true.B }
    when(lsu.io.output.valid & lsu.io.output.ready) {
      if concurrent then
        when(memoryPending) {
          when(!memoryAdvance) {
            when(!memoryLane1Mem & !memoryLane2Mem) { memoryPackets(0) :<= headCompletion }
            if width >= 2 then when(memoryLane1Mem) { memoryPackets(1) :<= headCompletion }
            if width >= 3 then when(memoryLane2Mem) { memoryPackets(2) :<= headCompletion }
            memoryPending := false.B
          }
        }.otherwise {
          when(extraPending.get) {
            when(!extraLane1Mem & !extraLane2Mem) { extraPackets.get(0) :<= tailCompletion.get }
            if width >= 2 then when(extraLane1Mem) { extraPackets.get(1) :<= tailCompletion.get }
            if width >= 3 then when(extraLane2Mem) { extraPackets.get(2) :<= tailCompletion.get }
            extraPending.get := false.B
          }
        }
      else memoryPending := false.B
    }
    when(earlyRedirect) { instructionCount := 0.U; decodedCount := 0.U }
    if enableLate then
      when(lateRedirect) {
        instructionCount := 0.U
        decodedCount := 0.U
        issuedCount := 0.U
        issLateValid.get := false.B
        issEarlyValid.foreach(_ := false.B)
      }
    when(redirect) {
      instructionCount := 0.U
      decodedCount := 0.U
      issuedCount := 0.U
      resultCount := 0.U
      resultMulPending.foreach(_ := false.B)
      issLateValid.foreach(_ := false.B)
      issEarlyValid.foreach(_ := false.B)
      resLateValid.foreach(_ := false.B)
      memoryCount := 0.U
      memorySplitFault.foreach(_ := false.B)
      commitCount := 0.U
      if concurrent then { extraCount.get := 0.U; extraPending.get := false.B; memoryPending := false.B }
    }
  private final case class VectorPipeRegs(
      vecFlushReg: Option[Reg[Bool]],
      vecStoreAllowedReg: Option[Reg[Bool]],
      vecQHead: Option[Reg[UInt]],
      vecQTail: Option[Reg[UInt]],
      vecQCount: Option[Reg[UInt]],
      vecQSerial: Option[Reg[Bool]],
      vecQEntries: Option[Reg[Vec[VecRobEntry]]],
      robIsVec: Option[Reg[Vec[Bool]]],
      robTag: Option[Reg[Vec[UInt]]],
      vecTagNext: Option[Reg[UInt]],
      vecInFlight: Option[Reg[UInt]],
      specValid: Option[Reg[Bool]],
      specVl: Option[Reg[UInt]],
      specVtype: Option[Reg[UInt]],
      commitIsVecDisp: Option[Reg[Bool]],
      memoryIsVecDisp: Option[Reg[Bool]],
      vecQEmpty: Referable[Bool])

  private def computeCommitSafeScalar(parameter: DitDahA1Parameter,
      commitValid: Referable[Bool], commitCount: Referable[UInt], retired: Referable[Bool],
      commitPackets: Referable[Vec[ResultPacket]], commitCsr: Referable[Bool], decoded0: Referable[DecodedPacket])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if !parameter.enableVector then false.B
    else
      val commitPacket = commitPackets(0)
      val upperSafe = (1 until parameter.issueWidth).map { lane =>
        val p = commitPackets(lane)
        (lane.U >= commitCount) | (!p.instruction.fault & !p.load & !p.store & !p.atomic & !p.fpWrite.getOrElse(false.B))
      }.foldLeft[Referable[Bool]](true.B)(_ & _)
      val csrSafe = !commitCsr | !commitPacket.rdWrite | (commitPacket.rd === 0.U(5)) |
        ((!decoded0.usesRs1 | (commitPacket.rd =/= decoded0.rs1)) & (!decoded0.usesRs2 | (commitPacket.rd =/= decoded0.rs2)))
      commitValid & retired & upperSafe & !commitPacket.vector.get &
        !commitPacket.instruction.fault & !commitPacket.load & !commitPacket.store & !commitPacket.atomic &
        !commitPacket.csrWrite & csrSafe & !commitPacket.mret & !commitPacket.sret &
        !commitPacket.wfi & !isWaitReservation(parameter, commitPacket) & !commitPacket.fenceI & !commitPacket.sfenceVma &
        !commitPacket.fpWrite.getOrElse(false.B)

  private def isWaitReservation(parameter: DitDahA1Parameter, packet: Referable[ResultPacket])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
    if !parameter.enableZawrs then false.B
    else
      val enc = packet.instruction.instruction
      (enc === 0x00d00073.U(32)) | (enc === 0x01d00073.U(32))

  private def computeExecDirect(parameter: DitDahA1Parameter, concurrent: Boolean,
      issuedCount: Referable[UInt], execution: Referable[Vec[ResultPacket]],
      resolved: Referable[Bool], mismatch: Referable[Bool], resolved1: Referable[Bool], mismatch1: Referable[Bool],
      isVector: Referable[Bool], execHasMul: Referable[Bool], issLateValid: Option[Reg[Bool]],
      executeOutValid: Referable[Bool], resultValid: Referable[Bool],
      memoryValid: Referable[Bool], memoryAdvance: Referable[Bool], memoryPending: Referable[Bool],
      memoryClear: Referable[Bool], memoryFault: Referable[Bool],
      memoryLane1Mem: Referable[Bool], memoryLane2Mem: Referable[Bool],
      memoryActiveMem: Referable[ResultPacket], completion: Referable[ResultPacket],
      extraValid: Referable[Bool], commitValid: Referable[Bool], retired: Referable[Bool],
      commitPacket: Referable[ResultPacket], vecCommitConsume: Referable[Bool], vecQEmpty: Referable[Bool],
      redirect: Referable[Bool], lateRedirect: Referable[Bool], interruptEligible: Referable[Bool],
      triggersActive: Referable[Bool])
      (using Arena, Context, Block, InstanceContext) =
    val width = parameter.issueWidth
    val commitClear = !commitValid | (retired & !commitPacket.csrWrite)
    val execLane1Mem = if width >= 2 then (issuedCount > 1.U) & !(resolved & mismatch) & !execution(0).instruction.fault & (execution(1).load | execution(1).store) & !execution(1).instruction.fault else false.B
    val execLane2Mem = if width >= 3 then (issuedCount > 2.U) & !(resolved & mismatch) & !(resolved1 & mismatch1) & !execution(0).instruction.fault & !execution(1).instruction.fault & (execution(2).load | execution(2).store) & !execution(2).instruction.fault else false.B
    val execActiveMem = Wire(new ResultPacket(parameter))
    execActiveMem :<= execution(0)
    if width >= 2 then when(execLane1Mem) { execActiveMem :<= execution(1) }
    if width >= 3 then when(execLane2Mem) { execActiveMem :<= execution(2) }
    val execMemOp = ((execution(0).load | execution(0).store) & !execution(0).instruction.fault) | execLane1Mem | execLane2Mem
    val execMemAppend = (memoryActiveMem.load | memoryActiveMem.store) & !memoryActiveMem.atomic &
      (execActiveMem.load | execActiveMem.store) & !execActiveMem.atomic & !execActiveMem.instruction.fault
    val execAppend = if !concurrent then false.B else memoryValid & !extraValid & !memoryFault & !memoryClear & execMemAppend
    val execDirectMem = !resultValid & !execHasMul & !issLateValid.getOrElse(false.B) & executeOutValid & execMemOp & commitClear & !redirect & !lateRedirect &
      !interruptEligible & !triggersActive &
      (if concurrent then ((memoryClear & !extraValid) | execAppend) & !memoryFault
       else !memoryPending & memoryClear)
    val laneMemFault = (memoryLane1Mem | memoryLane2Mem) & completion.instruction.fault
    val execSimpleOk = !execMemOp & !isVector & !execution(0).instruction.fault & !execution(0).csrWrite & !execution(0).fenceI &
      !execution(0).sfenceVma & !execution(0).mret & !execution(0).sret & !execution(0).wfi & !isWaitReservation(parameter, execution(0))
    val execSimpleAppend = if !concurrent then false.B else memoryValid & memoryPending & !extraValid & !memoryFault & !memoryClear & execSimpleOk
    val execDirectSimple = !resultValid & !execHasMul & !issLateValid.getOrElse(false.B) & executeOutValid & execSimpleOk & !redirect & !lateRedirect &
      !interruptEligible & !triggersActive & ((!memoryValid | (memoryAdvance & !extraValid & !laneMemFault & !memoryFault)) | execSimpleAppend)
    val execDirectCommit = if parameter.enableVector then
      execDirectSimple & !memoryValid & !extraValid & !vecCommitConsume & vecQEmpty &
        (!commitValid | (retired & !commitPacket.instruction.fault & !commitPacket.csrWrite))
    else false.B
    (commitClear, execActiveMem, execAppend, execDirectMem, laneMemFault, execSimpleAppend, execDirectSimple, execDirectCommit)

  private def computeVectorOverlap(parameter: DitDahA1Parameter,
      decoded0: Referable[DecodedPacket], csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      vp: VectorPipeRegs, issuedValid: Referable[Bool], issuedCount: Referable[UInt],
      issuedPacket: Referable[IssuedPacket], isVector: Referable[Bool],
      execution0: Referable[ResultPacket], execDirectCommit: Referable[Bool], earlyRedirect: Referable[Bool],
      vecEnqueue: Referable[Bool], robScalarEnqueue: Referable[Bool], vecCanPipeAfter: Referable[Bool],
      vecCommitConsume: Referable[Bool], vecCommitResult: Referable[ResultPacket],
      resultValid: Referable[Bool], memoryValid: Referable[Bool], memorySafeScalar: Referable[Bool], extraValid: Referable[Bool],
      commitValid: Referable[Bool], commitPacket: Referable[ResultPacket], commitSafeScalar: Referable[Bool], retired: Referable[Bool],
      interruptEligible: Referable[Bool], stepping: Referable[Bool], debugging: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[Bool]) =
    if !parameter.enableVector then (false.B, false.B)
    else
      import DitDahA1Isa.*
      val (robDepth, _, robCntBits) = vecRobShape(parameter.vectorQueueEntries)
      val commitIsDirectVset = commitPacket.vector.get & !vp.commitIsVecDisp.get &
        commitPacket.vectorCsrUpdate.get.writeVtypeVl & !commitPacket.instruction.fault
      val commitVecUnsafe = commitValid & !commitSafeScalar & !commitIsDirectVset & (!commitPacket.vector.get | commitPacket.instruction.fault |
        commitPacket.vectorCsrUpdate.get.writeVtypeVl |
        (commitPacket.vectorCsrUpdate.get.writeVstart & (commitPacket.vectorCsrUpdate.get.nextVstart =/= 0.U)) |
        commitPacket.fpWrite.getOrElse(false.B))
      val issEnc = issuedPacket.decoded.instruction.instruction.asBits
      val issCsr = (issEnc.bits(6, 0) === 0x73.B(7)) & (issEnc.bits(13, 12) =/= 0.B(2))
      val issuedSafeScalar = issuedValid & (execDirectCommit | robScalarEnqueue) &
        !execution0.fpWrite.getOrElse(false.B) & !issCsr & !earlyRedirect
      val vectorOverlap = decoded0.vector.get & !decoded0.instruction.fault &
        !resultValid & !(memoryValid & !memorySafeScalar) & !extraValid & !commitVecUnsafe &
        !vp.vecQSerial.get & !interruptEligible & !stepping & !debugging &
        (csr.io.vector.get.view.vstart === 0.U) &
        (!issuedValid | (isVector & vecEnqueue & vecCanPipeAfter) | issuedSafeScalar)
      val decEnc = decoded0.instruction.instruction.asBits
      val decReadOnlyCsr = (decEnc.bits(6, 0) === 0x73.B(7)) &
        ((decEnc.bits(13, 12) === 2.B(2)) | (decEnc.bits(13, 12) === 3.B(2))) & (decEnc.bits(19, 15) === 0.B(5))
      val csrOverlap = decReadOnlyCsr & !decoded0.instruction.fault &
        !issuedValid & !resultValid & !memoryValid & !extraValid & vp.vecQEmpty &
        commitValid & retired & commitPacket.vector.get & !commitPacket.instruction.fault &
        !commitPacket.rdWrite & !commitPacket.fpWrite.getOrElse(false.B) &
        !interruptEligible & !stepping & !debugging
      val decTgtBits = (decoded0.instruction.pc.asBits.bits(1, 0).asUInt + decoded0.immediate.asBits.bits(1, 0).asUInt).asBits
      val decTgtAligned = if parameter.enableC then !decTgtBits.bit(0) else decTgtBits.bits(1, 0) === 0.B(2)
      val decPureAlu = Seq(Lui, Auipc, Addi, Add, AluImmediate, AluRegister, AluWordImmediate, AluWordRegister)
        .map(op => decoded0.operation === op.U(operationBits)).reduce(_ | _)
      val decPureBr = decTgtAligned & Seq(Beq, Branch, Jal)
        .map(op => decoded0.operation === op.U(operationBits)).reduce(_ | _)
      val decRobScalar = (robDepth > 1).B & !decoded0.vector.get & !decoded0.instruction.fault &
        !decoded0.serializing & !decoded0.floating.getOrElse(false.B) & !isMulDecoded(parameter, decoded0) &
        (decPureAlu | decPureBr) &
        !vp.vecQSerial.get & !interruptEligible & !stepping & !debugging &
        !resultValid & !memoryValid & !extraValid & !commitVecUnsafe &
        (csr.io.vector.get.view.vstart === 0.U) &
        (!issuedValid | (isVector & vecEnqueue & vecCanPipeAfter) | issuedSafeScalar)
      val vecLastCleanConsume = (vp.vecQCount.get === 1.U(robCntBits)) & vecCommitConsume & !interruptEligible &
        !vecCommitResult.instruction.fault & !vecCommitResult.rdWrite & !vecCommitResult.fpWrite.getOrElse(false.B) &
        !vecCommitResult.vectorCsrUpdate.get.writeVtypeVl & !issuedValid
      val vecBlockScalar = ((!vp.vecQEmpty & !vecLastCleanConsume) | (issuedValid & isVector)) &
        !decoded0.vector.get & !decRobScalar
      (vectorOverlap | csrOverlap, vecBlockScalar)

  private def allocVectorPipeRegs(parameter: DitDahA1Parameter)
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): VectorPipeRegs =
    val vecFlushReg = Option.when(parameter.enableVector)(RegInit(false.B))
    val vecStoreAllowedReg = Option.when(parameter.enableVector)(RegInit(false.B))
    val qDepth = parameter.vectorQueueEntries
    val vecQIdxBits = parameter.vectorQueueIdBits
    val vecQCntBits = 32 - Integer.numberOfLeadingZeros(qDepth)
    val (robDepth, robIdxBits, robCntBits) = vecRobShape(qDepth)
    val vecQHead = Option.when(parameter.enableVector)(RegInit(0.U(robIdxBits)))
    val vecQTail = Option.when(parameter.enableVector)(RegInit(0.U(robIdxBits)))
    val vecQCount = Option.when(parameter.enableVector)(RegInit(0.U(robCntBits)))
    val vecQSerial = Option.when(parameter.enableVector)(RegInit(false.B))
    val vecQEntries = Option.when(parameter.enableVector)(Reg(Vec(robDepth, new VecRobEntry)))
    val robIsVec = Option.when(parameter.enableVector)(Reg(Vec(robDepth, Bool())))
    val robTag = Option.when(parameter.enableVector)(Reg(Vec(robDepth, UInt(vecQIdxBits))))
    val vecTagNext = Option.when(parameter.enableVector)(RegInit(0.U(vecQIdxBits)))
    val vecInFlight = Option.when(parameter.enableVector)(RegInit(0.U(vecQCntBits)))
    val specValid = Option.when(parameter.enableVector)(RegInit(false.B))
    val specVl = Option.when(parameter.enableVector)(RegInit(0.U(parameter.vectorVlBits)))
    val specVtype = Option.when(parameter.enableVector)(RegInit(0.U(64)))
    val commitIsVecDisp = Option.when(parameter.enableVector)(RegInit(false.B))
    val memoryIsVecDisp = Option.when(parameter.enableVector)(RegInit(false.B))
    val vecQEmpty = vecQCount.map(_ === 0.U(robCntBits)).getOrElse(true.B)
    VectorPipeRegs(vecFlushReg,
      vecStoreAllowedReg, vecQHead, vecQTail, vecQCount, vecQSerial, vecQEntries,
      robIsVec, robTag, vecTagNext, vecInFlight, specValid, specVl, specVtype,
      commitIsVecDisp, memoryIsVecDisp, vecQEmpty)

  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateBackend()
    val io = summon[Interface[DitDahA1BackendIO]]
    val probe = summon[ProbeInterface[DitDahA1Probe]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    val icCap = 2 * width
    val icBits = 32 - Integer.numberOfLeadingZeros(icCap)
    val instructionCount = RegInit(0.U(icBits))
    val instructionPackets = Reg(Vec(icCap, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    val decodedCount = RegInit(0.U(countBits))
    val decodedValid = decodedCount =/= 0.U
    val decodedPackets = Reg(Vec(width, new DecodedPacket(parameter)))
    val issuedCount = RegInit(0.U(countBits))
    val issuedValid = issuedCount =/= 0.U
    val issuedPackets = Reg(Vec(width, new IssuedPacket(parameter)))
    val issuedPacket = issuedPackets(0)
    val resultCount = RegInit(0.U(countBits))
    val resultValid = resultCount =/= 0.U
    val resultPackets = Reg(Vec(width, new ResultPacket(parameter)))
    val resultPacket = resultPackets(0)
    val memoryCount = RegInit(0.U(countBits))
    val memoryValid = memoryCount =/= 0.U
    val memoryPackets = Reg(Vec(width, new ResultPacket(parameter)))
    val memoryPacket = memoryPackets(0)
    val commitCount = RegInit(0.U(countBits))
    val commitValid = commitCount =/= 0.U
    val commitPackets = Reg(Vec(width, new ResultPacket(parameter)))
    val commitPacket = commitPackets(0)
    def csrInstruction(instruction: Referable[UInt]): Referable[Bool] =
      val encoding = instruction.asBits
      (encoding.bits(6, 0) === 0x73.B(7)) & (encoding.bits(13, 12) =/= 0.B(2))
    val commitCsr = commitValid & csrInstruction(commitPacket.instruction.instruction)
    val csrInFlight = (issuedValid & csrInstruction(issuedPacket.decoded.instruction.instruction)) |
      (resultValid & csrInstruction(resultPacket.instruction.instruction)) |
      (memoryValid & csrInstruction(memoryPacket.instruction.instruction)) | commitCsr
    val memoryPending = RegInit(false.B)
    val concurrent = parameter.loadQueueEntries == 2
    val extraCount = Option.when(concurrent)(RegInit(0.U(countBits)))
    val extraPackets = Option.when(concurrent)(Reg(Vec(width, new ResultPacket(parameter))))
    val extraPending = Option.when(concurrent)(RegInit(false.B))
    val extraValid = extraCount.map(_ =/= 0.U).getOrElse(false.B)
    val executePending = Option.when(parameter.enableM || parameter.floatingPointBits != 0)(RegInit(false.B))
    val resultMulPending = Option.when(parameter.enableM)(RegInit(false.B))
    val resultMulLane = Option.when(parameter.enableM && width >= 2)(RegInit(0.U(2)))
    val enableLate = (width >= 2) && !parameter.enableC
    val issLateValid = Option.when(enableLate)(RegInit(false.B))
    val issLateLane = Option.when(enableLate)(Reg(UInt(2)))
    val issLateProd1 = Option.when(enableLate)(Reg(Bool()))
    val issLateKind = Option.when(enableLate)(Reg(UInt(2)))
    val issLateSrc1 = Option.when(enableLate)(Reg(Bool()))
    val issLateSrc2 = Option.when(enableLate)(Reg(Bool()))
    val resLateValid = Option.when(enableLate)(RegInit(false.B))
    val resLateLane = Option.when(enableLate)(Reg(UInt(2)))
    val resLateProd1 = Option.when(enableLate)(Reg(Bool()))
    val resLateKind = Option.when(enableLate)(Reg(UInt(2)))
    val resLateSrc1 = Option.when(enableLate)(Reg(Bool()))
    val resLateSrc2 = Option.when(enableLate)(Reg(Bool()))
    val resLateOp = Option.when(enableLate)(Reg(UInt(DitDahA1Isa.operationBits)))
    val resLateImm = Option.when(enableLate)(Reg(UInt(64)))
    val resLateOp1 = Option.when(enableLate)(Reg(UInt(64)))
    val resLateOp2 = Option.when(enableLate)(Reg(UInt(64)))
    val resLatePredPc = Option.when(enableLate)(Reg(UInt(64)))
    val resLatePredHist = Option.when(enableLate)(Reg(UInt(20)))
    val issEarlyValid = Option.when(parameter.enableEarlyLoad)(RegInit(false.B))
    val issEarlyLane = Option.when(parameter.enableEarlyLoad)(Reg(UInt(2)))
    val issEarlyAddr = Option.when(parameter.enableEarlyLoad)(Reg(UInt(16)))
    val resumePc = Option.when(parameter.enableInterrupts || parameter.enableJtag)(RegInit(parameter.resetVector.U(64)))
    val bootLatched = Option.when(parameter.enableExternalResetVector)(RegInit(false.B))
    val bootedOk = bootLatched.getOrElse(true.B)
    bootLatched.foreach { b =>
      when(!b) {
        b := true.B
        resumePc.foreach(_ := io.resetVector.get)
      }
    }
    val debugBreakPending = Option.when(parameter.enableJtag)(RegInit(false.B))
    val debugTriggerPending = Option.when(parameter.enableJtag && parameter.triggerCount > 0)(RegInit(false.B))
    val stepIssued = Option.when(parameter.enableJtag)(RegInit(false.B))
    val sleep = Option.when(parameter.enableInterrupts)(RegInit(false.B))
    val sleeping = if parameter.enableInterrupts then sleep.get else false.B
    val decode = DitDahA1Decode.instantiate(parameter)
    val decodes = decode +: Seq.fill(width - 1)(DitDahA1Decode.instantiate(parameter))
    val issue = DitDahA1Issue.instantiate(parameter)
    val issues = issue +: Seq.fill(width - 1)(DitDahA1Issue.instantiate(parameter))
    val execute = DitDahA1Execute.instantiate(parameter)
    val mulDiv = Option.when(parameter.enableM)(DitDahA1MulDiv.instantiate(parameter))
    val fpu = Option.when(parameter.floatingPointBits != 0)(DitDahA1Fpu.instantiate(parameter))
    val vector = Option.when(parameter.enableVector)(DitDahA1VectorTop.instantiate(parameter))
    val vp = allocVectorPipeRegs(parameter)
    val vecQEmpty = vp.vecQEmpty
    val vectorIdle = vector.map(v => v.io.idle & vecQEmpty & !vp.vecFlushReg.get).getOrElse(true.B)
    val commit = DitDahA1Commit.instantiate(parameter)
    val gpr = DitDahA1Gpr.instantiate(parameter)
    val csr = DitDahA1Csr.instantiate(parameter)
    val lsu = DitDahA1Lsu.instantiate(parameter)
    val triggers = Option.when(parameter.triggerCount > 0)(DitDahA1Triggers.instantiate(parameter))
    val trigChecked = Option.when(parameter.triggerCount > 0)(RegInit(false.B))
    val trigFireReg = Option.when(parameter.triggerCount > 0)(RegInit(false.B))
    val trigDebugReg = Option.when(parameter.triggerCount > 0)(RegInit(false.B))
    val trigTvalReg = Option.when(parameter.triggerCount > 0)(RegInit(0.U(64)))
    val trigMaskReg = Option.when(parameter.triggerCount > 0)(RegInit(0.U(parameter.triggerCount)))
    val trigGvaReg = Option.when(parameter.triggerCount > 0 && parameter.enableHypervisorMode)(RegInit(false.B))
    val debugging = csr.io.debug.map(_.mode).getOrElse(false.B)
    val stepping = csr.io.debug.map(_.step).getOrElse(false.B)
    val stepAllowIrq = csr.io.debug.map(_.stepie).getOrElse(false.B)
    val haltReq = io.debug.map(_.haltReq).getOrElse(false.B)
    val traceStall = io.hwTrace.map(_.stall).getOrElse(false.B)
    val stopDispatch = if parameter.enableJtag then !debugging & (haltReq | debugBreakPending.get | debugTriggerPending.getOrElse(false.B) | stepIssued.get) else false.B
    val enterDebug = if parameter.enableJtag then bootedOk & stopDispatch & !issuedValid & !resultValid & !memoryValid &
      !commitValid & !extraValid & !executePending.getOrElse(false.B) & !resultMulPending.getOrElse(false.B) &
      !issLateValid.getOrElse(false.B) & !resLateValid.getOrElse(false.B) & lsu.io.idle.get & vectorIdle else false.B
    io.idle.foreach(_ := (instructionCount === 0.U) & !decodedValid & !issuedValid & !resultValid &
      !memoryValid & !commitValid & !extraValid & !executePending.getOrElse(false.B) & !resultMulPending.getOrElse(false.B) &
      !issLateValid.getOrElse(false.B) & !resLateValid.getOrElse(false.B) & vectorIdle & !sleeping & !stopDispatch)
    io.debug.foreach(_.mode := debugging)
    execute.io.debugMode.foreach(_ := debugging)
    lsu.io.debugMode.foreach(_ := debugging)
    connectExecuteAndLsu(parameter, io, execute, csr, lsu, gpr, mulDiv, fpu, vector, issuedPacket, commitCsr, commitPacket)
    val (triggersActive, trigHold, resultTrigFire, postTriggerDebug, icountFlush) =
      DitDahA1BackendDebug.connectTriggers(parameter, io, csr, triggers, debugging, resultValid, resultPacket,
        trigChecked, trigFireReg)
    // Completed data operations keep ownership until their architectural event.
    val interruptEligible = if parameter.enableInterrupts then
      csr.io.interruptPending.get & !debugging & (!stepping | stepAllowIrq) & !stopDispatch
    else false.B
    val resultLane1Mem = if width >= 2 then (resultCount > 1.U) & !resultPacket.instruction.fault & (resultPackets(1).load | resultPackets(1).store) & !resultPackets(1).instruction.fault else false.B
    val resultLane2Mem = if width >= 3 then (resultCount > 2.U) & !resultPacket.instruction.fault & !resultPackets(1).instruction.fault & (resultPackets(2).load | resultPackets(2).store) & !resultPackets(2).instruction.fault else false.B
    val memoryLane1Mem = if width >= 2 then (memoryCount > 1.U) & (memoryPackets(1).load | memoryPackets(1).store) else false.B
    val memoryLane2Mem = if width >= 3 then (memoryCount > 2.U) & (memoryPackets(2).load | memoryPackets(2).store) else false.B
    val extraLane1Mem = if concurrent && width >= 2 then (extraCount.get > 1.U) & (extraPackets.get(1).load | extraPackets.get(1).store) else false.B
    val extraLane2Mem = if concurrent && width >= 3 then (extraCount.get > 2.U) & (extraPackets.get(2).load | extraPackets.get(2).store) else false.B
    val commitLane1Mem = if width >= 2 then (commitCount > 1.U) & (commitPackets(1).load | commitPackets(1).store) & !commitPackets(1).instruction.fault else false.B
    val commitLane2Mem = if width >= 3 then (commitCount > 2.U) & (commitPackets(2).load | commitPackets(2).store) & !commitPackets(2).instruction.fault else false.B
    val memorySplitFault = Option.when(!concurrent && width >= 2)(RegInit(false.B))
    // Vectors issue alone in lane 0 and can write the VRF or memory before retirement.
    val vecInPipe = if parameter.enableVector then
      (resultValid & resultPacket.vector.get) | (memoryValid & memoryPacket.vector.get) |
        (if concurrent then extraValid & extraPackets.get(0).vector.get else false.B) |
        (commitValid & commitPacket.vector.get)
    else false.B
    val takeInterrupt = interruptEligible & !traceStall & !memoryPending & vectorIdle & !vecInPipe &
      (if concurrent then !extraValid & !(memoryValid & (memoryPacket.load | memoryPacket.store | memoryLane1Mem | memoryLane2Mem))
       else !memorySplitFault.getOrElse(false.B)) &
      !(commitValid & (commitPacket.load | commitPacket.store | commitLane1Mem | commitLane2Mem | commitPacket.instruction.fault))
    val interruptCause = if parameter.enableInterrupts then csr.io.interruptCause.get else 0.U(64)
    val (retire, retired, retireCount, retirement, breakpoint, triggerFireCommit, debugTriggerBreak, debugBreak, debugReturn, floatingOperands) =
      connectCommitStage(parameter, commit, csr, lsu, commitCount, commitValid, commitPackets, commitCsr,
        decodedPackets(0), takeInterrupt, debugging, stepping, stopDispatch, enterDebug, haltReq,
        traceStall, postTriggerDebug, resumePc, debugBreakPending, debugTriggerPending, stepIssued)
    triggers.foreach { t =>
      val finalTrap = takeInterrupt | (retired & retire.bits.instruction.fault & !debugging & !debugBreak & !debugTriggerBreak)
      val finalTrapCause = takeInterrupt.?(interruptCause, retire.bits.instruction.cause)
      t.io.commitTriggerFire := triggerFireCommit
      t.io.commitTriggerMask := retire.bits.triggerMask.get
      t.io.commitRetire := retired & !debugging & !retire.bits.instruction.fault & !takeInterrupt
      t.io.commitTrap := finalTrap
      t.io.commitTrapCause := finalTrapCause
    }
    val enterWfi = retired & retire.bits.wfi & !retire.bits.instruction.fault & !debugging & !stepping
    val retryStore = if parameter.enableVector && parameter.enableMisaligned then
      retrySplitStore(csr, retire.bits, retired, issuedPacket, takeInterrupt, enterDebug)
    else false.B
    val (pmpUpdate, translationUpdate) = connectTranslationMaintenance(parameter, io, retire, retired)
    val redirect = takeInterrupt | (retired & (retire.bits.instruction.fault | retire.bits.mret | retire.bits.sret |
      pmpUpdate | translationUpdate | retire.bits.fenceI)) | enterWfi | enterDebug | icountFlush |
      (parameter.enableJtag.B & postTriggerDebug)
    if parameter.iCacheBytes != 0 || parameter.wideUncachedFetch then io.invalidate.get := retired & (retire.bits.fenceI | pmpUpdate | translationUpdate)
    val commitReady = !commitValid | retired
    val resultActiveMem = Wire(new ResultPacket(parameter))
    resultActiveMem :<= resultPacket
    if width >= 2 then when(resultLane1Mem) { resultActiveMem :<= resultPackets(1) }
    if width >= 3 then when(resultLane2Mem) { resultActiveMem :<= resultPackets(2) }
    val (lateProdVal, lateAluVal, lateBrTaken, lateBrMispred, lateBrNextPc, lateBrPc) = if enableLate then
      val prod = if width >= 3 then resLateProd1.get.?(resultPackets(1).value, resultPackets(0).value) else resultPackets(0).value
      val inA = resLateSrc1.get.?(prod, resLateOp1.get)
      val inB = resLateSrc2.get.?(prod, resLateOp2.get)
      val lp = Wire(new ResultPacket(parameter))
      lp :<= resultPackets(1)
      if width >= 3 then when(resLateLane.get === 2.U(2)) { lp :<= resultPackets(2) }
      val (av, bt, bm, bnpc) = DitDahA1Alu.lateEval(parameter, resLateOp.get, lp.instruction.instruction,
        lp.instruction.pc, lp.instruction.length, resLateImm.get, inA, inB, lp.instruction.predictedTaken, resLatePredPc.get)
      when(resLateValid.get & (resLateKind.get === 2.U(2))) { resultActiveMem.storeData := prod }
      (prod, av, bt, bm, bnpc, lp.instruction.pc)
    else (0.U(64), 0.U(64), false.B, false.B, 0.U(64), 0.U(64))
    val memoryActiveMem = Wire(new ResultPacket(parameter))
    memoryActiveMem :<= memoryPacket
    if width >= 2 then when(memoryLane1Mem) { memoryActiveMem :<= memoryPackets(1) }
    if width >= 3 then when(memoryLane2Mem) { memoryActiveMem :<= memoryPackets(2) }
    val memoryOperation = (resultActiveMem.load | resultActiveMem.store) & !resultActiveMem.instruction.fault & !resultTrigFire
    val memoryCompletion = (memoryActiveMem.load | memoryActiveMem.store) & !memoryActiveMem.instruction.fault
    val completion = Wire(new ResultPacket(parameter))
    completion :<= memoryActiveMem
    def completedMemory(original: Referable[ResultPacket]): Referable[ResultPacket] =
      val target = Wire(new ResultPacket(parameter))
      val completed = lsu.io.output.bits
      target :<= original
      target.value := completed.value
      target.address := completed.address
      target.instruction.fault := completed.instruction.fault
      target.instruction.cause := completed.instruction.cause
      target.instruction.tval := completed.instruction.tval
      target.instruction.guestValue.foreach(_ := completed.instruction.guestValue.get)
      target.instruction.implicitRead.foreach(_ := completed.instruction.implicitRead.get)
      target.instruction.gva.foreach(_ := completed.instruction.gva.get)
      target
    val headCompletion = if concurrent then completedMemory(memoryActiveMem) else lsu.io.output.bits
    val tailCompletion = extraPackets.map { packets =>
      val orig = Wire(new ResultPacket(parameter))
      orig :<= packets(0)
      if width >= 2 then when(extraLane1Mem) { orig :<= packets(1) }
      if width >= 3 then when(extraLane2Mem) { orig :<= packets(2) }
      completedMemory(orig)
    }
    when(memoryPending & (if concurrent then lsu.io.output.valid else true.B)) { completion :<= headCompletion }
    val memoryFault = memoryValid & (memoryPacket.instruction.fault | completion.instruction.fault)
    val memoryFaultReg = memoryValid & (memoryPacket.instruction.fault |
      (if width >= 2 then memoryLane1Mem & memoryPackets(1).instruction.fault else false.B) |
      (if width >= 3 then memoryLane2Mem & memoryPackets(2).instruction.fault else false.B))
    val memoryClear = !memoryValid | (!memoryPending & commitReady & !extraValid & !memoryFaultReg &
      !memoryPacket.csrWrite & !memoryPacket.mret & !memoryPacket.sret & !memoryPacket.wfi & !isWaitReservation(parameter, memoryPacket) & !memoryPacket.fenceI & !memoryPacket.sfenceVma)
    val memorySlotReady = !memoryValid | (!memoryPending & commitReady & !extraValid & !memoryFaultReg)
    val tailReceiving = extraPending.getOrElse(false.B) & !memoryPending & lsu.io.output.valid
    val memoryReady = if concurrent then !memoryPending | lsu.io.output.valid else !memoryCompletion | (memoryPending & lsu.io.output.valid)
    val memoryAdvance = memoryValid & memoryReady & commitReady & !redirect &
      (if concurrent then !tailReceiving & (!memoryFault | !extraPending.get) else true.B)
    val nonMemoryAppend = !memoryOperation & !resultTrigFire & !(resLateValid.getOrElse(false.B) & (resLateKind.getOrElse(0.U(2)) =/= 0.U(2))) & !resultPacket.csrWrite & !resultPacket.mret & !resultPacket.sret &
      !resultPacket.fenceI & !resultPacket.sfenceVma & !resultPacket.wfi & !isWaitReservation(parameter, resultPacket) & !resultPacket.instruction.fault
    val memAppend = (memoryActiveMem.load | memoryActiveMem.store) & !memoryActiveMem.atomic &
      (resultActiveMem.load | resultActiveMem.store) & !resultActiveMem.atomic & !resultActiveMem.instruction.fault & !resultTrigFire
    val append = if !concurrent then false.B else memoryValid & !extraValid & !memoryFault & !memoryClear &
      (memAppend | (memoryPending & nonMemoryAppend))
    val resultLsuValid = Wire(Bool())
    val resultAdvance = resultValid & !trigHold & (memorySlotReady | append) &
      (!memoryOperation | (resultLsuValid & lsu.io.input.ready)) & !redirect &
      (if concurrent then !interruptEligible | !memoryOperation else true.B)
    val lateBrActive = if enableLate then resultValid & resLateValid.get & (resLateKind.get === 1.U(2)) else false.B
    val lateRedirect = if enableLate then resultAdvance & lateBrActive & lateBrMispred else false.B
    def isMulDecoded(d: Referable[DecodedPacket]): Referable[Bool] = DitDahA1Backend.isMulDecoded(parameter, d)
    val floating = issuedPacket.decoded.floating.getOrElse(false.B)
    val vecFlag = issuedPacket.decoded.vector.getOrElse(false.B)
    val arithmetic = issuedPacket.decoded.operation === DitDahA1Isa.Arithmetic.U(DitDahA1Isa.operationBits)
    val issuedFn2 = if parameter.enableC then issuedPacket.decoded.functionCode.get.asBits.bit(2) else issuedPacket.decoded.instruction.instruction.asBits.bit(14)
    val isDiv = parameter.enableM.B & arithmetic & !floating & !vecFlag & !issuedPacket.decoded.instruction.fault & issuedFn2
    val isFloating = floating & arithmetic & !execute.io.output.bits.instruction.fault
    val isVector = vecFlag & !execute.io.output.bits.instruction.fault
    val longOperation = isDiv | isFloating
    val longReady = (isDiv & !resultMulPending.getOrElse(false.B) & mulDiv.map(_.io.output.valid).getOrElse(false.B)) |
      (isFloating & fpu.map(_.io.output.valid).getOrElse(false.B))
    val robScalarCanEnqueueWire = Wire(Bool()); robScalarCanEnqueueWire := false.B
    execute.io.input.valid := issuedValid & !isVector & (!longOperation | (executePending.getOrElse(false.B) & longReady)) & !redirect & !lateRedirect
    execute.io.output.ready := (if parameter.enableVector then vecQEmpty.?(!resultValid | resultAdvance, robScalarCanEnqueueWire) else (!resultValid | resultAdvance)) & !redirect
    val executed = execute.io.output.valid & execute.io.output.ready
    val execution = Wire(Vec(width, new ResultPacket(parameter)))
    execution(0) :<= execute.io.output.bits
    mulDiv.foreach { resource => when(isDiv) { execution(0).value := resource.io.output.bits } }
    fpu.foreach { resource => when(isFloating) { execution(0).value := resource.io.output.bits.value; execution(0).fpFlags.get := resource.io.output.bits.flags } }
    val commitSafeScalar = computeCommitSafeScalar(parameter, commitValid, commitCount, retired, commitPackets, commitCsr, decodedPackets(0))
    val memorySafeScalar = if parameter.enableVector then
      val upperMemSafe = (1 until width).map { lane =>
        val p = memoryPackets(lane)
        (lane.U >= memoryCount) | (!p.instruction.fault & !p.load & !p.store & !p.atomic & !p.fpWrite.getOrElse(false.B))
      }.foldLeft[Referable[Bool]](true.B)(_ & _)
      memoryValid & memoryAdvance & !memoryPending & !memoryFaultReg & upperMemSafe & !memoryPacket.vector.get &
        !memoryPacket.instruction.fault & !memoryPacket.load & !memoryPacket.store & !memoryPacket.atomic &
        !memoryPacket.csrWrite & !memoryPacket.mret & !memoryPacket.sret & !memoryPacket.wfi & !isWaitReservation(parameter, memoryPacket) &
        !memoryPacket.fenceI & !memoryPacket.sfenceVma & !memoryPacket.fpWrite.getOrElse(false.B)
    else false.B
    val lane1AddImm = Wire(UInt(64)); lane1AddImm := 0.U(64)
    val lane2AddImm = Wire(UInt(64)); lane2AddImm := 0.U(64)
    for lane <- 1 until width do
      val (addImmL, _, _) = DitDahA1Alu.result(parameter, issuedPackets(lane), execution(lane))
      if lane == 1 then lane1AddImm := addImmL
      if lane == 2 then lane2AddImm := addImmL
    val control = Seq(DitDahA1Isa.Beq, DitDahA1Isa.Branch, DitDahA1Isa.Jal, DitDahA1Isa.Jalr)
      .map(op => issuedPacket.decoded.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
    val execLane1Late = if enableLate then issLateValid.get & (issLateLane.get === 1.U(2)) else false.B
    val execLane2Late = if enableLate && width >= 3 then issLateValid.get & (issLateLane.get === 2.U(2)) else false.B
    val resolved = control & !execution(0).instruction.fault
    val predictedOffset = if parameter.enableBranchPrediction then issuedPacket.decoded.instruction.predictedTaken
      .?(issuedPacket.decoded.immediate, issuedPacket.decoded.instruction.length) else issuedPacket.decoded.instruction.length
    val predictedPc = if parameter.branchPredictorEntries != 0 then
      issuedPacket.decoded.instruction.predictedTaken.?(issuedPacket.decoded.instruction.predictedPc.get,
        (issuedPacket.decoded.instruction.pc + issuedPacket.decoded.instruction.length).asBits.bits(63, 0).asUInt)
      else (issuedPacket.decoded.instruction.pc + predictedOffset).asBits.bits(63, 0).asUInt
    val conditional = (issuedPacket.decoded.operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
      (issuedPacket.decoded.operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits))
    val mismatch = conditional.?(execute.io.conditionalRedirect, execute.io.jumpTarget =/= predictedPc)
    val (rawResolved1, mismatch1, conditional1, taken1, nextPc1, branchPc1) = if width >= 2 then
      DitDahA1Alu.lane1ControlAndMemory(parameter, issuedCount > 1.U, issuedPackets(1), execution(1), lane1AddImm)
    else (false.B, false.B, false.B, false.B, 0.U(64), 0.U(64))
    val (rawResolved2, mismatch2, conditional2, taken2, nextPc2, branchPc2) = if width >= 3 then
      DitDahA1Alu.lane1ControlAndMemory(parameter, issuedCount > 2.U, issuedPackets(2), execution(2), lane2AddImm)
    else (false.B, false.B, false.B, false.B, 0.U(64), 0.U(64))
    val resolved1 = rawResolved1 & !execLane1Late
    val resolved2 = rawResolved2 & !execLane2Late
    val lane0MispredRaw = resolved & mismatch
    val lane1MispredRaw = !lane0MispredRaw & !execution(0).instruction.fault & resolved1 & mismatch1
    val execCountRaw = lane0MispredRaw.?(1.U(countBits), if width >= 2 then lane1MispredRaw.?(2.U(countBits), issuedCount) else issuedCount)
    val (vecEnqueue, vecCanPipeAfter, vecCommitConsume, vecCommitCount, vecCommitResults,
      robScalarCanEnqueue, robScalarEnqueue, isVsetDirect, vsetVal, robDests) =
      connectVector(parameter, vector, vp,
        csr, execute, execution, issuedValid, issuedCount, execCountRaw, issuedPacket, isVector, retryStore,
        resultValid, memoryValid, commitValid, commitPacket, commitSafeScalar, retired, extraValid,
        redirect, lateRedirect, interruptEligible, stepping, debugging, triggersActive)
    robScalarCanEnqueueWire := robScalarCanEnqueue
    val lane0Mispred = executed & lane0MispredRaw
    val lane1Mispred = executed & lane1MispredRaw
    val lane2Mispred = executed & !lane0Mispred & !lane1Mispred & !execution(0).instruction.fault & resolved2 & mismatch2
    val earlyRedirect = lane0Mispred | lane1Mispred | lane2Mispred
    applyEarlyLoadEx(parameter, io, issEarlyValid, issEarlyLane, issEarlyAddr, execution, (resolved & mismatch) | execution(0).instruction.fault, !(resolved & mismatch) & !execution(0).instruction.fault & resolved1 & mismatch1)
    val execLane0Mul = isMulDecoded(issuedPacket.decoded)
    val execLane1Mul = if width >= 2 then (issuedCount > 1.U) & !(resolved & mismatch) & !execution(0).instruction.fault & isMulDecoded(issuedPackets(1).decoded) else false.B
    val execLane2Mul = if width >= 3 then (issuedCount > 2.U) & !(resolved & mismatch) & !(resolved1 & mismatch1) & !execution(0).instruction.fault & isMulDecoded(issuedPackets(2).decoded) else false.B
    val execHasMul = execLane0Mul | execLane1Mul | execLane2Mul
    connectFpuAndMulDiv(parameter, fpu, mulDiv, csr, execute, issuedValid, issuedPackets,
      isFloating, isDiv, executePending, resultMulPending, executed, execHasMul,
      execLane1Mul, execLane2Mul, resultAdvance, redirect, lateRedirect)
    val resultOutPackets = Wire(Vec(width, new ResultPacket(parameter)))
    for lane <- 0 until width do
      resultOutPackets(lane) :<= resultPackets(lane)
      mulDiv.foreach { resource =>
        val isThisMul = resultMulPending.get & (if width >= 2 then resultMulLane.get === lane.U(2) else (lane == 0).B)
        when(isThisMul) { resultOutPackets(lane).value := resource.io.output.bits }
      }
      if enableLate && (lane == 1 || lane == 2) then
        val isThisLate = resLateValid.get & (resLateLane.get === lane.U(2))
        when(isThisLate & (resLateKind.get === 0.U(2))) { resultOutPackets(lane).value := lateAluVal }
        when(isThisLate & (resLateKind.get === 1.U(2))) {
          resultOutPackets(lane).nextPc := lateBrNextPc
          resultOutPackets(lane).branchTaken.foreach(_ := lateBrTaken)
        }
        when(isThisLate & (resLateKind.get === 2.U(2))) { resultOutPackets(lane).storeData := lateProdVal }
    DitDahA1BackendDebug.applyTriggerResult(parameter, resultValid, resultTrigFire,
      trigDebugReg, trigTvalReg, trigMaskReg, trigGvaReg, resultOutPackets(0))
    DitDahA1BackendDebug.updateTriggerPipe(triggers, resultValid, trigHold,
      trigChecked, trigFireReg, trigDebugReg, trigTvalReg, trigMaskReg, trigGvaReg,
      resultAdvance, redirect, lateRedirect)
    connectPredictionUpdate(parameter, io, redirect, resultAdvance, lateBrActive,
      lateBrPc, lateBrNextPc, lateBrTaken, lateBrMispred, resLatePredHist,
      executed, issuedPackets, execution(0), resolved, conditional, mismatch,
      resolved1, conditional1, mismatch1, taken1, nextPc1, branchPc1,
      resolved2, conditional2, mismatch2, taken2, nextPc2, branchPc2)
    val flushYounger = redirect | lateRedirect | earlyRedirect
    val destinations = buildDestinations(parameter, concurrent, enableLate,
      commitCount, commitPackets, memoryCount, memoryPackets, memoryLane1Mem, memoryLane2Mem,
      memoryPending, memoryCompletion, completion, lsu,
      extraCount, extraPackets, extraLane1Mem, extraLane2Mem, extraPending,
      resultCount, resultOutPackets, memoryOperation, resultLane1Mem, resultLane2Mem,
      issuedCount, issuedPackets, execute, execution,
      execLane0Mul, execLane1Mul, execLane2Mul, execLane1Late, execLane2Late,
      isVector, isVsetDirect, vsetVal, robDests)
    val (commitClear, execActiveMem, execAppend, execDirectMem, laneMemFault, execSimpleAppend, execDirectSimple, execDirectCommit) =
      computeExecDirect(parameter, concurrent, issuedCount, execution, resolved, mismatch, resolved1, mismatch1,
        isVector, execHasMul, issLateValid, execute.io.output.valid, resultValid,
        memoryValid, memoryAdvance, memoryPending, memoryClear, memoryFault,
        memoryLane1Mem, memoryLane2Mem, memoryActiveMem, completion,
        extraValid, commitValid, retired, commitPacket, vecCommitConsume, vecQEmpty,
        redirect, lateRedirect, interruptEligible, triggersActive)
    val older = issuedValid | resultValid | memoryValid | commitValid | !vecQEmpty
    val independentFma = computeIndependentFma(parameter, decodedPackets(0), extraValid, memoryPending,
      issuedCount, issuedPacket, resultCount, resultPacket, memoryCount, memoryPacket, commitCount, commitPacket)
    // Back-to-back vector ops with stable VL and vstart stream into the vector queue.
    val (vectorOverlap, vecBlockScalar) = computeVectorOverlap(parameter, decodedPackets(0), csr, vp,
      issuedValid, issuedCount, issuedPacket, isVector, execution(0), execDirectCommit, earlyRedirect,
      vecEnqueue, robScalarEnqueue, vecCanPipeAfter, vecCommitConsume, vecCommitResults(0),
      resultValid, memoryValid, memorySafeScalar, extraValid, commitValid, commitPacket, commitSafeScalar, retired,
      interruptEligible, stepping, debugging)
    val allowSerialOverlap = independentFma | vectorOverlap
    val csrBlocked = csrInFlight & !(vectorOverlap & commitSafeScalar & !issuedValid & !resultValid & !memoryValid)
    val executionAvailable = !executePending.getOrElse(false.B) | (executed & allowSerialOverlap)
    val available = (!issuedValid | executed | vecEnqueue) & !vecBlockScalar & !csrBlocked & executionAvailable & !flushYounger & !sleeping & !stopDispatch &
      (if parameter.enableJtag then !debugging | !older else true.B)
    val robScalarOnly = if parameter.enableVector then !vecQEmpty | (issuedValid & isVector) else false.B
    val forceSingle = if parameter.enableVector then decodedPackets(0).vector.get else false.B
    val (prefix, stalled, issueCount, issueL1Late, issueL1LateKind, issueL1LateSrc1, issueL1LateSrc2,
      issueL2Late, issueL2LateProd1, issueL2LateKind, issueL2LateSrc1, issueL2LateSrc2) =
      connectIssueStage(parameter, enableLate, decodedCount, decodedPackets, issues, gpr,
        destinations, floatingOperands, older, allowSerialOverlap, available, forceSingle, robScalarOnly, flushYounger, sleeping, stepping, debugging, triggersActive)
    val issued = issueCount =/= 0.U
    val (earlyLoadFired, earlyLoadLane, earlyLoadAddr) = computeEarlyLoad(parameter, io, csr, gpr,
      concurrent, enableLate, decodedCount, decodedPackets, issuedValid, issuedCount, issuedPackets,
      resultValid, resultCount, resultPackets, resultPacket, resultActiveMem, memoryOperation,
      resultLane1Mem, resultLane2Mem, resultMulPending, resultMulLane, resLateValid, resLateLane,
      memoryValid, memoryCount, memoryPackets, memoryPacket, memoryActiveMem, memoryPending,
      memoryLane1Mem, memoryLane2Mem, extraValid, extraCount, extraPackets, extraPending,
      extraLane1Mem, extraLane2Mem, commitCount, commitPackets, issEarlyValid, issEarlyLane, issEarlyAddr,
      execLane1Late, execLane2Late, available, sleeping, debugging, stepping, triggersActive)
    connectDecodeAndFetchQueues(parameter, io, decodes, instructionCount, instructionPackets,
      decodedCount, decodedPackets, issueCount, redirect, flushYounger, sleeping, stopDispatch)
    io.redirect := flushYounger
    io.redirectPc := redirect.?(retire.bits.nextPc, lateRedirect.?(lateBrNextPc, lane0Mispred.?(execution(0).nextPc, lane1Mispred.?(nextPc1, nextPc2))))
    io.debug.foreach { debug =>
      when(debugging & retired & retire.bits.instruction.fault) { io.redirectPc := breakpoint.?(debug.entryPc, debug.exceptionPc) }
      when(enterDebug) { io.redirectPc := debug.entryPc }
    }
    resultLsuValid := resultValid & !trigHold & memoryOperation & commitClear & !redirect &
      !interruptEligible &
      (if concurrent then ((memoryClear & !extraValid) | append) & !memoryFault
       else !memoryPending & memoryClear)
    lsu.io.input.valid := resultLsuValid | execDirectMem
    lsu.io.input.bits :<= execActiveMem
    when(resultValid) { lsu.io.input.bits :<= resultActiveMem }
    val execDirectFire = execDirectMem & lsu.io.input.ready
    lsu.io.storeAllowed := (if concurrent then !memoryValid | memoryPending | memoryClear else memoryClear) & commitClear & !redirect & !memoryFault
    lsu.io.output.ready := (if concurrent then true.B else memoryValid & memoryPending & commitReady) & !redirect
    if parameter.enableJtag then
      when((debugging | stopDispatch) & !memoryPending & !extraPending.getOrElse(false.B) & !redirect) { lsu.io.output.ready := true.B }
    lsu.io.cancel.foreach(_ := memoryFaultReg | redirect)
    connectRetireAndCsr(parameter, io, gpr, csr, lsu, vector, retire, retired, retireCount, retirement,
      debugging, debugBreak, debugTriggerBreak, debugReturn, enterWfi, enterDebug, takeInterrupt, interruptCause,
      issued, stepping, sleeping, resumePc, stepIssued, sleep)
    val appendToExtra = append & (!memoryAdvance | laneMemFault)
    val execAppendToExtra = execAppend & (!memoryAdvance | laneMemFault)
    val executedCount = lane0Mispred.?(1.U(countBits), if width >= 2 then lane1Mispred.?(2.U(countBits), issuedCount) else issuedCount)
    updatePipelineState(parameter, concurrent, enableLate, width, countBits,
      instructionCount, decodedCount, issuedCount, issuedPackets,
      resultCount, resultPackets, resultOutPackets, resultMulPending, resultMulLane,
      issLateValid, issLateLane, issLateProd1, issLateKind, issLateSrc1, issLateSrc2,
      resLateValid, resLateLane, resLateProd1, resLateKind, resLateSrc1, resLateSrc2,
      resLateOp, resLateImm, resLateOp1, resLateOp2, resLatePredPc, resLatePredHist,
      issEarlyValid, issEarlyLane, issEarlyAddr,
      memoryCount, memoryPackets, memoryPending, memorySplitFault,
      extraCount, extraPackets, extraPending, commitCount, commitPackets,
      issues, lsu, execution, completion, headCompletion, tailCompletion,
      retired, memoryAdvance, laneMemFault, memoryLane1Mem, memoryLane2Mem, memoryFault,
      extraValid, extraLane1Mem, extraLane2Mem,
      vecCommitConsume, vecCommitCount, vecCommitResults, interruptEligible,
      resultAdvance, appendToExtra, memoryOperation,
      executed, executedCount, execDirectFire, execDirectSimple, execDirectCommit, execAppendToExtra, execSimpleAppend,
      execHasMul, execLane1Mul, execLane2Mul, lane0Mispred, lane1Mispred,
      vecEnqueue, robScalarEnqueue, issued, issueCount, earlyLoadFired, earlyLoadLane, earlyLoadAddr,
      issueL1Late, issueL1LateKind, issueL1LateSrc1, issueL1LateSrc2,
      issueL2Late, issueL2LateProd1, issueL2LateKind, issueL2LateSrc1, issueL2LateSrc2,
      resultValid, earlyRedirect, lateRedirect, redirect)
    if parameter.enableVector then
      val headIsVecNow = vp.robIsVec.get.ref(vp.vecQHead.get)
      when(retired) { vp.commitIsVecDisp.get := false.B }
      when(memoryAdvance) {
        vp.commitIsVecDisp.get := !laneMemFault & vp.memoryIsVecDisp.get
        vp.memoryIsVecDisp.get := false.B
      }
      when(vecCommitConsume) {
        when(interruptEligible) { vp.memoryIsVecDisp.get := headIsVecNow }
          .otherwise { vp.commitIsVecDisp.get := headIsVecNow }
      }
      when(executed & !robScalarEnqueue & execDirectCommit) { vp.commitIsVecDisp.get := false.B }
      when(redirect) { vp.commitIsVecDisp.get := false.B; vp.memoryIsVecDisp.get := false.B }
    connectDvProbe(parameter, io, probe, csr, vector, vp.commitIsVecDisp, debugging, debugBreak, debugTriggerBreak, takeInterrupt, retired, redirect, retireCount, issueCount,
      Seq(instructionCount, decodedCount, issuedCount, resultCount, memoryCount, commitCount) ++ extraCount.toSeq,
      decodedValid, stalled, retirement, resumePc, interruptCause)
    DitDahA1BackendDebug.connectHwTrace(parameter, io, csr, retire, retired, retireCount, retirement,
      debugging, debugBreak, debugTriggerBreak, triggerFireCommit, postTriggerDebug, takeInterrupt, resumePc, interruptCause)
    DitDahA1CoreFormal.backend(
      parameter, memoryValid, memoryCount, memoryPackets, memoryPending, memoryClear,
      memoryActiveMem, memoryFaultReg, completion, laneMemFault,
      enterDebug, debugBreakPending, haltReq, csr.io.debug.map(_.cause)
    )

