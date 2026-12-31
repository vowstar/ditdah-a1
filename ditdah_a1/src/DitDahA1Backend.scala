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

private object DitDahA1BackendHpm:
  def connect(
      parameter: DitDahA1Parameter,
      io: Interface[DitDahA1BackendIO],
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      retired: Referable[Bool],
      retireFault: Referable[Bool],
      commitCount: Referable[UInt],
      retirement: Referable[Vec[ResultPacket]],
      issuedOp0: Referable[UInt],
      issuedOp1: Referable[UInt],
      issuedOp2: Referable[UInt],
      lane0Mispred: Referable[Bool],
      conditional: Referable[Bool],
      lane1Mispred: Referable[Bool],
      conditional1: Referable[Bool],
      lane2Mispred: Referable[Bool],
      conditional2: Referable[Bool],
      lateRedirect: Referable[Bool],
      decodedValid: Referable[Bool],
      issued: Referable[Bool]
  )(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    csr.io.hpmEvents.foreach { ev =>
      val cleanRetire = retired & !retireFault
      def countLanes(pred: Referable[ResultPacket] => Referable[Bool]): Referable[UInt] =
        (0 until width).map { lane =>
          val active = cleanRetire & (lane.U < commitCount) & pred(retirement(lane))
          if countBits == 1 then active.asBits.asUInt else (0.B(countBits - 1) ## active.asBits).asUInt
        }.reduce((a, b) => (a + b).asBits.bits(countBits - 1, 0).asUInt)
      def isCompressed(p: Referable[ResultPacket]): Referable[Bool] =
        parameter.enableC.B & (p.instruction.length === 2.U(3))
      ev.branches := countLanes { p =>
        val insn = p.instruction.instruction.asBits
        val isC = isCompressed(p)
        (!isC & (insn.bits(6, 0) === 0x63.B(7))) |
          (isC & (insn.bits(1, 0) === 1.B(2)) & (insn.bits(15, 14) === 3.B(2)))
      }
      ev.jumps := countLanes { p =>
        val insn = p.instruction.instruction.asBits
        val isC = isCompressed(p)
        (!isC & ((insn.bits(6, 0) === 0x6f.B(7)) | (insn.bits(6, 0) === 0x67.B(7)))) |
          (isC & (((insn.bits(1, 0) === 1.B(2)) & (insn.bits(15, 13) === 5.B(3))) |
            ((insn.bits(1, 0) === 2.B(2)) & (insn.bits(15, 13) === 4.B(3)) &
              (insn.bits(6, 2) === 0.B(5)) & (insn.bits(11, 7) =/= 0.B(5)))))
      }
      ev.loads := countLanes { p =>
        val insn = p.instruction.instruction.asBits
        val isC = isCompressed(p)
        val cLoad = isC & ((((insn.bits(1, 0) === 0.B(2)) | (insn.bits(1, 0) === 2.B(2))) &
          ((insn.bits(15, 13) === 1.B(3)) | (insn.bits(15, 13) === 2.B(3)) | (insn.bits(15, 13) === 3.B(3)))) |
          (parameter.enableZcb.B & (insn.bits(1, 0) === 0.B(2)) & (insn.bits(15, 11) === 0x10.B(5))))
        val wLoad = !isC & !p.vector.getOrElse(false.B) & ((insn.bits(6, 0) === 0x03.B(7)) |
          (insn.bits(6, 0) === 0x07.B(7)) | (p.load & !p.atomic & (insn.bits(6, 0) =/= 0x0f.B(7))))
        cLoad | wLoad
      }
      ev.stores := countLanes { p =>
        val insn = p.instruction.instruction.asBits
        val isC = isCompressed(p)
        val cStore = isC & ((((insn.bits(1, 0) === 0.B(2)) | (insn.bits(1, 0) === 2.B(2))) &
          ((insn.bits(15, 13) === 5.B(3)) | (insn.bits(15, 13) === 6.B(3)) | (insn.bits(15, 13) === 7.B(3)))) |
          (parameter.enableZcb.B & (insn.bits(1, 0) === 0.B(2)) & (insn.bits(15, 11) === 0x11.B(5))))
        val wStore = !isC & !p.vector.getOrElse(false.B) & ((insn.bits(6, 0) === 0x23.B(7)) |
          (insn.bits(6, 0) === 0x27.B(7)) | (p.store & !p.atomic & (insn.bits(6, 0) =/= 0x0f.B(7))))
        cStore | wStore
      }
      ev.atomics := cleanRetire & retirement(0).atomic
      ev.vectorOps := cleanRetire & retirement(0).vector.getOrElse(false.B)
      val isJalr0 = issuedOp0 === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)
      val isJalr1 = parameter.enableC.B & (issuedOp1 === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits))
      val isJalr2 = parameter.enableC.B & (issuedOp2 === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits))
      val rawBrMispred = (lane0Mispred & (conditional | isJalr0)) |
        (lane1Mispred & (conditional1 | isJalr1)) | (lane2Mispred & (conditional2 | isJalr2)) | lateRedirect
      val brMispredReg = RegInit(false.B); brMispredReg := rawBrMispred
      val stallReg = RegInit(false.B); stallReg := decodedValid & !issued
      ev.branchMispredicts := brMispredReg
      ev.pipelineStall := stallReg
      val ext = io.hpmExternal.get
      ev.iCacheMiss := ext.iCacheMiss
      ev.dCacheMiss := ext.dCacheMiss
      ev.iTlbMiss := ext.iTlbMiss
      ev.dTlbMiss := ext.dTlbMiss
      ev.sTlbMiss := ext.sTlbMiss
    }

@generator
object DitDahA1Backend extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1BackendIO, DitDahA1Probe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Backend"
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

  private def connectIssueStage(parameter: DitDahA1Parameter, enableLate: Boolean, enableLoadLate: Boolean,
      exLoadValid: Referable[Bool], exLoadRd: Referable[UInt],
      decodedCount: Referable[UInt], decodedPackets: Referable[Vec[DecodedPacket]],
      issues: Seq[Instance[DitDahA1IssueIO, DitDahA1UnitProbe]], gpr: Instance[DitDahA1GprIO, DitDahA1UnitProbe],
      destinations: Seq[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])],
      lmbBusyMask: Referable[UInt],
      wawBlockMask: Referable[UInt],
      floatingOperands: Option[Seq[Referable[UInt]]],
      older: Referable[Bool], allowSerialOverlap: Referable[Bool], available: Referable[Bool], rawAvailable: Referable[Bool],
      forceSingle: Referable[Bool], robScalarOnly: Referable[Bool],
      flushYounger: Referable[Bool], sleeping: Referable[Bool], stepping: Referable[Bool], debugging: Referable[Bool],
      triggersActive: Referable[Bool])
      (using Arena, Context, Block, InstanceContext) =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    // Two-level one-hot bypass: resolve registered/non-EX sources in parallel,
    // then merge late EX lanes in a single one-level mux.
    val earlyDests = destinations.dropRight(width)
    val exDests = destinations.takeRight(width)
    def resolve(address: Referable[UInt], original: Referable[UInt]) =
      val earlyHits = earlyDests.map { case (valid, rd, _, _) => valid & (rd =/= 0.U(5)) & (address === rd) }
      val earlyOneHot = earlyHits.indices.map { i =>
        if i == earlyHits.size - 1 then earlyHits(i)
        else earlyHits(i) & !earlyHits.drop(i + 1).reduce(_ | _)
      }
      val earlyAny = if earlyHits.isEmpty then false.B else earlyHits.reduce(_ | _)
      val earlyData = if earlyDests.isEmpty then original
      else
        val terms = earlyOneHot.zip(earlyDests).map { case (sel, (_, _, _, data)) => sel.?(data.asBits, 0.B(64)) } :+
          (!earlyAny).?(original.asBits, 0.B(64))
        var cur: Seq[Referable[Bits]] = terms
        while cur.size > 1 do
          cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
        cur.head.asUInt
      val earlyBlocked = if earlyDests.isEmpty then false.B
      else earlyOneHot.zip(earlyDests).map { case (sel, (_, _, ready, _)) => sel & !ready }.reduce(_ | _)

      val exHits = exDests.map { case (valid, rd, _, _) => valid & (rd =/= 0.U(5)) & (address === rd) }
      val exOneHot = exHits.indices.map { i =>
        if i == exHits.size - 1 then exHits(i)
        else exHits(i) & !exHits.drop(i + 1).reduce(_ | _)
      }
      val exAny = exHits.reduce(_ | _)
      val finalData = (exOneHot.zip(exDests).map { case (sel, (_, _, _, data)) => sel.?(data.asBits, 0.B(64)) } :+
        (!exAny).?(earlyData.asBits, 0.B(64))).reduce(_ | _).asUInt
      val exBlocked = exOneHot.zip(exDests).map { case (sel, (_, _, ready, _)) => sel & !ready }.reduce(_ | _)
      val finalBlocked = exAny.?(exBlocked, earlyBlocked)
      (finalData, finalBlocked)
    val prefix = Wire(Vec(width, Bool()))
    val simple = (0 until width).map { lane =>
      import DitDahA1Isa.*
      val needsLane0 = if lane == 0 || !parameter.enableZbc then false.B else
        val raw = decodedPackets(lane).instruction.instruction.asBits
        DitDahA1BitManip.zbc.map { (_, mask, encoding) =>
          (raw & BigInt(mask).B(32)) === BigInt(encoding).B(32)
        }.reduce(_ | _)
      !decodedPackets(lane).instruction.fault & !decodedPackets(lane).serializing &
        !decodedPackets(lane).vector.getOrElse(false.B) & !needsLane0 &
        Seq(Lui, Auipc, Addi, Add, AluImmediate, AluRegister,
          AluWordImmediate, AluWordRegister).map(op => decodedPackets(lane).operation === op.U(operationBits)).reduce(_ | _)
    }
    val lane0Mem = !decodedPackets(0).serializing & !decodedPackets(0).floating.getOrElse(false.B) & !decodedPackets(0).instruction.fault &
      Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load, DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
        .map(op => decodedPackets(0).operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
    val lane0TgtBits = (decodedPackets(0).instruction.pc.asBits.bits(1, 0).asUInt + decodedPackets(0).immediate.asBits.bits(1, 0).asUInt).asBits
    val lane0Aligned = if parameter.enableC then !lane0TgtBits.bit(0) else lane0TgtBits.bits(1, 0) === 0.B(2)
    val lane0Ctrl = !decodedPackets(0).serializing & !decodedPackets(0).floating.getOrElse(false.B) & !decodedPackets(0).instruction.fault &
      ((lane0Aligned &
        ((decodedPackets(0).operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
         (decodedPackets(0).operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)) |
         (decodedPackets(0).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)))) |
       (parameter.enableC.B & (decodedPackets(0).operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits))))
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
    val issueLdLateLanes = Seq.fill(width)(Wire(Bool()))
    issueLdLateLanes.foreach(_ := false.B)
    val issueLdLateKinds = Seq.fill(width)(Wire(UInt(2)))
    issueLdLateKinds.foreach(_ := 0.U(2))
    val issueLdLateSrc1s = Seq.fill(width)(Wire(Bool()))
    issueLdLateSrc1s.foreach(_ := false.B)
    val issueLdLateSrc2s = Seq.fill(width)(Wire(Bool()))
    issueLdLateSrc2s.foreach(_ := false.B)
    val lane0TakenCtrl = lane0Ctrl & ((decodedPackets(0).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)) |
      (decodedPackets(0).operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)) | decodedPackets(0).instruction.predictedTaken)
    val lane1Mem = if width >= 2 then
      !decodedPackets(1).serializing & !decodedPackets(1).floating.getOrElse(false.B) & !decodedPackets(1).instruction.fault &
        Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load, DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
          .map(op => decodedPackets(1).operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
    else false.B
    val lane1Ctrl = if width >= 2 then
      !decodedPackets(1).serializing & !decodedPackets(1).floating.getOrElse(false.B) & !decodedPackets(1).instruction.fault &
        ((decodedPackets(1).operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
         (decodedPackets(1).operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)) |
         (decodedPackets(1).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)) |
         (parameter.enableC.B & (decodedPackets(1).operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits))))
    else false.B
    val lane1TakenCtrl = if width >= 2 then lane1Ctrl & ((decodedPackets(1).operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)) |
      (decodedPackets(1).operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)) | decodedPackets(1).instruction.predictedTaken) else false.B
    val lane1Mul = if width >= 2 then isMulDecoded(parameter, decodedPackets(1)) else false.B
    // A register copy already has its value on the source bypass bus.
    // Never chain a second in-group bypass through a dependent copy.
    val operands = (0 until width).map { lane =>
      val unit = issues(lane)
      (resolve(unit.io.raddr1, gpr.io.rdata1(lane)), resolve(unit.io.raddr2, gpr.io.rdata2(lane)))
    }
    def earlyValue(lane: Int) =
      val d = decodedPackets(lane)
      val lui = d.operation === DitDahA1Isa.Lui.U(DitDahA1Isa.operationBits)
      val auipc = d.operation === DitDahA1Isa.Auipc.U(DitDahA1Isa.operationBits)
      val add = d.operation === DitDahA1Isa.Add.U(DitDahA1Isa.operationBits)
      val copy2 = add & (d.rs1 === 0.U(5))
      val copy1 = (add & (d.rs2 === 0.U(5))) |
        ((d.operation === DitDahA1Isa.Addi.U(DitDahA1Isa.operationBits)) & (d.immediate === 0.U(64)))
      val source = copy2.?(d.rs2, d.rs1)
      val independent = if lane == 0 then true.B else
        !decodedPackets(0).writesRd | (source =/= decodedPackets(0).rd) | (source === 0.U(5))
      // Load-dependent copies may issue for late evaluation. The bypass
      // operand is stale until the older load completes.
      val waitsForLoad = exLoadValid & (source === exLoadRd)
      // A single bitwise operation needs no carry propagation. Restrict
      // this bypass to the head so neither input can itself be a late
      // result of the current group. Extended operations share the ALU
      // opcode and must use their own execution paths.
      val fn = d.functionCode.map(_.asBits.bits(2, 0))
        .getOrElse(d.instruction.instruction.asBits.bits(14, 12))
      val logic = (lane == 0).B & (d.operation === DitDahA1Isa.AluRegister.U(DitDahA1Isa.operationBits)) &
        (d.exCtrl === 0.U(DitDahA1BitManip.ctrlBits)) &
        ((fn === 4.B(3)) | (fn === 6.B(3)) | (fn === 7.B(3))) &
        !(exLoadValid & ((d.rs1 === exLoadRd) | (d.rs2 === exLoadRd)))
      val valid = simple(lane) & d.writesRd & (d.rd =/= 0.U(5)) &
        (logic | lui | auipc | ((copy1 | copy2) & independent & !waitsForLoad))
      val constant = lui.?(d.immediate, (d.instruction.pc + d.immediate).asBits.bits(63, 0).asUInt)
      val a = operands(lane)._1._1.asBits
      val b = operands(lane)._2._1.asBits
      val bits = fn.bit(0).?(a & b, fn.bit(1).?(a | b, a ^ b))
      val value = (lui | auipc).?(constant, logic.?(bits, copy2.?(b, a)).asUInt)
      (valid, value)
    val (l0EarlyOk, l0EarlyVal) = earlyValue(0)
    val (l1EarlyOk, l1EarlyVal) = if width >= 2 then earlyValue(1) else (false.B, 0.U(64))
    val dependencies = (0 until width).map { lane =>
      val unit = issues(lane)
      val packet = decodedPackets(lane)
      unit.io.input.bits :<= packet
      gpr.io.raddr1(lane) := unit.io.raddr1
      gpr.io.raddr2(lane) := unit.io.raddr2
      val (operand1, rawBlocked1) = operands(lane)._1
      val (operand2, rawBlocked2) = operands(lane)._2
      val lmbBusy1 = if parameter.hasScoreboardLmb then packet.usesRs1 & (lmbBusyMask >> packet.rs1).asBits.bit(0) else false.B
      val lmbBusy2 = if parameter.hasScoreboardLmb then packet.usesRs2 & (lmbBusyMask >> packet.rs2).asBits.bit(0) else false.B
      val lmbWaw = if parameter.hasScoreboardLmb then
        packet.writesRd & !packet.fpWrite.getOrElse(false.B) & (wawBlockMask >> packet.rd).asBits.bit(0)
      else false.B
      val blocked1 = rawBlocked1 | lmbBusy1
      val blocked2 = rawBlocked2 | lmbBusy2
      val blocked = blocked1 | blocked2 | lmbWaw | (packet.serializing & older & !(if lane == 0 then allowSerialOverlap else false.B))
      def conflictWith(prev: Int): Referable[Bool] =
        val writer = decodedPackets(prev)
        writer.writesRd & (writer.rd =/= 0.U(5)) &
          ((packet.usesRs1 & (writer.rd === packet.rs1)) | (packet.usesRs2 & (writer.rd === packet.rs2)) |
            (packet.writesRd & (writer.rd === packet.rd)))
      val conflict = (0 until lane).map(conflictWith).foldLeft[Referable[Bool]](false.B)(_ | _)
      val brTgtBits = (packet.instruction.pc.asBits.bits(1, 0).asUInt + packet.immediate.asBits.bits(1, 0).asUInt).asBits
      val brAligned = if parameter.enableC then !brTgtBits.bit(0) else brTgtBits.bits(1, 0) === 0.B(2)
      val isJalrCand = parameter.enableC.B & (packet.operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits))
      val isBrCand = !packet.instruction.fault & !packet.serializing &
        ((brAligned &
          ((packet.operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
           (packet.operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)) |
           (packet.operation === DitDahA1Isa.Jal.U(DitDahA1Isa.operationBits)))) |
         isJalrCand)
      val isMemCand = !packet.instruction.fault & !packet.serializing & !packet.floating.getOrElse(false.B) &
        Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load, DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
          .map(op => packet.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      val isStCand = isMemCand & Seq(DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
        .map(op => packet.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      val branchLane = if lane == 1 then !lane0TakenCtrl & isBrCand else if lane == 2 then !lane0TakenCtrl & !lane1TakenCtrl & isBrCand else false.B
      val memLane = !robScalarOnly & (if lane == 1 then !lane0Mem & isMemCand else if lane == 2 then !lane0Mem & !lane1Mem & isMemCand else false.B)
      val mulLane = !robScalarOnly & (if lane == 1 then !lane0Mul & isMulDecoded(parameter, packet) else if lane == 2 then !lane0Mul & !lane1Mul & isMulDecoded(parameter, packet) else false.B)
      val earlyConsumer = simple(lane) | memLane | (branchLane & isJalrCand)
      val earlyFwd = if lane == 1 then
        val h1 = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val h2 = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        l0EarlyOk & earlyConsumer & (h1 | h2)
      else if lane == 2 then
        val h1a = packet.usesRs1 & (packet.rs1 === decodedPackets(1).rd)
        val h1b = packet.usesRs2 & (packet.rs2 === decodedPackets(1).rd)
        val f1 = l1EarlyOk & !conflictWith(0) & earlyConsumer & (h1a | h1b)
        val h0a = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val h0b = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        val f0 = l0EarlyOk & !conflictWith(1) & !(decodedPackets(1).writesRd & (decodedPackets(1).rd === decodedPackets(0).rd)) &
          earlyConsumer & (h0a | h0b)
        f1 | f0
      else false.B
      val fwdVal = if lane == 2 then
        val h1a = packet.usesRs1 & (packet.rs1 === decodedPackets(1).rd)
        val h1b = packet.usesRs2 & (packet.rs2 === decodedPackets(1).rd)
        (l1EarlyOk & (h1a | h1b)).?(l1EarlyVal, l0EarlyVal)
      else l0EarlyVal
      val fwdMatch1 = if lane == 1 then earlyFwd & packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        else if lane == 2 then earlyFwd & packet.usesRs1 & ((l1EarlyOk & (packet.rs1 === decodedPackets(1).rd)) | (l0EarlyOk & (packet.rs1 === decodedPackets(0).rd)))
        else false.B
      val fwdMatch2 = if lane == 1 then earlyFwd & packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        else if lane == 2 then earlyFwd & packet.usesRs2 & ((l1EarlyOk & (packet.rs2 === decodedPackets(1).rd)) | (l0EarlyOk & (packet.rs2 === decodedPackets(0).rd)))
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
      val isSlowLate = (parameter.enableZbb || parameter.enableZbc).B & DitDahA1BitManip.isSlowCtrl(packet.exCtrl)
      val lane0Fn2 = if parameter.enableC then decodedPackets(0).functionCode.get.asBits.bit(2) else decodedPackets(0).instruction.instruction.asBits.bit(14)
      val lane0FastEx = !decodedPackets(0).floating.getOrElse(false.B) & !decodedPackets(0).vector.getOrElse(false.B) &
        !(parameter.enableM.B & (decodedPackets(0).operation === DitDahA1Isa.Arithmetic.U(DitDahA1Isa.operationBits)) & lane0Fn2)
      // exLoadValid identifies the youngest EX writer. A matching
      // source necessarily waits for it, regardless of older bypasses.
      val dep1ExLoad = enableLoadLate.B & packet.usesRs1 & exLoadValid & (packet.rs1 === exLoadRd) & !lmbBusy1
      val dep2ExLoad = enableLoadLate.B & packet.usesRs2 & exLoadValid & (packet.rs2 === exLoadRd) & !lmbBusy2
      val depAnyExLoad = dep1ExLoad | dep2ExLoad
      val nonLoadBlocked = (blocked1 & !dep1ExLoad) | (blocked2 & !dep2ExLoad) | lmbWaw |
        (packet.serializing & older & !(if lane == 0 then allowSerialOverlap else false.B))
      val prevLdLate = (0 until lane).map(issueLdLateLanes).foldLeft[Referable[Bool]](false.B)(_ | _)
      val isCondBrHere = !packet.instruction.fault & !packet.serializing & brAligned &
        ((packet.operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
         (packet.operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)))
      val okLdAlu = simple(lane) & !isSlowLate & depAnyExLoad
      val okLdBr = (if lane == 0 then isCondBrHere else branchLane & isCondBrHere) & depAnyExLoad
      val okLdSt = (if lane == 0 then lane0Mem & isStCand else memLane & isStCand) & !dep1ExLoad & dep2ExLoad
      // Select the late operand independently of unrelated pending writes.
      // Only a conflict-free slot can use EX load data. The issue prefix
      // still checks every other dependency before admitting that slot.
      val lateLoad = enableLoadLate.B & !robScalarOnly & !forceSingle & !prevLdLate &
        (if lane == 0 then true.B else lane0FastEx) &
        (okLdAlu | okLdBr | okLdSt) & !conflict &
        !(if lane == 0 then false.B else issueL1Late)
      issueLdLateLanes(lane) := lateLoad
      val allowLoadLate = lateLoad & !nonLoadBlocked
      issueLdLateKinds(lane) := okLdSt.?(2.U(2), okLdBr.?(1.U(2), 0.U(2)))
      issueLdLateSrc1s(lane) := dep1ExLoad
      issueLdLateSrc2s(lane) := dep2ExLoad
      val allowLate = if enableLate && lane == 1 then
        val w0 = simple(0) & decodedPackets(0).writesRd & (decodedPackets(0).rd =/= 0.U(5)) & !issueLdLateLanes(0)
        val hit1 = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val hit2 = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        val raw0 = hit1 | hit2
        val isBr1 = branchLane & ((packet.operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) | (packet.operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)))
        val okAlu = simple(1) & !isSlowLate & raw0
        val okBr = isBr1 & raw0
        val okSt = memLane & isStCand & !hit1 & hit2
        // MUL and MULW share the low word. ADDW can consume the two
        // registered product rows while the multiplier finishes its own sum.
        val raw = packet.instruction.instruction.asBits
        val fn = packet.functionCode.map(_.asBits).getOrElse(raw.bits(30, 30) ## raw.bits(14, 12))
        val addWord = (packet.operation === DitDahA1Isa.AluWordRegister.U(DitDahA1Isa.operationBits)) &
          (fn === 0.B(4))
        val mulAdd = lane0Mul & (decodedPackets(0).instruction.instruction.asBits.bits(14, 12) === 0.B(3)) &
          (decodedPackets(0).rd =/= 0.U(5)) & (decodedPackets(0).rd =/= packet.rd) &
          simple(1) & addWord & (hit1 ^ hit2) & !issueLdLateLanes(0)
        val ok = ((w0 & (okAlu | okBr | okSt)) | mulAdd) & !robScalarOnly & !earlyFwd
        issueL1Late := ok
        issueL1LateKind := mulAdd.?(3.U(2), okSt.?(2.U(2), okBr.?(1.U(2), 0.U(2))))
        issueL1LateSrc1 := hit1
        issueL1LateSrc2 := hit2
        ok
      else if enableLate && lane == 2 then
        val isBr2 = branchLane & ((packet.operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) | (packet.operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits)))
        val isSt2 = memLane & isStCand
        val w1 = simple(1) & decodedPackets(1).writesRd & (decodedPackets(1).rd =/= 0.U(5)) & !issueL1Late & !issueLdLateLanes(0) & !issueLdLateLanes(1)
        val h1a = packet.usesRs1 & (packet.rs1 === decodedPackets(1).rd)
        val h1b = packet.usesRs2 & (packet.rs2 === decodedPackets(1).rd)
        val ok1 = w1 & !conflictWith(0) & ((simple(2) & !isSlowLate & (h1a | h1b)) | (isBr2 & (h1a | h1b)) | (isSt2 & !h1a & h1b))
        val w0 = simple(0) & decodedPackets(0).writesRd & (decodedPackets(0).rd =/= 0.U(5)) & !issueL1Late & !issueLdLateLanes(0) & !issueLdLateLanes(1) &
          !(decodedPackets(1).writesRd & (decodedPackets(1).rd === decodedPackets(0).rd))
        val h0a = packet.usesRs1 & (packet.rs1 === decodedPackets(0).rd)
        val h0b = packet.usesRs2 & (packet.rs2 === decodedPackets(0).rd)
        val ok0 = w0 & !conflictWith(1) & ((simple(2) & !isSlowLate & (h0a | h0b)) | (isBr2 & (h0a | h0b)) | (isSt2 & !h0a & h0b))
        val ok = (ok1 | ok0) & !robScalarOnly & !earlyFwd
        issueL2Late := ok
        issueL2LateProd1 := ok1
        issueL2LateKind := isSt2.?(2.U(2), isBr2.?(1.U(2), 0.U(2)))
        issueL2LateSrc1 := ok1.?(h1a, h0a)
        issueL2LateSrc2 := ok1.?(h1b, h0b)
        ok
      else false.B
      // A normally resolved prediction can be followed by a non-control
      // instruction. Execute already truncates the group on a mismatch.
      // Late branches and trace boundaries still end the group.
      val prevStop =
        if lane == 1 then (if parameter.enableHwTrace then lane0Ctrl else false.B) | (issueLdLateLanes(0) & (issueLdLateKinds(0) === 1.U(2)))
        else if lane >= 2 then (if parameter.enableHwTrace then lane1Ctrl else false.B) | (issueL1Late & (issueL1LateKind === 1.U(2))) |
          (issueLdLateLanes(0) & (issueLdLateKinds(0) === 1.U(2))) | (issueLdLateLanes(1) & (issueLdLateKinds(1) === 1.U(2)))
        else false.B
      val effectiveBlocked = blocked & !allowLoadLate
      prefix(lane) := (lane.U < decodedCount) & !effectiveBlocked &
        (if lane == 0 then true.B else prefix(lane - 1) & groupedHead &
          (((simple(lane) | branchLane | memLane | mulLane) & (!conflict | earlyFwd)) | allowLate | allowLoadLate) & !prevStop & !stepping & !debugging & !triggersActive)
      unit.io.input.valid := prefix(lane) & !flushYounger & !sleeping
      unit.io.output.ready := available
      effectiveBlocked
    }
    val stalled = dependencies.head
    val prefixSum = (0 until width).map(lane => prefix(lane).?(1.U(countBits), 0.U(countBits))).reduce(_ + _)
      .asBits.bits(countBits - 1, 0).asUInt
    val rawIssueCount = Wire(UInt(countBits))
    rawIssueCount := rawAvailable.?(prefixSum, 0.U(countBits))
    val issueCount = Wire(UInt(countBits))
    issueCount := available.?(prefixSum, 0.U(countBits))
    (prefix, stalled, issueCount, rawIssueCount, issueL1Late, issueL1LateKind, issueL1LateSrc1, issueL1LateSrc2,
      issueL2Late, issueL2LateProd1, issueL2LateKind, issueL2LateSrc1, issueL2LateSrc2,
      issueLdLateLanes, issueLdLateKinds, issueLdLateSrc1s, issueLdLateSrc2s)
  private def connectFpuAndMulDiv(parameter: DitDahA1Parameter,
      fpu: Option[Instance[DitDahA1FpuIO, DitDahA1NoProbe]],
      mulDiv: Option[Instance[DitDahA1MulDivIO, DitDahA1UnitProbe]],
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      execute: Instance[DitDahA1ExecuteIO, DitDahA1UnitProbe],
      issuedValid: Referable[Bool], issuedPackets: Referable[Vec[IssuedPacket]],
      isFloating: Referable[Bool], isDiv: Referable[Bool],
      executePending: Option[Reg[Bool]], resultMulPending: Option[Reg[Bool]],
      executed: Referable[Bool], execHasMul: Referable[Bool],
      selLane1Mul: Referable[Bool], selLane2Mul: Referable[Bool],
      resultAdvance: Referable[Bool], redirect: Referable[Bool], lateRedirect: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Unit =
    val width = parameter.issueWidth
    val issuedPacket = issuedPackets(0)
    fpu.foreach { resource =>
      val encoding = issuedPacket.decoded.instruction.instruction.asBits
      resource.io.input.bits.instruction := encoding.asUInt
      resource.io.input.bits.c := issuedPacket.operand3.get
      resource.io.input.bits.roundingMode := (encoding.bits(14, 12) === 7.B(3)).?(csr.io.roundingMode.get, encoding.bits(14, 12).asUInt)
      resource.io.input.valid := issuedValid & isFloating & !executePending.get & !redirect & !lateRedirect
      resource.io.output.ready := !issuedValid | (isFloating & execute.io.output.ready)
      when(resource.io.input.valid & resource.io.input.ready) { executePending.get := true.B }
      when(resource.io.output.valid & resource.io.output.ready) { executePending.get := false.B }
    }
    mulDiv.foreach { resource =>
      // The lane selectors advance with the operand registers, even
      // when a redirect discards the issue group.
      resource.io.input.bits :<= issuedPacket
      if width >= 2 then when(selLane1Mul) { resource.io.input.bits :<= issuedPackets(1) }
      if width >= 3 then when(selLane2Mul) { resource.io.input.bits :<= issuedPackets(2) }
      val mulFire = executed & execHasMul
      val divFire = issuedValid & isDiv & !executePending.get & !redirect & !lateRedirect
      resource.io.input.valid := mulFire | divFire
      resource.io.output.ready := resultMulPending.get.?(resultAdvance | redirect, !issuedValid | (isDiv & execute.io.output.ready))
      when(divFire & resource.io.input.ready) { executePending.get := true.B }
      when(!resultMulPending.get & resource.io.output.valid & resource.io.output.ready) { executePending.get := false.B }
    }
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
      execution: Referable[Vec[ResultPacket]], sbEmpty: Referable[Bool], lane0Mispred: Referable[Bool], lane1Mispred: Referable[Bool])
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
      val hit = issEarlyValid.get & sbEmpty & e.respValid & e.respWordValid & wordMatch & tagMatch & aligned & cacheable & upperZero &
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
      val pmpAnyLocked: Referable[Bool] = if parameter.pmpEntries == 0 then false.B else csr.io.pmp.get.anyActive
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
      lateBrMispred: Referable[Bool], lateBrCompressed: Referable[Bool],
      resLatePredHist: Option[Reg[UInt]], resLateRasSp: Option[Reg[UInt]], resLateRasCnt: Option[Reg[UInt]],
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
      val isJalr0 = issuedPacket.decoded.operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)
      val isJalr1 = if width >= 2 then parameter.enableC.B & (issuedPackets(1).decoded.operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)) else false.B
      val isJalr2 = if width >= 3 then parameter.enableC.B & (issuedPackets(2).decoded.operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)) else false.B
      val u0 = resolved & (conditional | isJalr0)
      val u1 = resolved1 & (conditional1 | isJalr1) & !(resolved & mismatch)
      val u2 = resolved2 & (conditional2 | isJalr2) & !(resolved & mismatch) & !(resolved1 & mismatch1)
      val m0 = u0 & mismatch
      val m1 = u1 & mismatch1
      val m2 = u2 & mismatch2
      val pick0 = m0 | (!m1 & !m2 & u0)
      val pick1 = !pick0 & (m1 | (!m2 & u1))
      def laneCallRet(p: Referable[IssuedPacket], isJ: Referable[Bool]) =
        val rd = p.decoded.rd
        val rs1 = p.decoded.rs1
        val linkRd = (rd === 1.U(5)) | (rd === 5.U(5))
        val linkRs1 = (rs1 === 1.U(5)) | (rs1 === 5.U(5))
        (isJ & linkRd, isJ & !linkRd & linkRs1,
          (p.decoded.instruction.pc + p.decoded.instruction.length).asBits.bits(63, 0).asUInt,
          p.decoded.instruction.length === 2.U(3),
          p.decoded.instruction.predictedTaken,
          p.decoded.instruction.rasSp.get,
          p.decoded.instruction.rasCnt.get)
      val (c0, r0, l0, cmp0, wt0, rsp0, rcnt0) = laneCallRet(issuedPacket, isJalr0)
      val (c1, r1, l1, cmp1, wt1, rsp1, rcnt1) = if width >= 2 then laneCallRet(issuedPackets(1), isJalr1)
        else (false.B, false.B, 0.U(64), false.B, false.B, 0.U(4), 0.U(5))
      val (c2, r2, l2, cmp2, wt2, rsp2, rcnt2) = if width >= 3 then laneCallRet(issuedPackets(2), isJalr2)
        else (false.B, false.B, 0.U(64), false.B, false.B, 0.U(4), 0.U(5))
      val exPc = pick0.?(issuedPacket.decoded.instruction.pc, pick1.?(branchPc1, branchPc2))
      val exNext = pick0.?(execution0.nextPc, pick1.?(nextPc1, nextPc2))
      val exCond = pick0.?(conditional, pick1.?(conditional1, conditional2))
      val taken0 = execution0.branchTaken.getOrElse(DitDahA1Alu.resolvedTaken(issuedPacket))
      val exTaken = pick0.?(taken0, pick1.?(taken1, taken2))
      val exMispred = pick0.?(mismatch, pick1.?(mismatch1, mismatch2))
      val h1 = if width >= 2 then issuedPackets(1).decoded.instruction.predictedHistory.get else 0.U(64)
      val h2 = if width >= 3 then issuedPackets(2).decoded.instruction.predictedHistory.get else 0.U(64)
      val exHist = pick0.?(issuedPacket.decoded.instruction.predictedHistory.get, pick1.?(h1, h2))
      update.valid := uLate | (executed & (u0 | u1 | u2))
      update.pc := uLate.?(lateBrPc, exPc)
      update.nextPc := uLate.?(lateBrNextPc, exNext)
      update.conditional := uLate.?(true.B, exCond)
      update.taken := uLate.?(lateBrTaken, exTaken)
      update.mispredicted := uLate.?(lateBrMispred, exMispred)
      update.history := uLate.?(resLatePredHist.getOrElse(0.U(64)), exHist)
      update.compressed := uLate.?(lateBrCompressed, pick0.?(cmp0, pick1.?(cmp1, cmp2)))
      update.isCall := uLate.?(false.B, pick0.?(c0, pick1.?(c1, c2)))
      update.isRet := uLate.?(false.B, pick0.?(r0, pick1.?(r1, r2)))
      update.wasTaken := uLate.?(false.B, pick0.?(wt0, pick1.?(wt1, wt2)))
      update.linkAddr := uLate.?(0.U(64), pick0.?(l0, pick1.?(l1, l2)))
      update.rasSp := uLate.?(resLateRasSp.getOrElse(0.U(4)), pick0.?(rsp0, pick1.?(rsp1, rsp2)))
      update.rasCnt := uLate.?(resLateRasCnt.getOrElse(0.U(5)), pick0.?(rcnt0, pick1.?(rcnt1, rcnt2)))
    }
  def isMulDecoded(parameter: DitDahA1Parameter, d: Referable[DecodedPacket])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    val fn = if parameter.enableC then d.functionCode.get.asBits.bits(2, 0) else d.instruction.instruction.asBits.bits(14, 12)
    parameter.enableM.B & (d.operation === DitDahA1Isa.Arithmetic.U(DitDahA1Isa.operationBits)) &
      !d.floating.getOrElse(false.B) & !d.vector.getOrElse(false.B) & !d.instruction.fault & !fn.bit(2)
  private def isMemDecoded(parameter: DitDahA1Parameter, d: Referable[DecodedPacket])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
    !d.instruction.fault & !d.serializing & !d.floating.getOrElse(false.B) &
      Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load, DitDahA1Isa.Sd, DitDahA1Isa.Sw, DitDahA1Isa.Store)
        .map(op => d.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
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
    csr.io.resetVector.foreach(_ := io.resetVector.get)
    csr.io.rnmiVectorIn.foreach(_ := io.rnmiVector.get)
    csr.io.mimpid.foreach(_ := io.mimpid.get)
    io.sstcWake.foreach(_ := csr.io.sstcWake.get)
    io.criticalErr.foreach(_ := csr.io.criticalErr.get)
    csr.io.timeValue.foreach(_ := io.timeValue.get)
    if parameter.enableInterrupts then csr.io.interrupts.get :<= io.interrupts.get
    if parameter.enableSmrnmi then csr.io.rnmi.get :<= io.rnmi.get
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
        val lsuFastFire = !xBusy & lsuX.request.valid & downX.request.ready & downX.response.valid & lsuX.response.ready
        val vecFastFire = !xBusy & pickVec & downX.request.ready & downX.response.valid & vecX.response.ready
        when(downX.request.valid & downX.request.ready & !(lsuFastFire | vecFastFire)) { xBusy := true.B; xOwner := pickVec }
        lsuX.response.valid := ((xBusy & !xOwner) | (!xBusy & lsuX.request.valid)) & downX.response.valid
        lsuX.response.bits :<= downX.response.bits
        vecX.response.valid := ((xBusy & xOwner) | (!xBusy & pickVec)) & downX.response.valid
        vecX.response.bits :<= downX.response.bits
        downX.response.ready := xBusy.?(xOwner.?(vecX.response.ready, lsuX.response.ready),
          pickVec.?(vecX.response.ready, lsuX.request.valid & lsuX.response.ready))
        when(xBusy & downX.response.valid & downX.response.ready) { xBusy := false.B }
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
      resetHaltCause: Referable[Bool],
      traceStall: Referable[Bool], postTriggerDebug: Referable[Bool], lsuFaultWait: Referable[Bool],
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
      val timeoutPending = RegInit(false.B)
      val encoding = commitPacket.instruction.instruction
      val active = commitValid & !commitPacket.instruction.fault & isWaitReservation(parameter, commitPacket) & !takeInterrupt
      val waiting = active & lsu.io.reservationValid.get & !csr.io.wakeup.getOrElse(false.B) &
        !debugging & !stepping & !stopDispatch
      val expired = elapsed === 63.U(6)
      waitStall := waiting & !expired
      waitFault := (active & timeoutPending) | (waiting & expired & (encoding === 0x00d00073.U(32)) & csr.io.waitTimeout.get)
      timeoutPending := traceStall & waitFault
      when(!(active & expired & traceStall)) {
        elapsed := waitStall.?((elapsed + 1.U(6)).asBits.bits(5, 0).asUInt, 0.U(6))
      }
    val lmbFaultWait = if parameter.hasScoreboardLmb then !lsu.io.lmbEmpty.get & commitPacket.instruction.fault else false.B
    commit.io.input.valid := commitValid & !takeInterrupt & !waitStall & !traceStall & !lmbFaultWait & !lsuFaultWait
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
    val nmiReturn = parameter.enableSmrnmi.B & retired & retire.bits.mret & !retire.bits.instruction.fault &
      (retire.bits.instruction.instruction === 0x70200073L.U(32))
    csr.io.mnret.foreach(_ := nmiReturn)
    csr.io.debug.foreach { debug =>
      debug.enter := enterDebug
      debug.pc := resumePc.get
      val haltCause: Referable[UInt] = if parameter.enableBootStraps then resetHaltCause.?(5.U(3), 3.U(3)) else 3.U(3)
      if parameter.triggerCount > 0 then
        debug.cause := debugTriggerPending.get.?(2.U(3), debugBreakPending.get.?(1.U(3), haltReq.?(haltCause, 4.U(3))))
      else
        debug.cause := debugBreakPending.get.?(1.U(3), haltReq.?(haltCause, 4.U(3)))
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
    (retire, retired, retireCount, retirement, breakpoint, triggerFireCommit, debugTriggerBreak, debugBreak, debugReturn, nmiReturn, floatingOperands)
  private def connectDecodeAndFetchQueues(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      decodes: Seq[Instance[DitDahA1DecodeIO, DitDahA1UnitProbe]],
      instructionCount: Reg[UInt], instructionRing: Reg[Vec[FetchPacket]], instructionPackets: Referable[Vec[FetchPacket]],
      icHead: Reg[UInt], icTail: Reg[UInt],
      decodedCount: Reg[UInt], decodedRing: Reg[Vec[DecodedPacket]], decHead: Option[Reg[UInt]],
      prefix: Referable[Vec[Bool]], available: Referable[Bool], rawAvailable: Referable[Bool],
      issueCount: Referable[UInt], rawIssueCount: Referable[UInt], redirect: Referable[Bool], flushYounger: Referable[Bool],
      sleeping: Referable[Bool], stopDispatch: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Unit =
    val width = parameter.issueWidth
    val countBits = parameter.issueCountBits
    val icCap = 2 * width
    val icBits = 32 - Integer.numberOfLeadingZeros(icCap)
    val icPtrBits = 32 - Integer.numberOfLeadingZeros(icCap - 1)
    val decPtrBits = if width > 1 then 32 - Integer.numberOfLeadingZeros(width - 1) else 1
    def wrapAdd(base: Referable[UInt], delta: Referable[UInt], cap: Int, ptrBits: Int): Referable[UInt] =
      if (cap & (cap - 1)) == 0 then
        (base + delta).asBits.bits(ptrBits - 1, 0).asUInt
      else
        val sum = (0.B(1) ## base.asBits).asUInt + (0.B(1) ## delta.asBits).asUInt
        (sum >= cap.U(ptrBits + 1)).?((sum - cap.U(ptrBits + 1)).asBits.bits(ptrBits - 1, 0).asUInt, sum.asBits.bits(ptrBits - 1, 0).asUInt)
    def wrapAddConst(base: Referable[UInt], k: Int, cap: Int, ptrBits: Int): Referable[UInt] =
      if k == 0 then base else wrapAdd(base, k.U(ptrBits), cap, ptrBits)

    // Circular instructionRing & decodedRing eliminate shift muxes and sever rawIssueCount from instructionRing ICG enables.
    val rawRemaining = (decodedCount - rawIssueCount).asBits.bits(countBits - 1, 0).asUInt
    val rawDecodedFree = (width.U(countBits) - rawRemaining).asBits.bits(countBits - 1, 0).asUInt
    val rawDecodedFreeWide = (0.B(icBits - countBits) ## rawDecodedFree.asBits).asUInt
    val rawDecodeCount = (!sleeping & !stopDispatch).?((instructionCount <= rawDecodedFreeWide).?(instructionCount.asBits.bits(countBits - 1, 0).asUInt, rawDecodedFree), 0.U(countBits))
      .asBits.bits(countBits - 1, 0).asUInt
    val decodeCount = (!flushYounger).?(rawDecodeCount, 0.U(countBits))
    val decodedInput = Wire(Vec(width, new DecodedPacket(parameter)))
    for lane <- 0 until width do
      decodes(lane).io.input.bits :<= instructionPackets(lane)
      decodes(lane).io.input.valid := (lane.U(icBits) < instructionCount) & !flushYounger & !sleeping
      decodes(lane).io.output.ready := lane.U < decodeCount
      decodedInput(lane) :<= decodes(lane).io.output.bits
    io.instruction.ready := !flushYounger & !sleeping & !stopDispatch & (instructionCount <= width.U(icBits))
    val rawReceived = io.instruction.valid & !sleeping & !stopDispatch & (instructionCount <= width.U(icBits))
    val rawTotal = (rawRemaining + rawDecodeCount).asBits.bits(countBits - 1, 0).asUInt
    when(!redirect) { decodedCount := rawTotal }
    if width == 1 then
      val keepSlot0 = (decodedCount =/= 0.U) & !(rawAvailable & prefix(0))
      when(!keepSlot0) { decodedRing(0) :<= decodedInput(0) }
    else
      val dh = decHead.get
      val decTail = wrapAdd(dh, decodedCount.asBits.bits(decPtrBits - 1, 0).asUInt, width, decPtrBits)
      val decCountFull = decodedCount === width.U(countBits)
      val tailIdx = if (width & (width - 1)) == 0 then decTail else decCountFull.?(dh, decTail)
      // Pre-select each slot's decode lane from registered ring state and gate
      // writes directly from issue prefix bits; unused suffix slots are dead.
      for slot <- 0 until width do
        val slotIn = Wire(new DecodedPacket(parameter))
        slotIn :<= decodedInput(0)
        for k <- 1 until width do
          when(wrapAddConst(tailIdx, k, width, decPtrBits) === slot.U(decPtrBits)) {
            slotIn :<= decodedInput(k)
          }
        val keepSlot = (0 until width).map { m =>
          (wrapAddConst(dh, m, width, decPtrBits) === slot.U(decPtrBits)) &
            (m.U(countBits) < decodedCount) & !(rawAvailable & prefix(m))
        }.reduce(_ | _)
        when(!keepSlot) { decodedRing(slot) :<= slotIn }
      val nextDecHead = (0 until width).map { k =>
        val pos = wrapAddConst(dh, k, width, decPtrBits)
        val sel = if k == 0 then !available | !prefix(0) | prefix(width - 1)
          else available & prefix(k - 1) & !prefix(k)
        sel.?(pos.asBits, 0.B(decPtrBits))
      }.reduce(_ | _).asUInt
      when(!flushYounger) { dh := nextDecHead }.otherwise { dh := 0.U(decPtrBits) }
    val rawDecodeCountWide = (0.B(icBits - countBits) ## rawDecodeCount.asBits).asUInt
    val rawIcRemaining = (instructionCount - rawDecodeCountWide).asBits.bits(icBits - 1, 0).asUInt
    val rawIcAdded = rawReceived.?(0.B(icBits - countBits) ## io.instruction.bits.count.asBits, 0.B(icBits)).asUInt
    val rawIcTotal = (rawIcRemaining + rawIcAdded).asBits.bits(icBits - 1, 0).asUInt
    when(!redirect) { instructionCount := rawIcTotal }
    // Admission reserves a full group in the free half of the ring.
    // Only the reported prefix advances the tail and becomes visible.
    // The next write replaces any unused suffix before decode can see it.
    for slot <- 0 until icCap do
      for k <- 0 until width do
        val target = wrapAddConst(icTail, k, icCap, icPtrBits)
        when(rawReceived & (target === slot.U(icPtrBits))) {
          instructionRing(slot) :<= io.instruction.bits.packets(k)
        }
    // Precompute the wrapped positions before issue frees decode slots.
    val nextIcHead = (0 to width).map { k =>
      val pos = wrapAddConst(icHead, k, icCap, icPtrBits)
      (rawDecodeCount === k.U(countBits)).?(pos.asBits, 0.B(icPtrBits))
    }.reduce(_ | _).asUInt
    val addCount = (io.instruction.valid & io.instruction.ready).?(io.instruction.bits.count, 0.U(countBits))
    val addPtr = if countBits > icPtrBits then addCount.asBits.bits(icPtrBits - 1, 0).asUInt
      else if countBits < icPtrBits then (0.B(icPtrBits - countBits) ## addCount.asBits).asUInt else addCount
    val nextIcTail = wrapAdd(icTail, addPtr, icCap, icPtrBits)
    when(!flushYounger) {
      icHead := nextIcHead
      icTail := nextIcTail
    }.otherwise {
      icHead := 0.U(icPtrBits)
      icTail := 0.U(icPtrBits)
    }
  private def connectRetireAndCsr(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      gpr: Instance[DitDahA1GprIO, DitDahA1UnitProbe], csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      lsu: Instance[DitDahA1LsuIO, DitDahA1UnitProbe],
      vector: Option[Instance[DitDahA1VectorTopIO, DitDahA1UnitProbe]],
      retire: Referable[Decoupled[ResultPacket]], retired: Referable[Bool], retireCount: Referable[UInt],
      retirement: Referable[Vec[ResultPacket]], debugging: Referable[Bool], debugBreak: Referable[Bool],
      debugTriggerBreak: Referable[Bool], debugReturn: Referable[Bool], nmiReturn: Referable[Bool], enterWfi: Referable[Bool], enterDebug: Referable[Bool],
      takeInterrupt: Referable[Bool], takeRnmi: Referable[Bool], interruptCause: Referable[UInt], issued: Referable[Bool],
      stepping: Referable[Bool], sleeping: Referable[Bool],
      resumePc: Option[Reg[UInt]], stepIssued: Option[Reg[Bool]], sleep: Option[Reg[Bool]])
      (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Unit =
    for lane <- 0 until parameter.issueWidth do
      gpr.io.we(lane) := (lane.U < retireCount) & retirement(lane).rdWrite
      gpr.io.waddr(lane) := retirement(lane).rd
      gpr.io.wdata(lane) := retirement(lane).value
    if parameter.hasScoreboardLmb then
      gpr.io.we(parameter.issueWidth) := lsu.io.lmbWb.get.valid
      gpr.io.waddr(parameter.issueWidth) := lsu.io.lmbWb.get.rd
      gpr.io.wdata(parameter.issueWidth) := lsu.io.lmbWb.get.data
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
    csr.io.mret := retired & retire.bits.mret & !debugReturn & !nmiReturn
    csr.io.sret := retired & retire.bits.sret
    csr.io.rnmiTrap.foreach(_ := false.B)
    if parameter.enableInterrupts || parameter.enableJtag || parameter.enableSmrnmi then
      for lane <- 0 until parameter.issueWidth do
        when(retired & !debugging & (retireCount === (lane + 1).U)) { resumePc.get := (debugBreak | debugTriggerBreak).?(retire.bits.instruction.pc, retirement(lane).nextPc) }
      when(debugReturn) { resumePc.get := retire.bits.nextPc }
    if parameter.enableJtag then
      when((issued | takeInterrupt | takeRnmi) & stepping) { stepIssued.get := true.B }
    if parameter.enableInterrupts then
      sleep.get := (sleep.get | enterWfi) & !csr.io.wakeup.get & !csr.io.rnmiWakeup.getOrElse(false.B) & !csr.io.trap & !takeRnmi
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
    if parameter.enableSmrnmi then
      when(takeRnmi) {
        resumePc.get := csr.io.rnmiVector.get
        io.redirectPc := csr.io.rnmiVector.get
        csr.io.rnmiTrap.get := true.B
        csr.io.trap := false.B
        csr.io.trapPc := resumePc.get
      }
    io.status.trap := csr.io.trap | csr.io.rnmiTrap.getOrElse(false.B)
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
    else if parameter.loadQueueEntries >= 2 then DitDahA1MemoryArbiter.scalarVector(lsu.io.memory, vector.get.io.slowMem, io.data)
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
      resLoadWait: Option[Reg[Bool]], resLateLane: Option[Reg[UInt]],
      issuedCount: Referable[UInt], issuedPackets: Referable[Vec[IssuedPacket]],
      execDataReady: Referable[Bool], execution: Referable[Vec[ResultPacket]],
      execLane0Mul: Referable[Bool], execLane1Mul: Referable[Bool], execLane2Mul: Referable[Bool],
      execLane0Late: Referable[Bool], execLane1Late: Referable[Bool], execLane2Late: Referable[Bool],
      isVector: Referable[Bool], isVsetDirect: Referable[Bool], vsetVal: Referable[UInt],
      robDests: Seq[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])])
      (using Arena, Context, Block, InstanceContext): Seq[(Referable[Bool], Referable[UInt], Referable[Bool], Referable[UInt])] =
    val width = parameter.issueWidth
    val lmbWbDest = if parameter.hasScoreboardLmb then
      Seq((lsu.io.lmbWb.get.valid, lsu.io.lmbWb.get.rd, true.B, lsu.io.lmbWb.get.data))
    else Seq.empty
    val lmbDet = lsu.io.lmbDetached.getOrElse(false.B)
    lmbWbDest ++ (0 until width).map { lane =>
      val packet = commitPackets(lane)
      ((lane.U < commitCount) & packet.rdWrite, packet.rd, !packet.instruction.fault, packet.value)
    } ++ (0 until width).map { lane =>
      val packet = memoryPackets(lane)
      val isMemLane = if lane == 0 then !memoryLane1Mem & !memoryLane2Mem else if lane == 1 then memoryLane1Mem else if lane == 2 then memoryLane2Mem else false.B
      val laneReady = (!isMemLane | (if concurrent then !memoryPending | (lsu.io.output.valid & !lmbDet) else !memoryCompletion | (memoryPending & lsu.io.output.valid))) &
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
      val isLoadWaitLane = resLoadWait.map(w => w & (resLateLane.get === lane.U(2))).getOrElse(false.B)
      ((lane.U < resultCount) & packet.rdWrite, packet.rd, !isMemLane & !isLoadWaitLane & !packet.instruction.fault, packet.value)
    } ++ robDests ++ (0 until width).map { lane =>
      val packet = issuedPackets(lane).decoded
      val isExecMulLane = if lane == 0 then execLane0Mul else if lane == 1 then execLane1Mul else if lane == 2 then execLane2Mul else false.B
      val isExecLateLane = if lane == 0 then execLane0Late else if lane == 1 then execLane1Late else if lane == 2 then execLane2Late else false.B
      val isSlowBm = (parameter.enableZbb || parameter.enableZbc).B & DitDahA1BitManip.isSlowCtrl(packet.exCtrl)
      import DitDahA1Isa.*
      // Registered decode check keeps EX->IS bypass readiness off Execute/redirect/LSU critical paths.
      val isSimpleExOp = Seq(Lui, Auipc, Addi, Add, AluImmediate, AluRegister, AluWordImmediate, AluWordRegister)
        .map(op => packet.operation === op.U(operationBits)).reduce(_ | _) |
        (if parameter.enableC then packet.operation === Jal.U(operationBits) else false.B)
      val simpleExRdy = execDataReady & !packet.instruction.fault & !packet.serializing &
        !packet.floating.getOrElse(false.B) & !packet.vector.getOrElse(false.B) &
        isSimpleExOp & !isExecMulLane & !isExecLateLane & !isSlowBm
      if lane == 0 && parameter.enableVector then
        val insn = packet.instruction.instruction.asBits
        val isScalarIntRd = isVector & (insn.bits(6, 0) === 0x57.B(7)) & (insn.bits(14, 12) === 2.B(3)) & (insn.bits(31, 26) === 0x10.B(6))
        val rdV = isVector.?(insn.bits(11, 7).asUInt, packet.rd)
        val wrV = (lane.U < issuedCount) & (isVector.?(isVsetDirect | isScalarIntRd, packet.writesRd))
        val rdyV = isVector.?(isVsetDirect, simpleExRdy)
        val valV = isVsetDirect.?(vsetVal, execution(lane).value)
        (wrV, rdV, rdyV, valV)
      else
        ((lane.U < issuedCount) & packet.writesRd, packet.rd, simpleExRdy, execution(lane).value)
    }
  private def updatePipelineState(parameter: DitDahA1Parameter, concurrent: Boolean, enableLate: Boolean, enableLoadLate: Boolean,
      width: Int, countBits: Int,
      instructionCount: Reg[UInt], decodedCount: Reg[UInt],
      issuedCount: Reg[UInt], issuedPackets: Reg[Vec[IssuedPacket]],
      resultCount: Reg[UInt], resultPackets: Reg[Vec[ResultPacket]], resultOutPackets: Referable[Vec[ResultPacket]],
      resultMulPending: Option[Reg[Bool]], resultMulLane: Option[Reg[UInt]],
      issLateValid: Option[Reg[Bool]], issLateLane: Option[Reg[UInt]], issLateProd1: Option[Reg[Bool]],
      issLateKind: Option[Reg[UInt]], issLateSrc1: Option[Reg[Bool]], issLateSrc2: Option[Reg[Bool]],
      issLoadLate: Option[Reg[Bool]],
      resLateValid: Option[Reg[Bool]], resLateLane: Option[Reg[UInt]], resLateProd1: Option[Reg[Bool]],
      resLateKind: Option[Reg[UInt]], resLateSrc1: Option[Reg[Bool]], resLateSrc2: Option[Reg[Bool]],
      resLoadLate: Option[Reg[Bool]], resLoadWait: Option[Reg[Bool]],
      resLoadWaitLmb: Option[Reg[Bool]], resLoadWaitRd: Option[Reg[UInt]], resLateExtProd: Option[Reg[UInt]],
      resLateOp: Option[Reg[UInt]], resLateImm: Option[Reg[UInt]], resLateFn: Option[Reg[UInt]], resLateExCtrl: Option[Reg[UInt]],
      resLateOp1: Option[Reg[UInt]],
      resLateOp2: Option[Reg[UInt]], resLatePredPc: Option[Reg[UInt]], resLatePredHist: Option[Reg[UInt]],
      resLateRasSp: Option[Reg[UInt]], resLateRasCnt: Option[Reg[UInt]],
      issEarlyValid: Option[Reg[Bool]], issEarlyLane: Option[Reg[UInt]], issEarlyAddr: Option[Reg[UInt]],
      memoryCount: Reg[UInt], memoryPackets: Reg[Vec[ResultPacket]], memoryPending: Reg[Bool],
      memoryActiveMem: Referable[ResultPacket],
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
      vecEnqueue: Referable[Bool], robScalarEnqueue: Referable[Bool], issued: Referable[Bool], rawIssued: Referable[Bool], issueCount: Referable[UInt],
      prefix: Referable[Vec[Bool]],
      earlyLoadFired: Referable[Bool], earlyLoadLane: Referable[UInt], earlyLoadAddr: Referable[UInt],
      issueL1Late: Referable[Bool], issueL1LateKind: Referable[UInt], issueL1LateSrc1: Referable[Bool], issueL1LateSrc2: Referable[Bool],
      issueL2Late: Referable[Bool], issueL2LateProd1: Referable[Bool], issueL2LateKind: Referable[UInt], issueL2LateSrc1: Referable[Bool], issueL2LateSrc2: Referable[Bool],
      issueLdLateLanes: Seq[Referable[Bool]], issueLdLateKinds: Seq[Referable[UInt]], issueLdLateSrc1s: Seq[Referable[Bool]], issueLdLateSrc2s: Seq[Referable[Bool]],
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
      resLoadLate.foreach(_ := false.B)
      resLoadWait.foreach(_ := false.B)
      resLoadWaitLmb.foreach(_ := false.B)
      if concurrent then
        when(appendToExtra) { extraCount.get := resultCount; extraPackets.get :<= resultOutPackets; extraPending.get := memoryOperation }
          .otherwise { memoryCount := resultCount; memoryPackets :<= resultOutPackets }
      else { memoryCount := resultCount; memoryPackets :<= resultOutPackets }
    }
    if enableLoadLate then
      if parameter.hasScoreboardLmb then
        when(resLoadWait.get) {
          when(resLoadWaitLmb.get) {
            when(lsu.io.lmbWb.get.valid & (lsu.io.lmbWb.get.rd === resLoadWaitRd.get)) {
              resLateExtProd.get := lsu.io.lmbWb.get.data
              resLoadWait.get := false.B
              resLoadWaitLmb.get := false.B
            }
          }.otherwise {
            when(memoryPending & lsu.io.output.valid) {
              when(lsu.io.lmbDetached.get) {
                resLoadWaitLmb.get := true.B
                resLoadWaitRd.get := memoryActiveMem.rd
              }.otherwise {
                resLateExtProd.get := completion.value
                resLoadWait.get := false.B
              }
            }
          }
        }
      else
        when(resLoadWait.get & memoryPending & lsu.io.output.valid) {
          resLateExtProd.get := completion.value
          resLoadWait.get := false.B
        }
    val memoryFreeForExec = !resultValid &
      ((memoryCount === 0.U) | (memoryAdvance & !extraValid & !laneMemFault)) &
      !(if parameter.enableVector then vecCommitConsume else false.B)
    val extraFreeForExec = if concurrent then
      !resultValid & (!extraValid | memoryAdvance) & !(extraPending.get & !memoryPending)
    else false.B
    when(executed & !robScalarEnqueue) {
      // Unconditionally capture execution payloads into free downstream buffers; only narrow counts depend on branch/fault/LSU.
      resultPackets :<= execution
      when(memoryFreeForExec) { memoryPackets :<= execution }
      if concurrent then when(extraFreeForExec) { extraPackets.get :<= execution }
      if enableLate then
        val lp = Wire(new IssuedPacket(parameter))
        lp :<= issuedPackets(0)
        if width >= 2 then when(issLateLane.get === 1.U(2)) { lp :<= issuedPackets(1) }
        if width >= 3 then when(issLateLane.get === 2.U(2)) { lp :<= issuedPackets(2) }
        resLateLane.get := issLateLane.get
        resLateProd1.get := issLateProd1.get
        resLateKind.get := issLateKind.get
        resLateSrc1.get := issLateSrc1.get
        resLateSrc2.get := issLateSrc2.get
        resLateOp.get := lp.decoded.operation
        resLateImm.get := lp.decoded.immediate
        resLateFn.foreach(_ := lp.decoded.functionCode.get)
        resLateExCtrl.get := lp.decoded.exCtrl
        resLateOp1.get := lp.operand1
        resLateOp2.get := lp.operand2
        resLatePredPc.get := lp.decoded.instruction.predictedPc.getOrElse(0.U(64))
        resLatePredHist.get := lp.decoded.instruction.predictedHistory.getOrElse(0.U(64))
        resLateRasSp.get := lp.decoded.instruction.rasSp.getOrElse(0.U(4))
        resLateRasCnt.get := lp.decoded.instruction.rasCnt.getOrElse(0.U(5))
      when(execDirectCommit) {
        resultCount := 0.U
        commitCount := executedCount
        commitPackets :<= execution
      }.otherwise {
        when(execDirectFire | execDirectSimple) {
          resultCount := 0.U
          if concurrent then
            when(execDirectFire.?(execAppendToExtra, execSimpleAppend & (!memoryAdvance | laneMemFault))) {
              extraCount.get := executedCount; extraPending.get := execDirectFire
            }.otherwise { memoryCount := executedCount }
          else { memoryCount := executedCount }
        }.otherwise {
          resultCount := executedCount
          resultMulPending.foreach(_ := execHasMul)
          resultMulLane.foreach(_ := execLane2Mul.?(2.U(2), execLane1Mul.?(1.U(2), 0.U(2))))
          if enableLate then
            val notKilled0 = (issLateLane.get === 0.U(2)) | (!lane0Mispred & !execution(0).instruction.fault)
            val keepLate = issLateValid.get & notKilled0 & !(lane1Mispred & (issLateLane.get === 2.U(2)))
            resLateValid.get := keepLate
            if enableLoadLate then
              val keepLoadLate = keepLate & issLoadLate.get
              resLoadLate.get := keepLoadLate
              val ldInResultNow = resultValid
              val lmbDetNow = lsu.io.lmbDetached.getOrElse(false.B)
              val ldDetachedHere = !ldInResultNow & memoryPending & lsu.io.output.valid & lmbDetNow
              val ldDoneHere = !ldInResultNow & ((memoryPending & lsu.io.output.valid & !lmbDetNow) | (!memoryPending & (memoryCount =/= 0.U)))
              resLoadWait.get := keepLoadLate & !ldDoneHere
              resLoadWaitLmb.foreach(_ := keepLoadLate & ldDetachedHere)
              resLoadWaitRd.foreach(r => when(keepLoadLate & ldDetachedHere) { r := memoryActiveMem.rd })
              when(keepLoadLate & ldDoneHere) {
                resLateExtProd.get := memoryPending.?(completion.value, memoryActiveMem.value)
              }
        }
      }
      issuedCount := 0.U
      issLateValid.foreach(_ := false.B)
      issLoadLate.foreach(_ := false.B)
      issEarlyValid.foreach(_ := false.B)
    }
    when((issuedCount =/= 0.U) & !executed) { issEarlyValid.foreach(_ := false.B) }
    if parameter.enableVector then
      when(vecEnqueue | robScalarEnqueue) {
        issuedCount := 0.U
        issLateValid.foreach(_ := false.B)
        issLoadLate.foreach(_ := false.B)
        issEarlyValid.foreach(_ := false.B)
      }
    when(rawIssued) {
      for lane <- 0 until width do issuedPackets(lane) :<= issues(lane).io.output.bits
    }
    when(issued) {
      issuedCount := issueCount
      issEarlyValid.foreach(_ := earlyLoadFired & (earlyLoadLane < issueCount))
      issEarlyLane.foreach(_ := earlyLoadLane)
      issEarlyAddr.foreach(_ := earlyLoadAddr)
      if enableLate then
        val takeL1 = prefix(1) & issueL1Late
        val takeL2 = if width >= 3 then prefix(2) & issueL2Late else false.B
        val takeLd = (0 until width).map(l => prefix(l) & issueLdLateLanes(l))
        val anyLd = if enableLoadLate then takeLd.reduce(_ | _) else false.B
        val ldLane = Wire(UInt(2)); ldLane := 0.U(2)
        val ldKind = Wire(UInt(2)); ldKind := issueLdLateKinds(0)
        val ldSrc1 = Wire(Bool()); ldSrc1 := issueLdLateSrc1s(0)
        val ldSrc2 = Wire(Bool()); ldSrc2 := issueLdLateSrc2s(0)
        for l <- 1 until width do
          when(takeLd(l)) {
            ldLane := l.U(2); ldKind := issueLdLateKinds(l)
            ldSrc1 := issueLdLateSrc1s(l); ldSrc2 := issueLdLateSrc2s(l)
          }
        issLateValid.get := anyLd | takeL1 | takeL2
        issLoadLate.foreach(_ := anyLd)
        issLateLane.get := anyLd.?(ldLane, takeL2.?(2.U(2), 1.U(2)))
        issLateProd1.get := !anyLd & takeL2 & issueL2LateProd1
        issLateKind.get := anyLd.?(ldKind, takeL2.?(issueL2LateKind, issueL1LateKind))
        issLateSrc1.get := anyLd.?(ldSrc1, takeL2.?(issueL2LateSrc1, issueL1LateSrc1))
        issLateSrc2.get := anyLd.?(ldSrc2, takeL2.?(issueL2LateSrc2, issueL1LateSrc2))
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
        issLoadLate.foreach(_ := false.B)
        issEarlyValid.foreach(_ := false.B)
      }
    when(redirect) {
      instructionCount := 0.U
      decodedCount := 0.U
      issuedCount := 0.U
      resultCount := 0.U
      resultMulPending.foreach(_ := false.B)
      issLateValid.foreach(_ := false.B)
      issLoadLate.foreach(_ := false.B)
      issEarlyValid.foreach(_ := false.B)
      resLateValid.foreach(_ := false.B)
      resLoadLate.foreach(_ := false.B)
      resLoadWait.foreach(_ := false.B)
      resLoadWaitLmb.foreach(_ := false.B)
      memoryCount := 0.U
      memorySplitFault.foreach(_ := false.B)
      commitCount := 0.U
      if concurrent then { extraCount.get := 0.U; extraPending.get := false.B; memoryPending := false.B }
    }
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

  private def computeLateAndOut(parameter: DitDahA1Parameter, enableLate: Boolean, enableLoadLate: Boolean,
      secondaryAlu: DitDahA1Parameter,
      resultPackets: Referable[Vec[ResultPacket]], resultActiveMem: Referable[ResultPacket],
      mulDiv: Option[Instance[DitDahA1MulDivIO, DitDahA1UnitProbe]],
      resultMulPending: Option[Reg[Bool]], resultMulLane: Option[Reg[UInt]],
      resLateValid: Option[Reg[Bool]], resLateLane: Option[Reg[UInt]], resLateProd1: Option[Reg[Bool]],
      resLateKind: Option[Reg[UInt]], resLateSrc1: Option[Reg[Bool]], resLateSrc2: Option[Reg[Bool]],
      resLoadLate: Option[Reg[Bool]], resLateExtProd: Option[Reg[UInt]],
      resLateOp: Option[Reg[UInt]], resLateImm: Option[Reg[UInt]], resLateFn: Option[Reg[UInt]],
      resLateExCtrl: Option[Reg[UInt]], resLateOp1: Option[Reg[UInt]], resLateOp2: Option[Reg[UInt]],
      resLatePredPc: Option[Reg[UInt]])
      (using Arena, Context, Block, InstanceContext) =
    val width = parameter.issueWidth
    val (lateProdVal, lateAluVal, lateBrTaken, lateBrMispred, lateBrNextPc, lateBrPc, lateBrCompressed) = if enableLate then
      val intraProd = if width >= 3 then resLateProd1.get.?(resultPackets(1).value, resultPackets(0).value) else resultPackets(0).value
      val prod = if enableLoadLate then resLoadLate.get.?(resLateExtProd.get, intraProd) else intraProd
      val inA = resLateSrc1.get.?(prod, resLateOp1.get)
      val inB = resLateSrc2.get.?(prod, resLateOp2.get)
      val lp = Wire(new ResultPacket(parameter))
      lp :<= resultPackets(0)
      if width >= 2 then when(resLateLane.get === 1.U(2)) { lp :<= resultPackets(1) }
      if width >= 3 then when(resLateLane.get === 2.U(2)) { lp :<= resultPackets(2) }
      val (av, bt, bm, bnpc) = DitDahA1Alu.lateEval(secondaryAlu, resLateOp.get, lp.instruction.instruction,
        lp.instruction.pc, lp.instruction.length, resLateImm.get, resLateFn, resLateExCtrl.get,
        inA, inB, lp.instruction.predictedTaken, resLatePredPc.get)
      when(resLateValid.get & (resLateKind.get === 2.U(2))) { resultActiveMem.storeData := prod }
      (prod, av, bt, bm, bnpc, lp.instruction.pc, lp.instruction.length === 2.U(3))
    else (0.U(64), 0.U(64), false.B, false.B, 0.U(64), 0.U(64), false.B)
    val resultOutPackets = Wire(Vec(width, new ResultPacket(parameter)))
    for lane <- 0 until width do
      resultOutPackets(lane) :<= resultPackets(lane)
      mulDiv.foreach { resource =>
        val isThisMul = resultMulPending.get & (if width >= 2 then resultMulLane.get === lane.U(2) else (lane == 0).B)
        when(isThisMul) { resultOutPackets(lane).value := resource.io.output.bits }
        if lane == 1 then
          // Reduce three operands before carry propagation. Both instructions
          // retain their own destination, result and retirement slot.
          val a = resource.io.wordSum.get.asBits
          val b = resource.io.wordCarry.get.asBits
          val c = resLateSrc1.get.?(resLateOp2.get, resLateOp1.get).asBits.bits(31, 0)
          val sum = a ^ b ^ c
          val carry = ((a & b) | (a & c) | (b & c)).bits(30, 0) ## 0.B(1)
          val word = (sum.asUInt + carry.asUInt).asBits.bits(31, 0)
          when(resLateValid.get & (resLateKind.get === 3.U(2))) {
            resultOutPackets(lane).value :=
              (word.bit(31).?(BigInt("ffffffff", 16).B(32), 0.B(32)) ## word).asUInt
          }
      }
      if enableLate then
        val isThisLate = resLateValid.get & (resLateLane.get === lane.U(2))
        when(isThisLate & (resLateKind.get === 0.U(2))) { resultOutPackets(lane).value := lateAluVal }
        when(isThisLate & (resLateKind.get === 1.U(2))) {
          resultOutPackets(lane).nextPc := lateBrNextPc
          resultOutPackets(lane).branchTaken.foreach(_ := lateBrTaken)
        }
        when(isThisLate & (resLateKind.get === 2.U(2))) { resultOutPackets(lane).storeData := lateProdVal }
    (lateBrTaken, lateBrMispred, lateBrNextPc, lateBrPc, lateBrCompressed, resultOutPackets)

  private def computeExecControl(parameter: DitDahA1Parameter, secondaryAlu: DitDahA1Parameter,
      issuedCount: Referable[UInt], issuedPackets: Referable[Vec[IssuedPacket]],
      execute: Instance[DitDahA1ExecuteIO, DitDahA1UnitProbe], execution: Referable[Vec[ResultPacket]],
      execLane0Late: Referable[Bool], execLane1Late: Referable[Bool], execLane2Late: Referable[Bool])
      (using Arena, Context, Block, InstanceContext) =
    val width = parameter.issueWidth
    val issuedPacket = issuedPackets(0)
    val lane1AddImm = Wire(UInt(64)); lane1AddImm := 0.U(64)
    val lane2AddImm = Wire(UInt(64)); lane2AddImm := 0.U(64)
    for lane <- 1 until width do
      val (addImmL, _, _) = DitDahA1Alu.result(secondaryAlu, issuedPackets(lane), execution(lane))
      if lane == 1 then lane1AddImm := addImmL
      if lane == 2 then lane2AddImm := addImmL
    val control = Seq(DitDahA1Isa.Beq, DitDahA1Isa.Branch, DitDahA1Isa.Jal, DitDahA1Isa.Jalr)
      .map(op => issuedPacket.decoded.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
    val resolved = control & !execution(0).instruction.fault & !execLane0Late
    val predictedOffset = if parameter.enableBranchPrediction then issuedPacket.decoded.instruction.predictedTaken
      .?(issuedPacket.decoded.immediate, issuedPacket.decoded.instruction.length) else issuedPacket.decoded.instruction.length
    val predictedPc = if parameter.branchPredictorEntries != 0 then
      issuedPacket.decoded.instruction.predictedTaken.?(issuedPacket.decoded.instruction.predictedPc.get,
        (issuedPacket.decoded.instruction.pc + issuedPacket.decoded.instruction.length).asBits.bits(63, 0).asUInt)
      else (issuedPacket.decoded.instruction.pc + predictedOffset).asBits.bits(63, 0).asUInt
    val conditional = (issuedPacket.decoded.operation === DitDahA1Isa.Beq.U(DitDahA1Isa.operationBits)) |
      (issuedPacket.decoded.operation === DitDahA1Isa.Branch.U(DitDahA1Isa.operationBits))
    val jalrOp = issuedPacket.decoded.operation === DitDahA1Isa.Jalr.U(DitDahA1Isa.operationBits)
    val jalrP = issuedPacket.operand1.asBits ^ issuedPacket.decoded.immediate.asBits
    val jalrG = issuedPacket.operand1.asBits & issuedPacket.decoded.immediate.asBits
    val predK = predictedPc.asBits
    val jalrCout = (jalrG.bits(62, 1) | (jalrP.bits(62, 1) & ~predK.bits(62, 1))) ## jalrG.bits(0, 0)
    val jalrTargetMatch = !predK.bit(0) & ((jalrP.bits(63, 1) ^ jalrCout) === predK.bits(63, 1))
    val d = issuedPacket.decoded
    val direct = if parameter.branchPredictorEntries != 0 then
      DitDahA1Alu.directMiss(d.instruction.pc, d.immediate,
        d.instruction.length, d.instruction.predictedTaken,
        d.instruction.predictedPc.get)
    else execute.io.jumpTarget =/= predictedPc
    val mismatch = conditional.?(execute.io.conditionalRedirect,
      jalrOp.?(!jalrTargetMatch, direct))
    val (rawResolved1, mismatch1, conditional1, taken1, nextPc1, branchPc1) = if width >= 2 then
      DitDahA1Alu.lane1ControlAndMemory(parameter, issuedCount > 1.U, issuedPackets(1), execution(1), lane1AddImm)
    else (false.B, false.B, false.B, false.B, 0.U(64), 0.U(64))
    val (rawResolved2, mismatch2, conditional2, taken2, nextPc2, branchPc2) = if width >= 3 then
      DitDahA1Alu.lane1ControlAndMemory(parameter, issuedCount > 2.U, issuedPackets(2), execution(2), lane2AddImm)
    else (false.B, false.B, false.B, false.B, 0.U(64), 0.U(64))
    (resolved, conditional, mismatch,
      rawResolved1 & !execLane1Late, mismatch1, conditional1, taken1, nextPc1, branchPc1,
      rawResolved2 & !execLane2Late, mismatch2, conditional2, taken2, nextPc2, branchPc2)

  private def connectViptAndExLoad(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
      enableLoadLate: Boolean, issuedValid: Referable[Bool], issuedCount: Referable[UInt],
      issuedPackets: Referable[Vec[IssuedPacket]], resultActiveMem: Referable[ResultPacket],
      memoryValid: Referable[Bool], memoryPending: Referable[Bool], memoryFaultReg: Referable[Bool],
      memoryCompletion: Referable[Bool], extraValid: Referable[Bool], resultValid: Referable[Bool],
      triggersActive: Referable[Bool], redirect: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): (Referable[Bool], Referable[UInt]) =
    val width = parameter.issueWidth
    io.viptHint.foreach { vh =>
      val resOrdLoad = resultValid & resultActiveMem.load & !resultActiveMem.store & !resultActiveMem.atomic &
        !resultActiveMem.instruction.fault & (resultActiveMem.memorySize <= 3.U(3))
      val isOrdLoad = (0 until width).map { l =>
        val d = issuedPackets(l).decoded
        (l.U < issuedCount) & !d.instruction.fault & !d.serializing & !d.floating.getOrElse(false.B) &
          Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load)
            .map(op => d.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      }
      val sel1 = if width >= 2 then !isOrdLoad(0) & isOrdLoad(1) else false.B
      val sel2 = if width >= 3 then !isOrdLoad(0) & !isOrdLoad(1) & isOrdLoad(2) else false.B
      val op1_16 = Wire(UInt(16)); op1_16 := issuedPackets(0).operand1.asBits.bits(15, 0).asUInt
      val imm_16 = Wire(UInt(16)); imm_16 := issuedPackets(0).decoded.immediate.asBits.bits(15, 0).asUInt
      if width >= 2 then when(sel1) { op1_16 := issuedPackets(1).operand1.asBits.bits(15, 0).asUInt; imm_16 := issuedPackets(1).decoded.immediate.asBits.bits(15, 0).asUInt }
      if width >= 3 then when(sel2) { op1_16 := issuedPackets(2).operand1.asBits.bits(15, 0).asUInt; imm_16 := issuedPackets(2).decoded.immediate.asBits.bits(15, 0).asUInt }
      val va16 = (op1_16 + imm_16).asBits.bits(15, 0)
      vh.valid := (resOrdLoad | (issuedValid & isOrdLoad.reduce(_ | _))) & !redirect
      vh.word := resOrdLoad.?(resultActiveMem.address.asBits.bits(15, 3).asUInt, va16.bits(15, 3).asUInt)
    }
    if enableLoadLate then
      val cands = (0 until width).map { l =>
        val d = issuedPackets(l).decoded
        val olderFault = (0 until l).map(k => issuedPackets(k).decoded.instruction.fault).foldLeft[Referable[Bool]](false.B)(_ | _)
        val youngerOverwrite = ((l + 1) until width).map { k =>
          val yd = issuedPackets(k).decoded
          (k.U < issuedCount) & yd.writesRd & (yd.rd === d.rd)
        }.foldLeft[Referable[Bool]](false.B)(_ | _)
        (l.U < issuedCount) & d.writesRd & (d.rd =/= 0.U(5)) & !d.instruction.fault & !olderFault & !youngerOverwrite &
          !d.serializing & !d.floating.getOrElse(false.B) & !d.fpWrite.getOrElse(false.B) & !d.vector.getOrElse(false.B) &
          Seq(DitDahA1Isa.Ld, DitDahA1Isa.Lw, DitDahA1Isa.Lwu, DitDahA1Isa.Load)
            .map(op => d.operation === op.U(DitDahA1Isa.operationBits)).reduce(_ | _)
      }
      val memSafeForLdLate = !memoryValid | (!memoryPending & !memoryFaultReg & !memoryCompletion)
      val any = issuedValid & memSafeForLdLate & !extraValid & !resultValid & !triggersActive &
        cands.reduce(_ | _)
      val rd = Wire(UInt(5)); rd := issuedPackets(0).decoded.rd
      if width >= 2 then when(cands(1)) { rd := issuedPackets(1).decoded.rd }
      if width >= 3 then when(cands(2)) { rd := issuedPackets(2).decoded.rd }
      (any, rd)
    else (false.B, 0.U(5))

  private def computeExecDirect(parameter: DitDahA1Parameter, concurrent: Boolean,
      issuedCount: Referable[UInt], issuedPackets: Referable[Vec[IssuedPacket]], execution: Referable[Vec[ResultPacket]],
      resolved: Referable[Bool], mismatch: Referable[Bool], resolved1: Referable[Bool], mismatch1: Referable[Bool],
      isVector: Referable[Bool], execHasMul: Referable[Bool], issLateValid: Option[Reg[Bool]],
      executeOutValid: Referable[Bool], resultValid: Referable[Bool],
      memoryValid: Referable[Bool], memoryAdvance: Referable[Bool], memoryPending: Referable[Bool],
      memoryClear: Referable[Bool], memoryFault: Referable[Bool], memoryFaultReg: Referable[Bool],
      memoryLane1Mem: Referable[Bool], memoryLane2Mem: Referable[Bool],
      memoryActiveMem: Referable[ResultPacket], completion: Referable[ResultPacket],
      extraValid: Referable[Bool], commitValid: Referable[Bool], retired: Referable[Bool],
      commitPacket: Referable[ResultPacket], vecCommitConsume: Referable[Bool], vecQEmpty: Referable[Bool],
      redirect: Referable[Bool], lateRedirect: Referable[Bool], interruptEligible: Referable[Bool],
      triggersActive: Referable[Bool])
      (using Arena, Context, Block, InstanceContext) =
    val width = parameter.issueWidth
    val commitClear = !commitValid | (retired & !commitPacket.csrWrite)
    val execLane1Mem = Wire(Bool())
    execLane1Mem := (if width >= 2 then (issuedCount > 1.U) & !(resolved & mismatch) & !execution(0).instruction.fault & (execution(1).load | execution(1).store) & !execution(1).instruction.fault else false.B)
    val execLane2Mem = Wire(Bool())
    execLane2Mem := (if width >= 3 then (issuedCount > 2.U) & !(resolved & mismatch) & !(resolved1 & mismatch1) & !execution(0).instruction.fault & !execution(1).instruction.fault & (execution(2).load | execution(2).store) & !execution(2).instruction.fault else false.B)
    // Select LSU input lane from registered decode state so lsu.io.input.ready does not depend on execute/mismatch.
    val selLane0Mem = isMemDecoded(parameter, issuedPackets(0).decoded) |
      (issuedPackets(0).decoded.operation === DitDahA1Isa.AmoaddD.U(DitDahA1Isa.operationBits)) |
      (issuedPackets(0).decoded.operation === DitDahA1Isa.Atomic.U(DitDahA1Isa.operationBits))
    val selLane1Mem = if width >= 2 then (issuedCount > 1.U) & !selLane0Mem & isMemDecoded(parameter, issuedPackets(1).decoded) else false.B
    val selLane2Mem = if width >= 3 then (issuedCount > 2.U) & !selLane0Mem & !selLane1Mem & isMemDecoded(parameter, issuedPackets(2).decoded) else false.B
    val execActiveMem = Wire(new ResultPacket(parameter))
    execActiveMem :<= execution(0)
    if width >= 2 then when(selLane1Mem) { execActiveMem :<= execution(1) }
    if width >= 3 then when(selLane2Mem) { execActiveMem :<= execution(2) }
    val execMemOp = ((execution(0).load | execution(0).store) & !execution(0).instruction.fault) | execLane1Mem | execLane2Mem
    val execMemAppend = (memoryActiveMem.load | memoryActiveMem.store) & !memoryActiveMem.atomic &
      (execActiveMem.load | execActiveMem.store) & !execActiveMem.atomic & !execActiveMem.instruction.fault
    val execAppend = if !concurrent then false.B else memoryValid & !extraValid & !memoryFaultReg & !memoryClear & execMemAppend
    // A fault can arrive while the registered head still looks healthy.
    // Veto both LSU handshakes on that cycle, before cancellation is visible.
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
    val icPtrBits = 32 - Integer.numberOfLeadingZeros(icCap - 1)
    val decPtrBits = if width > 1 then 32 - Integer.numberOfLeadingZeros(width - 1) else 1
    val instructionCount = RegInit(0.U(icBits))
    val icHead = RegInit(0.U(icPtrBits))
    val icTail = RegInit(0.U(icPtrBits))
    val instructionRing = Reg(Vec(icCap, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    val instructionPackets = Wire(Vec(icCap, new FetchPacket(hypervisor = parameter.enableHypervisorMode)))
    for lane <- 0 until icCap do
      instructionPackets(lane) :<= instructionRing(lane)
      for h <- 0 until icCap do
        when(icHead === h.U(icPtrBits)) { instructionPackets(lane) :<= instructionRing((h + lane) % icCap) }
    val decodedCount = RegInit(0.U(countBits))
    val decodedValid = decodedCount =/= 0.U
    val decHead = Option.when(width > 1)(RegInit(0.U(decPtrBits)))
    val decodedRing = Reg(Vec(width, new DecodedPacket(parameter)))
    val decodedPackets = Wire(Vec(width, new DecodedPacket(parameter)))
    for lane <- 0 until width do
      decodedPackets(lane) :<= decodedRing(lane)
      decHead.foreach { dh =>
        for h <- 0 until width do
          when(dh === h.U(decPtrBits)) { decodedPackets(lane) :<= decodedRing((h + lane) % width) }
      }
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
    val concurrent = parameter.loadQueueEntries >= 2
    val extraCount = Option.when(concurrent)(RegInit(0.U(countBits)))
    val extraPackets = Option.when(concurrent)(Reg(Vec(width, new ResultPacket(parameter))))
    val extraPending = Option.when(concurrent)(RegInit(false.B))
    val extraValid = extraCount.map(_ =/= 0.U).getOrElse(false.B)
    val executePending = Option.when(parameter.enableM || parameter.floatingPointBits != 0)(RegInit(false.B))
    val resultMulPending = Option.when(parameter.enableM)(RegInit(false.B))
    val resultMulLane = Option.when(parameter.enableM && width >= 2)(RegInit(0.U(2)))
    val enableLate = width >= 2
    val enableLoadLate = enableLate && parameter.enableViptFast
    val issLateValid = Option.when(enableLate)(RegInit(false.B))
    val issLateLane = Option.when(enableLate)(Reg(UInt(2)))
    val issLateProd1 = Option.when(enableLate)(Reg(Bool()))
    val issLateKind = Option.when(enableLate)(Reg(UInt(2)))
    val issLateSrc1 = Option.when(enableLate)(Reg(Bool()))
    val issLateSrc2 = Option.when(enableLate)(Reg(Bool()))
    val issLoadLate = Option.when(enableLoadLate)(RegInit(false.B))
    val resLateValid = Option.when(enableLate)(RegInit(false.B))
    val resLateLane = Option.when(enableLate)(Reg(UInt(2)))
    val resLateProd1 = Option.when(enableLate)(Reg(Bool()))
    val resLateKind = Option.when(enableLate)(Reg(UInt(2)))
    val resLateSrc1 = Option.when(enableLate)(Reg(Bool()))
    val resLateSrc2 = Option.when(enableLate)(Reg(Bool()))
    val resLoadLate = Option.when(enableLoadLate)(RegInit(false.B))
    val resLoadWait = Option.when(enableLoadLate)(RegInit(false.B))
    val resLoadWaitLmb = Option.when(enableLoadLate && parameter.hasScoreboardLmb)(RegInit(false.B))
    val resLoadWaitRd = Option.when(enableLoadLate && parameter.hasScoreboardLmb)(Reg(UInt(5)))
    val resLateExtProd = Option.when(enableLoadLate)(Reg(UInt(64)))
    val resLateOp = Option.when(enableLate)(Reg(UInt(DitDahA1Isa.operationBits)))
    val resLateImm = Option.when(enableLate)(Reg(UInt(64)))
    val resLateFn = Option.when(enableLate && parameter.enableC)(Reg(UInt(4)))
    val resLateExCtrl = Option.when(enableLate)(Reg(UInt(DitDahA1BitManip.ctrlBits)))
    val resLateOp1 = Option.when(enableLate)(Reg(UInt(64)))
    val resLateOp2 = Option.when(enableLate)(Reg(UInt(64)))
    val resLatePredPc = Option.when(enableLate)(Reg(UInt(64)))
    val resLatePredHist = Option.when(enableLate)(Reg(UInt(64)))
    val resLateRasSp = Option.when(enableLate)(Reg(UInt(4)))
    val resLateRasCnt = Option.when(enableLate)(Reg(UInt(5)))
    val issEarlyValid = Option.when(parameter.enableEarlyLoad)(RegInit(false.B))
    val issEarlyLane = Option.when(parameter.enableEarlyLoad)(Reg(UInt(2)))
    val issEarlyAddr = Option.when(parameter.enableEarlyLoad)(Reg(UInt(16)))
    val resumePc = Option.when(parameter.enableInterrupts || parameter.enableJtag || parameter.enableSmrnmi)(RegInit(parameter.resetVector.U(64)))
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
    val vp = DitDahA1BackendHelpers.allocVectorPipeRegs(parameter)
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
    val lmbEmpty = lsu.io.lmbEmpty.getOrElse(true.B)
    val lmbBusyMask = lsu.io.lmbBusyMask.getOrElse(0.U(32))
    val enterDebug = if parameter.enableJtag then bootedOk & stopDispatch & !issuedValid & !resultValid & !memoryValid &
      !commitValid & !extraValid & !executePending.getOrElse(false.B) & !resultMulPending.getOrElse(false.B) &
      !issLateValid.getOrElse(false.B) & !resLateValid.getOrElse(false.B) & lsu.io.idle.get & vectorIdle & lmbEmpty else false.B
    io.idle.foreach(_ := (instructionCount === 0.U) & !decodedValid & !issuedValid & !resultValid &
      !memoryValid & !commitValid & !extraValid & !executePending.getOrElse(false.B) & !resultMulPending.getOrElse(false.B) &
      !issLateValid.getOrElse(false.B) & !resLateValid.getOrElse(false.B) & vectorIdle & !sleeping & !stopDispatch &
      lsu.io.storeBufferEmpty.getOrElse(true.B) & lmbEmpty)
    io.debug.foreach { debug =>
      debug.mode := debugging
      debug.haltedByReq := csr.io.debug.get.cause === 3.U(3)
    }
    execute.io.debugMode.foreach(_ := debugging)
    lsu.io.debugMode.foreach(_ := debugging)
    lsu.io.snoopAlert.foreach(_ :<= io.snoopAlert.get)
    lsu.io.viptMiss.foreach(_ := io.viptMiss.get)
    val sbEmpty = lsu.io.storeBufferEmpty.getOrElse(true.B)
    connectExecuteAndLsu(parameter, io, execute, csr, lsu, gpr, mulDiv, fpu, vector, issuedPacket, commitCsr, commitPacket)
    val checkPacket = if parameter.triggerCount > 0 && parameter.enableSsnpm then
      val packet = Wire(new ResultPacket(parameter))
      packet :<= resultPacket
      val executeRead = DitDahA1Lsu.executeLoad(parameter, resultPacket.instruction.instruction)
      packet.address := DitDahA1Memory.maskedAddress(parameter, resultPacket.address,
        lsu.io.pointerMask.get & !executeRead, lsu.io.virtualPointers.getOrElse(false.B))
      packet
    else resultPacket
    val (triggersActive, trigHold, resultTrigFire, postTriggerDebug, icountFlush) =
      DitDahA1BackendDebug.connectTriggers(parameter, io, csr, triggers, debugging, resultValid, checkPacket,
        trigChecked, trigFireReg)
    triggers.foreach { trig =>
      trig.io.checkExecHalfword := checkPacket.instruction.length === 2.U(3)
    }
    // Completed data operations keep ownership until their architectural event.
    val regularInterruptEligible = if parameter.enableInterrupts then
      csr.io.interruptPending.get & !debugging & (!stepping | stepAllowIrq) & !stopDispatch
    else false.B
    val rnmiEligible = if parameter.enableSmrnmi then
      csr.io.rnmiPending.get & !debugging & (!stepping | stepAllowIrq) & !stopDispatch
    else false.B
    val interruptEligible = regularInterruptEligible | rnmiEligible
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
    val takeAnyInterrupt = interruptEligible & !traceStall & !memoryPending & vectorIdle & !vecInPipe & sbEmpty & lmbEmpty &
      (if concurrent then !extraValid & !(memoryValid & (memoryPacket.load | memoryPacket.store | memoryLane1Mem | memoryLane2Mem))
       else !memorySplitFault.getOrElse(false.B)) &
      !(commitValid & (commitPacket.load | commitPacket.store | commitLane1Mem | commitLane2Mem | commitPacket.instruction.fault))
    val takeRnmi = parameter.enableSmrnmi.B & rnmiEligible & takeAnyInterrupt
    val takeInterrupt = regularInterruptEligible & !rnmiEligible & takeAnyInterrupt
    val rnmiCause64 = if parameter.enableSmrnmi then (1.B(1) ## io.rnmi.get.cause.asBits).asUInt else 0.U(64)
    val interruptCause = if parameter.enableInterrupts then csr.io.interruptCause.get else 0.U(64)
    val effectiveIrqCause = takeRnmi.?(rnmiCause64, interruptCause)
    val lsuFaultWait = if concurrent then commitPacket.instruction.fault & (memoryPending | extraPending.getOrElse(false.B)) else false.B
    val (retire, retired, retireCount, retirement, breakpoint, triggerFireCommit, debugTriggerBreak, debugBreak, debugReturn, nmiReturn, floatingOperands) =
      connectCommitStage(parameter, commit, csr, lsu, commitCount, commitValid, commitPackets, commitCsr,
        decodedPackets(0), takeAnyInterrupt, debugging, stepping, stopDispatch, enterDebug, haltReq,
        io.debug.flatMap(_.resetHaltCause).getOrElse(false.B),
        traceStall, postTriggerDebug, lsuFaultWait, resumePc, debugBreakPending, debugTriggerPending, stepIssued)
    triggers.foreach { t =>
      val finalTrap = takeInterrupt | (retired & retire.bits.instruction.fault & !debugging & !debugBreak & !debugTriggerBreak)
      val triggerIrqCause = csr.io.triggerCsr.get.trapDestVirt.?(
        (interruptCause - 1.U(64)).asBits.bits(63, 0).asUInt, interruptCause)
      t.io.commitTriggerFire := triggerFireCommit
      t.io.commitTriggerMask := retire.bits.triggerMask.get
      t.io.commitRetire := retired & !debugging & !retire.bits.instruction.fault & !takeAnyInterrupt
      t.io.commitTrap := finalTrap
      t.io.commitTrapCause := takeInterrupt.?(triggerIrqCause, retire.bits.instruction.cause)
    }
    val enterWfi = retired & retire.bits.wfi & !retire.bits.instruction.fault & !debugging & !stepping
    val retryStore = if parameter.enableVector && parameter.enableMisaligned then
      retrySplitStore(csr, retire.bits, retired, issuedPacket, takeAnyInterrupt, enterDebug)
    else false.B
    val (pmpUpdate, translationUpdate) = connectTranslationMaintenance(parameter, io, retire, retired)
    vector.foreach { v =>
      v.io.tlbInvalidate.foreach { inv =>
        inv := (retired & (translationUpdate | pmpUpdate | retire.bits.csrWrite |
          retire.bits.mret | retire.bits.sret | retire.bits.instruction.fault)) |
          takeAnyInterrupt | enterDebug |
          io.invalidateTranslation.getOrElse(false.B) |
          io.translationMaintenance.map(_.valid).getOrElse(false.B)
      }
    }
    val redirect = takeAnyInterrupt | (retired & (retire.bits.instruction.fault | retire.bits.mret | retire.bits.sret |
      pmpUpdate | translationUpdate | retire.bits.fenceI)) | enterWfi | enterDebug | icountFlush |
      (parameter.enableJtag.B & postTriggerDebug)
    if parameter.iCacheBytes != 0 || parameter.wideUncachedFetch then io.invalidate.get := retired & (retire.bits.fenceI | pmpUpdate | translationUpdate)
    val commitReady = !commitValid | retired
    val resultActiveMem = Wire(new ResultPacket(parameter))
    resultActiveMem :<= resultPacket
    if width >= 2 then when(resultLane1Mem) { resultActiveMem :<= resultPackets(1) }
    if width >= 3 then when(resultLane2Mem) { resultActiveMem :<= resultPackets(2) }
    val secondaryAlu = parameter.copy(enableZbc = false)
    val (lateBrTaken, lateBrMispred, lateBrNextPc, lateBrPc, lateBrCompressed, resultOutPackets) =
      computeLateAndOut(parameter, enableLate, enableLoadLate, secondaryAlu, resultPackets, resultActiveMem,
        mulDiv, resultMulPending, resultMulLane,
        resLateValid, resLateLane, resLateProd1, resLateKind, resLateSrc1, resLateSrc2,
        resLoadLate, resLateExtProd, resLateOp, resLateImm, resLateFn, resLateExCtrl,
        resLateOp1, resLateOp2, resLatePredPc)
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
      target.rdWrite := original.rdWrite & !lsu.io.lmbDetached.getOrElse(false.B)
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
    val append = if !concurrent then false.B else memoryValid & !extraValid & !memoryFaultReg & !memoryClear &
      (memAppend | (memoryPending & nonMemoryAppend))
    val resultLsuValid = Wire(Bool())
    val resLoadWaitActive = resLoadWait.getOrElse(false.B)
    val resultAdvance = resultValid & !trigHold & !resLoadWaitActive & (memorySlotReady | append) &
      (!memoryOperation | (resultLsuValid & lsu.io.input.ready)) & !redirect &
      (if concurrent then !interruptEligible | !memoryOperation else true.B)
    val lateBrActive = if enableLate then resultValid & !resLoadWaitActive & resLateValid.get & (resLateKind.get === 1.U(2)) else false.B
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
    val execDataReady = issuedValid & !isVector & (!longOperation | (executePending.getOrElse(false.B) & longReady))
    execute.io.input.valid := execDataReady & !redirect & !lateRedirect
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
    val execLane0Late = if enableLoadLate then issLateValid.get & (issLateLane.get === 0.U(2)) else false.B
    val execLane1Late = if enableLate then issLateValid.get & (issLateLane.get === 1.U(2)) else false.B
    val execLane2Late = if enableLate && width >= 3 then issLateValid.get & (issLateLane.get === 2.U(2)) else false.B
    val (resolved, conditional, mismatch,
      resolved1, mismatch1, conditional1, taken1, nextPc1, branchPc1,
      resolved2, mismatch2, conditional2, taken2, nextPc2, branchPc2) =
      computeExecControl(parameter, secondaryAlu, issuedCount, issuedPackets, execute, execution,
        execLane0Late, execLane1Late, execLane2Late)
    val lane0MispredRaw = resolved & mismatch
    val lane1MispredRaw = !lane0MispredRaw & !execution(0).instruction.fault & resolved1 & mismatch1
    val execCountRaw = lane0MispredRaw.?(1.U(countBits), if width >= 2 then lane1MispredRaw.?(2.U(countBits), issuedCount) else issuedCount)
    val (vecEnqueue, vecCanPipeAfter, vecCommitConsume, vecCommitCount, vecCommitResults,
      robScalarCanEnqueue, robScalarEnqueue, isVsetDirect, vsetVal, robDests) =
      DitDahA1BackendHelpers.connectVector(parameter, vector, vp,
        csr, execute, execution, issuedValid, issuedCount, execCountRaw, issuedPacket, isVector, retryStore,
        resultValid, memoryValid, memorySafeScalar, commitValid, commitPacket, commitSafeScalar, retired, extraValid,
        redirect, lateRedirect, interruptEligible, stepping, debugging, triggersActive)
    robScalarCanEnqueueWire := robScalarCanEnqueue
    val lane0Mispred = executed & lane0MispredRaw
    val lane1Mispred = executed & lane1MispredRaw
    val lane2Mispred = executed & !lane0Mispred & !lane1Mispred & !execution(0).instruction.fault & resolved2 & mismatch2
    // Redirect needs no winner priority. Keep arbitration on the PC path.
    val earlyRedirect = executed & (lane0MispredRaw |
      (!execution(0).instruction.fault &
        ((resolved1 & mismatch1) | (resolved2 & mismatch2))))
    applyEarlyLoadEx(parameter, io, issEarlyValid, issEarlyLane, issEarlyAddr, execution, sbEmpty,
      (resolved & mismatch) | execution(0).instruction.fault, !(resolved & mismatch) & !execution(0).instruction.fault & resolved1 & mismatch1)
    val execLane0Mul = isMulDecoded(issuedPacket.decoded)
    val execLane1Mul = if width >= 2 then (issuedCount > 1.U) & !(resolved & mismatch) & !execution(0).instruction.fault & isMulDecoded(issuedPackets(1).decoded) else false.B
    val execLane2Mul = if width >= 3 then (issuedCount > 2.U) & !(resolved & mismatch) & !(resolved1 & mismatch1) & !execution(0).instruction.fault & isMulDecoded(issuedPackets(2).decoded) else false.B
    val execHasMul = execLane0Mul | execLane1Mul | execLane2Mul
    val captureIssue = Wire(Bool())
    val nextHead = issues.head.io.output.bits
    val selectMul = (1 until width).map { lane =>
      val select = Reg(Bool())
      val head = nextHead.decoded
      val headLong = (head.operation ===
        DitDahA1Isa.Arithmetic.U(DitDahA1Isa.operationBits)) &
        !head.floating.getOrElse(false.B) &
        !head.vector.getOrElse(false.B) & !head.instruction.fault
      val earlier = (1 until lane).foldLeft[Referable[Bool]](headLong) {
        (prev, k) => prev | isMulDecoded(issues(k).io.output.bits.decoded)
      }
      val mul = isMulDecoded(issues(lane).io.output.bits.decoded)
      when(captureIssue) { select := !earlier & mul }
      select
    }
    connectFpuAndMulDiv(parameter, fpu, mulDiv, csr, execute, issuedValid,
      issuedPackets, isFloating, isDiv, executePending, resultMulPending,
      executed, execHasMul, selectMul.lift(0).getOrElse(false.B),
      selectMul.lift(1).getOrElse(false.B), resultAdvance, redirect,
      lateRedirect)
    fpu.foreach { resource =>
      // Isolate the aligner inputs from integer execution fanout.
      val a = Reg(UInt(64))
      val b = Reg(UInt(64))
      when(captureIssue & nextHead.decoded.floating.get) {
        a := nextHead.operand1
        b := nextHead.operand2
      }
      resource.io.input.bits.a := a
      resource.io.input.bits.b := b
    }
    DitDahA1BackendDebug.applyTriggerResult(parameter, resultValid, resultTrigFire,
      trigDebugReg, trigTvalReg, trigMaskReg, trigGvaReg, resultOutPackets(0))
    DitDahA1BackendDebug.updateTriggerPipe(triggers, resultValid, trigHold,
      trigChecked, trigFireReg, trigDebugReg, trigTvalReg, trigMaskReg, trigGvaReg,
      resultAdvance, redirect, lateRedirect)
    connectPredictionUpdate(parameter, io, redirect, resultAdvance, lateBrActive,
      lateBrPc, lateBrNextPc, lateBrTaken, lateBrMispred, lateBrCompressed,
      resLatePredHist, resLateRasSp, resLateRasCnt,
      executed, issuedPackets, execution(0), resolved, conditional, mismatch,
      resolved1, conditional1, mismatch1, taken1, nextPc1, branchPc1,
      resolved2, conditional2, mismatch2, taken2, nextPc2, branchPc2)
    val flushYounger = redirect | lateRedirect | earlyRedirect
    val (exLoadValid, exLoadRd) = connectViptAndExLoad(parameter, io, enableLoadLate,
      issuedValid, issuedCount, issuedPackets, resultActiveMem,
      memoryValid, memoryPending, memoryFaultReg, memoryCompletion, extraValid, resultValid, triggersActive, redirect)
    val destinations = buildDestinations(parameter, concurrent, enableLate,
      commitCount, commitPackets, memoryCount, memoryPackets, memoryLane1Mem, memoryLane2Mem,
      memoryPending, memoryCompletion, completion, lsu,
      extraCount, extraPackets, extraLane1Mem, extraLane2Mem, extraPending,
      resultCount, resultOutPackets, memoryOperation, resultLane1Mem, resultLane2Mem,
      resLoadWait, resLateLane,
      issuedCount, issuedPackets, execDataReady, execution,
      execLane0Mul, execLane1Mul, execLane2Mul, execLane0Late, execLane1Late, execLane2Late,
      isVector, isVsetDirect, vsetVal, robDests)
    val (commitClear, execActiveMem, execAppend, execDirectMem, laneMemFault, execSimpleAppend, execDirectSimple, execDirectCommit) =
      computeExecDirect(parameter, concurrent, issuedCount, issuedPackets, execution, resolved, mismatch, resolved1, mismatch1,
        isVector, execHasMul, issLateValid, execute.io.output.valid, resultValid,
        memoryValid, memoryAdvance, memoryPending, memoryClear, memoryFault, memoryFaultReg,
        memoryLane1Mem, memoryLane2Mem, memoryActiveMem, completion,
        extraValid, commitValid, retired, commitPacket, vecCommitConsume, vecQEmpty,
        redirect, lateRedirect, interruptEligible, triggersActive)
    val older = issuedValid | resultValid | memoryValid | commitValid | !vecQEmpty | !sbEmpty | !lmbEmpty
    val independentFma = computeIndependentFma(parameter, decodedPackets(0), extraValid, memoryPending,
      issuedCount, issuedPacket, resultCount, resultPacket, memoryCount, memoryPacket, commitCount, commitPacket)
    // Back-to-back vector ops with stable VL and vstart stream into the vector queue.
    val (vectorOverlap, vecBlockScalar) = DitDahA1BackendHelpers.computeVectorOverlap(parameter, decodedPackets(0), csr, vp,
      issuedValid, issuedCount, issuedPacket, isVector, execution(0), execDirectCommit, earlyRedirect,
      vecEnqueue, robScalarEnqueue, vecCanPipeAfter, vecCommitConsume, vecCommitCount, vecCommitResults(0),
      resultValid, memoryValid, memorySafeScalar, extraValid, commitValid, commitPacket, commitSafeScalar, retired,
      interruptEligible, stepping, debugging)
    val allowSerialOverlap = (independentFma | vectorOverlap) & sbEmpty & lmbEmpty
    val wawBlockMask: Referable[UInt] = if !parameter.hasScoreboardLmb then 0.U(32) else lmbBusyMask
    if parameter.hasScoreboardLmb then
      val youngerWrites = (0 until width).map { l =>
        val d = decodedPackets(l)
        ((l.U < decodedCount) & d.writesRd & !d.fpWrite.getOrElse(false.B) & !d.instruction.fault, d.rd)
      } ++ (0 until width).map { l =>
        val d = issuedPackets(l).decoded
        ((l.U < issuedCount) & d.writesRd & !d.fpWrite.getOrElse(false.B) & !d.instruction.fault, d.rd)
      } ++ (0 until width).map { l =>
        val p = resultPackets(l)
        ((l.U < resultCount) & p.rdWrite & !p.fpWrite.getOrElse(false.B) & !p.instruction.fault, p.rd)
      } ++ (0 until width).map { l =>
        val p = extraPackets.get(l)
        ((l.U < extraCount.get) & p.rdWrite & !p.fpWrite.getOrElse(false.B) & !p.instruction.fault, p.rd)
      }
      val pipeWriteMask = ((1 until 32).reverse.map { r =>
        youngerWrites.map { case (v, rd) => v & (rd === r.U(5)) }.reduce(_ | _).asBits
      }.reduce(_ ## _) ## 0.B(1)).asUInt
      lsu.io.lmbBlockMask.get := pipeWriteMask
    val csrBlocked = csrInFlight & !(vectorOverlap & commitSafeScalar & !issuedValid & !resultValid & !memoryValid)
    val executionAvailable = !executePending.getOrElse(false.B) | (executed & allowSerialOverlap)
    val rawAvailable = (!issuedValid | executed | vecEnqueue) & !vecBlockScalar & !csrBlocked & executionAvailable & !sleeping & !stopDispatch &
      (if parameter.enableJtag then !debugging | !older else true.B)
    val available = Wire(Bool())
    available := (!issuedValid | executed | vecEnqueue) & !vecBlockScalar & !csrBlocked & executionAvailable & !flushYounger & !sleeping & !stopDispatch &
      (if parameter.enableJtag then !debugging | !older else true.B)
    val robScalarOnly = if parameter.enableVector then !vecQEmpty | (issuedValid & isVector) else false.B
    val forceSingle = if parameter.enableVector then decodedPackets(0).vector.get else false.B
    val (prefix, stalled, issueCount, rawIssueCount, issueL1Late, issueL1LateKind, issueL1LateSrc1, issueL1LateSrc2,
      issueL2Late, issueL2LateProd1, issueL2LateKind, issueL2LateSrc1, issueL2LateSrc2,
      issueLdLateLanes, issueLdLateKinds, issueLdLateSrc1s, issueLdLateSrc2s) =
      connectIssueStage(parameter, enableLate, enableLoadLate, exLoadValid, exLoadRd, decodedCount, decodedPackets, issues, gpr,
        destinations, lmbBusyMask, wawBlockMask, floatingOperands, older, allowSerialOverlap, available, rawAvailable, forceSingle, robScalarOnly, flushYounger, sleeping, stepping, debugging, triggersActive)
    // The lanes form a contiguous prefix. Keep the population count off
    // the control path for issue and late-operand selection.
    val issued = available & prefix(0)
    val rawIssued = rawAvailable & prefix(0)
    captureIssue := rawIssued
    val (earlyLoadFired, earlyLoadLane, earlyLoadAddr) = computeEarlyLoad(parameter, io, csr, gpr,
      concurrent, enableLate, decodedCount, decodedPackets, issuedValid, issuedCount, issuedPackets,
      resultValid, resultCount, resultPackets, resultPacket, resultActiveMem, memoryOperation,
      resultLane1Mem, resultLane2Mem, resultMulPending, resultMulLane, resLateValid, resLateLane,
      memoryValid, memoryCount, memoryPackets, memoryPacket, memoryActiveMem, memoryPending,
      memoryLane1Mem, memoryLane2Mem, extraValid, extraCount, extraPackets, extraPending,
      extraLane1Mem, extraLane2Mem, commitCount, commitPackets, issEarlyValid, issEarlyLane, issEarlyAddr,
      execLane1Late, execLane2Late, available & sbEmpty, sleeping, debugging, stepping, triggersActive)
    connectDecodeAndFetchQueues(parameter, io, decodes, instructionCount, instructionRing, instructionPackets,
      icHead, icTail, decodedCount, decodedRing, decHead, prefix, available, rawAvailable, issueCount, rawIssueCount, redirect, flushYounger, sleeping, stopDispatch)
    io.redirect := flushYounger
    io.redirectPc := redirect.?(retire.bits.nextPc, lateRedirect.?(lateBrNextPc, lane0Mispred.?(execution(0).nextPc, lane1Mispred.?(nextPc1, nextPc2))))
    io.debug.foreach { debug =>
      when(debugging & retired & retire.bits.instruction.fault) { io.redirectPc := breakpoint.?(debug.entryPc, debug.exceptionPc) }
      when(enterDebug) { io.redirectPc := debug.entryPc }
    }
    resultLsuValid := resultValid & !trigHold & !resLoadWaitActive & memoryOperation & commitClear & !redirect &
      !interruptEligible &
      (if concurrent then ((memoryClear & !extraValid) | append) & !memoryFault
       else !memoryPending & memoryClear)
    lsu.io.input.valid := resultLsuValid | execDirectMem
    lsu.io.input.bits :<= execActiveMem
    when(resultValid) { lsu.io.input.bits :<= resultActiveMem }
    val execDirectFire = execDirectMem & lsu.io.input.ready
    lsu.io.storeAllowed := (if concurrent then !memoryValid | memoryPending else memoryClear) & commitClear & !redirect & !memoryFaultReg
    lsu.io.output.ready := (if concurrent then true.B else memoryValid & memoryPending & commitReady) & !redirect
    if parameter.enableJtag then
      when((debugging | stopDispatch) & !memoryPending & !extraPending.getOrElse(false.B) & !redirect) { lsu.io.output.ready := true.B }
    lsu.io.cancel.foreach(_ := memoryFaultReg | (commitValid & commitPacket.instruction.fault) | redirect)
    connectRetireAndCsr(parameter, io, gpr, csr, lsu, vector, retire, retired, retireCount, retirement,
      debugging, debugBreak, debugTriggerBreak, debugReturn, nmiReturn, enterWfi, enterDebug, takeInterrupt, takeRnmi, interruptCause,
      issued, stepping, sleeping, resumePc, stepIssued, sleep)
    val issuedOp1 = if width >= 2 then issuedPackets(1).decoded.operation else 0.U(DitDahA1Isa.operationBits)
    val issuedOp2 = if width >= 3 then issuedPackets(2).decoded.operation else 0.U(DitDahA1Isa.operationBits)
    DitDahA1BackendHpm.connect(
      parameter, io, csr, retired, retire.bits.instruction.fault, commitCount, retirement,
      issuedPacket.decoded.operation, issuedOp1, issuedOp2, lane0Mispred, conditional, lane1Mispred, conditional1,
      lane2Mispred, conditional2, lateRedirect, decodedValid, issued
    )
    val appendToExtra = append & (!memoryAdvance | laneMemFault)
    val execAppendToExtra = execAppend & (!memoryAdvance | laneMemFault)
    val executedCount = lane0Mispred.?(1.U(countBits), if width >= 2 then lane1Mispred.?(2.U(countBits), issuedCount) else issuedCount)
    updatePipelineState(parameter, concurrent, enableLate, enableLoadLate, width, countBits,
      instructionCount, decodedCount, issuedCount, issuedPackets,
      resultCount, resultPackets, resultOutPackets, resultMulPending, resultMulLane,
      issLateValid, issLateLane, issLateProd1, issLateKind, issLateSrc1, issLateSrc2, issLoadLate,
      resLateValid, resLateLane, resLateProd1, resLateKind, resLateSrc1, resLateSrc2,
      resLoadLate, resLoadWait, resLoadWaitLmb, resLoadWaitRd, resLateExtProd,
      resLateOp, resLateImm, resLateFn, resLateExCtrl, resLateOp1, resLateOp2,
      resLatePredPc, resLatePredHist, resLateRasSp, resLateRasCnt,
      issEarlyValid, issEarlyLane, issEarlyAddr,
      memoryCount, memoryPackets, memoryPending, memoryActiveMem, memorySplitFault,
      extraCount, extraPackets, extraPending, commitCount, commitPackets,
      issues, lsu, execution, completion, headCompletion, tailCompletion,
      retired, memoryAdvance, laneMemFault, memoryLane1Mem, memoryLane2Mem, memoryFault,
      extraValid, extraLane1Mem, extraLane2Mem,
      vecCommitConsume, vecCommitCount, vecCommitResults, interruptEligible,
      resultAdvance, appendToExtra, memoryOperation,
      executed, executedCount, execDirectFire, execDirectSimple, execDirectCommit, execAppendToExtra, execSimpleAppend,
      execHasMul, execLane1Mul, execLane2Mul, lane0Mispred, lane1Mispred,
      vecEnqueue, robScalarEnqueue, issued, rawIssued, issueCount, prefix, earlyLoadFired, earlyLoadLane, earlyLoadAddr,
      issueL1Late, issueL1LateKind, issueL1LateSrc1, issueL1LateSrc2,
      issueL2Late, issueL2LateProd1, issueL2LateKind, issueL2LateSrc1, issueL2LateSrc2,
      issueLdLateLanes, issueLdLateKinds, issueLdLateSrc1s, issueLdLateSrc2s,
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
    DitDahA1BackendHelpers.connectDvProbe(parameter, io, probe, csr, vector, vp.commitIsVecDisp, debugging, debugBreak, debugTriggerBreak, takeAnyInterrupt, retired, redirect, retireCount, issueCount,
      Seq(instructionCount, decodedCount, issuedCount, resultCount, memoryCount, commitCount) ++ extraCount.toSeq,
      decodedValid, stalled, retirement, resumePc, effectiveIrqCause)
    DitDahA1BackendDebug.connectHwTrace(parameter, io, csr, retire, retired, retireCount, retirement,
      debugging, debugBreak, debugTriggerBreak, triggerFireCommit, postTriggerDebug, takeAnyInterrupt, resumePc, effectiveIrqCause)
    DitDahA1CoreFormal.backend(
      parameter, memoryValid, memoryCount, memoryPackets, memoryPending, memoryClear,
      memoryActiveMem, memoryFaultReg, completion, laneMemFault,
      enterDebug, debugBreakPending, haltReq, csr.io.debug.map(_.cause),
      issued, decodedPackets(0), sbEmpty
    )

