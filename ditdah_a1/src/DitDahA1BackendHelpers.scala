// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

final case class VectorPipeRegs(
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

object DitDahA1BackendHelpers:
  def vecRobShape(qDepth: Int): (Int, Int, Int) =
    if qDepth >= 4 then (16, 4, 5) else (1, 1, 1)
  def packVecRob(pkt: Referable[ResultPacket])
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
  def unpackVecRob(parameter: DitDahA1Parameter, e: Referable[VecRobEntry])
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

  def evalDirectVset(parameter: DitDahA1Parameter, insnBits: Referable[Bits],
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

  def mergeVecCommit(parameter: DitDahA1Parameter, orig: Referable[ResultPacket], c: Referable[VectorCommit])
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

  def connectVector(parameter: DitDahA1Parameter,
      vector: Option[Instance[DitDahA1VectorTopIO, DitDahA1UnitProbe]],
      vp: VectorPipeRegs,
      csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      execute: Instance[DitDahA1ExecuteIO, DitDahA1UnitProbe],
      execution: Referable[Vec[ResultPacket]],
      issuedValid: Referable[Bool], issuedCount: Referable[UInt], execCountRaw: Referable[UInt],
      issuedPacket: Referable[IssuedPacket],
      isVector: Referable[Bool], retryStore: Referable[Bool],
      resultValid: Referable[Bool], memoryValid: Referable[Bool], memorySafeScalar: Referable[Bool],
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

      // An older, non-faulting ALU group already advancing into commit
      // retains priority over vector completion and store permission.
      val passingScalar = memorySafeScalar & !stepping & !debugging & !triggersActive
      val pipeClearForEnqueue = !redirect & !lateRedirect & !robFull & !qSerial &
        !resultValid & (!memoryValid | passingScalar) & !extraValid &
        !(commitValid & !commitSafeScalar & !commitIsDirectVset & (!commitPacket.vector.get | commitPacket.instruction.fault)) &
        !interruptEligible &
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

  def connectDvProbe(parameter: DitDahA1Parameter, io: Interface[DitDahA1BackendIO],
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
      if parameter.enableInterrupts || parameter.enableSmrnmi then
        when(takeInterrupt) {
          tracePc(0) := resumePc.get
          traceInstruction(0) := 0.U(32)
          traceFetchTag(0) := 0.U(8)
          traceNextPc(0) := io.redirectPc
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
        if parameter.enableInterrupts || parameter.enableSmrnmi then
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

  def computeVectorOverlap(parameter: DitDahA1Parameter,
      decoded0: Referable[DecodedPacket], csr: Instance[DitDahA1CsrIO, DitDahA1UnitProbe],
      vp: VectorPipeRegs, issuedValid: Referable[Bool], issuedCount: Referable[UInt],
      issuedPacket: Referable[IssuedPacket], isVector: Referable[Bool],
      execution0: Referable[ResultPacket], execDirectCommit: Referable[Bool], earlyRedirect: Referable[Bool],
      vecEnqueue: Referable[Bool], robScalarEnqueue: Referable[Bool], vecCanPipeAfter: Referable[Bool],
      vecCommitConsume: Referable[Bool], vecCommitCount: Referable[UInt], vecCommitResult: Referable[ResultPacket],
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
        !decoded0.serializing & !decoded0.floating.getOrElse(false.B) & !DitDahA1Backend.isMulDecoded(parameter, decoded0) &
        (decPureAlu | decPureBr) &
        !vp.vecQSerial.get & !interruptEligible & !stepping & !debugging &
        !resultValid & !memoryValid & !extraValid & !commitVecUnsafe &
        (csr.io.vector.get.view.vstart === 0.U) &
        (!issuedValid | (isVector & vecEnqueue & vecCanPipeAfter) | issuedSafeScalar)
      // Co-retiring scalar entries remain visible to GPR forwarding for
      // the whole cycle. Release issue when the entire group leaves.
      val countBits = parameter.issueCountBits
      val retiring = if robCntBits > countBits then (0.B(robCntBits - countBits) ## vecCommitCount.asBits).asUInt
        else vecCommitCount.asBits.bits(robCntBits - 1, 0).asUInt
      val vecLastCleanConsume = (vp.vecQCount.get === retiring) & vecCommitConsume & !interruptEligible &
        !vecCommitResult.instruction.fault & !vecCommitResult.rdWrite & !vecCommitResult.fpWrite.getOrElse(false.B) &
        !vecCommitResult.vectorCsrUpdate.get.writeVtypeVl & !issuedValid
      val vecBlockScalar = ((!vp.vecQEmpty & !vecLastCleanConsume) | (issuedValid & isVector)) &
        !decoded0.vector.get & !decRobScalar
      (vectorOverlap | csrOverlap, vecBlockScalar)

  def allocVectorPipeRegs(parameter: DitDahA1Parameter)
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

