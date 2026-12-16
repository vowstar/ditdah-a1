// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1DebugModuleIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val hartsReset = Flipped(Bool())
  val hartsResetVec = Flipped(Vec(parameter.hartCount, Bool()))
  val ndmreset = Aligned(Bool())
  val harts = Flipped(Vec(parameter.hartCount, new DebugHartPort(parameter.enableBootStraps)))
  val dmi = Flipped(new DmiPort)
  val memory = Flipped(new MemoryPort(parameter))
  val memoryHart = Flipped(UInt(4))
  val sba = Option.when(parameter.enableDebugSba)(Aligned(new AxiBundle(AxiParameter(parameter.physicalAddressBits, 64, 1))))
  val extResetHaltReq = Option.when(parameter.enableBootStraps)(Flipped(Bool()))
  val debugWake = Option.when(parameter.enableAlwaysOnClock)(Aligned(Bool()))

private object DebugProgram:
  val exception = 0x80
  val access = 0x100
  val program = 0x180
  val data = program + 32
  val dataHi = data + 8
  val scratch0 = data + 16
  val scratch1 = data + 24
  val flags = 0x200
  val halted = 0x208
  val failed = 0x210
  val nop = 0x00000013
  val ebreak = 0x00100073
  def csr(rd: Int, address: Int, rs: Int, operation: Int): Int =
    ((address & 0xfff) << 20) | (rs << 15) | (operation << 12) | (rd << 7) | 0x73
  def csrSwap(r: Int): Int = csr(r, 0x7b2, r, 1)
  def auipc(rd: Int): Int = (rd << 7) | 0x17
  def lui(rd: Int, imm20: Int): Int = ((imm20 & 0xfffff) << 12) | (rd << 7) | 0x37
  def loadI(rd: Int, rs1: Int, funct3: Int, offset: Int): Int =
    ((offset & 0xfff) << 20) | (rs1 << 15) | (funct3 << 12) | (rd << 7) | 0x03
  def storeI(rs2: Int, rs1: Int, funct3: Int, offset: Int): Int =
    (((offset >> 5) & 0x7f) << 25) | (rs2 << 20) | (rs1 << 15) | (funct3 << 12) | ((offset & 31) << 7) | 0x23
  def load(r: Int, offset: Int): Int = loadI(r, r, 2, offset)
  def store(offset: Int): Int = storeI(0, 8, 2, offset)
  def branch(offset: Int): Int = ((offset >> 12 & 1) << 31) | ((offset >> 5 & 63) << 25) |
    (8 << 15) | ((offset >> 1 & 15) << 8) | ((offset >> 11 & 1) << 7) | 0x63
  def jump(offset: Int): Int = ((offset >> 20 & 1) << 31) | ((offset >> 1 & 1023) << 21) |
    ((offset >> 11 & 1) << 20) | ((offset >> 12 & 255) << 12) | 0x6f
  val saveStatus = Seq(csrSwap(8), 0x20437, csr(8, 0x300, 8, 3), csr(0, 0x7b3, 8, 1))
  val restoreStatus = Seq(csr(8, 0x7b3, 0, 2), csr(0, 0x300, 8, 1), csrSwap(8))
  val entry = saveStatus ++ Seq(auipc(8), store(halted - 16), auipc(8), load(8, flags - 24),
    branch(-8), 0xfff40413, branch(12), csrSwap(8), jump(access - 48)) ++ restoreStatus ++ Seq(0x7b200073)
  val progbufHandler = saveStatus ++ Seq(auipc(8), store(failed - exception - 16)) ++ restoreStatus ++ Seq(ebreak, nop)

@generator
object DitDahA1DebugModule extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1DebugModuleIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1DebugModule"
  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.enableJtag && parameter.debugBase.nonEmpty, "Debug module requires a dedicated memory window")
    val io = summon[Interface[DitDahA1DebugModuleIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val harts = parameter.hartCount
    val active = RegInit(false.B)
    val ndmreset = RegInit(false.B)
    val selectBits = math.max(1, 32 - Integer.numberOfLeadingZeros(harts - 1))
    val selected = RegInit(0.U(selectBits))
    val hasel = RegInit(false.B)
    val hawindow = RegInit(0.U(harts))
    val halt = Seq.fill(harts)(RegInit(false.B))
    val resume = Seq.fill(harts)(RegInit(false.B))
    val acknowledged = Seq.fill(harts)(RegInit(false.B))
    val haveReset = Seq.fill(harts)(RegInit(true.B))
    val resetHaltReq = Seq.fill(harts)(RegInit(false.B))
    val resetHaltPending = Seq.fill(harts)(RegInit(false.B))
    val extBootSampled = Option.when(parameter.enableBootStraps)(RegInit(false.B))
    val extResetHaltPending = Option.when(parameter.enableBootStraps)(RegInit(false.B))
    val haltGroup = Seq.fill(harts)(RegInit(0.U(2)))
    val haltGroupPending = Seq.fill(harts)(RegInit(false.B))
    val prevMode = Seq.fill(harts)(RegInit(false.B))
    val data = RegInit(0.U(64))
    val dataHi = RegInit(0.U(64))
    val scratch0 = RegInit(0.U(64))
    val scratch1 = RegInit(0.U(64))
    val savedX9 = RegInit(false.B)
    val savedX10 = RegInit(false.B)
    val inAccessFault = RegInit(false.B)
    val program = Seq.fill(8)(RegInit(0.U(32)))
    val command = RegInit(0.U(32))
    val autoexec = RegInit(false.B)
    val autoexecDataHi = RegInit(0.U(3))
    val autoexecProgbuf = RegInit(0.U(8))
    val owner = RegInit(0.U(selectBits))
    val busy = RegInit(false.B)
    val started = RegInit(false.B)
    val error = RegInit(0.U(3))
    // Quick Access FSM: 0=idle/normal, 1=halting, 2=executing progbuf, 3=resuming
    val quickState = RegInit(0.U(2))
    val quickFailed = RegInit(false.B)
    val base = parameter.debugBase.get
    io.ndmreset := ndmreset

    val hartReset = (0 until harts).map(n => io.hartsReset | io.hartsResetVec(n))
    val justHalted = (0 until harts).map(n => !hartReset(n) & io.harts(n).mode & !prevMode(n))
    val groupTriggered = (1 to 3).map { g =>
      (0 until harts).map(n => justHalted(n) & (haltGroup(n) === g.U(2))).reduce(_ | _)
    }
    val groupFire = (0 until harts).map { n =>
      (1 to 3).map(g => (haltGroup(n) === g.U(2)) & groupTriggered(g - 1)).reduce(_ | _)
    }
    for n <- 0 until harts do
      prevMode(n) := !hartReset(n) & io.harts(n).mode
      val quickHalt = (quickState === 1.U(2)) & (owner === n.U(selectBits))
      val extHaltN: Referable[Bool] = if n == 0 then extResetHaltPending.getOrElse(false.B) else false.B
      io.harts(n).haltReq := (active & (halt(n) | resetHaltPending(n) | quickHalt | haltGroupPending(n))) | extHaltN
      io.harts(n).resetHaltCause.foreach(_ := (active & resetHaltPending(n)) | extHaltN)
      io.harts(n).entryPc := base.U(64)
      io.harts(n).exceptionPc := (base + DebugProgram.exception).U(64)
      when(active & groupFire(n) & (!io.harts(n).mode | resume(n))) { haltGroupPending(n) := true.B }
      when(io.harts(n).mode) {
        resetHaltPending(n) := false.B
        if n == 0 then extResetHaltPending.foreach(_ := false.B)
        when(!resume(n)) { haltGroupPending(n) := false.B }
      }
      when(resume(n) & !io.harts(n).mode) { resume(n) := false.B; acknowledged(n) := true.B }
      when(hartReset(n)) {
        haveReset(n) := true.B; resume(n) := false.B; acknowledged(n) := false.B; haltGroupPending(n) := false.B
        when(active & resetHaltReq(n)) { resetHaltPending(n) := true.B }
        if n == 0 then
          for (pending, extReq) <- extResetHaltPending.zip(io.extResetHaltReq) do
            when(extReq) { pending := true.B }
      }
    for ((sampled, pending), extReq) <- extBootSampled.zip(extResetHaltPending).zip(io.extResetHaltReq) do
      when(!sampled) {
        sampled := true.B
        when(extReq) { pending := true.B }
      }

    // Quick Access FSM transitions
    val ownerHalted = (0 until harts).map(n => (owner === n.U(selectBits)) & io.harts(n).mode).reduce(_ | _)
    val ownerHaltedByReq = (0 until harts).map(n => (owner === n.U(selectBits)) & io.harts(n).haltedByReq).reduce(_ | _)
    val ownerReset = (0 until harts).map(n => (owner === n.U(selectBits)) & hartReset(n)).reduce(_ | _)
    val wrongHalt = (quickState === 1.U(2)) & ownerHalted & !ownerHaltedByReq
    when(active & !ownerReset) {
      when((quickState === 1.U(2)) & ownerHalted & ownerHaltedByReq) { quickState := 2.U(2) }
      when((quickState === 3.U(2)) & !ownerHalted) { quickState := 0.U(2); busy := false.B; started := false.B }
    }

    val exists = selected < harts.U(selectBits + 1)
    val selMask = (0 until harts).map(n => (selected === n.U(selectBits)) | (hasel & hawindow.asBits.bit(n)))
    val anySelExist = selMask.reduce(_ | _)
    val haltedPrimary = (0 until harts).map(n => (selected === n.U(selectBits)) & io.harts(n).mode).reduce(_ | _)
    val primaryReset = (0 until harts).map(n => (selected === n.U(selectBits)) & hartReset(n)).reduce(_ | _)
    val anyHalted = (0 until harts).map(n => selMask(n) & !hartReset(n) & io.harts(n).mode).reduce(_ | _)
    val allHalted = exists & (0 until harts).map(n => !selMask(n) | (!hartReset(n) & io.harts(n).mode)).reduce(_ & _)
    val anyRunning = (0 until harts).map(n => selMask(n) & !hartReset(n) & !io.harts(n).mode).reduce(_ | _)
    val allRunning = exists & (0 until harts).map(n => !selMask(n) | (!hartReset(n) & !io.harts(n).mode)).reduce(_ & _)
    val anyUnavail = (0 until harts).map(n => selMask(n) & hartReset(n)).reduce(_ | _)
    val allUnavail = exists & (0 until harts).map(n => !selMask(n) | hartReset(n)).reduce(_ & _)
    val anyNonexistent = !exists
    val allNonexistent = !anySelExist
    val anyAck = (0 until harts).map(n => selMask(n) & acknowledged(n)).reduce(_ | _)
    val allAck = exists & (0 until harts).map(n => !selMask(n) | acknowledged(n)).reduce(_ & _)
    val anyHaveReset = (0 until harts).map(n => selMask(n) & haveReset(n)).reduce(_ | _)
    val allHaveReset = exists & (0 until harts).map(n => !selMask(n) | haveReset(n)).reduce(_ & _)
    val status = 0.B(12) ## allHaveReset.asBits ## anyHaveReset.asBits ##
      allAck.asBits ## anyAck.asBits ## allNonexistent.asBits ## anyNonexistent.asBits ##
      allUnavail.asBits ## anyUnavail.asBits ##
      allRunning.asBits ## anyRunning.asBits ## allHalted.asBits ## anyHalted.asBits ## 0xa3.B(8)

    val haltsum0Bits = (0 until harts).reverse.map(n => io.harts(n).mode.asBits).reduce(_ ## _)
    val haltsum0 = (if harts < 32 then (0.B(32 - harts) ## haltsum0Bits) else haltsum0Bits).asUInt
    val selectedGroup = Wire(UInt(2))
    selectedGroup := 0.U(2)
    for n <- 0 until harts do when(selected === n.U(selectBits)) { selectedGroup := haltGroup(n) }

    val request = io.dmi.request
    val replyValid = RegInit(false.B)
    val replyData = Reg(UInt(32))
    val replyStatus = Reg(UInt(2))
    request.ready := !replyValid
    io.dmi.response.valid := replyValid
    io.dmi.response.bits.data := replyData
    io.dmi.response.bits.status := replyStatus
    val access = request.valid & request.ready
    val reading = access & (request.bits.op === 1.U(2))
    val writing = access & (request.bits.op === 2.U(2))
    val address = request.bits.address
    val value = request.bits.data
    val controlWrite = writing & (address === 0x10.U(7))
    val controlClear = controlWrite & !value.asBits.bit(0)
    val stateAccess = ((address >= 4.U(7)) & (address < 8.U(7))) | ((address >= 0x20.U(7)) & (address < 0x28.U(7)))

    // Optional System Bus Access (SBA) AXI4 master
    val sbaReadData = Wire(UInt(32)); sbaReadData := 0.U(32)
    val sbaHit = Wire(Bool()); sbaHit := false.B
    var sbaFormalOpt: Option[(Referable[Bool], Referable[Bool], Referable[UInt], Referable[Bool])] = None
    io.sba.foreach { axi =>
      val sbState = RegInit(0.U(3)) // 0=idle, 1=ar, 2=r, 3=aw/w, 4=b
      val sbAwDone = RegInit(false.B)
      val sbWDone = RegInit(false.B)
      val sbAbort = RegInit(false.B)
      val sbAddr = RegInit(0.U(64))
      val sbData = RegInit(0.U(64))
      val sbAccess = RegInit(2.U(3))
      val sbReadOnAddr = RegInit(false.B)
      val sbAutoInc = RegInit(false.B)
      val sbReadOnData = RegInit(false.B)
      val sbError = RegInit(0.U(3))
      val sbBusyError = RegInit(false.B)
      val sbBusy = sbState =/= 0.U(3)
      val sbDeactivate = !active | controlClear
      val sbCsVal = (1.B(3) ## 0.B(6) ## sbBusyError.asBits ## sbBusy.asBits ## sbReadOnAddr.asBits ##
        sbAccess.asBits ## sbAutoInc.asBits ## sbReadOnData.asBits ## sbError.asBits ##
        parameter.physicalAddressBits.B(7) ## 0.B(1) ## 15.B(4)).asUInt
      when(address === 0x38.U(7)) { sbaHit := true.B; sbaReadData := sbCsVal }
      when(address === 0x39.U(7)) { sbaHit := true.B; sbaReadData := sbAddr.asBits.bits(31, 0).asUInt }
      when(address === 0x3a.U(7)) { sbaHit := true.B; sbaReadData := sbAddr.asBits.bits(63, 32).asUInt }
      when(address === 0x3c.U(7)) { sbaHit := true.B; sbaReadData := sbData.asBits.bits(31, 0).asUInt }
      when(address === 0x3d.U(7)) { sbaHit := true.B; sbaReadData := sbData.asBits.bits(63, 32).asUInt }

      val sbShift = (sbAddr.asBits.bits(2, 0) ## 0.B(3)).asUInt
      val paBits = parameter.physicalAddressBits
      val sbInc = (1.U(4) << sbAccess).asBits.bits(3, 0).asUInt
      val sbNext = (sbAddr.asBits.bits(paBits - 1, 0).asUInt + sbInc).asBits.bits(paBits - 1, 0)
      val incrementedAddr = (0.B(64 - paBits) ## sbNext).asUInt
      val sbStrbBase = (sbAccess === 0.U(3)).?(1.U(8), (sbAccess === 1.U(3)).?(3.U(8), (sbAccess === 2.U(3)).?(15.U(8), 255.U(8))))
      // Drive AXI4 VALID/READY purely from sbState so dmactive=0 drains cleanly without dropping VALID.
      axi.ar.valid := sbState === 1.U(3)
      axi.ar.bits.addr := sbAddr.asBits.bits(parameter.physicalAddressBits - 1, 0).asUInt
      axi.ar.bits.id := 0.U(1)
      axi.ar.bits.len := 0.U(8)
      axi.ar.bits.size := sbAccess
      axi.ar.bits.burst := 1.U(2)
      axi.ar.bits.lock := false.B
      axi.ar.bits.cache := 0.U(4)
      axi.ar.bits.prot := (if parameter.axiNonSecure then 2 else 0).U(3)
      axi.ar.bits.qos := 0.U(4)
      axi.ar.bits.region.foreach(_ := 0.U(4))
      axi.r.ready := sbState === 2.U(3)
      axi.aw.valid := (sbState === 3.U(3)) & !sbAwDone
      axi.aw.bits.addr := sbAddr.asBits.bits(parameter.physicalAddressBits - 1, 0).asUInt
      axi.aw.bits.id := 0.U(1)
      axi.aw.bits.len := 0.U(8)
      axi.aw.bits.size := sbAccess
      axi.aw.bits.burst := 1.U(2)
      axi.aw.bits.lock := false.B
      axi.aw.bits.cache := 0.U(4)
      axi.aw.bits.prot := (if parameter.axiNonSecure then 2 else 0).U(3)
      axi.aw.bits.qos := 0.U(4)
      axi.aw.bits.region.foreach(_ := 0.U(4))
      axi.w.valid := (sbState === 3.U(3)) & !sbWDone
      axi.w.bits.data := (sbData << sbShift).asBits.bits(63, 0).asUInt
      axi.w.bits.strb := (sbStrbBase << sbAddr.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
      axi.w.bits.last := true.B
      axi.b.ready := sbState === 4.U(3)

      val rFire = axi.r.valid & axi.r.ready
      val bFire = axi.b.valid & axi.b.ready
      val sbDone = rFire | bFire
      val sbBusErr = !sbAbort & !sbDeactivate & ((rFire & (axi.r.bits.resp =/= 0.U(2))) | (bFire & (axi.b.bits.resp =/= 0.U(2))))
      val sbErrCleared = (active & writing & (address === 0x38.U(7))).?((sbError.asBits & ~value.asBits.bits(14, 12)).asUInt, sbError)
      sbError := sbBusErr.?(2.U(3), sbErrCleared)

      when(axi.ar.valid & axi.ar.ready) { sbState := 2.U(3) }
      when(rFire) {
        when(!sbAbort & !sbDeactivate) {
          val raw = (axi.r.bits.data >> sbShift).asBits.bits(63, 0)
          val masked = (sbAccess === 0.U(3)).?(0.B(56) ## raw.bits(7, 0),
            (sbAccess === 1.U(3)).?(0.B(48) ## raw.bits(15, 0),
            (sbAccess === 2.U(3)).?(0.B(32) ## raw.bits(31, 0), raw)))
          sbData := masked.asUInt
          when((axi.r.bits.resp === 0.U(2)) & sbAutoInc) { sbAddr := incrementedAddr }
        }.otherwise {
          sbAbort := false.B; sbAddr := 0.U(64); sbData := 0.U(64); sbAccess := 2.U(3)
        }
        sbState := 0.U(3)
      }
      when(sbState === 3.U(3)) {
        val awNow = sbAwDone | (axi.aw.valid & axi.aw.ready)
        val wNow = sbWDone | (axi.w.valid & axi.w.ready)
        sbAwDone := awNow
        sbWDone := wNow
        when(awNow & wNow) { sbState := 4.U(3); sbAwDone := false.B; sbWDone := false.B }
      }
      when(bFire) {
        when(!sbAbort & !sbDeactivate) {
          when((axi.b.bits.resp === 0.U(2)) & sbAutoInc) { sbAddr := incrementedAddr }
        }.otherwise {
          sbAbort := false.B; sbAddr := 0.U(64); sbData := 0.U(64); sbAccess := 2.U(3)
        }
        sbState := 0.U(3)
      }

      val sbAddrWrite = writing & ((address === 0x39.U(7)) | (address === 0x3a.U(7)))
      val sbDataTouch = (reading | writing) & ((address === 0x3c.U(7)) | (address === 0x3d.U(7)))
      when(active & sbBusy & (sbAddrWrite | sbDataTouch)) { sbBusyError := true.B }
      when(active & writing & (address === 0x38.U(7))) {
        when(value.asBits.bit(22)) { sbBusyError := false.B }
        when(!sbBusy) {
          sbReadOnAddr := value.asBits.bit(20)
          sbAccess := value.asBits.bits(19, 17).asUInt
          sbAutoInc := value.asBits.bit(16)
          sbReadOnData := value.asBits.bit(15)
        }
      }
      val nextAddrLo = (sbAddr.asBits.bits(63, 32) ## value.asBits).asUInt
      val launchAddr = (writing & (address === 0x39.U(7))).?(nextAddrLo, sbAddr)
      val badSize = sbAccess > 3.U(3)
      val badAlign = ((sbAccess === 1.U(3)) & launchAddr.asBits.bit(0)) |
        ((sbAccess === 2.U(3)) & (launchAddr.asBits.bits(1, 0) =/= 0.B(2))) |
        ((sbAccess === 3.U(3)) & (launchAddr.asBits.bits(2, 0) =/= 0.B(3)))
      val sbReadyToStart = active & !sbBusy & !sbBusyError & (sbError === 0.U(3))
      when(active & !sbBusy & writing) {
        when(address === 0x39.U(7)) {
          sbAddr := nextAddrLo
          when(sbReadOnAddr & !sbBusyError & (sbError === 0.U(3))) {
            when(badSize) { sbError := 4.U(3) }
              .otherwise { when(badAlign) { sbError := 3.U(3) }.otherwise { sbState := 1.U(3) } }
          }
        }
        if paBits > 32 then
          when(address === 0x3a.U(7)) {
            sbAddr := (0.B(64 - paBits) ## value.asBits.bits(paBits - 33, 0) ## sbAddr.asBits.bits(31, 0)).asUInt
          }
      }
      when(sbReadyToStart & writing) {
        when(address === 0x3c.U(7)) {
          sbData := (sbData.asBits.bits(63, 32) ## value.asBits).asUInt
          when(badSize) { sbError := 4.U(3) }
            .otherwise { when(badAlign) { sbError := 3.U(3) }.otherwise { sbState := 3.U(3); sbAwDone := false.B; sbWDone := false.B } }
        }
        when(address === 0x3d.U(7)) { sbData := (value.asBits ## sbData.asBits.bits(31, 0)).asUInt }
      }
      when(sbReadyToStart & reading & (address === 0x3c.U(7)) & sbReadOnData) {
        when(badSize) { sbError := 4.U(3) }
          .otherwise { when(badAlign) { sbError := 3.U(3) }.otherwise { sbState := 1.U(3) } }
      }
      when(sbDeactivate) {
        sbReadOnAddr := false.B; sbAutoInc := false.B; sbReadOnData := false.B
        sbError := 0.U(3); sbBusyError := false.B
        when(sbBusy & !sbDone) {
          sbAbort := true.B
        }.otherwise {
          sbAbort := false.B; sbState := 0.U(3); sbAwDone := false.B; sbWDone := false.B
          sbAddr := 0.U(64); sbData := 0.U(64); sbAccess := 2.U(3)
        }
      }
      sbaFormalOpt = Some((sbBusy, sbBusyError, sbError, sbBusErr))
    }

    val readData = Wire(UInt(32))
    readData := 0.U(32)
    when(address === 0x10.U(7)) {
      val haselBit = if harts > 1 then hasel.asBits else 0.B(1)
      readData := (0.B(5) ## haselBit ## 0.B(10 - selectBits) ## selected.asBits ## 0.B(14) ## ndmreset.asBits ## active.asBits).asUInt
    }
    when(address === 0x11.U(7)) { readData := status.asUInt }
    val hartInfoVal = if base == 0 then 0x002141a0L else 0x00200000L
    when(address === 0x12.U(7)) { readData := exists.?(hartInfoVal.U(32), 0.U(32)) }
    when(address === 0x14.U(7)) { readData := 0.U(32) }
    when(address === 0x15.U(7)) { readData := (if harts < 32 then (0.B(32 - harts) ## hawindow.asBits) else hawindow.asBits).asUInt }
    when(address === 0x16.U(7)) { readData := (8.B(8) ## 0.B(11) ## busy.asBits ## 0.B(1) ## error.asBits ## 4.B(8)).asUInt }
    when(address === 0x18.U(7)) { readData := (0.B(8) ## autoexecProgbuf.asBits ## 0.B(12) ## autoexecDataHi.asBits ## autoexec.asBits).asUInt }
    when(address === 0x32.U(7)) { readData := (0.B(28) ## selectedGroup.asBits ## 0.B(2)).asUInt }
    when(address === 0x40.U(7)) { readData := haltsum0 }
    when(sbaHit) { readData := sbaReadData }
    for n <- 0 until 2 do when(address === (4 + n).U(7)) { readData := data.asBits.bits(32 * n + 31, 32 * n).asUInt }
    for n <- 0 until 2 do when(address === (6 + n).U(7)) { readData := dataHi.asBits.bits(32 * n + 31, 32 * n).asUInt }
    for n <- 0 until 8 do when(address === (0x20 + n).U(7)) { readData := program(n) }
    when(io.dmi.response.valid & io.dmi.response.ready) { replyValid := false.B }
    when(access) {
      replyValid := true.B
      replyData := readData
      replyStatus := ((request.bits.op === 1.U(2)) | (request.bits.op === 2.U(2))).?(0.U(2), 2.U(2))
    }

    val abortCommand = busy & (ownerReset | wrongHalt)
    val blockedAccess = active & access & busy & !abortCommand &
      (stateAccess | writing & ((address === 0x16.U(7)) | (address === 0x17.U(7)) | (address === 0x18.U(7))))
    when(blockedAccess & (error === 0.U(3))) { error := 1.U(3) }
    val clrResetHaltMask = Seq.fill(harts)(Wire(Bool()))
    for n <- 0 until harts do clrResetHaltMask(n) := false.B
    when(controlWrite) {
      active := value.asBits.bit(0)
      when(active & value.asBits.bit(0)) {
        ndmreset := value.asBits.bit(1)
        when(!busy) {
          val nextSelected = if harts == 1 then 0.U(selectBits) else value.asBits.bits(16 + selectBits - 1, 16).asUInt
          val nextHasel = if harts > 1 then value.asBits.bit(26) else false.B
          selected := nextSelected
          hasel := nextHasel
          for n <- 0 until harts do
            val hit = (nextSelected === n.U(selectBits)) | (nextHasel & hawindow.asBits.bit(n))
            when(hit) {
              halt(n) := value.asBits.bit(31)
              when(value.asBits.bit(30) & !value.asBits.bit(31) & !hartReset(n)) {
                resume(n) := true.B; acknowledged(n) := false.B
                when(groupFire(n)) { haltGroupPending(n) := true.B }
              }
              when(value.asBits.bit(28) & !hartReset(n)) { haveReset(n) := false.B }
              when(value.asBits.bit(3)) {
                resetHaltReq(n) := true.B
                when(hartReset(n)) { resetHaltPending(n) := true.B }
              }
              when(value.asBits.bit(2)) {
                resetHaltReq(n) := false.B; resetHaltPending(n) := false.B
                if n == 0 then extResetHaltPending.foreach(_ := false.B)
                clrResetHaltMask(n) := true.B
              }
            }
        }
      }
    }
    val nextDataHi = Wire(UInt(64))
    nextDataHi := dataHi
    when(writing & (address === 6.U(7))) { nextDataHi := (dataHi.asBits.bits(63, 32) ## value.asBits).asUInt }
    when(writing & (address === 7.U(7))) { nextDataHi := (value.asBits ## dataHi.asBits.bits(31, 0)).asUInt }
    when(active & !busy & writing) {
      for n <- 0 until 2 do when(address === (4 + n).U(7)) {
        data := (if n == 0 then data.asBits.bits(63, 32) ## value.asBits else value.asBits ## data.asBits.bits(31, 0)).asUInt
      }
      dataHi := nextDataHi
      for n <- 0 until 8 do when(address === (0x20 + n).U(7)) { program(n) := value }
      when(address === 0x15.U(7)) { hawindow := value.asBits.bits(harts - 1, 0).asUInt }
      when(address === 0x18.U(7)) {
        autoexec := value.asBits.bit(0)
        autoexecDataHi := value.asBits.bits(3, 1).asUInt
        autoexecProgbuf := value.asBits.bits(23, 16).asUInt
      }
      when(address === 0x16.U(7)) { error := (error.asBits & ~value.asBits.bits(10, 8)).asUInt }
      when(address === 0x32.U(7)) {
        val hgwrite = value.asBits.bit(1)
        val hgselect = value.asBits.bit(0)
        val grpType = value.asBits.bit(11)
        val grpVal = value.asBits.bits(6, 2).asUInt
        when(hgwrite & !hgselect & !grpType & (grpVal <= 3.U(5))) {
          for n <- 0 until harts do when(selMask(n)) { haltGroup(n) := grpVal.asBits.bits(1, 0).asUInt }
        }
      }
    }

    val commandWrite = writing & (address === 0x17.U(7))
    val repeatData = (0 until 4).map { k =>
      val en = if k == 0 then autoexec else autoexecDataHi.asBits.bit(k - 1)
      en & (address === (4 + k).U(7))
    }.reduce(_ | _)
    val repeatProg = (0 until 8).map(k => autoexecProgbuf.asBits.bit(k) & (address === (0x20 + k).U(7))).reduce(_ | _)
    val repeatCommand = access & ((request.bits.op === 1.U(2)) | (request.bits.op === 2.U(2))) & (repeatData | repeatProg)
    when(active & !busy & (commandWrite | repeatCommand) & (error === 0.U(3))) {
      val nextCommand = commandWrite.?(value, command)
      val bits = nextCommand.asBits
      val cmdType = bits.bits(31, 24).asUInt
      val size = bits.bits(22, 20).asUInt
      val regno = bits.bits(15, 0).asUInt
      val isGpr = bits.bits(15, 5) === 0x80.B(11)
      val isFpr = if parameter.floatingPointBits != 0 then
        (bits.bits(15, 5) === 0x81.B(11)) & ((size === 2.U(3)) | ((parameter.floatingPointBits == 64).B & (size === 3.U(3))))
      else false.B
      val scratchWrite = bits.bit(16) & ((regno === 0x7b2.U(16)) | (regno === 0x7b3.U(16)))
      val isCsr = (bits.bits(15, 12) === 0.B(4)) & !scratchWrite
      val regSizeOk = (size === 2.U(3)) | (size === 3.U(3))
      val cmd0Supported = (cmdType === 0.U(8)) & !bits.bit(23) &
        (!bits.bit(17) | ((isGpr | isCsr) & regSizeOk) | isFpr)
      val cmd1Supported = (cmdType === 1.U(8)) & (bits.bits(23, 0) === 0.B(24))
      // Autoexec sees the just-written address. Translation preserves only the page offset.
      val target = nextDataHi.asBits
      val mayAlias = bits.bit(23) & (parameter.enableTranslation || parameter.enableSsnpm).B
      val dmPage = mayAlias | (target.bits(63, 12) === (base >> 12).B(52))
      val word = target.bits(11, 3)
      val crossesWord = ((size === 1.U(3)) & (target.bits(2, 0) === 7.B(3))) |
        ((size === 2.U(3)) & (target.bits(2, 0).asUInt > 4.U(3))) |
        ((size === 3.U(3)) & (target.bits(2, 0) =/= 0.B(3)))
      val privateWord = Seq(DebugProgram.halted, DebugProgram.failed, DebugProgram.scratch0, DebugProgram.scratch1)
        .map(off => word === (off >> 3).B(9)).reduce(_ | _)
      val overlaps = crossesWord & ((word === (DebugProgram.flags >> 3).B(9)) | (word === (DebugProgram.dataHi >> 3).B(9)))
      val cmd2Supported = (cmdType === 2.U(8)) & (size <= 3.U(3)) & (bits.bits(18, 17) === 0.B(2)) &
        (regno === 0.U(16)) & !(dmPage & (privateWord | overlaps))
      val supported = cmd0Supported | cmd1Supported | cmd2Supported
      command := nextCommand
      when(!supported) { error := 2.U(3) }.otherwise {
        when(cmd1Supported) {
          when(!exists | haltedPrimary | primaryReset) { error := 4.U(3) }.otherwise {
            busy := true.B; started := false.B; owner := selected; quickState := 1.U(2)
          }
        }.otherwise {
          when(!exists | !haltedPrimary | primaryReset) { error := 4.U(3) }.otherwise {
            busy := true.B; started := false.B; owner := selected; quickState := 0.U(2)
          }
        }
      }
    }

    // Dynamic Abstract Command Program Generation
    val memory = io.memory
    val pending = RegInit(false.B)
    val memoryData = Reg(UInt(64))
    val memoryFault = Reg(Bool())
    val tag = Reg(UInt(8))
    memory.request.ready := (!pending | memory.response.ready) & !io.hartsReset
    memory.response.valid := pending
    memory.response.bits.data := memoryData
    memory.response.bits.fault := memoryFault
    memory.response.bits.tag := tag
    memory.response.bits.last := true.B
    val m = memory.request.bits
    val offset = (m.address - base.U(64)).asBits.bits(11, 0).asUInt
    val sameHart = io.memoryHart === owner
    val commandBits = command.asBits
    val cmdType = commandBits.bits(31, 24).asUInt
    val isCmd0 = cmdType === 0.U(8)
    val isCmd1 = cmdType === 1.U(8)
    val isCmd2 = cmdType === 2.U(8)
    val transfer = isCmd0 & commandBits.bit(17)
    val cmdWrite = commandBits.bit(16)
    val cmdSize = commandBits.bits(22, 20).asUInt
    val target = commandBits.bits(4, 0)
    val isGprCmd = transfer & (commandBits.bits(15, 5) === 0x80.B(11))
    val isFprCmd = transfer & (parameter.floatingPointBits != 0).B & (commandBits.bits(15, 5) === 0x81.B(11))
    val isCsrCmd = transfer & (commandBits.bits(15, 12) === 0.B(4))
    val helper = (target === 8.B(5)).?(9.B(5), 8.B(5))
    val swapHelper = (0x7b2.B(12) ## helper ## 1.B(3) ## helper ## 0x73.B(7)).asUInt
    val gprStoreF3 = (cmdSize === 2.U(3)).?(2.B(3), 3.B(3))
    val gprLoadF3 = (cmdSize === 2.U(3)).?(6.B(3), 3.B(3))
    val dataOff104 = DebugProgram.data - DebugProgram.access - 4
    val dataHiOff104 = DebugProgram.dataHi - DebugProgram.access - 4
    val scr0Off104 = DebugProgram.scratch0 - DebugProgram.access - 4
    val scr1Off104 = DebugProgram.scratch1 - DebugProgram.access - 4
    val gprLoad = (dataOff104.B(12) ## helper ## gprLoadF3 ## target ## 0x03.B(7)).asUInt
    val gprStore = ((dataOff104 >> 5).B(7) ## target ## helper ## gprStoreF3 ## (dataOff104 & 31).B(5) ## 0x23.B(7)).asUInt

    // FPR encodings (base x8 from auipc at 0x10c)
    val dataOff10c = DebugProgram.data - DebugProgram.access - 12
    val fprF3 = (cmdSize === 2.U(3)).?(2.B(3), 3.B(3))
    val fprLoad = (dataOff10c.B(12) ## 8.B(5) ## fprF3 ## target ## 0x07.B(7)).asUInt
    val fprStore = ((dataOff10c >> 5).B(7) ## target ## 8.B(5) ## fprF3 ## (dataOff10c & 31).B(5) ## 0x27.B(7)).asUInt

    // CSR encodings (substitute dscratch1 0x7b3 when accessing mstatus 0x300)
    val rawCsrAddr = commandBits.bits(11, 0)
    val effCsrAddr = (rawCsrAddr === 0x300.B(12)).?(0x7b3.B(12), rawCsrAddr)
    val csrReadInsn = (effCsrAddr ## 0.B(5) ## 2.B(3) ## 9.B(5) ## 0x73.B(7)).asUInt
    val csrWriteInsn = (effCsrAddr ## 9.B(5) ## 1.B(3) ## 0.B(5) ## 0x73.B(7)).asUInt
    val csrDataLoad = (dataOff104.B(12) ## 8.B(5) ## gprLoadF3 ## 9.B(5) ## 0x03.B(7)).asUInt
    val csrDataStore = ((dataOff104 >> 5).B(7) ## 9.B(5) ## 8.B(5) ## gprStoreF3 ## (dataOff104 & 31).B(5) ## 0x23.B(7)).asUInt

    // Access Memory encodings
    val aamVirtual = commandBits.bit(23)
    val memLoadF3 = (cmdSize === 0.U(3)).?(4.B(3), (cmdSize === 1.U(3)).?(5.B(3), (cmdSize === 2.U(3)).?(6.B(3), 3.B(3))))
    val memStoreF3 = cmdSize.asBits.bits(2, 0)
    val memLoadInsn = (0.B(12) ## 9.B(5) ## memLoadF3 ## 9.B(5) ## 0x03.B(7)).asUInt
    val memStoreInsn = (0.B(7) ## 10.B(5) ## 9.B(5) ## memStoreF3 ## 0.B(5) ## 0x23.B(7)).asUInt

    val nopU = DebugProgram.nop.U(32)
    val csrSwap8 = (DebugProgram.csrSwap(8).toLong & 0xffffffffL).U(32)
    val auipc8 = DebugProgram.auipc(8).U(32)
    val saveX9 = DebugProgram.storeI(9, 8, 3, scr0Off104).U(32)
    val saveX10 = DebugProgram.storeI(10, 8, 3, scr1Off104).U(32)
    val loadX9At104 = DebugProgram.loadI(9, 8, 3, scr0Off104).U(32)
    val loadAddrX9 = DebugProgram.loadI(9, 8, 3, dataHiOff104).U(32)
    val loadDataX10 = DebugProgram.loadI(10, 8, 3, dataOff104).U(32)
    val loadX10At12c = DebugProgram.loadI(10, 8, 3, DebugProgram.scratch1 - DebugProgram.access - 44).U(32)
    val storeX9DataAt12c = DebugProgram.storeI(9, 8, 3, DebugProgram.data - DebugProgram.access - 44).U(32)
    val loadX9At12c = DebugProgram.loadI(9, 8, 3, DebugProgram.scratch0 - DebugProgram.access - 44).U(32)
    val loadSavedMstatus = (DebugProgram.csr(8, 0x7b3, 0, 2).toLong & 0xffffffffL).U(32)
    val writeMstatus = (DebugProgram.csr(0, 0x300, 8, 1).toLong & 0xffffffffL).U(32)
    val luiMprv = (DebugProgram.lui(8, 0x20).toLong & 0xffffffffL).U(32)
    val setMprv = DebugProgram.csr(0, 0x300, 8, 2).U(32)
    val clrMprv = (DebugProgram.csr(0, 0x300, 8, 3).toLong & 0xffffffffL).U(32)
    val luiFs = (DebugProgram.lui(8, 0x2).toLong & 0xffffffffL).U(32)
    val setFs = (DebugProgram.csr(0, 0x300, 8, 2).toLong & 0xffffffffL).U(32)
    val luiFsDirty = (DebugProgram.lui(8, 0x6).toLong & 0xffffffffL).U(32)
    val setDscratch1Fs = (DebugProgram.csr(0, 0x7b3, 8, 2).toLong & 0xffffffffL).U(32)
    val readDscratch1X9 = (DebugProgram.csr(9, 0x7b3, 0, 2).toLong & 0xffffffffL).U(32)
    val andX9X8 = ((0 << 25) | (8 << 20) | (9 << 15) | (7 << 12) | (9 << 7) | 0x33).U(32)
    val readMstatusX8 = (DebugProgram.csr(8, 0x300, 0, 2).toLong & 0xffffffffL).U(32)
    val orX8X9 = ((0 << 25) | (9 << 20) | (8 << 15) | (6 << 12) | (8 << 7) | 0x33).U(32)
    val writeDscratch1X8 = (DebugProgram.csr(0, 0x7b3, 8, 1).toLong & 0xffffffffL).U(32)
    val isSstatusWrite = isCsrCmd & cmdWrite & (rawCsrAddr === 0x100.B(12))
    val isFprWrite = isFprCmd & cmdWrite

    val w0 = isGprCmd.?(swapHelper, (isFprCmd | isCsrCmd | isCmd2).?(csrSwap8, nopU))
    val w1 = isGprCmd.?((0.B(20) ## helper ## 0x17.B(7)).asUInt,
      isFprCmd.?(luiFs, (isCsrCmd | isCmd2).?(auipc8, nopU)))
    val w2 = isGprCmd.?(cmdWrite.?(gprLoad, gprStore),
      isFprCmd.?(setFs, (isCsrCmd | isCmd2).?(saveX9, nopU)))
    val w3 = isGprCmd.?(swapHelper,
      isFprCmd.?(auipc8,
      isCsrCmd.?(cmdWrite.?(csrDataLoad, csrReadInsn),
      (isCmd2 & cmdWrite).?(saveX10, nopU))))
    val w4 = isFprCmd.?(cmdWrite.?(fprLoad, fprStore),
      isCsrCmd.?(cmdWrite.?(csrWriteInsn, csrDataStore),
      isCmd2.?(loadAddrX9, nopU)))
    val w5 = isFprCmd.?(isFprWrite.?(luiFsDirty, csrSwap8),
      isCsrCmd.?(isSstatusWrite.?(readDscratch1X9, loadX9At104),
      (isCmd2 & cmdWrite).?(loadDataX10, nopU)))
    val w6 = isFprWrite.?(setDscratch1Fs,
      isCsrCmd.?(isSstatusWrite.?(luiMprv, csrSwap8),
      (isCmd2 & aamVirtual).?(luiMprv, nopU)))
    val w7 = isFprWrite.?(csrSwap8,
      isSstatusWrite.?(andX9X8,
      (isCmd2 & aamVirtual).?(setMprv, nopU)))
    val w8 = isSstatusWrite.?(readMstatusX8, isCmd2.?(cmdWrite.?(memStoreInsn, memLoadInsn), nopU))
    val w9 = isSstatusWrite.?(orX8X9, (isCmd2 & aamVirtual).?(luiMprv, nopU))
    val w10 = isSstatusWrite.?(writeDscratch1X8, (isCmd2 & aamVirtual).?(clrMprv, nopU))
    val w11 = (isSstatusWrite | isCmd2).?(auipc8, nopU)
    val w12 = isSstatusWrite.?(loadX9At12c, isCmd2.?(cmdWrite.?(loadX10At12c, storeX9DataAt12c), nopU))
    val w13 = isSstatusWrite.?(csrSwap8, isCmd2.?(loadX9At12c, nopU))
    val w14 = isCmd2.?(csrSwap8, nopU)
    val jumpToProgbuf = (isCmd0 & commandBits.bit(18)) | isCmd1
    val w19 = jumpToProgbuf.?((DebugProgram.jump(DebugProgram.program - DebugProgram.access - 76).toLong & 0xffffffffL).U(32),
      DebugProgram.ebreak.U(32))
    val generated = Seq(w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14) ++
      (Seq(DebugProgram.csrSwap(8)) ++ DebugProgram.restoreStatus).map(v => (v.toLong & 0xffffffffL).U(32)) ++
      Seq(w19)

    // Dynamic exception handler (accessHandler preserves x9/x10/mstatus/x8 when an abstract command faults)
    val accHandlerWords = Seq(
      luiMprv, clrMprv, auipc8,
      DebugProgram.store(DebugProgram.failed - DebugProgram.exception - 8).U(32),
      savedX9.?(DebugProgram.loadI(9, 8, 3, DebugProgram.scratch0 - DebugProgram.exception - 8).U(32), nopU),
      savedX10.?(DebugProgram.loadI(10, 8, 3, DebugProgram.scratch1 - DebugProgram.exception - 8).U(32), nopU),
      loadSavedMstatus, writeMstatus, csrSwap8, DebugProgram.ebreak.U(32), nopU
    )
    val handlerWords = DebugProgram.progbufHandler.zip(accHandlerWords).map { case (pb, ac) =>
      savedX9.?(ac, (pb.toLong & 0xffffffffL).U(32))
    }

    val words = DebugProgram.entry.zipWithIndex.map((v, n) => (4 * n, (v.toLong & 0xffffffffL).U(32))) ++
      handlerWords.zipWithIndex.map((v, n) => (DebugProgram.exception + 4 * n, v)) ++
      generated.zipWithIndex.map((v, n) => (DebugProgram.access + 4 * n, v)) ++
      program.zipWithIndex.map((v, n) => (DebugProgram.program + 4 * n, v))
    val wordAddress = (offset.asBits.bits(11, 2) ## 0.B(2)).asUInt
    // Adjacent words share the same one-hot address decode.
    val byAddress = words.toMap
    val locations = (byAddress.keySet ++ byAddress.keys.map(addr => (addr - 4) & 4095)).toSeq.sorted
    def selectPair(lo: Int, hi: Int): (Referable[Bool], Referable[Bits]) =
      if hi - lo == 1 then
        val addr = locations(lo)
        val hit = wordAddress === addr.U(12)
        val low = byAddress.getOrElse(addr, 0.U(32))
        val high = byAddress.getOrElse((addr + 4) & 4095, 0.U(32))
        (if byAddress.contains(addr) then hit else false.B, hit.?(high.asBits ## low.asBits, 0.B(64)))
      else
        val mid = (lo + hi) / 2
        val (lh, ld) = selectPair(lo, mid)
        val (rh, rd) = selectPair(mid, hi)
        (lh | rh, ld | rd)
    val (codeHit, pair) = selectPair(0, locations.size)
    val readValue = Wire(UInt(64))
    readValue := pair.asUInt >> (offset.asBits.bits(1, 0).asUInt << 3)
    val dataHit = (offset >= DebugProgram.data.U(12)) & (offset < (DebugProgram.data + 8).U(12))
    val dataHiHit = (offset >= DebugProgram.dataHi.U(12)) & (offset < (DebugProgram.dataHi + 8).U(12))
    val scr0Hit = (offset >= DebugProgram.scratch0.U(12)) & (offset < (DebugProgram.scratch0 + 8).U(12))
    val scr1Hit = (offset >= DebugProgram.scratch1.U(12)) & (offset < (DebugProgram.scratch1 + 8).U(12))
    val anyDataHit = dataHit | dataHiHit | scr0Hit | scr1Hit
    val flagsHit = offset === DebugProgram.flags.U(12)
    val flags = Wire(UInt(32))
    flags := 0.U(32)
    val canStartCmd = busy & !ownerReset & !started & sameHart & ((quickState === 0.U(2)) | (quickState === 2.U(2)))
    for n <- 0 until harts do when(io.memoryHart === n.U(4)) {
      flags := canStartCmd.?(2.U(32), resume(n).?(1.U(32), 0.U(32)))
    }
    when(flagsHit) { readValue := flags }
    val shift = offset.asBits.bits(2, 0).asUInt << 3
    when(dataHit) { readValue := data >> shift }
    when(dataHiHit) { readValue := dataHi >> shift }
    when(scr0Hit) { readValue := scratch0 >> shift }
    when(scr1Hit) { readValue := scratch1 >> shift }
    val allowed = Wire(Bool())
    allowed := false.B
    for size <- 0 to 3 do
      val bytes = 1 << size
      val aligned = if size == 0 then true.B else offset.asBits.bits(size - 1, 0) === 0.B(size)
      val mask = (m.mask =/= 0.U(8)) & ((m.mask.asBits & (255 ^ ((1 << bytes) - 1)).B(8)) === 0.B(8))
      val inDataWindow = (dataHit & (offset <= (DebugProgram.data + 8 - bytes).U(12))) |
        (dataHiHit & (offset <= (DebugProgram.dataHi + 8 - bytes).U(12))) |
        (scr0Hit & (offset <= (DebugProgram.scratch0 + 8 - bytes).U(12))) |
        (scr1Hit & (offset <= (DebugProgram.scratch1 + 8 - bytes).U(12)))
      val registerData = inDataWindow & busy & sameHart & !ownerReset
      val notification = (offset === DebugProgram.halted.U(12)) | (offset === DebugProgram.failed.U(12))
      when((m.size === size.U(3)) & aligned) {
        allowed := m.write.?(mask & !m.fetch & (registerData | (size == 2).B & notification),
          registerData & !m.fetch | flagsHit & !m.fetch & (size <= 2).B | codeHit & (size <= 2).B)
      }
    val authorized = m.debug.get & (io.memoryHart < harts.U(5)) &
      (m.address >= base.U(64)) & (m.address < (base + 4096).U(64)) & !m.atomic & (m.cacheOperation === 0.U(2))
    val accepted = memory.request.valid & memory.request.ready
    val completing = Wire(Bool())
    completing := accepted & authorized & allowed & m.write & (offset === DebugProgram.halted.U(12)) & busy & started & sameHart & !ownerReset
    when(memory.response.valid & memory.response.ready) { pending := false.B }
    when(accepted) {
      pending := true.B; memoryData := readValue; memoryFault := !authorized | !allowed; tag := m.tag
      when(authorized & allowed) {
        when(!m.write & flagsHit & canStartCmd) { started := true.B }
        when(m.write & anyDataHit) {
          val expanded = (0 until 8).reverse.map(n => m.mask.asBits.bit(n).?(255.B(8), 0.B(8))).reduce(_ ## _)
          val mask = (expanded.asUInt << shift).asBits.bits(63, 0)
          val writeVal = (m.data << shift).asBits.bits(63, 0) & mask
          when(dataHit) { data := ((data.asBits & ~mask) | writeVal).asUInt }
          when(dataHiHit) { dataHi := ((dataHi.asBits & ~mask) | writeVal).asUInt }
          when(scr0Hit) { scratch0 := ((scratch0.asBits & ~mask) | writeVal).asUInt; savedX9 := true.B }
          when(scr1Hit) { scratch1 := ((scratch1.asBits & ~mask) | writeVal).asUInt; savedX10 := true.B }
        }
        when(!m.write & scr0Hit & !inAccessFault) { savedX9 := false.B; savedX10 := false.B }
        when(m.write & (offset === DebugProgram.failed.U(12)) & busy & sameHart) {
          when(quickState === 2.U(2)) { quickFailed := true.B }
          when(savedX9) { inAccessFault := true.B }
          when((error === 0.U(3)) & !blockedAccess) { error := 3.U(3) }
        }
        when(completing) {
          savedX9 := false.B; savedX10 := false.B; inAccessFault := false.B
          when(error === 0.U(3)) {
            when(isCmd0 & commandBits.bit(19)) {
              command := (commandBits.bits(31, 16) ## (commandBits.bits(15, 0).asUInt + 1.U(16)).asBits.bits(15, 0)).asUInt
            }
            when(isCmd2 & commandBits.bit(19)) {
              dataHi := (dataHi + (1.U(64) << cmdSize).asBits.bits(63, 0).asUInt).asBits.bits(63, 0).asUInt
            }
          }
          when((quickState === 2.U(2)) & !quickFailed) {
            quickState := 3.U(2); started := false.B
            for n <- 0 until harts do when(owner === n.U(selectBits)) {
              resume(n) := true.B; acknowledged(n) := false.B
              when(groupFire(n)) { haltGroupPending(n) := true.B }
            }
          }.otherwise {
            busy := false.B; started := false.B; quickState := 0.U(2); quickFailed := false.B
          }
        }
      }
    }
    when(io.hartsReset) { pending := false.B }
    when(abortCommand) {
      busy := false.B; started := false.B; quickState := 0.U(2); quickFailed := false.B
      savedX9 := false.B; savedX10 := false.B; inAccessFault := false.B
      error := 4.U(3)
    }
    when(!active | controlClear) {
      ndmreset := false.B; selected := 0.U(selectBits); hasel := false.B; hawindow := 0.U(harts)
      data := 0.U(64); dataHi := 0.U(64); scratch0 := 0.U(64); scratch1 := 0.U(64)
      savedX9 := false.B; savedX10 := false.B; inAccessFault := false.B
      command := 0.U(32); autoexec := false.B; autoexecDataHi := 0.U(3); autoexecProgbuf := 0.U(8)
      busy := false.B; started := false.B; error := 0.U(3); quickState := 0.U(2); quickFailed := false.B
      for n <- 0 until harts do
        halt(n) := false.B; resume(n) := false.B; acknowledged(n) := false.B
        resetHaltReq(n) := false.B; resetHaltPending(n) := false.B
        haltGroup(n) := 0.U(2); haltGroupPending(n) := false.B
      for word <- program do word := 0.U(32)
    }

    io.debugWake.foreach { w =>
      val anyHartWake = (0 until harts).map(n => io.harts(n).haltReq | resume(n)).reduce(_ | _)
      val sbaBusy = sbaFormalOpt.map(_._1).getOrElse(false.B)
      w := active | ndmreset | anyHartWake | busy | sbaBusy | replyValid
    }

    DitDahA1DebugFormal.debugModule(
      parameter, io, active, controlClear, busy, completing, error, command,
      blockedAccess, commandWrite, access, address, readData,
      resetHaltReq, resetHaltPending, clrResetHaltMask, sbaFormalOpt
    )
