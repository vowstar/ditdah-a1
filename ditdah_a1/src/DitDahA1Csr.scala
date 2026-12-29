// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DebugCsrPort extends Bundle:
  val enter = Flipped(Bool())
  val pc = Flipped(UInt(64))
  val cause = Flipped(UInt(3))
  val dret = Flipped(Bool())
  val mode = Aligned(Bool())
  val haltedByReq = Aligned(Bool())
  val step = Aligned(Bool())
  val stepie = Aligned(Bool())
  val ebreak = Aligned(Bool())

class DitDahA1CsrIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val timeValue = Option.when(parameter.enableCounters)(Flipped(UInt(64)))
  val retiredCount = Option.when(parameter.enableCounters)(Flipped(UInt(parameter.issueCountBits)))
  val hpmEvents = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Flipped(new HpmEvents(parameter)))
  val debug = Option.when(parameter.enableJtag)(Aligned(new DebugCsrPort))
  val triggerCsr = Option.when(parameter.triggerCount > 0)(Aligned(new TriggerCsrPort))
  val fpEnabled = Option.when(parameter.floatingPointBits != 0)(Aligned(Bool()))
  val roundingMode = Option.when(parameter.floatingPointBits != 0)(Aligned(UInt(3)))
  val fpDirty = Option.when(parameter.floatingPointBits != 0)(Flipped(Bool()))
  val fpFlags = Option.when(parameter.floatingPointBits != 0)(Flipped(UInt(5)))
  val vector = Option.when(parameter.enableVector)(Aligned(new VectorCsrPort(parameter)))
  val interrupts = Option.when(parameter.enableInterrupts)(Flipped(new InterruptBundle))
  val supervisorExternal = Option.when(parameter.enableSupervisorExternalInterrupt)(Flipped(Bool()))
  val setSupervisorSoftware = Option.when(parameter.enableAclintSswi)(Flipped(Bool()))
  val interruptPending = Option.when(parameter.enableInterrupts)(Aligned(Bool()))
  val wakeup = Option.when(parameter.enableInterrupts)(Aligned(Bool()))
  val interruptCause = Option.when(parameter.enableInterrupts)(Aligned(UInt(64)))
  val pmp = Option.when(parameter.pmpEntries != 0)(Aligned(new PmpState(parameter)))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val hartId = Flipped(UInt(parameter.hartIdBits))
  val resetVector = Option.when(parameter.enableExternalResetVector)(Flipped(UInt(64)))
  val rnmiVectorIn = Option.when(parameter.enableBootStraps && parameter.enableSmrnmi)(Flipped(UInt(64)))
  val mimpid = Option.when(parameter.enableBootStraps)(Flipped(UInt(32)))
  val sstcWake = Option.when(parameter.enableSstc && parameter.enablePowerControl)(Aligned(Bool()))
  val criticalErr = Option.when(parameter.enableCoreStatus)(Aligned(Bool()))
  val readAddress = Flipped(UInt(12))
  val readData = Aligned(UInt(64))
  val rmwReadData = Option.when(parameter.enableSupervisorExternalInterrupt)(Aligned(UInt(64)))
  val legal = Aligned(Bool())
  val privilege = Aligned(UInt(2))
  val virtualMode = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val virtualInstruction = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val wfiVirtual = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val sretVirtual = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val sfenceVirtual = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val dataPrivilege = Aligned(UInt(2))
  val dataVirtualMode = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val guestAccessLegal = Option.when(parameter.enableHypervisorMode)(Aligned(Bool()))
  val guestPrivilege = Option.when(parameter.enableHypervisorMode)(Aligned(UInt(2)))
  val guestPointerMask = Option.when(parameter.enableHypervisorMode && parameter.enableSsnpm)(Aligned(Bool()))
  val pointerMask = Option.when(parameter.enableSsnpm)(Aligned(Bool()))
  val translationState = Option.when(parameter.enableTranslation)(Aligned(new TranslationState(parameter)))
  val sfenceLegal = Aligned(Bool())
  val wfiLegal = Aligned(Bool())
  val waitTimeout = Option.when(parameter.enableZawrs)(Aligned(Bool()))
  val waitVirtual = Option.when(parameter.enableHypervisorMode && parameter.enableZawrs)(Aligned(Bool()))
  val zeroLegal = Option.when(parameter.enableZicboz)(Aligned(Bool()))
  val zeroVirtual = Option.when(parameter.enableHypervisorMode && parameter.enableZicboz)(Aligned(Bool()))
  val cleanLegal = Option.when(parameter.enableZicbom)(Aligned(Bool()))
  val cleanVirtual = Option.when(parameter.enableHypervisorMode && parameter.enableZicbom)(Aligned(Bool()))
  val invalidateLegal = Option.when(parameter.enableZicbom)(Aligned(Bool()))
  val invalidateVirtual = Option.when(parameter.enableHypervisorMode && parameter.enableZicbom)(Aligned(Bool()))
  val write = Flipped(Bool())
  val writeAddress = Flipped(UInt(12))
  val writeData = Flipped(UInt(64))
  val trap = Flipped(Bool())
  val trapPc = Flipped(UInt(64))
  val trapCause = Flipped(UInt(64))
  val trapValue = Flipped(UInt(64))
  val trapGuestValue = Option.when(parameter.enableHypervisorMode)(Flipped(UInt(62)))
  val trapImplicitRead = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val trapGva = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val mret = Flipped(Bool())
  val sret = Flipped(Bool())
  val sretLegal = Aligned(Bool())
  val trapVector = Aligned(UInt(64))
  val trapEpcBank = Option.when(parameter.enableVector && parameter.enableMisaligned)(Aligned(UInt(2)))
  val returnPc = Aligned(UInt(64))
  val rnmi = Option.when(parameter.enableSmrnmi)(Flipped(new RnmiPort))
  val rnmiPending = Option.when(parameter.enableSmrnmi)(Aligned(Bool()))
  val rnmiWakeup = Option.when(parameter.enableSmrnmi)(Aligned(Bool()))
  val rnmiTrap = Option.when(parameter.enableSmrnmi)(Flipped(Bool()))
  val mnret = Option.when(parameter.enableSmrnmi)(Flipped(Bool()))
  val rnmiVector = Option.when(parameter.enableSmrnmi)(Aligned(UInt(64)))

@generator
object DitDahA1Csr extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1CsrIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Csr"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateProtection()
    parameter.validateCounters()
    val io = summon[Interface[DitDahA1CsrIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val status = RegInit(0.U(64))
    val debugMode = Option.when(parameter.enableJtag)(RegInit(false.B))
    val debugging = debugMode.getOrElse(false.B)
    val debugStopCount = Wire(Bool())
    val debugStopTime = Wire(Bool())
    debugStopCount := false.B
    debugStopTime := false.B
    val virtualState = Option.when(parameter.enableHypervisorMode)(RegInit(false.B))
    val virtualMode = virtualState.getOrElse(false.B) & !debugging
    io.virtualMode.foreach(_ := virtualMode)
    val hstatus = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val vsstatus = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val hedeleg = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val hideleg = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val hvip = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(14)))
    val contextControl = parameter.enableHypervisorMode && parameter.triggerCount > 0
    def stateenWidth(index: Int): Int = if index != 0 then 1 else if contextControl then 7 else 2
    val machineStateen = Option.when(parameter.enableHypervisorMode)(Seq.tabulate(4)(n => RegInit(0.U(stateenWidth(n)))))
    val hypervisorStateen = Option.when(parameter.enableHypervisorMode)(Seq.tabulate(4)(n => RegInit(0.U(stateenWidth(n)))))
    val readAddress = Wire(UInt(12))
    val writeAddress = Wire(UInt(12))
    readAddress := io.readAddress
    writeAddress := io.writeAddress
    if parameter.enableHypervisorMode then
      for address <- Seq(0x100, 0x104, 0x105, 0x140, 0x141, 0x142, 0x143, 0x144, 0x180) do
        when(virtualMode & (io.readAddress === address.U(12))) { readAddress := (address + 0x100).U(12) }
        when(virtualMode & (io.writeAddress === address.U(12))) { writeAddress := (address + 0x100).U(12) }
    val implementedLegal = Wire(Bool())
    val virtualAccess = Wire(Bool())
    virtualAccess := false.B
    io.readData := 0.U(64)
    implementedLegal := false.B
    val fpStatus = Wire(UInt(64))
    val guestFpStatus = Wire(UInt(64))
    fpStatus := 0.U(64)
    guestFpStatus := 0.U(64)
    val vectorStatus = Wire(UInt(64))
    val guestVectorStatus = Wire(UInt(64))
    vectorStatus := 0.U(64)
    guestVectorStatus := 0.U(64)
    val vecFsTrace = Option.when(parameter.enableVector)(Wire(UInt(2)))
    val vecFflagsTrace = Option.when(parameter.enableVector)(Wire(UInt(5)))
    vecFsTrace.foreach(_ := 0.U(2))
    vecFflagsTrace.foreach(_ := 0.U(5))
    if parameter.floatingPointBits != 0 then
      val fs = RegInit(0.U(2))
      val guestFs = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(2)))
      val fcsr = RegInit(0.U(8))
      vecFsTrace.foreach(_ := virtualMode.?(guestFs.getOrElse(fs), fs))
      vecFflagsTrace.foreach(_ := fcsr.asBits.bits(4, 0).asUInt)
      fpStatus := ((fs === 3.U(2)).asBits ## 0.B(48) ## fs.asBits ## 0.B(13)).asUInt
      guestFpStatus := ((guestFs.getOrElse(0.U(2)) === 3.U(2)).asBits ## 0.B(48) ## guestFs.getOrElse(0.U(2)).asBits ## 0.B(13)).asUInt
      io.fpEnabled.get := (fs =/= 0.U(2)) & (!virtualMode | (guestFs.getOrElse(0.U(2)) =/= 0.U(2)))
      io.roundingMode.get := fcsr.asBits.bits(7, 5).asUInt
      when(io.write & ((writeAddress === 0x300.U(12)) | (parameter.enableSupervisorMode.B & (writeAddress === 0x100.U(12))))) { fs := io.writeData.asBits.bits(14, 13).asUInt }
      guestFs.foreach(value => when(io.write & (writeAddress === 0x200.U(12))) { value := io.writeData.asBits.bits(14, 13).asUInt })
      when(io.fpDirty.get) {
        fcsr := (fcsr.asBits | io.fpFlags.get.asBits).asUInt
        fs := 3.U(2)
        guestFs.foreach(value => when(virtualMode) { value := 3.U(2) })
      }
      for address <- 1 to 3 do
        when(readAddress === address.U(12)) {
          io.readData := (if address == 1 then fcsr.asBits.bits(4, 0) else if address == 2 then fcsr.asBits.bits(7, 5) else fcsr.asBits).asUInt
          implementedLegal := io.fpEnabled.get
        }
        when(io.write & io.fpEnabled.get & (writeAddress === address.U(12))) {
          fcsr := (if address == 1 then fcsr.asBits.bits(7, 5) ## io.writeData.asBits.bits(4, 0) else if address == 2 then io.writeData.asBits.bits(2, 0) ## fcsr.asBits.bits(4, 0) else io.writeData.asBits.bits(7, 0)).asUInt
          fs := 3.U(2)
          guestFs.foreach(value => when(virtualMode) { value := 3.U(2) })
        }
    if parameter.enableVector then
      val vs = RegInit(0.U(2))
      val guestVs = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(2)))
      val vstart = RegInit(0.U(parameter.vectorVstartBits))
      val vxsat = RegInit(false.B)
      val vxrm = RegInit(0.U(2))
      val vl = RegInit(0.U(parameter.vectorVlBits))
      val vtype = RegInit((BigInt(1) << 63).U(64))
      val vecEnabled = (vs =/= 0.U(2)) & (!virtualMode | (guestVs.getOrElse(0.U(2)) =/= 0.U(2)))
      vectorStatus := ((vs === 3.U(2)).asBits ## 0.B(52) ## vs.asBits ## 0.B(9)).asUInt
      guestVectorStatus := ((guestVs.getOrElse(0.U(2)) === 3.U(2)).asBits ## 0.B(52) ## guestVs.getOrElse(0.U(2)).asBits ## 0.B(9)).asUInt
      when(io.write & ((writeAddress === 0x300.U(12)) | (parameter.enableSupervisorMode.B & (writeAddress === 0x100.U(12))))) {
        vs := io.writeData.asBits.bits(10, 9).asUInt
      }
      guestVs.foreach(value => when(io.write & (writeAddress === 0x200.U(12))) { value := io.writeData.asBits.bits(10, 9).asUInt })
      val vport = io.vector.get
      vport.view.vstart := vstart
      vport.view.vxsat := vxsat
      vport.view.vxrm := vxrm
      vport.view.vl := vl
      vport.view.vtype := vtype
      vport.view.vlenb := parameter.vectorVlenBytes.U(16)
      vport.view.vsState := virtualMode.?(guestVs.getOrElse(vs), vs)
      vport.view.fsState := vecFsTrace.get
      vport.view.fflags := vecFflagsTrace.get
      vport.view.vectorEnabled := vecEnabled
      vport.view.fpEnabled := io.fpEnabled.get
      vport.view.frm := io.roundingMode.get
      val u = vport.update
      when(u.valid) {
        when(u.writeVtypeVl) { vl := u.nextVl; vtype := u.nextVtype }
        when(u.writeVstart) { vstart := u.nextVstart }
        when(u.setVxsat) { vxsat := true.B }
        when(u.setVsDirty) {
          vs := 3.U(2)
          guestVs.foreach(value => when(virtualMode) { value := 3.U(2) })
        }
      }
      val vstartPad = 64 - parameter.vectorVstartBits
      val vlPad = 64 - parameter.vectorVlBits
      when(readAddress === 0x008.U(12)) { io.readData := (0.B(vstartPad) ## vstart.asBits).asUInt; implementedLegal := vecEnabled }
      when(readAddress === 0x009.U(12)) { io.readData := (0.B(63) ## vxsat.asBits).asUInt; implementedLegal := vecEnabled }
      when(readAddress === 0x00a.U(12)) { io.readData := (0.B(62) ## vxrm.asBits).asUInt; implementedLegal := vecEnabled }
      when(readAddress === 0x00f.U(12)) { io.readData := (0.B(61) ## vxrm.asBits ## vxsat.asBits).asUInt; implementedLegal := vecEnabled }
      when(readAddress === 0xc20.U(12)) { io.readData := (0.B(vlPad) ## vl.asBits).asUInt; implementedLegal := vecEnabled }
      when(readAddress === 0xc21.U(12)) { io.readData := vtype; implementedLegal := vecEnabled }
      when(readAddress === 0xc22.U(12)) { io.readData := parameter.vectorVlenBytes.U(64); implementedLegal := vecEnabled }
      val vecCsrWrite = io.write & vecEnabled
      when(vecCsrWrite & (writeAddress === 0x008.U(12))) {
        vstart := io.writeData.asBits.bits(parameter.vectorVstartBits - 1, 0).asUInt
        vs := 3.U(2); guestVs.foreach(value => when(virtualMode) { value := 3.U(2) })
      }
      when(vecCsrWrite & (writeAddress === 0x009.U(12))) {
        vxsat := io.writeData.asBits.bit(0)
        vs := 3.U(2); guestVs.foreach(value => when(virtualMode) { value := 3.U(2) })
      }
      when(vecCsrWrite & (writeAddress === 0x00a.U(12))) {
        vxrm := io.writeData.asBits.bits(1, 0).asUInt
        vs := 3.U(2); guestVs.foreach(value => when(virtualMode) { value := 3.U(2) })
      }
      when(vecCsrWrite & (writeAddress === 0x00f.U(12))) {
        vxsat := io.writeData.asBits.bit(0)
        vxrm := io.writeData.asBits.bits(2, 1).asUInt
        vs := 3.U(2); guestVs.foreach(value => when(virtualMode) { value := 3.U(2) })
      }
    val satp = Option.when(parameter.enableTranslation)(RegInit(0.U(64)))
    val vsatp = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val hgatp = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val hpbmte = Option.when(parameter.enableHypervisorMode && parameter.enableSvpbmt)(RegInit(false.B))
    val pbmte = Option.when(parameter.enableSvpbmt)(RegInit(false.B))
    val userPointerMask = Option.when(parameter.enableSsnpm)(RegInit(false.B))
    val hypervisorPointerMask = Option.when(parameter.enableHypervisorMode && parameter.enableSsnpm)(RegInit(false.B))
    val machineFiom = Option.when(parameter.enableTranslation)(RegInit(false.B))
    val supervisorFiom = Option.when(parameter.enableTranslation)(RegInit(false.B))
    val hypervisorFiom = Option.when(parameter.enableHypervisorMode)(RegInit(false.B))
    val cacheBlocks = parameter.enableZicboz || parameter.enableZicbom
    val machineEnable = Option.when(parameter.enableUserMode && cacheBlocks)(RegInit(0.U(4)))
    val supervisorEnable = Option.when(parameter.enableSupervisorMode && cacheBlocks)(RegInit(0.U(4)))
    val hypervisorEnable = Option.when(parameter.enableHypervisorMode && cacheBlocks)(RegInit(0.U(4)))
    if parameter.enableTranslation then
      io.translationState.get.pbmte.foreach(_ := pbmte.get)
      io.translationState.get.satp := satp.get
      io.translationState.get.sum := status.asBits.bit(18)
      io.translationState.get.mxr := status.asBits.bit(19)
      io.translationState.get.vsatp.foreach(_ := vsatp.get)
      io.translationState.get.hgatp.foreach(_ := hgatp.get)
      io.translationState.get.vsSum.foreach(_ := vsstatus.get.asBits.bit(18))
      io.translationState.get.vsMxr.foreach(_ := vsstatus.get.asBits.bit(19))
      io.translationState.get.vsPbmte.foreach(_ := hpbmte.get & pbmte.get)
    val mode = Option.when(parameter.enableSupervisorMode)(RegInit(3.U(2)))
    val user = Option.when(parameter.enableUserMode && !parameter.enableSupervisorMode)(RegInit(false.B))
    val savedPrivilege = mode.getOrElse(user.map(_.?(0.U(2), 3.U(2))).getOrElse(3.U(2)))
    val privilege = if parameter.enableJtag then debugging.?(3.U(2), savedPrivilege) else savedPrivilege
    io.privilege := privilege
    val waitGuestTimeout = virtualMode & !status.asBits.bit(21) & hstatus.map(_.asBits.bit(21)).getOrElse(false.B)
    io.waitTimeout.foreach(_ := ((privilege =/= 3.U(2)) & status.asBits.bit(21)) | waitGuestTimeout)
    io.waitVirtual.foreach(_ := waitGuestTimeout)
    val nmieReg = Option.when(parameter.enableSmrnmi)(RegInit(false.B))
    val inRnmiReg = Option.when(parameter.enableSmrnmi)(RegInit(false.B))
    val effectiveMprv = status.asBits.bit(17) & nmieReg.getOrElse(true.B)
    io.dataPrivilege := (if parameter.enableUserMode then
      ((privilege === 3.U(2)) & effectiveMprv).?(status.asBits.bits(12, 11).asUInt, privilege)
    else 3.U(2))
    io.dataVirtualMode.foreach(_ := virtualMode | ((privilege === 3.U(2)) & effectiveMprv &
      (status.asBits.bits(12, 11) =/= 3.B(2)) & status.asBits.bit(39)))
    io.guestAccessLegal.foreach(_ := !virtualMode & ((privilege =/= 0.U(2)) | hstatus.get.asBits.bit(9)))
    io.guestPrivilege.foreach(_ := hstatus.get.asBits.bit(8).?(1.U(2), 0.U(2)))
    val dataMxr = status.asBits.bit(19) | (io.dataVirtualMode.getOrElse(false.B) & vsstatus.map(_.asBits.bit(19)).getOrElse(false.B))
    io.pointerMask.foreach(_ := !dataMxr & ((io.dataPrivilege === 0.U(2)).?(userPointerMask.get,
      io.dataVirtualMode.getOrElse(false.B) & hypervisorPointerMask.getOrElse(false.B))))
    io.guestPointerMask.foreach(_ := !(status.asBits.bit(19) | vsstatus.get.asBits.bit(19)) &
      hstatus.get.asBits.bit(8).?(hypervisorPointerMask.get, (privilege === 0.U(2)).?(
        hstatus.get.asBits.bits(49, 48) === 2.B(2), userPointerMask.get)))
    val hostWfiLegal = (if parameter.enableSupervisorMode then
      (privilege === 3.U(2)) | ((privilege === 1.U(2)) & !status.asBits.bit(21))
    else if parameter.enableUserMode then (privilege === 3.U(2)) | !status.asBits.bit(21) else true.B)
    val hostSretLegal = (if parameter.enableSupervisorMode then
      (privilege === 3.U(2)) | ((privilege === 1.U(2)) & !status.asBits.bit(22)) else false.B)
    val hostSfenceLegal = (if parameter.enableTranslation || parameter.enableSvinval then
      (privilege === 3.U(2)) | ((privilege === 1.U(2)) & !status.asBits.bit(20)) else false.B)
    val guestWfi = virtualMode & !status.asBits.bit(21) &
      ((privilege === 0.U(2)) | hstatus.map(_.asBits.bit(21)).getOrElse(false.B))
    val guestSret = virtualMode & ((privilege === 0.U(2)) | hstatus.map(_.asBits.bit(22)).getOrElse(false.B))
    val guestSfence = virtualMode & ((privilege === 0.U(2)) | hstatus.map(_.asBits.bit(20)).getOrElse(false.B))
    io.wfiVirtual.foreach(_ := guestWfi)
    io.sretVirtual.foreach(_ := guestSret)
    io.sfenceVirtual.foreach(_ := guestSfence)
    io.wfiLegal := hostWfiLegal & !guestWfi
    io.sretLegal := virtualMode.?(!guestSret, hostSretLegal)
    io.sfenceLegal := virtualMode.?(!guestSfence, hostSfenceLegal)
    val overflowRequest = Option.when(parameter.hpmCounters > 0)(RegInit(false.B))
    val overflowPending = Option.when(parameter.hpmCounters > 0)(RegInit(false.B))
    val stimecmp = Option.when(parameter.enableSstc)(RegInit(((BigInt(1) << 64) - 1).U(64)))
    val stce = Option.when(parameter.enableSstc)(RegInit(false.B))
    val hstce = Option.when(parameter.enableHypervisorMode && parameter.enableSstc)(RegInit(false.B))
    val vstimecmp = Option.when(parameter.enableHypervisorMode && parameter.enableSstc)(RegInit(((BigInt(1) << 64) - 1).U(64)))
    val hcounteren = Option.when(parameter.enableHypervisorMode && parameter.enableCounters)(RegInit(0.U(32)))
    val htimedelta = Option.when(parameter.enableHypervisorMode && parameter.enableCounters)(RegInit(0.U(64)))
    val effectiveTime: Referable[UInt] = if parameter.enableCounters && parameter.enableJtag then
      val rawTime = io.timeValue.get
      val timeFrozen = RegInit(0.U(64))
      when(!debugStopTime) { timeFrozen := rawTime }
      debugStopTime.?(timeFrozen, rawTime)
    else io.timeValue.getOrElse(0.U(64))
    val guestTime = (effectiveTime + htimedelta.getOrElse(0.U(64))).asBits.bits(63, 0).asUInt
    val guestTimerEnabled = hstce.getOrElse(false.B) & stce.getOrElse(false.B)
    val sv48 = parameter.virtualAddressBits == 48
    val rootMode = io.writeData.asBits.bits(63, 60)
    val supportedMode = if sv48 then rootMode.bits(3, 1) === 4.B(3) else rootMode === 8.B(4)
    val storedRootMode = if sv48 then 4.B(3) ## rootMode.bit(0).asBits else 8.B(4)
    val ppnMask = (BigInt(1) << (parameter.physicalAddressBits - 12)) - 1
    if parameter.enableHypervisorMode then
      when(readAddress === 0x60a.U(12)) {
        io.readData := (guestTimerEnabled.asBits ## (hpbmte.getOrElse(false.B) & pbmte.getOrElse(false.B)).asBits ##
          0.B(28) ## hypervisorPointerMask.getOrElse(false.B).asBits ## 0.B(25) ##
          hypervisorEnable.getOrElse(0.U(4)).asBits ## 0.B(3) ## hypervisorFiom.get.asBits).asUInt
        implementedLegal := true.B
      }
      when(readAddress === 0x680.U(12)) { io.readData := hgatp.get; implementedLegal := true.B }
      when(io.write & (writeAddress === 0x680.U(12))) {
        val ppn = io.writeData.asBits.bits(43, 0) & (ppnMask & ~BigInt(3)).B(44)
        when(rootMode === 0.B(4)) { hgatp.get := 0.U(64) }
        when(supportedMode) { hgatp.get := (storedRootMode ## 0.B(16) ## ppn).asUInt }
      }
      hpbmte.foreach { value =>
        when(io.write & (writeAddress === 0x60a.U(12))) { value := io.writeData.asBits.bit(62) & pbmte.get }
      }
      hypervisorPointerMask.foreach { value =>
        when(io.write & (writeAddress === 0x60a.U(12))) { value := io.writeData.asBits.bits(33, 32) === 2.B(2) }
      }
      when(readAddress === 0x606.U(12)) { io.readData := hcounteren.getOrElse(0.U(32)); implementedLegal := true.B }
      when(readAddress === 0x605.U(12)) { io.readData := htimedelta.getOrElse(0.U(64)); implementedLegal := true.B }
      htimedelta.foreach { value =>
        when(io.write & (writeAddress === 0x605.U(12))) { value := io.writeData }
      }
      hstce.foreach { value =>
        when(io.write & (writeAddress === 0x60a.U(12))) { value := io.writeData.asBits.bit(63) & stce.get }
      }
    if parameter.enableCounters then
      val countMask = ((BigInt(1) << (parameter.hpmCounters + 3)) - 1)
      val inhibitMask = countMask & ~BigInt(2)
      val mcounteren = Option.when(parameter.enableUserMode)(RegInit(0.U(32)))
      val scounteren = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(32)))
      val inhibit = RegInit(0.U(32))
      val cycle = RegInit(0.U(64))
      val instret = RegInit(0.U(64))
      val hpm = Seq.fill(parameter.hpmCounters)(RegInit(0.U(64)))
      val selectors = Seq.fill(parameter.hpmCounters)(RegInit(0.U(5)))
      val filterBits = if parameter.enableHypervisorMode then 5 else 3
      val filters = Seq.fill(parameter.hpmCounters)(RegInit(0.U(filterBits)))
      val flags = Seq.fill(parameter.hpmCounters)(RegInit(false.B))
      val cb = parameter.issueCountBits
      def flagDelta(b: Referable[Bool]): Referable[UInt] =
        if cb == 1 then b.asBits.asUInt else (0.B(cb - 1) ## b.asBits).asUInt
      val hpmEventTable: Seq[Referable[UInt]] = if parameter.hpmCounters > 0 then
        val ev = io.hpmEvents.get
        val isExc = io.trap & !io.trapCause.asBits.bit(63)
        val isIrq = io.trap & io.trapCause.asBits.bit(63)
        Seq(
          0.U(cb),
          1.U(cb),
          io.retiredCount.get,
          ev.branches,
          flagDelta(ev.branchMispredicts),
          ev.jumps,
          ev.loads,
          ev.stores,
          flagDelta(ev.atomics),
          flagDelta(ev.vectorOps),
          flagDelta(ev.iCacheMiss),
          flagDelta(ev.dCacheMiss),
          flagDelta(ev.iTlbMiss),
          flagDelta(ev.dTlbMiss),
          flagDelta(ev.sTlbMiss),
          flagDelta(ev.pipelineStall),
          flagDelta(isExc),
          flagDelta(isIrq)
        )
      else Seq.empty
      def select32(sel: Referable[UInt], table: Seq[Referable[UInt]]): Referable[UInt] =
        var cur = table
        var bit = 0
        while cur.size > 1 do
          val s = sel.asBits.bit(bit)
          cur = cur.grouped(2).map(g => s.?(g(1), g(0))).toSeq
          bit += 1
        cur.head
      def balOr(xs: Seq[Referable[Bool]]): Referable[Bool] =
        if xs.isEmpty then false.B
        else
          var cur = xs
          while cur.size > 1 do
            cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
          cur.head
      def addSmallPrefix(counter: Referable[UInt], delta: Referable[UInt], deltaBits: Int): (Referable[UInt], Referable[Bool]) =
        val cBits = counter.asBits
        val lowSum = (0.U(deltaBits + 1) + cBits.bits(deltaBits - 1, 0).asUInt + delta).asBits
        val lowOut = lowSum.bits(deltaBits - 1, 0)
        val carryIn = lowSum.bit(deltaBits)
        val hiWidth = 64 - deltaBits
        var ones = (0 until hiWidth).map(k => cBits.bit(deltaBits + k))
        var step = 1
        while step < hiWidth do
          val prev = ones
          ones = (0 until hiWidth).map(k => if k >= step then prev(k) & prev(k - step) else prev(k))
          step <<= 1
        val hiOut = (0 until hiWidth).reverse.map { k =>
          (cBits.bit(deltaBits + k) ^ (if k == 0 then carryIn else carryIn & ones(k - 1))).asBits
        }.reduce(_ ## _)
        ((hiOut ## lowOut).asUInt, carryIn & ones(hiWidth - 1))
      for (address, register, mask) <- Seq((0x320, inhibit, inhibitMask)) ++
          mcounteren.map((0x306, _, countMask)) ++ scounteren.map((0x106, _, countMask)) ++ hcounteren.map((0x606, _, countMask)) do
        when(readAddress === address.U(12)) { io.readData := register; implementedLegal := true.B }
        when(io.write & (writeAddress === address.U(12))) { register := (io.writeData.asBits.bits(31, 0) & mask.B(32)).asUInt }
      for (index, register, delta) <- Seq((0, cycle, 1.U(parameter.issueCountBits)), (2, instret, io.retiredCount.get)) do
        val (nextVal, _) = addSmallPrefix(register, delta, cb)
        when(!inhibit.asBits.bit(index) & !debugStopCount) { register := nextVal }
        when(io.write & (writeAddress === (0xb00 + index).U(12))) { register := io.writeData }
      val requests = (0 until parameter.hpmCounters).map { index =>
        val filtering = filters(index).asBits
        val hostBlocked = (privilege === 3.U(2)).?(filtering.bit(filterBits - 1),
          (privilege === 1.U(2)).?(filtering.bit(filterBits - 2), filtering.bit(filterBits - 3)))
        val blocked = if parameter.enableHypervisorMode then virtualMode.?((privilege === 1.U(2)).?(filtering.bit(1), filtering.bit(0)), hostBlocked) else hostBlocked
        val delta = select32(selectors(index), hpmEventTable.padTo(32, 0.U(cb)))
        val (nextVal, overflowed) = addSmallPrefix(hpm(index), delta, cb)
        val writing = io.write & (writeAddress === (0xb03 + index).U(12))
        val writingEvent = io.write & (writeAddress === (0x323 + index).U(12))
        val request = Wire(Bool())
        request := false.B
        when(!inhibit.asBits.bit(index + 3) & !debugStopCount & !blocked & !writing) {
          hpm(index) := nextVal
          when(overflowed) { flags(index) := true.B; request := !flags(index) & !writingEvent }
        }
        when(writing) { hpm(index) := io.writeData }
        when(io.write & (writeAddress === (0x323 + index).U(12))) {
          val selection = io.writeData.asBits.bits(4, 0).asUInt
          val upperZero = io.writeData.asBits.bits(57, 5) === 0.B(53)
          selectors(index) := (upperZero & (selection <= 17.U(5))).?(selection, 0.U(5))
          val mask = if parameter.enableHypervisorMode then 31 else 4 | (if parameter.enableSupervisorMode then 2 else 0) | (if parameter.enableUserMode then 1 else 0)
          filters(index) := (io.writeData.asBits.bits(62, 63 - filterBits) & mask.B(filterBits)).asUInt
          flags(index) := io.writeData.asBits.bit(63)
        }
        request
      }
      overflowRequest.foreach(_ := balOr(requests))
      val values: Seq[Referable[UInt]] = Seq(cycle, virtualMode.?(guestTime, effectiveTime), instret) ++ hpm ++ Seq.fill(29 - parameter.hpmCounters)(0.U(64))
      val bank = readAddress.asBits.bits(11, 5)
      val slot = readAddress.asBits.bits(4, 0).asUInt
      val counter = select32(slot, values)
      val machineAllowed = mcounteren.map(reg => (reg >> slot).asBits.bit(0)).getOrElse(false.B)
      val supervisorAllowed = (privilege =/= 0.U(2)) | scounteren.map(reg => (reg >> slot).asBits.bit(0)).getOrElse(true.B)
      val hypervisorAllowed = !virtualMode | (hcounteren.getOrElse(0.U(32)) >> slot).asBits.bit(0)
      when(bank === (0xc00 >> 5).B(7)) {
        io.readData := counter
        implementedLegal := (privilege === 3.U(2)) | (machineAllowed & supervisorAllowed & hypervisorAllowed)
        virtualAccess := virtualMode & machineAllowed & (!hypervisorAllowed | !supervisorAllowed)
      }
      when((bank === (0xb00 >> 5).B(7)) & (slot =/= 1.U(5))) {
        io.readData := counter
        implementedLegal := true.B
      }
      val events = flags.indices.map { i =>
        (flags(i).asBits ## filters(i).asBits ## 0.B(58 - filterBits) ## selectors(i).asBits).asUInt
      }
      val event = select32(slot, (Seq.fill(3)(0.U(64)) ++ events).padTo(32, 0.U(64)))
      when((bank === (0x320 >> 5).B(7)) & (slot >= 3.U(5))) {
        io.readData := event
        implementedLegal := true.B
      }
      if parameter.enableSupervisorMode && parameter.hpmCounters > 0 then
        val bits = flags.zipWithIndex.foldLeft[Referable[Bits]](0.B(32)) { case (value, (flag, index)) =>
          value | flag.?((BigInt(1) << (index + 3)).B(32), 0.B(32)) }
        when(readAddress === 0xda0.U(12)) {
          io.readData := (bits & (privilege === 3.U(2)).?(countMask.B(32), mcounteren.get.asBits) &
            virtualMode.?(hcounteren.getOrElse(0.U(32)).asBits, BigInt("ffffffff", 16).B(32))).asUInt
          implementedLegal := true.B
        }
      if parameter.enableSstc then
        val allowed = (privilege === 3.U(2)) | ((privilege === 1.U(2)) & stce.get & mcounteren.get.asBits.bit(1))
        when(readAddress === 0x14d.U(12)) { io.readData := stimecmp.get; implementedLegal := allowed }
        when(io.write & (writeAddress === 0x14d.U(12)) & allowed) { stimecmp.get := io.writeData }
        when(io.write & (writeAddress === 0x30a.U(12))) { stce.get := io.writeData.asBits.bit(63) }
        if parameter.enableHypervisorMode then
          when(virtualMode & (io.readAddress === 0x14d.U(12))) { readAddress := 0x24d.U(12) }
          when(virtualMode & (io.writeAddress === 0x14d.U(12))) { writeAddress := 0x24d.U(12) }
          val qualified = stce.get & mcounteren.get.asBits.bit(1)
          val guestAllowed = (privilege === 1.U(2)) & qualified & guestTimerEnabled & hcounteren.get.asBits.bit(1)
          val timerAllowed = virtualMode.?(guestAllowed, (privilege === 3.U(2)) | qualified)
          when(readAddress === 0x24d.U(12)) {
            io.readData := vstimecmp.get
            implementedLegal := timerAllowed
            virtualAccess := virtualMode & qualified & !guestAllowed
          }
          when(io.write & (writeAddress === 0x24d.U(12)) & timerAllowed) { vstimecmp.get := io.writeData }
    if cacheBlocks then
      val machine = machineEnable.getOrElse(0.U(4)).asBits
      val supervisor = supervisorEnable.getOrElse(15.U(4)).asBits
      val hypervisor = hypervisorEnable.getOrElse(15.U(4)).asBits
      val unrestricted = privilege === 3.U(2)
      val supervisorMode = privilege === 1.U(2)
      for (legal, virtualTrap, upper, guest, lower) <- Seq(
        (io.zeroLegal, io.zeroVirtual, machine.bit(3), hypervisor.bit(3), supervisor.bit(3)),
        (io.cleanLegal, io.cleanVirtual, machine.bit(2), hypervisor.bit(2), supervisor.bit(2)),
        (io.invalidateLegal, io.invalidateVirtual, machine.bits(1, 0) =/= 0.B(2),
          hypervisor.bits(1, 0) =/= 0.B(2), supervisor.bits(1, 0) =/= 0.B(2))) do
        val allowed = unrestricted | (upper & (!virtualMode | guest) & (supervisorMode | lower))
        legal.foreach(_ := allowed)
        virtualTrap.foreach(_ := virtualMode & upper & !allowed)
      val cbie = io.writeData.asBits.bits(5, 4)
      val fields = (io.writeData.asBits.bits(7, 6) ## (cbie === 2.B(2)).?(0.B(2), cbie)) &
        ((if parameter.enableZicboz then 8 else 0) | (if parameter.enableZicbom then 7 else 0)).B(4)
      if parameter.enableUserMode then
        when(io.write & (writeAddress === 0x30a.U(12))) { machineEnable.get := fields.asUInt }
      if parameter.enableSupervisorMode then
        when(io.write & (writeAddress === 0x10a.U(12))) { supervisorEnable.get := fields.asUInt }
      hypervisorEnable.foreach(value => when(io.write & (writeAddress === 0x60a.U(12))) { value := fields.asUInt })
    if parameter.enableUserMode then
      when(readAddress === 0x30a.U(12)) {
        io.readData := (stce.getOrElse(false.B).asBits ## pbmte.getOrElse(false.B).asBits ## 0.B(54) ## machineEnable.getOrElse(0.U(4)).asBits ## 0.B(3) ## machineFiom.getOrElse(false.B).asBits).asUInt
      }
    if parameter.enableSupervisorMode then
      when(readAddress === 0x10a.U(12)) {
        io.readData := (0.B(30) ## userPointerMask.getOrElse(false.B).asBits ## 0.B(25) ## supervisorEnable.getOrElse(0.U(4)).asBits ## 0.B(3) ## supervisorFiom.getOrElse(false.B).asBits).asUInt
      }
    userPointerMask.foreach { enabled =>
      when(io.write & (writeAddress === 0x10a.U(12))) { enabled := io.writeData.asBits.bits(33, 32) === 2.B(2) }
    }
    for (field, csr) <- Seq(machineFiom -> 0x30a, supervisorFiom -> 0x10a, hypervisorFiom -> 0x60a) do field.foreach { value =>
      when(io.write & (writeAddress === csr.U(12))) { value := io.writeData.asBits.bit(0) }
    }
    pbmte.foreach { enabled =>
      when(io.write & (writeAddress === 0x30a.U(12))) { enabled := io.writeData.asBits.bit(62) }
    }
    val mtvec = RegInit(0.U(64))
    val mscratch = RegInit(0.U(64))
    val alignment = if parameter.enableC then 1 else 2
    val mepc = RegInit(0.U(64))
    val mcause = RegInit(0.U(64))
    val mtval = RegInit(0.U(64))
    val mtval2 = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(62)))
    val htval = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(62)))
    val mtinst = Option.when(parameter.enableHypervisorMode)(RegInit(false.B))
    val htinst = Option.when(parameter.enableHypervisorMode)(RegInit(false.B))
    if parameter.enableHypervisorMode then
      for (address, value) <- Seq(0x34b -> mtval2.get, 0x643 -> htval.get) do
        when(readAddress === address.U(12)) { io.readData := value; implementedLegal := true.B }
        when(io.write & (writeAddress === address.U(12))) { value := io.writeData.asBits.bits(61, 0).asUInt }
      for (address, value) <- Seq(0x34a -> mtinst.get, 0x64a -> htinst.get) do
        when(readAddress === address.U(12)) { io.readData := value.?(0x3000.U(64), 0.U(64)); implementedLegal := true.B }
        when(io.write & (writeAddress === address.U(12))) { value := io.writeData === 0x3000.U(64) }
    val medeleg = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(64)))
    val mideleg = Option.when(parameter.enableSupervisorMode)(RegInit((if parameter.enableHypervisorMode then 0x1444 else 0).U(64)))
    val stvec = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(64)))
    val sscratch = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(64)))
    val sepc = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(64)))
    val scause = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(64)))
    val stval = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(64)))
    val vstvec = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val vsscratch = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val vsepc = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val vscause = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val vstval = Option.when(parameter.enableHypervisorMode)(RegInit(0.U(64)))
    val supervisorTrap = if parameter.enableSupervisorMode then
      val delegation = io.trapCause.asBits.bit(63).?(mideleg.get, medeleg.get)
      (privilege =/= 3.U(2)) & (io.trapCause.asBits.bits(62, 6) === 0.B(57)) &
        (delegation >> io.trapCause.asBits.bits(5, 0).asUInt).asBits.bit(0)
    else false.B
    val guestTrap = if parameter.enableHypervisorMode then
      val delegation = io.trapCause.asBits.bit(63).?(hideleg.get, hedeleg.get)
      virtualMode & supervisorTrap & (delegation >> io.trapCause.asBits.bits(5, 0).asUInt).asBits.bit(0)
    else false.B
    io.trapEpcBank.foreach(_ := guestTrap.?(2.U(2), supervisorTrap.?(1.U(2), 3.U(2))))
    io.trapVector := (if parameter.enableSupervisorMode then supervisorTrap.?(guestTrap.?(vstvec.getOrElse(0.U(64)), stvec.get), mtvec) else mtvec)
    io.returnPc := (if parameter.enableSupervisorMode then io.sret.?(virtualMode.?(vsepc.getOrElse(0.U(64)), sepc.get), mepc) else mepc)
    if parameter.enableJtag then
      val debug = io.debug.get
      val dcsrBits = if parameter.enableHypervisorMode then 18 else 16
      val dcsr = RegInit(3.U(dcsrBits))
      val dpc = RegInit(parameter.resetVector.U(64))
      val dpcBootLatched = Option.when(parameter.enableExternalResetVector)(RegInit(false.B))
      val dpcAlignedReset = io.resetVector.map(rv => (rv.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt)
      val dpcEffective = dpcBootLatched.zip(dpcAlignedReset).map { case (latched, rv) => latched.?(dpc, rv) }.getOrElse(dpc)
      for (latched, rv) <- dpcBootLatched.zip(dpcAlignedReset) do
        when(!latched) {
          latched := true.B
          dpc := rv
        }
      val dscratch = RegInit(0.U(64))
      val dscratch1 = Option.when(parameter.debugBase.nonEmpty)(RegInit(0.U(64)))
      debug.mode := debugging
      debug.haltedByReq := dcsr.asBits.bits(8, 6) === 3.B(3)
      debug.step := dcsr.asBits.bit(2) & !debugging
      debug.stepie := dcsr.asBits.bit(11)
      debugStopCount := debugging & dcsr.asBits.bit(10)
      debugStopTime := debugging & dcsr.asBits.bit(9)
      val hostEbreak = (savedPrivilege === 3.U(2)).?(dcsr.asBits.bit(15),
        (savedPrivilege === 1.U(2)).?(dcsr.asBits.bit(13), dcsr.asBits.bit(12)))
      debug.ebreak := (if parameter.enableHypervisorMode then virtualMode.?(
        (savedPrivilege === 1.U(2)).?(dcsr.asBits.bit(17), dcsr.asBits.bit(16)), hostEbreak) else hostEbreak)
      val nmip = io.rnmi.map(_.pending).getOrElse(false.B)
      Seq(0x7b0 -> ((BigInt("40000010", 16).B(64) | dcsr.asBits | (nmip.asBits ## 0.B(3))).asUInt),
        0x7b1 -> dpcEffective, 0x7b2 -> dscratch).concat(dscratch1.map(0x7b3 -> _)).foreach { (address, value) =>
        when(readAddress === address.U(12)) { io.readData := value; implementedLegal := debugging }
      }
      when(debugging & io.write) {
        when(writeAddress === 0x7b0.U(12)) {
          val prv = io.writeData.asBits.bits(1, 0)
          val legalPrv = (prv === 3.B(2)) | (parameter.enableUserMode.B & (prv === 0.B(2))) |
            (parameter.enableSupervisorMode.B & (prv === 1.B(2)))
          val mask = 0x8e04 | (if parameter.enableUserMode then 0x1000 else 0) |
            (if parameter.enableSupervisorMode then 0x2000 else 0) | (if parameter.enableHypervisorMode then 0x30000 else 0)
          val virtual = parameter.enableHypervisorMode.B & legalPrv & (prv =/= 3.B(2)) & io.writeData.asBits.bit(5)
          dcsr := ((dcsr.asBits & 0x1c0.B(dcsrBits)) | (io.writeData.asBits.bits(dcsrBits - 1, 0) & mask.B(dcsrBits)) |
            virtual.?(32.B(dcsrBits), 0.B(dcsrBits)) | legalPrv.?(prv, 3.B(2))).asUInt
        }
        when(writeAddress === 0x7b1.U(12)) {
          dpc := (io.writeData.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt
          dpcBootLatched.foreach(_ := true.B)
        }
        when(writeAddress === 0x7b2.U(12)) { dscratch := io.writeData }
        dscratch1.foreach(value => when(writeAddress === 0x7b3.U(12)) { value := io.writeData })
      }
      when(debug.enter) {
        debugMode.get := true.B
        dpc := (debug.pc.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt
        dpcBootLatched.foreach(_ := true.B)
        val mask = ((BigInt(1) << dcsrBits) - 1) & ~BigInt(0x1c3 | (if parameter.enableHypervisorMode then 0x20 else 0))
        dcsr := ((dcsr.asBits & mask.B(dcsrBits)) | (debug.cause.asBits ## 0.B(6)) |
          virtualMode.?(32.B(dcsrBits), 0.B(dcsrBits)) | savedPrivilege.asBits).asUInt
      }
      when(debug.dret) {
        debugMode.get := false.B
        io.returnPc := dpcEffective
        mode.foreach(_ := dcsr.asBits.bits(1, 0).asUInt)
        user.foreach(_ := dcsr.asBits.bits(1, 0) === 0.B(2))
        virtualState.foreach(_ := (dcsr.asBits.bits(1, 0) =/= 3.B(2)) & dcsr.asBits.bit(5))
        when(dcsr.asBits.bits(1, 0) =/= 3.B(2)) { status := (status.asBits & BigInt("fffffffffffdffff", 16).B(64)).asUInt }
      }
    Seq(0x301, 0x304, 0x344, 0xf11, 0xf12, 0xf13, 0xf14, 0xf15).foreach { address =>
      when(readAddress === address.U(12)) { implementedLegal := true.B }
    }
    if parameter.enableJtag then
      val extensions = Seq(0 -> parameter.enableA, 1 -> (parameter.enableZba && parameter.enableZbb && parameter.enableZbs),
        2 -> parameter.enableC, 3 -> (parameter.floatingPointBits == 64), 5 -> (parameter.floatingPointBits != 0),
        7 -> parameter.enableHypervisorMode, 8 -> true, 12 -> parameter.enableM, 18 -> parameter.enableSupervisorMode,
        20 -> parameter.enableUserMode, 21 -> parameter.enableVector)
      val misa = extensions.foldLeft(BigInt(2) << 62) { case (value, (bit, enabled)) => if enabled then value.setBit(bit) else value }
      when(readAddress === 0x301.U(12)) { io.readData := misa.U(64) }
    io.mimpid.foreach(v => when(readAddress === 0xf13.U(12)) { io.readData := v })
    when(readAddress === 0xf14.U(12)) { io.readData := io.hartId }
    val machineRegisters = Seq((0x305, mtvec), (0x340, mscratch), (0x341, mepc), (0x342, mcause), (0x343, mtval))
    val supervisorRegisters = if parameter.enableSupervisorMode then
      Seq((0x105, stvec.get), (0x140, sscratch.get), (0x141, sepc.get), (0x142, scause.get), (0x143, stval.get))
    else Seq.empty
    val guestRegisters = if parameter.enableHypervisorMode then
      Seq((0x205, vstvec.get), (0x240, vsscratch.get), (0x241, vsepc.get), (0x242, vscause.get), (0x243, vstval.get))
    else Seq.empty
    (machineRegisters ++ supervisorRegisters ++ guestRegisters).foreach { case (address, register) =>
      when(readAddress === address.U(12)) { io.readData := register; implementedLegal := true.B }
      when(io.write & (writeAddress === address.U(12))) {
        if Set(0x105, 0x141, 0x205, 0x241, 0x305, 0x341).contains(address) then
          val bits = if Set(0x141, 0x241, 0x341).contains(address) then alignment else 2
          register := (io.writeData.asBits.bits(63, bits) ## 0.B(bits)).asUInt
        else register := io.writeData
      }
    }
    val fixedStatus = if parameter.enableSupervisorMode then BigInt("a00000000", 16)
      else if parameter.enableUserMode then BigInt("200000000", 16) else BigInt(0x1800)
    when(readAddress === 0x300.U(12)) { io.readData := (status.asBits | fixedStatus.B(64) | fpStatus.asBits | vectorStatus.asBits).asUInt; implementedLegal := true.B }
    when(io.write & (writeAddress === 0x300.U(12))) {
      if parameter.enableUserMode then
        val mpp = io.writeData.asBits.bits(12, 11)
        val savedPrivilege = (mpp === 3.B(2)).?(0x1800.B(64),
          (parameter.enableSupervisorMode.B & (mpp === 1.B(2))).?(0x800.B(64), 0.B(64)))
        val mask = (if parameter.enableTranslation then 0x7e01aa else if parameter.enableSupervisorMode then 0x7201aa else 0x220088) |
          (if parameter.enableSsnpm then 0x80000 else 0)
        val hypervisorMask = if parameter.enableHypervisorMode then BigInt(3) << 38 else BigInt(0)
        status := ((io.writeData.asBits & (BigInt(mask) | hypervisorMask).B(64)) | savedPrivilege).asUInt
      else status := (io.writeData.asBits & 0x88.B(64)).asUInt
    }
    if parameter.enableSupervisorMode then
      val supervisorMask = (if parameter.enableTranslation then 0xc0122 else 0x122) | (if parameter.enableSsnpm then 0x80000 else 0)
      when(readAddress === 0x100.U(12)) {
        io.readData := ((status.asBits & supervisorMask.B(64)) | BigInt("200000000", 16).B(64) | fpStatus.asBits | vectorStatus.asBits).asUInt
        implementedLegal := true.B
      }
      when(io.write & (writeAddress === 0x100.U(12))) {
        status := ((status.asBits & (BigInt("ffffffffffffffff", 16) ^ supervisorMask).B(64)) | (io.writeData.asBits & supervisorMask.B(64))).asUInt
      }
      Seq((0x302, medeleg.get, (if parameter.enableTranslation then 0xb3ff else 0x3ff) | (if parameter.enableHypervisorMode then 0xf00400 else 0)),
          (0x303, mideleg.get, 0x222 | (if parameter.hpmCounters > 0 then 0x2000 else 0))).foreach { case (address, register, mask) =>
        val fixed = if address == 0x303 && parameter.enableHypervisorMode then 0x1444 else 0
        when(readAddress === address.U(12)) { io.readData := (register.asBits | fixed.B(64)).asUInt; implementedLegal := true.B }
        when(io.write & (writeAddress === address.U(12))) { register := ((io.writeData.asBits & mask.B(64)) | fixed.B(64)).asUInt }
      }
      Seq(0x106, 0x10a, 0x180).foreach { address =>
        when(readAddress === address.U(12)) { implementedLegal := true.B }
      }
      if parameter.enableTranslation then
        for (address, register) <- Seq(0x180 -> satp.get) ++ vsatp.map(0x280 -> _) do
          when(readAddress === address.U(12)) { io.readData := register; implementedLegal := true.B }
          when(io.write & (writeAddress === address.U(12))) {
            val ppn = io.writeData.asBits.bits(43, 0)
            val legalPpn = if address == 0x280 then ppn else ppn & ppnMask.B(44)
            when(rootMode === 0.B(4)) { register := 0.U(64) }
            when(supportedMode) {
              val asid = if parameter.asidBits == 0 then 0.B(16) else
                0.B(16 - parameter.asidBits) ## io.writeData.asBits.bits(43 + parameter.asidBits, 44)
              register := (storedRootMode ## asid ## legalPpn).asUInt
            }
          }
      when(io.sret) {
        val returningStatus = virtualMode.?(vsstatus.getOrElse(0.U(64)), status).asBits
        mode.get := returningStatus.bit(8).?(1.U(2), 0.U(2))
        val popped = ((returningStatus & BigInt("fffffffffffdfedd", 16).B(64)) |
          returningStatus.bit(5).?(0x22.B(64), 0x20.B(64))).asUInt
        when(!virtualMode) { status := popped }
        if parameter.enableHypervisorMode then
          when(virtualMode) { vsstatus.get := popped; status := (status.asBits & BigInt("fffffffffffdffff", 16).B(64)).asUInt }
            .otherwise {
              virtualState.get := hstatus.get.asBits.bit(7)
              hstatus.get := (hstatus.get.asBits & BigInt("ffffffffffffff7f", 16).B(64)).asUInt
            }
      }
    if parameter.enableHypervisorMode then
      for (address, register, mask) <- Seq((0x600, hstatus.get, BigInt(0x7003c0)),
          (0x602, hedeleg.get, BigInt(0xcb1ff)), (0x603, hideleg.get, BigInt(0x444)),
          (0x200, vsstatus.get, BigInt(0xc0122))) do
        val fixed = if address == 0x600 || address == 0x200 then BigInt(2) << 32 else BigInt(0)
        when(readAddress === address.U(12)) {
          io.readData := (register.asBits | fixed.B(64) | (if address == 0x200 then guestFpStatus.asBits | guestVectorStatus.asBits else 0.B(64))).asUInt
          implementedLegal := true.B
        }
        when(io.write & (writeAddress === address.U(12))) { register := (io.writeData.asBits & mask.B(64)).asUInt }
      if parameter.enableSsnpm then
        when(io.write & (writeAddress === 0x600.U(12))) {
          hstatus.get := ((io.writeData.asBits & 0x7003c0.B(64)) |
            (io.writeData.asBits.bits(49, 48) === 2.B(2)).?((BigInt(2) << 48).B(64), 0.B(64))).asUInt
        }
    when(io.mret) {
      if parameter.enableSupervisorMode then mode.get := status.asBits.bits(12, 11).asUInt
      else if parameter.enableUserMode then user.get := status.asBits.bits(12, 11) === 0.B(2)
      val toMachine = status.asBits.bits(12, 11) === 3.B(2)
      virtualState.foreach(_ := !toMachine & status.asBits.bit(39))
      val mask = if parameter.enableUserMode then BigInt("ffffffffffffe777", 16) else BigInt(0)
      status := ((status.asBits & mask.B(64) & toMachine.?(BigInt("ffffffffffffffff", 16).B(64), BigInt("fffffffffffdffff", 16).B(64))) |
        status.asBits.bit(7).?(0x88.B(64), 0x80.B(64))).asUInt
      if parameter.enableHypervisorMode then
        status := ((status.asBits & (mask ^ (BigInt(1) << 39)).B(64) & toMachine.?(BigInt("ffffffffffffffff", 16).B(64), BigInt("fffffffffffdffff", 16).B(64))) |
          status.asBits.bit(7).?(0x88.B(64), 0x80.B(64))).asUInt
    }
    when(io.trap) {
      val guestPageFault = !io.trapCause.asBits.bit(63) & Seq(20, 21, 23).map(cause => io.trapCause === cause.U(64)).reduce(_ | _)
      when(guestTrap) {
        if parameter.enableHypervisorMode then
          vsepc.get := (io.trapPc.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt
          vscause.get := io.trapCause.asBits.bit(63).?((io.trapCause - 1.U(64)).asBits.bits(63, 0).asUInt, io.trapCause)
          vstval.get := io.trapValue
          mode.get := 1.U(2)
          vsstatus.get := ((vsstatus.get.asBits & BigInt("fffffffffffffedd", 16).B(64)) |
            (privilege === 1.U(2)).?(0x100.B(64), 0.B(64)) | vsstatus.get.asBits.bit(1).?(0x20.B(64), 0.B(64))).asUInt
      }
      when(supervisorTrap & !guestTrap) {
        if parameter.enableSupervisorMode then
          sepc.get := (io.trapPc.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt
          scause.get := io.trapCause
          stval.get := io.trapValue
          mode.get := 1.U(2)
          status := ((status.asBits & BigInt("fffffffffffffedd", 16).B(64)) |
            (privilege === 1.U(2)).?(0x100.B(64), 0.B(64)) | status.asBits.bit(1).?(0x20.B(64), 0.B(64))).asUInt
          if parameter.enableHypervisorMode then
            virtualState.get := false.B
            hstatus.get := ((hstatus.get.asBits & BigInt("ffffffffffffff3f", 16).B(64) & virtualMode.?(BigInt("fffffffffffffeff", 16).B(64), BigInt("ffffffffffffffff", 16).B(64))) |
              virtualMode.?(0x80.B(64) | (privilege === 1.U(2)).?(0x100.B(64), 0.B(64)), 0.B(64)) |
              io.trapGva.get.?(64.B(64), 0.B(64))).asUInt
            htval.get := guestPageFault.?(io.trapGuestValue.get, 0.U(62))
            htinst.get := guestPageFault & io.trapImplicitRead.get
      }
      when(!supervisorTrap) {
        mepc := (io.trapPc.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt
        mcause := io.trapCause
        mtval := io.trapValue
        mode.foreach(_ := 3.U(2))
        user.foreach(_ := false.B)
        val savedPrivilege = if parameter.enableUserMode then (privilege.asBits ## 0.B(11)).asUInt else 0.U(64)
        status := ((status.asBits & BigInt("ffffffffffffe777", 16).B(64)) | savedPrivilege.asBits |
          status.asBits.bit(3).?(0x80.B(64), 0.B(64))).asUInt
        if parameter.enableHypervisorMode then
          virtualState.get := false.B
          status := ((status.asBits & BigInt("ffffff3fffffe777", 16).B(64)) | savedPrivilege.asBits |
            virtualMode.?((BigInt(1) << 39).B(64), 0.B(64)) | io.trapGva.get.?((BigInt(1) << 38).B(64), 0.B(64)) |
            status.asBits.bit(3).?(0x80.B(64), 0.B(64))).asUInt
          mtval2.get := guestPageFault.?(io.trapGuestValue.get, 0.U(62))
          mtinst.get := guestPageFault & io.trapImplicitRead.get
      }
    }
    val mipPendingWire = Wire(Bits(14)); mipPendingWire := 0.B(14)
    val mipSwSeipWire = Wire(Bool()); mipSwSeipWire := false.B
    val irqPendingWire = Wire(Bits(14)); irqPendingWire := 0.B(14)
    val stimeExpiredWire = Wire(Bool()); stimeExpiredWire := false.B
    val stimeExpiredRegWire = Option.when(parameter.enableInterrupts && parameter.enableSupervisorMode && parameter.enableSstc)(Wire(Bool()))
    stimeExpiredRegWire.foreach(_ := false.B)
    val virtualTimerWire = Wire(Bool()); virtualTimerWire := false.B
    val vstimeExpiredRegWire = Option.when(parameter.enableInterrupts && parameter.enableHypervisorMode && parameter.enableSstc)(Wire(Bool()))
    vstimeExpiredRegWire.foreach(_ := false.B)
    val nmieWire = Wire(Bool()); nmieWire := true.B
    val mnppReg = Option.when(parameter.enableSmrnmi)(RegInit(3.U(2)))
    val mnpvReg = Option.when(parameter.enableSmrnmi && parameter.enableHypervisorMode)(RegInit(false.B))
    if parameter.enableSmrnmi then
      val mnscratch = RegInit(0.U(64))
      val mnepc = RegInit(0.U(64))
      val mncause = RegInit(0.U(64))
      val nmie = nmieReg.get
      val mnpp = mnppReg.get
      val mnpv = mnpvReg
      val mnstatusVal = (0.B(51) ## mnpp.asBits ## 0.B(3) ## mnpv.getOrElse(false.B).asBits ## 0.B(3) ## nmie.asBits ## 0.B(3)).asUInt
      nmieWire := nmie
      io.rnmiPending.get := io.rnmi.get.pending & nmie
      io.rnmiWakeup.get := io.rnmi.get.pending
      io.rnmiVector.get := io.rnmiVectorIn.map(v => (v.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt).getOrElse(parameter.rnmiVector.U(64))
      for (address, value) <- Seq(0x740 -> mnscratch, 0x741 -> mnepc, 0x742 -> mncause, 0x744 -> mnstatusVal) do
        when(readAddress === address.U(12)) { io.readData := value; implementedLegal := true.B }
      when(io.write & (writeAddress === 0x740.U(12))) { mnscratch := io.writeData }
      when(io.write & (writeAddress === 0x741.U(12))) { mnepc := (io.writeData.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt }
      when(io.write & (writeAddress === 0x742.U(12))) { mncause := io.writeData }
      when(io.write & (writeAddress === 0x744.U(12))) {
        when(io.writeData.asBits.bit(3)) { nmie := true.B }
        if parameter.enableUserMode then
          val reqPp = io.writeData.asBits.bits(12, 11)
          val legalPp = (reqPp === 3.B(2)) | (reqPp === 0.B(2)) | (parameter.enableSupervisorMode.B & (reqPp === 1.B(2)))
          mnpp := legalPp.?(reqPp.asUInt, 0.U(2))
        mnpv.foreach(_ := io.writeData.asBits.bit(7))
      }
      when(io.mnret.get) {
        io.returnPc := mnepc
        nmie := true.B
        inRnmiReg.foreach(_ := false.B)
        if parameter.enableSupervisorMode then mode.get := mnpp
        else if parameter.enableUserMode then user.get := mnpp === 0.U(2)
        val toMachine = mnpp === 3.U(2)
        virtualState.foreach(_ := !toMachine & mnpv.get)
        when(!toMachine) { status := (status.asBits & BigInt("fffffffffffdffff", 16).B(64)).asUInt }
        mnpp := (if parameter.enableUserMode then 0.U(2) else 3.U(2))
        mnpv.foreach(_ := false.B)
      }
      when(io.rnmiTrap.get) {
        mnepc := (io.trapPc.asBits.bits(63, alignment) ## 0.B(alignment)).asUInt
        mncause := (1.B(1) ## io.rnmi.get.cause.asBits).asUInt
        mnpp := privilege
        mnpv.foreach(_ := virtualMode)
        nmie := false.B
        inRnmiReg.foreach(_ := true.B)
        mode.foreach(_ := 3.U(2))
        user.foreach(_ := false.B)
        virtualState.foreach(_ := false.B)
      }
    io.sstcWake.foreach(_ := false.B)
    io.criticalErr.foreach { ce =>
      val latched = RegInit(false.B)
      val syncTrap = io.trap & !io.trapCause.asBits.bit(63)
      val rnmiDoubleFault = syncTrap & inRnmiReg.getOrElse(false.B)
      val vectorLoopFault = syncTrap & (io.trapPc === io.trapVector)
      when(rnmiDoubleFault | vectorLoopFault) { latched := true.B }
      ce := latched
    }
    io.rmwReadData.foreach(_ := io.readData)
    if parameter.enableInterrupts then
      val supported = 0x888 | (if parameter.enableSupervisorMode then 0x222 else 0) |
        (if parameter.enableHypervisorMode then 0x444 else 0) | (if parameter.hpmCounters > 0 then 0x2000 else 0)
      val enables = RegInit(0.U(14))
      val softwarePending = Option.when(parameter.enableSupervisorMode)(RegInit(0.U(3)))
      val inputs = io.interrupts.get
      val hwSeip = io.supervisorExternal.getOrElse(false.B)
      val sswiPulse = io.setSupervisorSoftware.getOrElse(false.B)
      val machineLevels = 0.B(2) ## inputs.external.asBits ## 0.B(3) ## inputs.timer.asBits ## 0.B(3) ## inputs.software.asBits ## 0.B(3)
      def ge64Prefix(a: Referable[UInt], b: Referable[UInt]): Referable[Bool] =
        val ab = a.asBits
        val bb = b.asBits
        var cur = (0 until 64 by 2).map { lo =>
          val aC = ab.bits(lo + 1, lo)
          val bC = bb.bits(lo + 1, lo)
          (aC.asUInt < bC.asUInt, aC === bC)
        }
        while cur.size > 1 do
          cur = cur.grouped(2).map { g =>
            val ((loLt, loEq), (hiLt, hiEq)) = (g(0), g(1))
            (hiLt | (hiEq & loLt), hiEq & loEq)
          }.toIndexedSeq
        !cur.head._1
      val stimeExpired = if parameter.enableSupervisorMode && parameter.enableSstc then ge64Prefix(effectiveTime, stimecmp.get) else false.B
      val stimeExpiredReg = Option.when(parameter.enableSupervisorMode && parameter.enableSstc)(RegInit(false.B))
      stimeExpiredReg.foreach(_ := stimeExpired & !(io.write & (writeAddress === 0x14d.U(12))))
      val supervisorLevels = if parameter.enableSupervisorMode then
        val software = softwarePending.get.asBits
        val timer = if parameter.enableSstc then stce.get.?(stimeExpired, software.bit(1)) else software.bit(1)
        val supExt = software.bit(2) | hwSeip
        mipSwSeipWire := software.bit(2)
        0.B(4) ## supExt.asBits ## 0.B(3) ## timer.asBits ## 0.B(3) ## software.bits(0, 0) ## 0.B(1)
      else 0.B(14)
      val supervisorLevelsIrq = if parameter.enableSupervisorMode && parameter.enableSstc then
        val software = softwarePending.get.asBits
        val timer = stce.get.?(stimeExpiredReg.get, software.bit(1))
        val supExt = software.bit(2) | hwSeip
        0.B(4) ## supExt.asBits ## 0.B(3) ## timer.asBits ## 0.B(3) ## software.bits(0, 0) ## 0.B(1)
      else supervisorLevels
      val virtualTimer = guestTimerEnabled & ge64Prefix(guestTime, vstimecmp.getOrElse(0.U(64)))
      val vstimeExpiredReg = Option.when(parameter.enableHypervisorMode && parameter.enableSstc)(RegInit(false.B))
      vstimeExpiredReg.foreach(_ := virtualTimer & !(io.write & ((writeAddress === 0x24d.U(12)) | (writeAddress === 0x605.U(12)))))
      val pending = machineLevels | supervisorLevels | hvip.getOrElse(0.U(14)).asBits |
        virtualTimer.?(64.B(14), 0.B(14)) | (overflowPending.getOrElse(false.B).asBits ## 0.B(13))
      val irqPending = machineLevels | supervisorLevelsIrq | hvip.getOrElse(0.U(14)).asBits |
        (guestTimerEnabled & vstimeExpiredReg.getOrElse(virtualTimer)).?(64.B(14), 0.B(14)) | (overflowPending.getOrElse(false.B).asBits ## 0.B(13))
      mipPendingWire := pending
      irqPendingWire := irqPending
      stimeExpiredWire := stimeExpired
      stimeExpiredRegWire.foreach(_ := stimeExpiredReg.get)
      virtualTimerWire := virtualTimer
      vstimeExpiredRegWire.foreach(_ := vstimeExpiredReg.get)
      val pendingRmw = (pending.bits(13, 10) ## mipSwSeipWire.asBits ## pending.bits(8, 0)).asUInt
      val mask = if parameter.enableSupervisorMode then mideleg.get.asBits.bits(13, 0) else 0.B(14)
      val supervisorCsrMask = mask & (if parameter.enableHypervisorMode then 0x2bbb.B(14) else 0x3fff.B(14))
      val active = enables.asBits & irqPending
      val machinePending = active & (mask ^ 0x3fff.B(14))
      val guestMask = hideleg.getOrElse(0.U(64)).asBits.bits(13, 0)
      val supervisorPending = active & mask & (guestMask ^ 0x3fff.B(14))
      val guestPending = active & mask & guestMask
      val machineEnabled = ((privilege =/= 3.U(2)) | status.asBits.bit(3)) & (machinePending =/= 0.B(14))
      val supervisorEnabled = parameter.enableSupervisorMode.B &
        (virtualMode | (privilege === 0.U(2)) | ((privilege === 1.U(2)) & status.asBits.bit(1))) & (supervisorPending =/= 0.B(14))
      val guestEnabled = virtualMode & ((privilege === 0.U(2)) | vsstatus.getOrElse(0.U(64)).asBits.bit(1)) & (guestPending =/= 0.B(14))
      def interruptCause(bits: Referable[Bits]): Referable[UInt] =
        Seq(13, 6, 2, 10, 5, 1, 9, 7, 3, 11).foldLeft[Referable[UInt]](BigInt("8000000000000007", 16).U(64)) { (cause, bit) =>
          bits.bit(bit).?((BigInt("8000000000000000", 16) | bit).U(64), cause)
        }
      io.wakeup.get := (enables.asBits & pending) =/= 0.B(14)
      DitDahA1Formal.safety(parameter):
        DitDahA1Formal.assertActive(io.wakeup.get === (enables.asBits & mipPendingWire).orR, "csr_wakeup_current_mip")
      DitDahA1Formal.cover(parameter):
        DitDahA1Formal.coverActive(io.wakeup.get, "csr_wakeup_enabled")
        if parameter.enableSstc then
          DitDahA1Formal.coverActive(io.wakeup.get & !(enables.asBits & irqPendingWire).orR, "csr_wakeup_before_irq")
          DitDahA1Formal.coverActive(!io.wakeup.get & (enables.asBits & irqPendingWire).orR, "csr_wakeup_before_irq_drop")
      io.sstcWake.foreach(_ := (stce.getOrElse(false.B) & stimeExpired & enables.asBits.bit(5)) |
        (virtualTimer & enables.asBits.bit(6)))
      io.interruptPending.get := (machineEnabled | supervisorEnabled | guestEnabled) & nmieWire
      io.interruptCause.get := machineEnabled.?(interruptCause(machinePending), supervisorEnabled.?(interruptCause(supervisorPending), interruptCause(guestPending)))
      for (address, bits) <- Seq((0x304, enables.asBits), (0x344, pending)) ++
          (if parameter.enableSupervisorMode then Seq((0x104, enables.asBits & supervisorCsrMask), (0x144, pending & supervisorCsrMask)) else Seq.empty) ++
          (if parameter.enableHypervisorMode then Seq((0x604, enables.asBits & 0x444.B(14)), (0x644, pending & 0x444.B(14)),
            (0x645, hvip.get.asBits), (0x204, (enables.asBits & guestMask) >> 1.U), (0x244, (pending & guestMask) >> 1.U),
            (0x607, 0.B(14)), (0xe12, 0.B(14))) else Seq.empty) do
        when(readAddress === address.U(12)) { io.readData := bits.asUInt; implementedLegal := true.B }
      io.rmwReadData.foreach { rmw =>
        when(readAddress === 0x344.U(12)) { rmw := pendingRmw }
      }
      when(io.write & (writeAddress === 0x304.U(12))) { enables := (io.writeData.asBits.bits(13, 0) & supported.B(14)).asUInt }
      if parameter.enableSupervisorMode then
        when(io.write & (writeAddress === 0x104.U(12))) {
          enables := ((enables.asBits & (supervisorCsrMask ^ 0x3fff.B(14))) | (io.writeData.asBits.bits(13, 0) & supervisorCsrMask & supported.B(14))).asUInt
        }
        val nextSwPending = Wire(Bits(3))
        nextSwPending := softwarePending.get.asBits
        when(io.write & (writeAddress === 0x344.U(12))) {
          val timer = stce.getOrElse(false.B).?(softwarePending.get.asBits.bits(1, 1), io.writeData.asBits.bits(5, 5))
          nextSwPending := io.writeData.asBits.bits(9, 9) ## timer ## io.writeData.asBits.bits(1, 1)
        }
        when(io.write & (writeAddress === 0x144.U(12)) & mask.bit(1)) {
          nextSwPending := softwarePending.get.asBits.bits(2, 1) ## io.writeData.asBits.bits(1, 1)
        }
        softwarePending.get := (nextSwPending.bits(2, 1) ## (nextSwPending.bit(0) | sswiPulse).asBits).asUInt
      if parameter.enableHypervisorMode then
        when(io.write & (writeAddress === 0x604.U(12))) {
          enables := ((enables.asBits & 0x3bbb.B(14)) | (io.writeData.asBits.bits(13, 0) & 0x444.B(14))).asUInt
        }
        when(io.write & (writeAddress === 0x204.U(12))) {
          enables := ((enables.asBits & (guestMask ^ 0x3fff.B(14))) | ((io.writeData.asBits.bits(12, 0) ## 0.B(1)) & guestMask)).asUInt
        }
        when(io.write & (writeAddress === 0x645.U(12))) { hvip.get := (io.writeData.asBits.bits(13, 0) & 0x444.B(14)).asUInt }
        when(io.write & ((writeAddress === 0x344.U(12)) | (writeAddress === 0x644.U(12)))) {
          hvip.get := ((hvip.get.asBits & 0x440.B(14)) | (io.writeData.asBits.bits(13, 0) & 4.B(14))).asUInt
        }
        when(io.write & (writeAddress === 0x244.U(12)) & guestMask.bit(2)) {
          hvip.get := ((hvip.get.asBits & 0x440.B(14)) | (io.writeData.asBits.bit(1).asBits ## 0.B(2))).asUInt
        }
      overflowPending.foreach { register =>
        val written = Wire(Bool())
        written := register
        when(io.write & ((writeAddress === 0x344.U(12)) | ((writeAddress === 0x144.U(12)) & mask.bit(13)))) {
          written := io.writeData.asBits.bit(13)
        }
        register := written | overflowRequest.get
      }
    if parameter.pmpEntries != 0 then
      val width = parameter.physicalAddressBits - 2
      val maskWidth = width + 1
      val allOnesMask = ((BigInt(1) << maskWidth) - 1).U(maskWidth)
      val config = Seq.fill(parameter.pmpEntries)(RegInit(0.U(6)))
      val address = Seq.fill(parameter.pmpEntries)(RegInit(0.U(width)))
      val napotMask = Seq.fill(parameter.pmpEntries)(RegInit(allOnesMask))
      val torNonempty = RegInit(0.U(parameter.pmpEntries))
      val anyActive = RegInit(false.B)
      val encoded = config.map(value => (value.asBits.bits(5, 5) ## 0.B(2) ## value.asBits.bits(4, 0)).asUInt)
      io.pmp.get.config := encoded.reverse.map(_.asBits).reduce(_ ## _).asUInt
      io.pmp.get.address := address.reverse.map(_.asBits).reduce(_ ## _).asUInt
      io.pmp.get.napotMask := napotMask.reverse.map(_.asBits).reduce(_ ## _).asUInt
      io.pmp.get.torNonempty := torNonempty
      io.pmp.get.anyActive := anyActive
      val cfgCsr = (readAddress.asBits.bits(11, 4) === 0x3a.B(8)) & !readAddress.asBits.bit(0)
      val addrCsr = (readAddress >= 0x3b0.U(12)) & (readAddress < 0x3f0.U(12))
      when(cfgCsr | addrCsr) { implementedLegal := true.B }
      val nextCfg = Wire(Vec(parameter.pmpEntries, UInt(6)))
      val nextAddr = Wire(Vec(parameter.pmpEntries, UInt(width)))
      val wrCfg = Wire(Vec(parameter.pmpEntries, Bool()))
      val wrAddr = Wire(Vec(parameter.pmpEntries, Bool()))
      for index <- config.indices do
        val slot = index % 8
        val csr = 0x3a0 + (index / 8) * 2
        val locked = config(index).asBits.bit(5)
        val predecessorLocked = if index + 1 == config.size then false.B else
          config(index + 1).asBits.bit(5) & (config(index + 1).asBits.bits(4, 3) === 1.B(2))
        if slot == 0 then
          when(readAddress === csr.U(12)) {
            io.readData := encoded.slice(index, index + 8).reverse.map(_.asBits).reduce(_ ## _).asUInt
          }
        when(readAddress === (0x3b0 + index).U(12)) { io.readData := address(index) }
        val wCfg = io.write & (writeAddress === csr.U(12)) & !locked
        val wAddr = io.write & (writeAddress === (0x3b0 + index).U(12)) & !locked & !predecessorLocked
        val value = io.writeData.asBits.bits(slot * 8 + 7, slot * 8)
        val newCfg = (value.bits(7, 7) ## (value.bits(4, 0) & value.bit(0).?(31.B(5), 29.B(5)))).asUInt
        val newAddr = io.writeData.asBits.bits(width - 1, 0).asUInt
        wrCfg(index) := wCfg
        wrAddr(index) := wAddr
        nextCfg(index) := wCfg.?(newCfg, config(index))
        nextAddr(index) := wAddr.?(newAddr, address(index))
        when(wCfg) { config(index) := newCfg }
        when(wAddr) { address(index) := newAddr }
        when(wCfg | wAddr) {
          napotMask(index) := DitDahA1Pmp.napotCmpMask(0.B(1) ## nextAddr(index).asBits, nextCfg(index).asBits.bit(3)).asUInt
        }
      val anyWrAddr = (0 until parameter.pmpEntries).map[Referable[Bool]](wrAddr(_)).reduce(_ | _)
      val anyWrCfg = (0 until parameter.pmpEntries).map[Referable[Bool]](wrCfg(_)).reduce(_ | _)
      when(anyWrAddr) {
        torNonempty := (0 until parameter.pmpEntries).reverse.map { i =>
          val ne = if i == 0 then nextAddr(0) =/= 0.U(width) else nextAddr(i - 1) < nextAddr(i)
          ne.asBits
        }.reduce(_ ## _).asUInt
      }
      when(anyWrCfg) {
        anyActive := (0 until parameter.pmpEntries).map { i =>
          nextCfg(i).asBits.bit(5) | (nextCfg(i).asBits.bits(4, 3) =/= 0.B(2))
        }.reduce(_ | _)
      }
    val machineContextAllowed = if contextControl then (privilege === 3.U(2)) | machineStateen.get(0).asBits.bit(0) else true.B
    val guestContextAllowed = if contextControl then !virtualMode | hypervisorStateen.get(0).asBits.bit(0) else true.B
    io.triggerCsr.foreach { tc =>
      tc.readAddress := readAddress
      val scontextWrite = writeAddress === 0x5a8.U(12)
      val hcontextWrite = writeAddress === 0x6a8.U(12)
      tc.write := io.write & (!scontextWrite | (machineContextAllowed & guestContextAllowed & (privilege =/= 0.U(2)))) &
        (!hcontextWrite | (machineContextAllowed & !virtualMode & (privilege =/= 0.U(2))))
      tc.writeAddress := writeAddress
      tc.writeData := io.writeData
      tc.debugMode := debugging
      tc.mTrap := io.trap & !supervisorTrap
      tc.mret := io.mret
      tc.trapDestPriv := supervisorTrap.?(1.U(2), 3.U(2))
      tc.trapDestVirt := guestTrap
      when(tc.csrHit) {
        io.readData := tc.csrReadData
        implementedLegal := true.B
      }
    }
    if parameter.enableUserMode then
      Seq(0x306, 0x30a).foreach { address =>
        when(readAddress === address.U(12)) { implementedLegal := true.B }
      }
    val requiredPrivilege = io.readAddress.asBits.bits(9, 8).asUInt
    val privilegeAllowed = if parameter.enableHypervisorMode then
      ((requiredPrivilege === 2.U(2)) & !virtualMode & (privilege =/= 0.U(2))) | (requiredPrivilege <= privilege)
    else requiredPrivilege <= privilege
    val hostTvm = parameter.enableSupervisorMode.B & !virtualMode &
      ((io.readAddress === 0x180.U(12)) | (parameter.enableHypervisorMode.B & (io.readAddress === 0x680.U(12)))) &
      (privilege === 1.U(2)) & status.asBits.bit(20)
    val guestTvm = virtualMode & (io.readAddress === 0x180.U(12)) & hstatus.map(_.asBits.bit(20)).getOrElse(false.B)
    val machineStateAllowed = Wire(Bool())
    val hypervisorStateAllowed = Wire(Bool())
    machineStateAllowed := true.B
    hypervisorStateAllowed := true.B
    if parameter.enableHypervisorMode then
      for index <- 0 until 4 do
        val bits = stateenWidth(index)
        val machine = machineStateen.get(index)
        val hypervisor = hypervisorStateen.get(index)
        val effective = hypervisor.asBits & machine.asBits
        val fields = io.writeData.asBits.bits(63, 64 - bits)
        val writable = if bits == 7 then fields & 0x61.B(7) else fields
        for (address, value) <- Seq((0x30c + index, machine.asBits), (0x60c + index, effective), (0x10c + index, 0.B(bits))) do
          when(readAddress === address.U(12)) { io.readData := (value ## 0.B(64 - bits)).asUInt; implementedLegal := true.B }
        when(io.write & (writeAddress === (0x30c + index).U(12))) { machine := writable.asUInt }
        when(io.write & (writeAddress === (0x60c + index).U(12))) { hypervisor := (writable & machine.asBits).asUInt }
        when((io.readAddress === (0x10c + index).U(12)) | (io.readAddress === (0x60c + index).U(12))) {
          machineStateAllowed := (privilege === 3.U(2)) | machine.asBits.bit(bits - 1)
          hypervisorStateAllowed := !virtualMode | (io.readAddress =/= (0x10c + index).U(12)) | effective.bit(bits - 1)
        }
      when((io.readAddress === 0x10a.U(12)) | (io.readAddress === 0x60a.U(12))) {
        val envcfg = stateenWidth(0) - 2
        machineStateAllowed := (privilege === 3.U(2)) | machineStateen.get(0).asBits.bit(envcfg)
        hypervisorStateAllowed := !virtualMode | (io.readAddress =/= 0x10a.U(12)) |
          (machineStateen.get(0).asBits.bit(envcfg) & hypervisorStateen.get(0).asBits.bit(envcfg))
      }
      if contextControl then
        when((io.readAddress === 0x5a8.U(12)) | (io.readAddress === 0x6a8.U(12))) {
          machineStateAllowed := machineContextAllowed
          hypervisorStateAllowed := guestContextAllowed
        }
    io.legal := implementedLegal & privilegeAllowed & !hostTvm & !guestTvm & machineStateAllowed & hypervisorStateAllowed
    io.virtualInstruction.foreach(_ := virtualAccess | (virtualMode & implementedLegal & machineStateAllowed &
      (requiredPrivilege =/= 3.U(2)) & (!privilegeAllowed | guestTvm | !hypervisorStateAllowed)))

    DitDahA1CoreFormal.csr(
      parameter, io, hgatp, mipPendingWire, mipSwSeipWire,
      irqPendingWire, readAddress, writeAddress,
      stce, hstce, guestTimerEnabled,
      stimeExpiredWire, stimeExpiredRegWire,
      virtualTimerWire, vstimeExpiredRegWire, hvip, status,
      mideleg, satp, vsatp, hedeleg, hideleg
    )
    DitDahA1RasFormal.smrnmiCsr(
      parameter, io, nmieReg.getOrElse(true.B), mnppReg.getOrElse(3.U(2)), mnpvReg.getOrElse(false.B),
      io.rnmiTrap.getOrElse(false.B), io.mnret.getOrElse(false.B)
    )
