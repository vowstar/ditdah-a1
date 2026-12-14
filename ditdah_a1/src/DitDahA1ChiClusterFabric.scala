// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.AddressRange
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1AxiPlatformBridgeIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val upAxi = Flipped(new AxiBundle(parameter.axiParameter))
  val timeTick = Option.when(parameter.localInterruptBase.nonEmpty)(Flipped(Bool()))
  val timeSync = Option.when(parameter.enableCounters && parameter.localInterruptBase.nonEmpty)(Aligned(new TimeSyncBundle))
  val timeTickOut = Option.when(parameter.asyncTimeTick)(Aligned(Bool()))
  val localInterrupts = Option.when(parameter.localInterruptBase.nonEmpty)(Aligned(Vec(parameter.hartCount, new InterruptBundle)))
  val setSupervisorSoftware = Option.when(parameter.enableAclintSswi)(Aligned(Vec(parameter.hartCount, Bool())))
  val debugMemory = Option.when(parameter.enableDebugMemory)(Aligned(new MemoryPort(parameter)))
  val debugHart = Option.when(parameter.enableDebugMemory)(Aligned(UInt(4)))
  val axi = Aligned(new AxiBundle(parameter.axiParameter))
  val mmioAxi = Option.when(parameter.enableSplitMmioAxi)(Aligned(new AxiBundle(parameter.axiParameter)))
  val idle = Aligned(Bool())

/** Zero-latency main-RAM AXI4 router on SN-F output with integrated CLINT/ACLINT,
  * optional Debug memory window, and optional split MMIO AXI4 port.
  */
@generator
object DitDahA1AxiPlatformBridge
    extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1AxiPlatformBridgeIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1AxiPlatformBridge"

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1AxiPlatformBridgeIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val up = io.upAxi
    val main = io.axi
    val paBits = parameter.physicalAddressBits
    val padPa = 64 - paBits
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val idBits = parameter.axiIdBits
    val splitMmio = parameter.enableSplitMmioAxi

    def toPhys64(addr: Referable[UInt]): Referable[UInt] =
      if padPa > 0 then (0.B(padPa) ## addr.asBits).asUInt else addr

    // Optional CLINT / ACLINT local interrupt controller
    val clint = Option.when(parameter.localInterruptBase.nonEmpty) {
      val li = DitDahA1LocalInterrupts.instantiate(parameter)
      li.io.clock := io.clock
      li.io.reset := io.reset
      li.io.timeTick := io.timeTick.get
      io.timeSync.foreach(_ :<= li.io.timeSync.get)
      io.timeTickOut.foreach(_ := li.io.timeTickOut.get)
      io.localInterrupts.get :<= li.io.interrupts
      io.setSupervisorSoftware.foreach(_ :<= li.io.setSupervisorSoftware.get)
      li
    }

    // Target classification (0=Main RAM/BootROM/unified MMIO, 1=Split MMIO, 2=Local CLINT/Debug)
    val arPhys = toPhys64(up.ar.bits.addr)
    val arIsClint = DitDahA1Memory.localInterruptWindow(parameter, arPhys)
    val arIsDebug = DitDahA1Memory.debugWindow(parameter, arPhys, 0.U(3))
    val arIsLocal = arIsClint | arIsDebug
    val arIsMmio = if splitMmio then DitDahA1Memory.physicalDevice(parameter, arPhys) & !arIsLocal else false.B
    val arIsMain = !arIsLocal & !arIsMmio

    val awPhys = toPhys64(up.aw.bits.addr)
    val awIsClint = DitDahA1Memory.localInterruptWindow(parameter, awPhys)
    val awIsDebug = DitDahA1Memory.debugWindow(parameter, awPhys, 0.U(3))
    val awIsLocal = awIsClint | awIsDebug
    val awIsMmio = if splitMmio then DitDahA1Memory.physicalDevice(parameter, awPhys) & !awIsLocal else false.B
    val awIsMain = !awIsLocal & !awIsMmio

    // Outstanding trackers for cross-target same-ID ordering
    val mainRdCnt = RegInit(0.U(5))
    val mainWrCnt = RegInit(0.U(5))
    val mmioRdActive = RegInit(false.B)
    val mmioRdId = RegInit(0.U(idBits))
    val mmioWrActive = RegInit(false.B)
    val mmioWrId = RegInit(0.U(idBits))

    // Local CLINT/Debug single-transaction FSM
    // 0=Idle, 1=WaitW, 2=IssueReq, 3=WaitResp, 4=SendB, 5=SendR
    val locState = RegInit(0.U(3))
    val locIsWr = RegInit(false.B)
    val locIsClint = RegInit(false.B)
    val locId = RegInit(0.U(idBits))
    val locAddr = RegInit(0.U(64))
    val locSize = RegInit(0.U(3))
    val locProt = RegInit(0.U(3))
    val locData = RegInit(0.U(64))
    val locMask = RegInit(0.U(8))
    val locRespData = RegInit(0.U(64))
    val locRespFault = RegInit(false.B)

    val locRdActive = (locState =/= 0.U(3)) & !locIsWr
    val locWrActive = (locState =/= 0.U(3)) & locIsWr

    // -------------------------------------------------------------------------
    // AXI4 AR Channel (0-cycle pass-through to main RAM)
    // -------------------------------------------------------------------------
    val arMainConflict = (mmioRdActive & (mmioRdId === up.ar.bits.id)) | (locRdActive & (locId === up.ar.bits.id))
    val arMmioConflict = (mainRdCnt =/= 0.U(5)) | mmioRdActive | (locRdActive & (locId === up.ar.bits.id))
    val arLocConflict = (mainRdCnt =/= 0.U(5)) | mmioRdActive | (locState =/= 0.U(3))

    main.ar.valid := up.ar.valid & arIsMain & !arMainConflict
    main.ar.bits :<= up.ar.bits
    io.mmioAxi.foreach { mm =>
      mm.ar.valid := up.ar.valid & arIsMmio & !arMmioConflict
      mm.ar.bits :<= up.ar.bits
    }
    val mmioArReady = io.mmioAxi.map(_.ar.ready).getOrElse(false.B)
    val locArReady = !arLocConflict
    up.ar.ready := arIsMain.?(main.ar.ready & !arMainConflict,
      arIsMmio.?(mmioArReady & !arMmioConflict, locArReady))

    val mainArFire = main.ar.valid & main.ar.ready
    val mmioArFire = io.mmioAxi.map(mm => mm.ar.valid & mm.ar.ready).getOrElse(false.B)
    val locArFire = up.ar.valid & arIsLocal & locArReady

    // -------------------------------------------------------------------------
    // AXI4 AW & W Channels (0-cycle pass-through to main RAM, AW->W target FIFO)
    // -------------------------------------------------------------------------
    val awFifoDepth = 8
    val awFifo = Seq.fill(awFifoDepth)(RegInit(0.U(2)))
    val awHead = RegInit(0.U(3))
    val awTail = RegInit(0.U(3))
    val awCnt = RegInit(0.U(4))
    val awFifoSpace = awCnt < awFifoDepth.U(4)

    val awMainConflict = (mmioWrActive & (mmioWrId === up.aw.bits.id)) | (locWrActive & (locId === up.aw.bits.id))
    val awMmioConflict = (mainWrCnt =/= 0.U(5)) | mmioWrActive | (locWrActive & (locId === up.aw.bits.id))
    val awLocConflict = (mainWrCnt =/= 0.U(5)) | mmioWrActive | (locState =/= 0.U(3)) | locArFire

    main.aw.valid := up.aw.valid & awIsMain & awFifoSpace & !awMainConflict
    main.aw.bits :<= up.aw.bits
    io.mmioAxi.foreach { mm =>
      mm.aw.valid := up.aw.valid & awIsMmio & awFifoSpace & !awMmioConflict
      mm.aw.bits :<= up.aw.bits
    }
    val mmioAwReady = io.mmioAxi.map(_.aw.ready).getOrElse(false.B)
    val locAwReady = awFifoSpace & !awLocConflict
    up.aw.ready := awIsMain.?(main.aw.ready & awFifoSpace & !awMainConflict,
      awIsMmio.?(mmioAwReady & awFifoSpace & !awMmioConflict, locAwReady))

    val mainAwFire = main.aw.valid & main.aw.ready
    val mmioAwFire = io.mmioAxi.map(mm => mm.aw.valid & mm.aw.ready).getOrElse(false.B)
    val locAwFire = up.aw.valid & awIsLocal & locAwReady
    val anyAwFire = mainAwFire | mmioAwFire | locAwFire
    val awTargetCode = awIsMain.?(0.U(2), awIsMmio.?(1.U(2), 2.U(2)))

    val wHeadTarget = Wire(UInt(2)); wHeadTarget := awFifo(0)
    for i <- 1 until awFifoDepth do
      when(awHead === i.U(3)) { wHeadTarget := awFifo(i) }
    val wHasTarget = awCnt =/= 0.U(4)
    val wToMain = wHasTarget & (wHeadTarget === 0.U(2))
    val wToMmio = wHasTarget & (wHeadTarget === 1.U(2))
    val wToLoc = wHasTarget & (wHeadTarget === 2.U(2))

    main.w.valid := up.w.valid & wToMain
    main.w.bits :<= up.w.bits
    io.mmioAxi.foreach { mm =>
      mm.w.valid := up.w.valid & wToMmio
      mm.w.bits :<= up.w.bits
    }
    val mmioWReady = io.mmioAxi.map(_.w.ready).getOrElse(false.B)
    val locWReady = locState === 1.U(3)
    up.w.ready := wToMain.?(main.w.ready, wToMmio.?(mmioWReady, wToLoc & locWReady))

    val wFire = up.w.valid & up.w.ready
    val wLastFire = wFire & up.w.bits.last

    when(anyAwFire) {
      for i <- 0 until awFifoDepth do
        when(awTail === i.U(3)) { awFifo(i) := awTargetCode }
      awTail := (awTail + 1.U(3)).asBits.bits(2, 0).asUInt
    }
    when(wLastFire) {
      awHead := (awHead + 1.U(3)).asBits.bits(2, 0).asUInt
    }
    when(anyAwFire & !wLastFire) { awCnt := (awCnt + 1.U(4)).asBits.bits(3, 0).asUInt }
    when(!anyAwFire & wLastFire) { awCnt := (awCnt - 1.U(4)).asBits.bits(3, 0).asUInt }

    // -------------------------------------------------------------------------
    // Local CLINT / Debug MemoryPort Execution
    // -------------------------------------------------------------------------
    val locLane = locAddr.asBits.bits(axiSizeLog - 1, 0).asUInt
    val locWrData = Wire(UInt(64))
    val locWrMask = Wire(UInt(8))
    locWrData := up.w.bits.data.asBits.bits(63, 0).asUInt
    locWrMask := up.w.bits.strb.asBits.bits(7, 0).asUInt
    for b <- 1 until axiBytes do
      when(locLane === b.U(axiSizeLog)) {
        val remDataBits = math.min(64, axiBits - b * 8)
        val remMaskBits = math.min(8, axiBytes - b)
        locWrData := (if remDataBits == 64 then up.w.bits.data.asBits.bits(b * 8 + 63, b * 8)
                      else 0.B(64 - remDataBits) ## up.w.bits.data.asBits.bits(axiBits - 1, b * 8)).asUInt
        locWrMask := (if remMaskBits == 8 then up.w.bits.strb.asBits.bits(b + 7, b)
                      else 0.B(8 - remMaskBits) ## up.w.bits.strb.asBits.bits(axiBytes - 1, b)).asUInt
      }

    when(locArFire) {
      locState := 2.U(3)
      locIsWr := false.B
      locIsClint := arIsClint
      locId := up.ar.bits.id
      locAddr := arPhys
      locSize := up.ar.bits.size
      locProt := up.ar.bits.prot
      locData := 0.U(64)
      locMask := 0.U(8)
      locRespFault := false.B
    }
    when(locAwFire) {
      locState := 1.U(3)
      locIsWr := true.B
      locIsClint := awIsClint
      locId := up.aw.bits.id
      locAddr := awPhys
      locSize := up.aw.bits.size
      locProt := up.aw.bits.prot
      locRespFault := false.B
    }
    when(wFire & wToLoc & (locState === 1.U(3))) {
      locData := locWrData
      locMask := locWrMask
      when(up.w.bits.last) { locState := 2.U(3) }
    }

    clint.foreach { li =>
      val sel = locIsClint
      li.io.memory.request.valid := (locState === 2.U(3)) & sel
      li.io.memory.request.bits.address := locAddr
      li.io.memory.request.bits.data := locData
      li.io.memory.request.bits.mask := locMask
      li.io.memory.request.bits.size := locSize
      li.io.memory.request.bits.tag := 0.U(8)
      li.io.memory.request.bits.write := locIsWr
      li.io.memory.request.bits.fetch := locProt.asBits.bit(2)
      li.io.memory.request.bits.privileged := locProt.asBits.bit(0)
      li.io.memory.request.bits.atomic := false.B
      li.io.memory.request.bits.atomicOperation := 0.U(5)
      li.io.memory.request.bits.scEligible := false.B
      li.io.memory.request.bits.cacheOperation := 0.U(2)
      li.io.memory.request.bits.refillSize := 0.U(3)
      li.io.memory.request.bits.pbmt.foreach(_ := 0.U(2))
      li.io.memory.request.bits.debug.foreach(_ := false.B)
      li.io.memory.request.bits.wide.foreach(_ := false.B)
      li.io.memory.response.ready := (locState === 3.U(3)) & sel
      when((locState === 2.U(3)) & sel & li.io.memory.request.ready) { locState := 3.U(3) }
      when((locState === 3.U(3)) & sel & li.io.memory.response.valid) {
        locRespData := li.io.memory.response.bits.data
        locRespFault := li.io.memory.response.bits.fault
        locState := locIsWr.?(4.U(3), 5.U(3))
      }
    }

    io.debugHart.foreach(_ := 0.U(4))
    io.debugMemory.foreach { dm =>
      val sel = !locIsClint
      dm.request.valid := (locState === 2.U(3)) & sel
      dm.request.bits.address := locAddr
      dm.request.bits.data := locData
      dm.request.bits.mask := locMask
      dm.request.bits.size := locSize
      dm.request.bits.tag := 0.U(8)
      dm.request.bits.write := locIsWr
      dm.request.bits.fetch := locProt.asBits.bit(2)
      dm.request.bits.privileged := locProt.asBits.bit(0)
      dm.request.bits.atomic := false.B
      dm.request.bits.atomicOperation := 0.U(5)
      dm.request.bits.scEligible := false.B
      dm.request.bits.cacheOperation := 0.U(2)
      dm.request.bits.refillSize := 0.U(3)
      dm.request.bits.pbmt.foreach(_ := 0.U(2))
      dm.request.bits.debug.foreach(_ := false.B)
      dm.request.bits.wide.foreach(_ := false.B)
      dm.response.ready := (locState === 3.U(3)) & sel
      when((locState === 2.U(3)) & sel & dm.request.ready) { locState := 3.U(3) }
      when((locState === 3.U(3)) & sel & dm.response.valid) {
        locRespData := dm.response.bits.data
        locRespFault := dm.response.bits.fault
        locState := locIsWr.?(4.U(3), 5.U(3))
      }
    }

    // -------------------------------------------------------------------------
    // AXI4 R Channel Arbiter (0-cycle pass-through for main RAM)
    // -------------------------------------------------------------------------
    val rLock = RegInit(false.B)
    val rLockSrc = RegInit(0.U(2)) // 0=main, 1=mmio, 2=local
    val mmioRValid = io.mmioAxi.map(_.r.valid).getOrElse(false.B)
    val locRValid = locState === 5.U(3)
    val rSrc = rLock.?(rLockSrc, main.r.valid.?(0.U(2), mmioRValid.?(1.U(2), 2.U(2))))
    val rSelMain = (rSrc === 0.U(2)) & main.r.valid
    val rSelMmio = (rSrc === 1.U(2)) & mmioRValid
    val rSelLoc = (rSrc === 2.U(2)) & locRValid
    val rAny = rSelMain | rSelMmio | rSelLoc

    val locRData = Wire(UInt(axiBits))
    locRData := (if axiBits == 64 then locRespData else (0.B(axiBits - 64) ## locRespData.asBits).asUInt)
    for b <- 1 until axiBytes do
      when(locLane === b.U(axiSizeLog)) {
        val takeBits = math.min(64, axiBits - b * 8)
        val topPad = axiBits - b * 8 - takeBits
        val mid = locRespData.asBits.bits(takeBits - 1, 0)
        locRData := (if topPad > 0 then 0.B(topPad) ## mid ## 0.B(b * 8) else mid ## 0.B(b * 8)).asUInt
      }
    val locRResp = locRespFault.?(2.U(2), 0.U(2))

    up.r.valid := rAny
    up.r.bits.id := main.r.bits.id
    up.r.bits.data := main.r.bits.data
    up.r.bits.resp := main.r.bits.resp
    up.r.bits.last := main.r.bits.last
    up.r.bits.user.foreach(_ := main.r.bits.user.get)
    io.mmioAxi.foreach { mm =>
      when(rSelMmio) {
        up.r.bits.id := mm.r.bits.id
        up.r.bits.data := mm.r.bits.data
        up.r.bits.resp := mm.r.bits.resp
        up.r.bits.last := mm.r.bits.last
        up.r.bits.user.foreach(_ := mm.r.bits.user.get)
      }
      mm.r.ready := rSelMmio & up.r.ready
    }
    when(rSelLoc) {
      up.r.bits.id := locId
      up.r.bits.data := locRData
      up.r.bits.resp := locRResp
      up.r.bits.last := true.B
      up.r.bits.user.foreach(_ := 0.U(parameter.axiParameter.userBits))
    }
    main.r.ready := rSelMain & up.r.ready

    when(rAny) {
      when(up.r.ready) {
        when(up.r.bits.last) { rLock := false.B }
          .otherwise { rLock := true.B; rLockSrc := rSrc }
      }.otherwise {
        rLock := true.B
        rLockSrc := rSrc
      }
    }

    val mainRLastFire = rSelMain & up.r.ready & main.r.bits.last
    val mmioRLastFire = io.mmioAxi.map(mm => rSelMmio & up.r.ready & mm.r.bits.last).getOrElse(false.B)
    val locRFire = rSelLoc & up.r.ready
    when(locRFire) { locState := 0.U(3) }

    when(mainArFire & !mainRLastFire) { mainRdCnt := (mainRdCnt + 1.U(5)).asBits.bits(4, 0).asUInt }
    when(!mainArFire & mainRLastFire) { mainRdCnt := (mainRdCnt - 1.U(5)).asBits.bits(4, 0).asUInt }
    when(mmioArFire) { mmioRdActive := true.B; mmioRdId := up.ar.bits.id }
    when(mmioRLastFire) { mmioRdActive := false.B }

    // -------------------------------------------------------------------------
    // AXI4 B Channel Arbiter (0-cycle pass-through for main RAM)
    // -------------------------------------------------------------------------
    val bLock = RegInit(false.B)
    val bLockSrc = RegInit(0.U(2))
    val mmioBValid = io.mmioAxi.map(_.b.valid).getOrElse(false.B)
    val locBValid = locState === 4.U(3)
    val bSrc = bLock.?(bLockSrc, main.b.valid.?(0.U(2), mmioBValid.?(1.U(2), 2.U(2))))
    val bSelMain = (bSrc === 0.U(2)) & main.b.valid
    val bSelMmio = (bSrc === 1.U(2)) & mmioBValid
    val bSelLoc = (bSrc === 2.U(2)) & locBValid
    val bAny = bSelMain | bSelMmio | bSelLoc

    up.b.valid := bAny
    up.b.bits.id := main.b.bits.id
    up.b.bits.resp := main.b.bits.resp
    up.b.bits.user.foreach(_ := main.b.bits.user.get)
    io.mmioAxi.foreach { mm =>
      when(bSelMmio) {
        up.b.bits.id := mm.b.bits.id
        up.b.bits.resp := mm.b.bits.resp
        up.b.bits.user.foreach(_ := mm.b.bits.user.get)
      }
      mm.b.ready := bSelMmio & up.b.ready
    }
    when(bSelLoc) {
      up.b.bits.id := locId
      up.b.bits.resp := locRespFault.?(2.U(2), 0.U(2))
      up.b.bits.user.foreach(_ := 0.U(parameter.axiParameter.userBits))
    }
    main.b.ready := bSelMain & up.b.ready

    when(bAny) {
      when(up.b.ready) { bLock := false.B }
        .otherwise { bLock := true.B; bLockSrc := bSrc }
    }

    val mainBFire = bSelMain & up.b.ready
    val mmioBFire = io.mmioAxi.map(_ => bSelMmio & up.b.ready).getOrElse(false.B)
    val locBFire = bSelLoc & up.b.ready
    when(locBFire) { locState := 0.U(3) }

    when(mainAwFire & !mainBFire) { mainWrCnt := (mainWrCnt + 1.U(5)).asBits.bits(4, 0).asUInt }
    when(!mainAwFire & mainBFire) { mainWrCnt := (mainWrCnt - 1.U(5)).asBits.bits(4, 0).asUInt }
    when(mmioAwFire) { mmioWrActive := true.B; mmioWrId := up.aw.bits.id }
    when(mmioBFire) { mmioWrActive := false.B }

    io.idle := (mainRdCnt === 0.U(5)) & (mainWrCnt === 0.U(5)) & !mmioRdActive & !mmioWrActive &
      (locState === 0.U(3)) & (awCnt === 0.U(4)) & !rLock & !bLock & !up.ar.valid & !up.aw.valid & !up.w.valid

// -----------------------------------------------------------------------------
// DitDahA1ChiClusterFabric: Full-System AMBA 5 CHI Issue E Multi-Cluster Fabric
// -----------------------------------------------------------------------------

class DitDahA1ChiClusterFabricIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val axi = Aligned(new AxiBundle(parameter.axiParameter))
  val mmioAxi = Option.when(parameter.enableSplitMmioAxi)(Aligned(new AxiBundle(parameter.axiParameter)))
  val dmaAxi = Option.when(parameter.enableCoherentDmaPort)(Flipped(new AxiBundle(parameter.axiParameter)))
  val timeTick = Option.when(parameter.localInterruptBase.nonEmpty)(Flipped(Bool()))
  val timeValue = Option.when(parameter.enableCounters && parameter.localInterruptBase.isEmpty)(Flipped(UInt(64)))
  val meip = Option.when(parameter.enableInterrupts)(Flipped(UInt(parameter.hartCount)))
  val msip = Option.when(parameter.enableInterrupts && parameter.localInterruptBase.isEmpty)(Flipped(UInt(parameter.hartCount)))
  val mtip = Option.when(parameter.enableInterrupts && parameter.localInterruptBase.isEmpty)(Flipped(UInt(parameter.hartCount)))
  val seip = Option.when(parameter.enableSupervisorExternalInterrupt)(Flipped(UInt(parameter.hartCount)))
  val resetVector = Option.when(parameter.enableExternalResetVector)(Flipped(Vec(parameter.hartCount, UInt(64))))
  val rnmi = Option.when(parameter.enableSmrnmi)(Flipped(Vec(parameter.hartCount, new RnmiPort)))
  val hartReset = Option.when(parameter.enablePerHartReset)(Flipped(Vec(parameter.hartCount, Bool())))
  val hartResetActive = Option.when(parameter.enablePerHartReset)(Aligned(Vec(parameter.hartCount, Bool())))
  val dft = Option.when(parameter.enableDft)(Flipped(new DftPort))
  val debug = Option.when(parameter.enableJtag)(Aligned(Vec(parameter.hartCount, new DebugHartPort)))
  val debugMemory = Option.when(parameter.enableDebugMemory)(Aligned(new MemoryPort(parameter)))
  val debugHart = Option.when(parameter.enableDebugMemory)(Aligned(UInt(4)))
  val hwTrace = Option.when(parameter.enableHwTrace)(Aligned(Vec(parameter.hartCount, new HwTracePort)))
  val status = Aligned(new StatusBundle)
  val hartSleep = Option.when(parameter.enableHartStatusPins)(Aligned(Vec(parameter.hartCount, Bool())))
  val localWake = Aligned(Bool())
  val fabricIdle = Aligned(Bool())
  val diagParity = Aligned(Bool())

/** Full-system AMBA 5 CHI Issue E coherent multi-cluster fabric integrating
  * 1..4 DitDahA1Cluster tiles, RN-F endpoints, optional RN-I coherent DMA bridge,
  * configurable Crossbar/Ring CHI-E ICN, directory HN-F with True DCT & True DMT,
  * SN-F AXI4 bridge, and zero-latency platform AXI/CLINT/Debug router.
  */
@generator
object DitDahA1ChiClusterFabric
    extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1ChiClusterFabricIO, DitDahA1SystemProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1ChiClusterFabric"

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect && parameter.chiInterconnect,
      "DitDahA1ChiClusterFabric requires clusterInterconnect and chiInterconnect")
    require(parameter.coherentDataBits == 256, "DitDahA1ChiClusterFabric requires coherentDataBits == 256")
    require(parameter.axiMemPorts == 1, "DitDahA1ChiClusterFabric requires axiMemPorts == 1")

    val io = summon[Interface[DitDahA1ChiClusterFabricIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val nClusters = parameter.clusterCount
    val chiAddrBits = math.max(44, math.min(52, math.max(48, parameter.physicalAddressBits)))
    val chiParam = ChiEParameter(
      nodeIdBits = 7,
      txnIdBits = 12,
      addrBits = chiAddrBits,
      dataBits = 256,
      lCreditDepth = parameter.chiLCreditDepth,
      pipelineStages = parameter.chiPipelineStages,
      enableDct = true,
      enableDmt = true,
      enableFormalLayers = false
    )
    val rnfIds = (0 until nClusters).toVector
    val rniIds = if parameter.enableCoherentDmaPort then Vector(8) else Vector.empty
    val hnfId = 16
    val snfId = 32
    val samBits = math.min(parameter.physicalAddressBits, chiAddrBits)

    // 1. Platform AXI router (CLINT/ACLINT, Debug window, optional Split MMIO, 0-cycle RAM fast path)
    val platBridge = DitDahA1AxiPlatformBridge.instantiate(parameter)
    platBridge.io.clock := io.clock
    platBridge.io.reset := io.reset
    platBridge.io.timeTick.foreach(_ := io.timeTick.get)
    io.axi :<>= platBridge.io.axi
    io.mmioAxi.foreach(_ :<>= platBridge.io.mmioAxi.get)
    io.debugMemory.foreach(_ :<>= platBridge.io.debugMemory.get)
    io.debugHart.foreach(_ := platBridge.io.debugHart.get)

    // 2. SN-F to AXI4 Memory Bridge
    val snfSlots = math.min(8, math.max(2, 1 << parameter.axiIdBits))
    val snf = DitDahA1ChiSnfAxiBridge.instantiate(
      DitDahA1ChiSnfAxiBridgeParameter(
        chi = chiParam,
        axiAddressBits = parameter.physicalAddressBits,
        axiDataBits = parameter.axiDataBits,
        axiIdBits = parameter.axiIdBits,
        axiRegionBits = parameter.axiParameter.regionBits,
        slots = snfSlots,
        nodeId = snfId,
        enableEarlyWriteAck = false,
        enableFormalLayers = false
      )
    )
    snf.io.clock.clock := io.clock
    snf.io.reset.reset := io.reset
    snf.io.txEnable := true.B
    platBridge.io.upAxi :<>= snf.io.axi

    // 3. Directory Home Node (HN-F) with True DCT + True DMT + Non-Blocking PoC
    val hnf = DitDahA1ChiHnf.instantiate(
      DitDahA1ChiHnfParameter(
        chi = chiParam,
        hnfNodeId = hnfId,
        snfNodeId = snfId,
        rnfNodeIds = rnfIds,
        rniNodeIds = rniIds,
        pocEntries = 8,
        dirEntries = 2048,
        dirWays = 4,
        enableFormalLayers = false,
        exportIdle = true
      )
    )
    hnf.io.clock.clock := io.clock
    hnf.io.reset.reset := io.reset

    // 4. Configurable Crossbar / Ring CHI-E Interconnect (ICN)
    val icn = DitDahA1ChiIcn.instantiate(
      DitDahA1ChiIcnParameter(
        chi = chiParam,
        topology = parameter.chiTopology,
        rnfNodeIds = rnfIds,
        rniNodeIds = rniIds,
        hnfNodeIds = Vector(hnfId),
        snfNodeIds = Vector(snfId),
        samRanges = Vector(AddressRange("hnf0", BigInt(0), BigInt(1) << samBits)),
        samHnfIndex = Vector(0),
        enableFormalLayers = false,
        exportIdle = true
      )
    )
    icn.io.clock.clock := io.clock
    icn.io.reset.reset := io.reset
    hnf.io.icn :<>= icn.io.hnf0
    icn.io.hnfSnpTgt0 :<= hnf.io.snpTgt
    icn.io.hnfMem0 :<>= hnf.io.mem
    snf.io.chi :<>= icn.io.snf0

    // 5. Optional RN-I IO-Coherent DMA Bridge
    val rniOpt = Option.when(parameter.enableCoherentDmaPort) {
      val rni = DitDahA1ChiRniDmaBridge.instantiate(
        DitDahA1ChiRniDmaBridgeParameter(
          chi = chiParam,
          axiAddressBits = parameter.physicalAddressBits,
          axiDataBits = parameter.axiDataBits,
          axiIdBits = parameter.axiIdBits,
          axiRegionBits = parameter.axiParameter.regionBits,
          maxOutstanding = parameter.dmaMaxOutstanding,
          srcNodeId = 8,
          homeNodeId = hnfId,
          homeNodeCount = 1,
          memoryRegions = parameter.memoryRegions,
          enableFormalLayers = false
        )
      )
      rni.io.clock.clock := io.clock
      rni.io.reset.reset := io.reset
      rni.io.txEnable := true.B
      rni.io.dmaAxi :<>= io.dmaAxi.get
      icn.io.rni0.get :<>= rni.io.chi
      rni
    }

    // 6. Active Clusters (1..4) + Dedicated Per-Cluster CHI-E RN-F Endpoints
    val icnRnfPorts = Seq(icn.io.rnf0) ++ icn.io.rnf1 ++ icn.io.rnf2 ++ icn.io.rnf3
    val lp = parameter.coherentLinkParameter
    val clTickSrc = platBridge.io.timeTickOut.getOrElse(io.timeTick.getOrElse(false.B))

    val clusterPairs = Seq.tabulate(nClusters) { c =>
      val localHarts = math.min(4, parameter.hartCount - c * 4)
      val cParam = parameter.copy(
        hartCount = localHarts,
        axiMemPorts = 1,
        enableCoherentDmaPort = false,
        enableSplitMmioAxi = false
      )
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"cluster_$c")
      val cl = DitDahA1Cluster.instantiate(cParam)
      cl.io.clock := io.clock
      cl.io.reset := io.reset
      cl.io.clusterId := c.U(2)

      // Pipelined 1-bit timeTick + registered timeSync per cluster
      cl.io.timeTick.foreach { tt =>
        if nClusters == 1 then
          tt := clTickSrc
        else
          val tickReg = RegInit(false.B)
          tickReg := clTickSrc
          tt := tickReg
      }
      cl.io.timeSync.foreach { ts =>
        val srcSync = platBridge.io.timeSync.get
        if nClusters == 1 then
          ts :<= srcSync
        else
          val syncDataReg = RegInit(0.U(64))
          val syncValidReg = RegInit(false.B)
          syncValidReg := srcSync.writeValid
          when(srcSync.writeValid) { syncDataReg := srcSync.writeData }
          ts.writeValid := syncValidReg
          ts.writeData := syncDataReg
      }
      cl.io.timeValue.foreach(_ := io.timeValue.get)

      if parameter.enableInterrupts then
        for h <- 0 until localHarts do
          val gh = c * 4 + h
          cl.io.interrupts.get(h).external := io.meip.get.asBits.bit(gh)
          if parameter.localInterruptBase.nonEmpty then
            cl.io.interrupts.get(h).software := platBridge.io.localInterrupts.get(gh).software
            cl.io.interrupts.get(h).timer := platBridge.io.localInterrupts.get(gh).timer
          else
            cl.io.interrupts.get(h).software := io.msip.get.asBits.bit(gh)
            cl.io.interrupts.get(h).timer := io.mtip.get.asBits.bit(gh)

      io.seip.foreach { se =>
        for h <- 0 until localHarts do cl.io.supervisorExternal.get(h) := se.asBits.bit(c * 4 + h)
      }
      cl.io.setSupervisorSoftware.foreach { sswi =>
        for h <- 0 until localHarts do sswi(h) := platBridge.io.setSupervisorSoftware.get(c * 4 + h)
      }
      io.resetVector.foreach { rv =>
        for h <- 0 until localHarts do cl.io.resetVector.get(h) := rv(c * 4 + h)
      }
      io.rnmi.foreach { rn =>
        for h <- 0 until localHarts do cl.io.rnmi.get(h) :<= rn(c * 4 + h)
      }
      io.hartReset.foreach { hr =>
        for h <- 0 until localHarts do cl.io.hartReset.get(h) := hr(c * 4 + h)
      }
      io.hartResetActive.foreach { hra =>
        for h <- 0 until localHarts do hra(c * 4 + h) := cl.io.hartResetActive.get(h)
      }
      io.dft.foreach(d => cl.io.dft.get :<= d)
      io.hartSleep.foreach { hs =>
        for h <- 0 until localHarts do hs(c * 4 + h) := cl.io.hartSleep.get(h)
      }
      io.debug.foreach { dbg =>
        for h <- 0 until localHarts do
          cl.io.debug.get(h).haltReq := dbg(c * 4 + h).haltReq
          cl.io.debug.get(h).entryPc := dbg(c * 4 + h).entryPc
          cl.io.debug.get(h).exceptionPc := dbg(c * 4 + h).exceptionPc
          dbg(c * 4 + h).mode := cl.io.debug.get(h).mode
          dbg(c * 4 + h).haltedByReq := cl.io.debug.get(h).haltedByReq
      }
      io.hwTrace.foreach { tr =>
        for h <- 0 until localHarts do tr(c * 4 + h) :<>= cl.io.hwTrace.get(h)
      }

      val rnf =
        given sourcecode.Name.Machine = sourcecode.Name.Machine(s"chi_rnf_$c")
        DitDahA1ChiRnf.instantiate(
          DitDahA1ChiRnfParameter(
            chi = chiParam,
            mshrCount = 8,
            nodeId = rnfIds(c),
            defaultHomeNodeId = hnfId,
            linkPhysicalAddressBits = parameter.physicalAddressBits,
            linkTxnIdBits = lp.txnIdBits,
            linkNodeIdBits = lp.nodeIdBits,
            enableFormalLayers = false,
            moduleNameOverride = s"DitDahA1ChiRnf_n${rnfIds(c)}"
          )
        )
      rnf.io.clock.clock := io.clock
      rnf.io.reset.reset := io.reset
      rnf.io.linkEnable := true.B
      rnf.io.cluster :<>= cl.io.link.get
      icnRnfPorts(c) :<>= rnf.io.chi
      (cl, rnf)
    }

    val clusters = clusterPairs.map(_._1)
    val rnfs = clusterPairs.map(_._2)

    io.status.trap := clusters.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
    io.status.busy := clusters.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
    io.status.sleep := clusters.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)

    val localWake: Referable[Bool] = platBridge.io.localInterrupts.map { li =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => li(h).software | li(h).timer).reduce(_ | _)
    }.getOrElse(false.B) | platBridge.io.setSupervisorSoftware.map { ss =>
      (0 until parameter.hartCount).map[Referable[Bool]](h => ss(h)).reduce(_ | _)
    }.getOrElse(false.B)
    io.localWake := localWake

    val clustersIdle = clusters.map[Referable[Bool]](cl => cl.io.fabricIdle.getOrElse(cl.io.activeMshrs === 0.U(5))).reduce(_ & _)
    val rnfsIdle = rnfs.map[Referable[Bool]](r => r.io.activeMshrs === 0.U(4)).reduce(_ & _)
    io.fabricIdle := clustersIdle & rnfsIdle & hnf.io.idle.get & icn.io.idle.get &
      snf.io.idle & platBridge.io.idle & rniOpt.map(_.io.idle).getOrElse(true.B)

    val rnfDiag = rnfs.map[Referable[Bool]](r =>
      r.io.diagParity ^ r.io.txLinkState.asBits.xorR ^ r.io.rxLinkState.asBits.xorR ^ r.io.rxLinkActive
    ).reduce(_ ^ _)
    io.diagParity := rnfDiag ^ icn.io.status.tick ^ hnf.io.status.tick
    val _ = rniOpt
