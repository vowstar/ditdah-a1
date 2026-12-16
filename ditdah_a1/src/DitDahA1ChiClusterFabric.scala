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
  val clkAlwaysOn = Option.when(parameter.enableAlwaysOnClock)(Flipped(Clock()))
  val reset = Flipped(Reset())
  val upAxi = Option.when(!parameter.externalAxi5)(Flipped(new AxiBundle(parameter.axiParameter)))
  val upAxi5 = Option.when(parameter.externalAxi5)(Flipped(new Axi5Bundle(parameter.axi5Parameter)))
  val timeTick = Option.when(parameter.localInterruptBase.nonEmpty)(Flipped(Bool()))
  val timeSync = Option.when(parameter.enableCounters && parameter.localInterruptBase.nonEmpty)(Aligned(new TimeSyncBundle))
  val timeTickOut = Option.when(parameter.asyncTimeTick)(Aligned(Bool()))
  val localInterrupts = Option.when(parameter.localInterruptBase.nonEmpty)(Aligned(Vec(parameter.hartCount, new InterruptBundle)))
  val setSupervisorSoftware = Option.when(parameter.enableAclintSswi)(Aligned(Vec(parameter.hartCount, Bool())))
  val debugMemory = Option.when(parameter.enableDebugMemory)(Aligned(new MemoryPort(parameter)))
  val debugHart = Option.when(parameter.enableDebugMemory)(Aligned(UInt(4)))
  val axi = Option.when(!parameter.externalAxi5)(Aligned(new AxiBundle(parameter.axiParameter)))
  val axi5 = Option.when(parameter.externalAxi5)(Aligned(new Axi5Bundle(parameter.axi5Parameter)))
  val mmioAxi = Option.when(parameter.enableSplitMmioAxi)(Aligned(new AxiBundle(parameter.axiParameter)))
  val idle = Aligned(Bool())

/** Zero-latency main-RAM AXI4/AXI5-L1 router on SN-F output with integrated CLINT/ACLINT,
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

    val paBits = parameter.physicalAddressBits
    val padPa = 64 - paBits
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val idBits = parameter.axiIdBits
    val splitMmio = parameter.enableSplitMmioAxi
    val isAxi5 = parameter.externalAxi5
    val hasAtop = parameter.effectiveAxi5Atomic
    val hasWakeup = parameter.effectiveAxi5Wakeup
    val hasPoison = parameter.effectiveAxi5Poison
    val poisonBits = parameter.axi5Parameter.poisonBits

    // Unified channel views over AxiBundle / Axi5Bundle
    val upArValid: Referable[Bool] = io.upAxi.map(_.ar.valid).getOrElse(io.upAxi5.get.ar.valid)
    val upArBits: Referable[AxiAddress] = io.upAxi.map(_.ar.bits).getOrElse(io.upAxi5.get.ar.bits)
    val upAwValid: Referable[Bool] = io.upAxi.map(_.aw.valid).getOrElse(io.upAxi5.get.aw.valid)
    val upAwId: Referable[UInt] = io.upAxi.map(_.aw.bits.id).getOrElse(io.upAxi5.get.aw.bits.id)
    val upAwAddr: Referable[UInt] = io.upAxi.map(_.aw.bits.addr).getOrElse(io.upAxi5.get.aw.bits.addr)
    val upAwLen: Referable[UInt] = io.upAxi.map(_.aw.bits.len).getOrElse(io.upAxi5.get.aw.bits.len)
    val upAwSize: Referable[UInt] = io.upAxi.map(_.aw.bits.size).getOrElse(io.upAxi5.get.aw.bits.size)
    val upAwBurst: Referable[UInt] = io.upAxi.map(_.aw.bits.burst).getOrElse(io.upAxi5.get.aw.bits.burst)
    val upAwLock: Referable[Bool] = io.upAxi.map(_.aw.bits.lock).getOrElse(io.upAxi5.get.aw.bits.lock)
    val upAwCache: Referable[UInt] = io.upAxi.map(_.aw.bits.cache).getOrElse(io.upAxi5.get.aw.bits.cache)
    val upAwProt: Referable[UInt] = io.upAxi.map(_.aw.bits.prot).getOrElse(io.upAxi5.get.aw.bits.prot)
    val upAwQos: Referable[UInt] = io.upAxi.map(_.aw.bits.qos).getOrElse(io.upAxi5.get.aw.bits.qos)
    val upAwAtop: Referable[UInt] = if hasAtop then io.upAxi5.get.aw.bits.atop.get else 0.U(6)
    val upWValid: Referable[Bool] = io.upAxi.map(_.w.valid).getOrElse(io.upAxi5.get.w.valid)
    val upWData: Referable[UInt] = io.upAxi.map(_.w.bits.data).getOrElse(io.upAxi5.get.w.bits.data)
    val upWStrb: Referable[UInt] = io.upAxi.map(_.w.bits.strb).getOrElse(io.upAxi5.get.w.bits.strb)
    val upWLast: Referable[Bool] = io.upAxi.map(_.w.bits.last).getOrElse(io.upAxi5.get.w.bits.last)
    val upWPoison: Referable[UInt] = if hasPoison then io.upAxi5.get.w.bits.poison.get else 0.U(poisonBits)
    val upRReady: Referable[Bool] = io.upAxi.map(_.r.ready).getOrElse(io.upAxi5.get.r.ready)
    val upBReady: Referable[Bool] = io.upAxi.map(_.b.ready).getOrElse(io.upAxi5.get.b.ready)
    val upAwakeup: Referable[Bool] = if hasWakeup then io.upAxi5.get.awakeup.get else false.B

    val mainArReady: Referable[Bool] = io.axi.map(_.ar.ready).getOrElse(io.axi5.get.ar.ready)
    val mainAwReady: Referable[Bool] = io.axi.map(_.aw.ready).getOrElse(io.axi5.get.aw.ready)
    val mainWReady: Referable[Bool] = io.axi.map(_.w.ready).getOrElse(io.axi5.get.w.ready)
    val mainRValid: Referable[Bool] = io.axi.map(_.r.valid).getOrElse(io.axi5.get.r.valid)
    val mainRId: Referable[UInt] = io.axi.map(_.r.bits.id).getOrElse(io.axi5.get.r.bits.id)
    val mainRData: Referable[UInt] = io.axi.map(_.r.bits.data).getOrElse(io.axi5.get.r.bits.data)
    val mainRResp: Referable[UInt] = io.axi.map(_.r.bits.resp).getOrElse(io.axi5.get.r.bits.resp)
    val mainRLast: Referable[Bool] = io.axi.map(_.r.bits.last).getOrElse(io.axi5.get.r.bits.last)
    val mainRPoison: Referable[UInt] = if hasPoison then io.axi5.get.r.bits.poison.get else 0.U(poisonBits)
    val mainBValid: Referable[Bool] = io.axi.map(_.b.valid).getOrElse(io.axi5.get.b.valid)
    val mainBId: Referable[UInt] = io.axi.map(_.b.bits.id).getOrElse(io.axi5.get.b.bits.id)
    val mainBResp: Referable[UInt] = io.axi.map(_.b.bits.resp).getOrElse(io.axi5.get.b.bits.resp)

    if hasWakeup then io.axi5.get.awakeup.get := upAwakeup

    def toPhys64(addr: Referable[UInt]): Referable[UInt] =
      if padPa > 0 then (0.B(padPa) ## addr.asBits).asUInt else addr

    // Optional CLINT / ACLINT local interrupt controller
    val clint = Option.when(parameter.localInterruptBase.nonEmpty) {
      val li = DitDahA1LocalInterrupts.instantiate(parameter)
      li.io.clock := io.clkAlwaysOn.getOrElse(io.clock)
      li.io.reset := io.reset
      li.io.timeTick := io.timeTick.get
      io.timeSync.foreach(_ :<= li.io.timeSync.get)
      io.timeTickOut.foreach(_ := li.io.timeTickOut.get)
      io.localInterrupts.get :<= li.io.interrupts
      io.setSupervisorSoftware.foreach(_ :<= li.io.setSupervisorSoftware.get)
      li
    }

    // Target classification (0=Main RAM/BootROM/unified MMIO, 1=Split MMIO, 2=Local CLINT/Debug)
    val arPhys = toPhys64(upArBits.addr)
    val arIsClint = DitDahA1Memory.localInterruptWindow(parameter, arPhys)
    val arIsDebug = DitDahA1Memory.debugWindow(parameter, arPhys, 0.U(3))
    val arIsLocal = arIsClint | arIsDebug
    val arIsMmio = if splitMmio then DitDahA1Memory.physicalDevice(parameter, arPhys) & !arIsLocal else false.B
    val arIsMain = !arIsLocal & !arIsMmio

    val awPhys = toPhys64(upAwAddr)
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

    // Local CLINT/Debug + atomic-to-MMIO/local SLVERR single-transaction FSM
    // 0=Idle, 1=WaitW, 2=IssueReq, 3=WaitResp, 4=SendB, 5=SendR, 6=SendErrBR
    val locState = RegInit(0.U(3))
    val locIsWr = RegInit(false.B)
    val locIsClint = RegInit(false.B)
    val locIsErrAtomic = RegInit(false.B)
    val locErrExpectsR = RegInit(false.B)
    val locErrBDone = RegInit(false.B)
    val locErrRDone = RegInit(false.B)
    val locErrRBeatsRem = RegInit(0.U(1))
    val locId = RegInit(0.U(idBits))
    val locAddr = RegInit(0.U(64))
    val locSize = RegInit(0.U(3))
    val locProt = RegInit(0.U(3))
    val locData = RegInit(0.U(64))
    val locMask = RegInit(0.U(8))
    val locRespData = RegInit(0.U(64))
    val locRespFault = RegInit(false.B)

    val locRdActive = (locState =/= 0.U(3)) & (!locIsWr | (locIsErrAtomic & locErrExpectsR))
    val locWrActive = (locState =/= 0.U(3)) & locIsWr

    // -------------------------------------------------------------------------
    // AXI AR Channel (0-cycle pass-through to main RAM)
    // -------------------------------------------------------------------------
    val arMainConflict = (mmioRdActive & (mmioRdId === upArBits.id)) | (locRdActive & (locId === upArBits.id))
    val arMmioConflict = (mainRdCnt =/= 0.U(5)) | mmioRdActive | (locRdActive & (locId === upArBits.id))
    val arLocConflict = (mainRdCnt =/= 0.U(5)) | mmioRdActive | (locState =/= 0.U(3))

    val mainArValid = upArValid & arIsMain & !arMainConflict
    io.axi.foreach { m => m.ar.valid := mainArValid; m.ar.bits :<= upArBits }
    io.axi5.foreach { m => m.ar.valid := mainArValid; m.ar.bits :<= upArBits }
    io.mmioAxi.foreach { mm =>
      mm.ar.valid := upArValid & arIsMmio & !arMmioConflict
      mm.ar.bits :<= upArBits
    }
    val mmioArReady = io.mmioAxi.map(_.ar.ready).getOrElse(false.B)
    val locArReady = !arLocConflict
    val upArReadyOut = arIsMain.?(mainArReady & !arMainConflict,
      arIsMmio.?(mmioArReady & !arMmioConflict, locArReady))
    io.upAxi.foreach(_.ar.ready := upArReadyOut)
    io.upAxi5.foreach(_.ar.ready := upArReadyOut)

    val mainArFire = mainArValid & mainArReady
    val mmioArFire = io.mmioAxi.map(mm => mm.ar.valid & mm.ar.ready).getOrElse(false.B)
    val locArFire = upArValid & arIsLocal & locArReady

    // -------------------------------------------------------------------------
    // AXI AW & W Channels (0-cycle pass-through to main RAM, AW->W target FIFO)
    // -------------------------------------------------------------------------
    val awFifoDepth = 8
    val awFifo = Seq.fill(awFifoDepth)(RegInit(0.U(2)))
    val awHead = RegInit(0.U(3))
    val awTail = RegInit(0.U(3))
    val awCnt = RegInit(0.U(4))
    val awFifoSpace = awCnt < awFifoDepth.U(4)

    val upAwIsAtomic = if hasAtop then upAwAtop =/= 0.U(6) else false.B
    val awExpectsR = if hasAtop then upAwAtop.asBits.bit(5) else false.B
    // Intercept atomics targeting MMIO or local CLINT/Debug: drain W locally and reply SLVERR
    val awIsErrAtomic = upAwIsAtomic & (awIsMmio | awIsLocal)
    val awEffMmio = awIsMmio & !upAwIsAtomic
    val awEffLocal = awIsLocal | awIsErrAtomic
    val awMainConflict = (mmioWrActive & (mmioWrId === upAwId)) | (locWrActive & (locId === upAwId)) |
      (awExpectsR & ((mmioRdActive & (mmioRdId === upAwId)) | (locRdActive & (locId === upAwId))))
    val awMmioConflict = (mainWrCnt =/= 0.U(5)) | mmioWrActive | (locWrActive & (locId === upAwId))
    val awLocConflict = (mainWrCnt =/= 0.U(5)) | mmioWrActive | (locState =/= 0.U(3)) | locArFire |
      (awExpectsR & ((mainRdCnt =/= 0.U(5)) | mmioRdActive))

    val mainAwValid = upAwValid & awIsMain & awFifoSpace & !awMainConflict
    io.axi.foreach { m =>
      m.aw.valid := mainAwValid
      m.aw.bits :<= io.upAxi.get.aw.bits
    }
    io.axi5.foreach { m =>
      m.aw.valid := mainAwValid
      m.aw.bits :<= io.upAxi5.get.aw.bits
    }
    io.mmioAxi.foreach { mm =>
      mm.aw.valid := upAwValid & awEffMmio & awFifoSpace & !awMmioConflict
      mm.aw.bits.id := upAwId
      mm.aw.bits.addr := upAwAddr
      mm.aw.bits.len := upAwLen
      mm.aw.bits.size := upAwSize
      mm.aw.bits.burst := upAwBurst
      mm.aw.bits.lock := upAwLock
      mm.aw.bits.cache := upAwCache
      mm.aw.bits.prot := upAwProt
      mm.aw.bits.qos := upAwQos
      mm.aw.bits.region.foreach(_ := io.upAxi.map(_.aw.bits.region.get).getOrElse(io.upAxi5.get.aw.bits.region.get))
      mm.aw.bits.user.foreach(_ := io.upAxi.map(_.aw.bits.user.get).getOrElse(io.upAxi5.get.aw.bits.user.get))
    }
    val mmioAwReady = io.mmioAxi.map(_.aw.ready).getOrElse(false.B)
    val locAwReady = awFifoSpace & !awLocConflict
    val upAwReadyOut = awIsMain.?(mainAwReady & awFifoSpace & !awMainConflict,
      awEffMmio.?(mmioAwReady & awFifoSpace & !awMmioConflict, locAwReady))
    io.upAxi.foreach(_.aw.ready := upAwReadyOut)
    io.upAxi5.foreach(_.aw.ready := upAwReadyOut)

    val mainAwFire = mainAwValid & mainAwReady
    val mainAwRFire = mainAwFire & awExpectsR
    val mmioAwFire = io.mmioAxi.map(mm => mm.aw.valid & mm.aw.ready).getOrElse(false.B)
    val locAwFire = upAwValid & awEffLocal & locAwReady
    val anyAwFire = mainAwFire | mmioAwFire | locAwFire
    val awTargetCode = awIsMain.?(0.U(2), awEffMmio.?(1.U(2), 2.U(2)))

    val wHeadTarget = Wire(UInt(2)); wHeadTarget := awFifo(0)
    for i <- 1 until awFifoDepth do
      when(awHead === i.U(3)) { wHeadTarget := awFifo(i) }
    val wHasTarget = awCnt =/= 0.U(4)
    val wToMain = wHasTarget & (wHeadTarget === 0.U(2))
    val wToMmio = wHasTarget & (wHeadTarget === 1.U(2))
    val wToLoc = wHasTarget & (wHeadTarget === 2.U(2))

    io.axi.foreach { m =>
      m.w.valid := upWValid & wToMain
      m.w.bits :<= io.upAxi.get.w.bits
    }
    io.axi5.foreach { m =>
      m.w.valid := upWValid & wToMain
      m.w.bits :<= io.upAxi5.get.w.bits
    }
    io.mmioAxi.foreach { mm =>
      mm.w.valid := upWValid & wToMmio
      mm.w.bits.data := upWData
      mm.w.bits.strb := upWStrb
      mm.w.bits.last := upWLast
      mm.w.bits.user.foreach(_ := io.upAxi.map(_.w.bits.user.get).getOrElse(io.upAxi5.get.w.bits.user.get))
    }
    val mmioWReady = io.mmioAxi.map(_.w.ready).getOrElse(false.B)
    val locWReady = locState === 1.U(3)
    val upWReadyOut = wToMain.?(mainWReady, wToMmio.?(mmioWReady, wToLoc & locWReady))
    io.upAxi.foreach(_.w.ready := upWReadyOut)
    io.upAxi5.foreach(_.w.ready := upWReadyOut)

    val wFire = upWValid & upWReadyOut
    val wLastFire = wFire & upWLast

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
    locWrData := upWData.asBits.bits(63, 0).asUInt
    locWrMask := upWStrb.asBits.bits(7, 0).asUInt
    for b <- 1 until axiBytes do
      when(locLane === b.U(axiSizeLog)) {
        val remDataBits = math.min(64, axiBits - b * 8)
        val remMaskBits = math.min(8, axiBytes - b)
        locWrData := (if remDataBits == 64 then upWData.asBits.bits(b * 8 + 63, b * 8)
                      else 0.B(64 - remDataBits) ## upWData.asBits.bits(axiBits - 1, b * 8)).asUInt
        locWrMask := (if remMaskBits == 8 then upWStrb.asBits.bits(b + 7, b)
                      else 0.B(8 - remMaskBits) ## upWStrb.asBits.bits(axiBytes - 1, b)).asUInt
      }

    when(locArFire) {
      locState := 2.U(3)
      locIsWr := false.B
      locIsClint := arIsClint
      locIsErrAtomic := false.B
      locErrExpectsR := false.B
      locId := upArBits.id
      locAddr := arPhys
      locSize := upArBits.size
      locProt := upArBits.prot
      locData := 0.U(64)
      locMask := 0.U(8)
      locRespFault := false.B
    }
    when(locAwFire) {
      locState := 1.U(3)
      locIsWr := true.B
      locIsClint := awIsClint & !awIsErrAtomic
      locIsErrAtomic := awIsErrAtomic
      locErrExpectsR := awIsErrAtomic & awExpectsR
      locErrBDone := false.B
      locErrRDone := false.B
      locErrRBeatsRem := (awIsErrAtomic & (upAwAtop === Axi5Atop.Compare.U(6)) &
        (upAwLen === 3.U(8)) & (axiBytes == 8).B).?(1.U(1), 0.U(1))
      locId := upAwId
      locAddr := awPhys
      locSize := upAwSize
      locProt := upAwProt
      locRespData := 0.U(64)
      locRespFault := awIsErrAtomic
    }
    when(wFire & wToLoc & (locState === 1.U(3))) {
      when(!locIsErrAtomic) {
        locData := locWrData
        locMask := locWrMask
      }
      when(upWLast) {
        locState := locIsErrAtomic.?(locErrExpectsR.?(6.U(3), 4.U(3)), 2.U(3))
      }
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
    // AXI R Channel Arbiter (0-cycle pass-through for main RAM)
    // -------------------------------------------------------------------------
    val rLock = RegInit(false.B)
    val rLockSrc = RegInit(0.U(2)) // 0=main, 1=mmio, 2=local
    val mmioRValid = io.mmioAxi.map(_.r.valid).getOrElse(false.B)
    val locRValid = (locState === 5.U(3)) | ((locState === 6.U(3)) & !locErrRDone)
    val rSrc = rLock.?(rLockSrc, mainRValid.?(0.U(2), mmioRValid.?(1.U(2), 2.U(2))))
    val rSelMain = (rSrc === 0.U(2)) & mainRValid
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

    val upRIdOut = Wire(UInt(idBits)); upRIdOut := mainRId
    val upRDataOut = Wire(UInt(axiBits)); upRDataOut := mainRData
    val upRRespOut = Wire(UInt(2)); upRRespOut := mainRResp
    val upRLastOut = Wire(Bool()); upRLastOut := mainRLast
    val upRPoisonOut = Wire(UInt(poisonBits)); upRPoisonOut := mainRPoison
    io.mmioAxi.foreach { mm =>
      when(rSelMmio) {
        upRIdOut := mm.r.bits.id
        upRDataOut := mm.r.bits.data
        upRRespOut := mm.r.bits.resp
        upRLastOut := mm.r.bits.last
        upRPoisonOut := 0.U(poisonBits)
      }
      mm.r.ready := rSelMmio & upRReady
    }
    when(rSelLoc) {
      upRIdOut := locId
      upRDataOut := locIsErrAtomic.?(0.U(axiBits), locRData)
      upRRespOut := locRResp
      upRLastOut := (locState === 6.U(3)).?(locErrRBeatsRem === 0.U(1), true.B)
      upRPoisonOut := 0.U(poisonBits)
    }

    io.upAxi.foreach { u =>
      u.r.valid := rAny
      u.r.bits.id := upRIdOut
      u.r.bits.data := upRDataOut
      u.r.bits.resp := upRRespOut
      u.r.bits.last := upRLastOut
      u.r.bits.user.foreach(_ := 0.U(parameter.axiParameter.userBits))
    }
    io.upAxi5.foreach { u =>
      u.r.valid := rAny
      u.r.bits.id := upRIdOut
      u.r.bits.data := upRDataOut
      u.r.bits.resp := upRRespOut
      u.r.bits.last := upRLastOut
      u.r.bits.user.foreach(_ := 0.U(parameter.axiParameter.userBits))
      u.r.bits.poison.foreach(_ := upRPoisonOut)
    }
    io.axi.foreach(_.r.ready := rSelMain & upRReady)
    io.axi5.foreach(_.r.ready := rSelMain & upRReady)

    when(rAny) {
      when(upRReady) {
        when(upRLastOut) { rLock := false.B }
          .otherwise { rLock := true.B; rLockSrc := rSrc }
      }.otherwise {
        rLock := true.B
        rLockSrc := rSrc
      }
    }

    val mainRLastFire = rSelMain & upRReady & mainRLast
    val mmioRLastFire = io.mmioAxi.map(mm => rSelMmio & upRReady & mm.r.bits.last).getOrElse(false.B)
    val locRFire = rSelLoc & upRReady
    when(locRFire & (locState === 5.U(3))) { locState := 0.U(3) }

    val mainRdAdd = (mainArFire & mainAwRFire).?(2.U(5), (mainArFire | mainAwRFire).?(1.U(5), 0.U(5)))
    val mainRdSub = mainRLastFire.?(1.U(5), 0.U(5))
    mainRdCnt := (mainRdCnt + mainRdAdd - mainRdSub).asBits.bits(4, 0).asUInt
    when(mmioArFire) { mmioRdActive := true.B; mmioRdId := upArBits.id }
    when(mmioRLastFire) { mmioRdActive := false.B }

    // -------------------------------------------------------------------------
    // AXI B Channel Arbiter (0-cycle pass-through for main RAM)
    // -------------------------------------------------------------------------
    val bLock = RegInit(false.B)
    val bLockSrc = RegInit(0.U(2))
    val mmioBValid = io.mmioAxi.map(_.b.valid).getOrElse(false.B)
    val locBValid = (locState === 4.U(3)) | ((locState === 6.U(3)) & !locErrBDone)
    val bSrc = bLock.?(bLockSrc, mainBValid.?(0.U(2), mmioBValid.?(1.U(2), 2.U(2))))
    val bSelMain = (bSrc === 0.U(2)) & mainBValid
    val bSelMmio = (bSrc === 1.U(2)) & mmioBValid
    val bSelLoc = (bSrc === 2.U(2)) & locBValid
    val bAny = bSelMain | bSelMmio | bSelLoc

    val upBIdOut = Wire(UInt(idBits)); upBIdOut := mainBId
    val upBRespOut = Wire(UInt(2)); upBRespOut := mainBResp
    io.mmioAxi.foreach { mm =>
      when(bSelMmio) {
        upBIdOut := mm.b.bits.id
        upBRespOut := mm.b.bits.resp
      }
      mm.b.ready := bSelMmio & upBReady
    }
    when(bSelLoc) {
      upBIdOut := locId
      upBRespOut := locRespFault.?(2.U(2), 0.U(2))
    }

    io.upAxi.foreach { u =>
      u.b.valid := bAny
      u.b.bits.id := upBIdOut
      u.b.bits.resp := upBRespOut
      u.b.bits.user.foreach(_ := 0.U(parameter.axiParameter.userBits))
    }
    io.upAxi5.foreach { u =>
      u.b.valid := bAny
      u.b.bits.id := upBIdOut
      u.b.bits.resp := upBRespOut
      u.b.bits.user.foreach(_ := 0.U(parameter.axiParameter.userBits))
    }
    io.axi.foreach(_.b.ready := bSelMain & upBReady)
    io.axi5.foreach(_.b.ready := bSelMain & upBReady)

    when(bAny) {
      when(upBReady) { bLock := false.B }
        .otherwise { bLock := true.B; bLockSrc := bSrc }
    }

    val mainBFire = bSelMain & upBReady
    val mmioBFire = io.mmioAxi.map(_ => bSelMmio & upBReady).getOrElse(false.B)
    val locBFire = bSelLoc & upBReady
    when(locBFire & (locState === 4.U(3))) {
      locState := 0.U(3)
      locIsErrAtomic := false.B
    }
    when(locState === 6.U(3)) {
      val rFinalHit = locRFire & (locErrRBeatsRem === 0.U(1))
      when(locBFire) { locErrBDone := true.B }
      when(locRFire) {
        when(locErrRBeatsRem =/= 0.U(1)) { locErrRBeatsRem := 0.U(1) }
          .otherwise { locErrRDone := true.B }
      }
      when((locErrBDone | locBFire) & (locErrRDone | rFinalHit)) {
        locState := 0.U(3)
        locIsErrAtomic := false.B
      }
    }

    when(mainAwFire & !mainBFire) { mainWrCnt := (mainWrCnt + 1.U(5)).asBits.bits(4, 0).asUInt }
    when(!mainAwFire & mainBFire) { mainWrCnt := (mainWrCnt - 1.U(5)).asBits.bits(4, 0).asUInt }
    when(mmioAwFire) { mmioWrActive := true.B; mmioWrId := upAwId }
    when(mmioBFire) { mmioWrActive := false.B }

    val wakeIdle = if hasWakeup then !upAwakeup else true.B
    val _ = (isAxi5, upWPoison)
    io.idle := (mainRdCnt === 0.U(5)) & (mainWrCnt === 0.U(5)) & !mmioRdActive & !mmioWrActive &
      (locState === 0.U(3)) & (awCnt === 0.U(4)) & !rLock & !bLock & !upArValid & !upAwValid & !upWValid & wakeIdle

// -----------------------------------------------------------------------------
// DitDahA1ChiClusterFabric: Full-System AMBA 5 CHI Issue E Multi-Cluster Fabric
// -----------------------------------------------------------------------------

class DitDahA1ChiClusterFabricIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val clkAlwaysOn = Option.when(parameter.enableAlwaysOnClock)(Flipped(Clock()))
  val reset = Flipped(Reset())
  val clusterIdStrap = Option.when(parameter.enableBootStraps)(Flipped(UInt(8)))
  val hartIdBase = Option.when(parameter.enableBootStraps)(Flipped(UInt(10)))
  val rnmiVector = Option.when(parameter.enableBootStraps && parameter.enableSmrnmi)(Flipped(UInt(64)))
  val mimpid = Option.when(parameter.enableBootStraps)(Flipped(UInt(32)))
  val axi = Option.when(parameter.hasExternalAxiPort && !parameter.externalAxi5)(Aligned(new AxiBundle(parameter.axiParameter)))
  val axi5 = Option.when(parameter.hasExternalAxiPort && parameter.externalAxi5)(Aligned(new Axi5Bundle(parameter.axi5Parameter)))
  val mmioAxi = Option.when(parameter.enableSplitMmioAxi)(Aligned(new AxiBundle(parameter.axiParameter)))
  val dmaAxi = Option.when(parameter.enableCoherentDmaPort)(Flipped(new AxiBundle(parameter.axiParameter)))
  val extChiRnf = Option.when(parameter.isExternalChiRnf)(Aligned(new ChiELinkPort(parameter.externalChiParameter, hasSnp = true)))
  val extChiPeerRnf = Option.when(parameter.isExternalChiPeer && parameter.externalChiPeerRnf)(Flipped(new ChiELinkPort(parameter.externalChiParameter, hasSnp = true)))
  val extChiPeerRni = Option.when(parameter.isExternalChiPeer && parameter.externalChiPeerRni)(Flipped(new ChiELinkPort(parameter.externalChiParameter, hasSnp = false)))
  val extChiSnf = Option.when(parameter.isExternalChiSnf)(Aligned(new ChiELinkPort(parameter.externalChiParameter, hasSnp = false)))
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
  val debug = Option.when(parameter.enableJtag)(Aligned(Vec(parameter.hartCount, new DebugHartPort(parameter.enableBootStraps))))
  val debugMemory = Option.when(parameter.enableDebugMemory)(Aligned(new MemoryPort(parameter)))
  val debugHart = Option.when(parameter.enableDebugMemory)(Aligned(UInt(4)))
  val hwTrace = Option.when(parameter.enableHwTrace)(Aligned(Vec(parameter.hartCount, new HwTracePort)))
  val status = Aligned(new StatusBundle)
  val hartSleep = Option.when(parameter.enableHartStatusPins)(Aligned(Vec(parameter.hartCount, Bool())))
  val sstcWake = Option.when(parameter.enableSstc && parameter.enablePowerControl)(Aligned(Bool()))
  val criticalErr = Option.when(parameter.enableCoreStatus)(Aligned(Bool()))
  val localWake = Aligned(Bool())
  val fabricIdle = Aligned(Bool())
  val l2FlushReq = Option.when(parameter.enablePowerControl)(Flipped(Bool()))
  val l2FlushDone = Option.when(parameter.enablePowerControl)(Aligned(Bool()))
  val syscoReq = Option.when(parameter.enableChiSysco)(Flipped(Bool()))
  val syscoAck = Option.when(parameter.enableChiSysco)(Aligned(Bool()))
  val diagParity = Aligned(Bool())

/** Full-system AMBA 5 CHI Issue E coherent multi-cluster fabric integrating
  * 1..4 DitDahA1Cluster tiles, RN-F endpoints, optional RN-I coherent DMA bridge,
  * configurable Crossbar/Ring CHI-E ICN, directory HN-F with True DCT & True DMT,
  * SN-F AXI4/AXI5-L1 bridge, platform AXI/CLINT/Debug router, and 3-mode external
  * CHI-E export (ExposeRnf, ExposeCoherentPeer, ExposeSnf).
  */
@generator
object DitDahA1ChiClusterFabric
    extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1ChiClusterFabricIO, DitDahA1SystemProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String =
    if parameter.isExternalChiRnf then s"DitDahA1ChiRnfClusterFabric_n${parameter.externalChiNodeId}"
    else "DitDahA1ChiClusterFabric"

  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.clusterInterconnect && parameter.chiInterconnect,
      "DitDahA1ChiClusterFabric requires clusterInterconnect and chiInterconnect")
    require(parameter.coherentDataBits == 256, "DitDahA1ChiClusterFabric requires coherentDataBits == 256")
    require(parameter.axiMemPorts == 1, "DitDahA1ChiClusterFabric requires axiMemPorts == 1")

    val io = summon[Interface[DitDahA1ChiClusterFabricIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val nClusters = parameter.clusterCount
    val chiParam = parameter.externalChiParameter
    val chiAddrBits = chiParam.addrBits
    val hnfId = parameter.externalChiHnfNodeId
    val snfId = parameter.externalChiSnfNodeId
    val samBits = math.min(parameter.physicalAddressBits, chiAddrBits)
    val lp = parameter.coherentLinkParameter

    def wireClusterAndRnf(
      c: Int,
      clusterIdVal: Int,
      rnfNodeIdVal: Int,
      platBridgeOpt: Option[Instance[DitDahA1AxiPlatformBridgeIO, DitDahA1UnitProbe]]
    ) =
      val localHarts = math.min(4, parameter.hartCount - c * 4)
      val cParam = parameter.copy(
        hartCount = localHarts,
        axiMemPorts = 1,
        enableCoherentDmaPort = false,
        enableSplitMmioAxi = false,
        externalChiMode = "None",
        externalChiPeerRnf = false,
        externalChiPeerRni = false,
        externalChiNodeId = 0,
        externalAxi5 = false,
        axi5Atomic = true,
        axi5Wakeup = true,
        axi5Poison = false
      )
      given sourcecode.Name.Machine = sourcecode.Name.Machine(s"cluster_$c")
      val cl = DitDahA1Cluster.instantiate(cParam)
      cl.io.clock := io.clock
      cl.io.clkAlwaysOn.foreach(_ := io.clkAlwaysOn.get)
      cl.io.reset := io.reset
      cl.io.clusterId := clusterIdVal.U(2)
      cl.io.clusterIdStrap.foreach(_ := io.clusterIdStrap.get)
      cl.io.hartIdBase.foreach(_ := io.hartIdBase.get)
      cl.io.rnmiVector.foreach(_ := io.rnmiVector.get)
      cl.io.mimpid.foreach(_ := io.mimpid.get)
      cl.io.l2FlushReq.foreach(_ := io.l2FlushReq.get)

      val clTickSrc = platBridgeOpt.flatMap(_.io.timeTickOut).getOrElse(io.timeTick.getOrElse(false.B))
      ClockScope.posedge(io.clkAlwaysOn.getOrElse(io.clock)) {
        cl.io.timeTick.foreach { tt =>
          if nClusters == 1 then
            tt := clTickSrc
          else
            val tickReg = RegInit(false.B)
            tickReg := clTickSrc
            tt := tickReg
        }
        cl.io.timeSync.foreach { ts =>
          val srcSync = platBridgeOpt.get.io.timeSync.get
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
      }
      cl.io.timeValue.foreach(_ := io.timeValue.get)

      if parameter.enableInterrupts then
        for h <- 0 until localHarts do
          val gh = c * 4 + h
          cl.io.interrupts.get(h).external := io.meip.get.asBits.bit(gh)
          if parameter.localInterruptBase.nonEmpty then
            cl.io.interrupts.get(h).software := platBridgeOpt.get.io.localInterrupts.get(gh).software
            cl.io.interrupts.get(h).timer := platBridgeOpt.get.io.localInterrupts.get(gh).timer
          else
            cl.io.interrupts.get(h).software := io.msip.get.asBits.bit(gh)
            cl.io.interrupts.get(h).timer := io.mtip.get.asBits.bit(gh)

      io.seip.foreach { se =>
        for h <- 0 until localHarts do cl.io.supervisorExternal.get(h) := se.asBits.bit(c * 4 + h)
      }
      cl.io.setSupervisorSoftware.foreach { sswi =>
        for h <- 0 until localHarts do sswi(h) := platBridgeOpt.get.io.setSupervisorSoftware.get(c * 4 + h)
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
      io.hartSleep.foreach { hs =>
        for h <- 0 until localHarts do hs(c * 4 + h) := cl.io.hartSleep.get(h)
      }
      io.debug.foreach { dbg =>
        for h <- 0 until localHarts do
          cl.io.debug.get(h).haltReq := dbg(c * 4 + h).haltReq
          cl.io.debug.get(h).resetHaltCause.foreach(_ := dbg(c * 4 + h).resetHaltCause.get)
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
            nodeId = rnfNodeIdVal,
            defaultHomeNodeId = hnfId,
            linkPhysicalAddressBits = parameter.physicalAddressBits,
            linkTxnIdBits = lp.txnIdBits,
            linkNodeIdBits = lp.nodeIdBits,
            axiNonSecure = parameter.axiNonSecure,
            enableFormalLayers = false,
            moduleNameOverride = s"DitDahA1ChiRnf_n$rnfNodeIdVal"
          )
        )
      rnf.io.clock.clock := io.clock
      rnf.io.reset.reset := io.reset
      rnf.io.linkEnable := true.B
      rnf.io.syscoReqIn.foreach(_ := io.syscoReq.get)
      rnf.io.cluster :<>= cl.io.link.get
      (cl, rnf)

    // -------------------------------------------------------------------------
    // Mode 1: ExposeRnf - Direct Cluster RN-F IP Export (skip internal ICN/HN-F/SN-F)
    // -------------------------------------------------------------------------
    if parameter.isExternalChiRnf then
      val (cl, rnf) = wireClusterAndRnf(
        c = 0,
        clusterIdVal = parameter.externalChiNodeId,
        rnfNodeIdVal = parameter.externalChiNodeId,
        platBridgeOpt = None
      )
      io.extChiRnf.get :<>= rnf.io.chi
      io.status :<= cl.io.status
      io.sstcWake.foreach(_ := cl.io.sstcWake.get)
      io.criticalErr.foreach(_ := cl.io.criticalErr.get)
      io.l2FlushDone.foreach(_ := cl.io.l2FlushDone.get)
      io.syscoAck.foreach(_ := rnf.io.syscoAckOut.get)
      io.localWake := false.B
      io.fabricIdle := cl.io.fabricIdle.getOrElse(cl.io.activeMshrs === 0.U(5)) & rnf.io.idle
      io.diagParity := rnf.io.diagParity ^ rnf.io.txLinkState.asBits.xorR ^ rnf.io.rxLinkState.asBits.xorR ^ rnf.io.rxLinkActive
    else
      // -----------------------------------------------------------------------
      // Modes None / ExposeCoherentPeer / ExposeSnf - Internal ICN + HN-F
      // -----------------------------------------------------------------------
      val extPeerRnf = parameter.isExternalChiPeer && parameter.externalChiPeerRnf
      val extPeerRni = parameter.isExternalChiPeer && parameter.externalChiPeerRni
      val rnfIds = (0 until nClusters).toVector ++ Option.when(extPeerRnf)(parameter.externalChiPeerRnfNodeId)
      val rniIds = Option.when(parameter.enableCoherentDmaPort)(8).toVector ++
        Option.when(extPeerRni)(parameter.externalChiPeerRniNodeId)

      // 1. Optional Platform AXI router + SN-F Bridge (skipped when ExposeSnf)
      val platAndSnfOpt = Option.when(!parameter.isExternalChiSnf) {
        val platBridge = DitDahA1AxiPlatformBridge.instantiate(parameter)
        platBridge.io.clock := io.clock
        platBridge.io.clkAlwaysOn.foreach(_ := io.clkAlwaysOn.get)
        platBridge.io.reset := io.reset
        platBridge.io.timeTick.foreach(_ := io.timeTick.get)
        io.axi.foreach(_ :<>= platBridge.io.axi.get)
        io.axi5.foreach(_ :<>= platBridge.io.axi5.get)
        io.mmioAxi.foreach(_ :<>= platBridge.io.mmioAxi.get)
        io.debugMemory.foreach(_ :<>= platBridge.io.debugMemory.get)
        io.debugHart.foreach(_ := platBridge.io.debugHart.get)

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
            enableAxi5 = parameter.externalAxi5,
            enableAxi5Atomic = parameter.effectiveAxi5Atomic,
            enableAxi5Wakeup = parameter.effectiveAxi5Wakeup,
            enableAxi5Poison = parameter.effectiveAxi5Poison,
            enableFormalLayers = false
          )
        )
        snf.io.clock.clock := io.clock
        snf.io.reset.reset := io.reset
        snf.io.txEnable := true.B
        if parameter.externalAxi5 then platBridge.io.upAxi5.get :<>= snf.io.axi5.get
        else platBridge.io.upAxi.get :<>= snf.io.axi.get
        (platBridge, snf)
      }

      // 2. Directory Home Node (HN-F) with True DCT + True DMT + Non-Blocking PoC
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

      // 3. Configurable Crossbar / Ring CHI-E Interconnect (ICN)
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

      // Connect ICN SN-F port either to internal SN-F bridge or top-level extChiSnf
      platAndSnfOpt match
        case Some((_, snf)) => snf.io.chi :<>= icn.io.snf0
        case None           => io.extChiSnf.get :<>= icn.io.snf0

      // 4. Optional Internal RN-I IO-Coherent DMA Bridge & Optional External Peer RN-I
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
      io.extChiPeerRni.foreach { peerRni =>
        if parameter.enableCoherentDmaPort then icn.io.rni1.get :<>= peerRni
        else icn.io.rni0.get :<>= peerRni
      }

      // 5. Internal Clusters (1..4) + Dedicated Per-Cluster CHI-E RN-F Endpoints + Optional External Peer RN-F
      val icnRnfPorts = Seq(icn.io.rnf0) ++ icn.io.rnf1 ++ icn.io.rnf2 ++ icn.io.rnf3
      val clusterPairs = Seq.tabulate(nClusters) { c =>
        val (cl, rnf) = wireClusterAndRnf(c, c, rnfIds(c), platAndSnfOpt.map(_._1))
        icnRnfPorts(c) :<>= rnf.io.chi
        (cl, rnf)
      }
      io.extChiPeerRnf.foreach(icnRnfPorts(nClusters) :<>= _)

      val clusters = clusterPairs.map(_._1)
      val rnfs = clusterPairs.map(_._2)

      io.status.trap := clusters.map[Referable[Bool]](_.io.status.trap).reduce(_ | _)
      io.status.busy := clusters.map[Referable[Bool]](_.io.status.busy).reduce(_ | _)
      io.status.sleep := clusters.map[Referable[Bool]](_.io.status.sleep).reduce(_ & _)
      io.sstcWake.foreach(_ := clusters.map[Referable[Bool]](_.io.sstcWake.get).reduce(_ | _))
      io.criticalErr.foreach(_ := clusters.map[Referable[Bool]](_.io.criticalErr.get).reduce(_ | _))
      io.l2FlushDone.foreach(_ := clusters.map[Referable[Bool]](_.io.l2FlushDone.get).reduce(_ & _))
      io.syscoAck.foreach { ack =>
        val allConn = rnfs.map[Referable[Bool]](_.io.syscoAckOut.get).reduce(_ & _)
        val anyConn = rnfs.map[Referable[Bool]](_.io.syscoAckOut.get).reduce(_ | _)
        ack := io.syscoReq.get.?(allConn, anyConn)
      }

      val localWake: Referable[Bool] = platAndSnfOpt.map(_._1).flatMap(_.io.localInterrupts).map { li =>
        (0 until parameter.hartCount).map[Referable[Bool]](h => li(h).software | li(h).timer).reduce(_ | _)
      }.getOrElse(false.B) | platAndSnfOpt.map(_._1).flatMap(_.io.setSupervisorSoftware).map { ss =>
        (0 until parameter.hartCount).map[Referable[Bool]](h => ss(h)).reduce(_ | _)
      }.getOrElse(false.B)
      io.localWake := localWake

      val clustersIdle = clusters.map[Referable[Bool]](cl => cl.io.fabricIdle.getOrElse(cl.io.activeMshrs === 0.U(5))).reduce(_ & _)
      val rnfsIdle = rnfs.map[Referable[Bool]](_.io.idle).reduce(_ & _)
      val snfAndPlatIdle: Referable[Bool] = platAndSnfOpt.map { case (pb, snf) => snf.io.idle & pb.io.idle }.getOrElse(true.B)
      io.fabricIdle := clustersIdle & rnfsIdle & hnf.io.idle.get & icn.io.idle.get &
        snfAndPlatIdle & rniOpt.map(_.io.idle).getOrElse(true.B)

      val rnfDiag = rnfs.map[Referable[Bool]](r =>
        r.io.diagParity ^ r.io.txLinkState.asBits.xorR ^ r.io.rxLinkState.asBits.xorR ^ r.io.rxLinkActive
      ).reduce(_ ^ _)
      io.diagParity := rnfDiag ^ icn.io.status.tick ^ hnf.io.status.tick
      val _ = rniOpt
