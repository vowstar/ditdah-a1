// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1PowerCtrlIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val qchannel = Aligned(new QChannelPort)
  val allHartsSleep = Flipped(Bool())
  val fabricIdle = Flipped(Bool())
  val wakePending = Flipped(Bool())
  val needL2Flush = Flipped(Bool())
  val dftClockBypass = Flipped(Bool())
  val syscoReq = Option.when(parameter.enableChiSysco)(Aligned(Bool()))
  val syscoAck = Option.when(parameter.enableChiSysco)(Flipped(Bool()))

/** Four-phase low-power Q-Channel controller with quiesce, L2 flush, optional CHI SYSCOREQ/SYSCOACK,
  * deny, and accept states.
  *
  * State encoding:
  * - 0: Q_STOPPED      (qacceptn=0, qdeny=0, clockGateEn=!dftClockBypass, syscoReq=0)
  * - 1: Q_RUN          (qacceptn=1, qdeny=0, syscoReq=1)
  * - 2: Q_REQUEST      (qacceptn=1, qdeny=0, quiesceReq=1, syscoReq=1)
  * - 3: Q_FLUSH        (qacceptn=1, qdeny=0, quiesceReq=1, l2FlushReq=1, syscoReq=1)
  * - 4: Q_DENIED       (qacceptn=1, qdeny=1, syscoReq=1)
  * - 5: Q_SYSCO_DISCON (qacceptn=1, qdeny=0, quiesceReq=1, syscoReq=0)
  * - 6: Q_SYSCO_CONN   (qacceptn=!fromStop, qdeny=0, quiesceReq=fromStop, syscoReq=1)
  */
@generator
object DitDahA1PowerCtrl extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1PowerCtrlIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1PowerCtrl"

  val QStopped = 0
  val QRun = 1
  val QRequest = 2
  val QFlush = 3
  val QDenied = 4
  val QSyscoDisconn = 5
  val QSyscoConn = 6

  /** Track outstanding AXI4 read and write transactions to report exact bus idleness. */
  def axiIdle(axi: Referable[AxiBundle])(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Referable[Bool] =
    val wInBurst = RegInit(false.B)
    val overflow = RegInit(false.B)
    val arFire = axi.ar.valid & axi.ar.ready
    val rDone = axi.r.valid & axi.r.ready & axi.r.bits.last
    val awFire = axi.aw.valid & axi.aw.ready
    val wFire = axi.w.valid & axi.w.ready
    val bDone = axi.b.valid & axi.b.ready
    when(wFire) { wInBurst := !axi.w.bits.last }
    // Count the first W beat independently of AW, including a stalled partial burst.
    def drained(start: Referable[Bool], done: Referable[Bool]): Referable[Bool] =
      val count = RegInit(0.U(6))
      when(start & !done) {
        when(count === 63.U(6)) { overflow := true.B }
          .otherwise { count := (count + 1.U(6)).asBits.bits(5, 0).asUInt }
      }
      when(!start & done & (count =/= 0.U(6))) { count := (count - 1.U(6)).asBits.bits(5, 0).asUInt }
      count === 0.U(6)
    val readsIdle = drained(arFire, rDone)
    val addressesIdle = drained(awFire, bDone)
    val dataIdle = drained(wFire & !wInBurst, bDone)
    readsIdle & addressesIdle & dataIdle & !wInBurst & !overflow &
      !axi.ar.valid & !axi.aw.valid & !axi.w.valid & !axi.r.valid & !axi.b.valid

  /** Track outstanding AXI5 read, write, and atomic-read transactions for bus idleness. */
  def axi5Idle(axi: Referable[Axi5Bundle])(using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): Referable[Bool] =
    val wInBurst = RegInit(false.B)
    val overflow = RegInit(false.B)
    val arFire = axi.ar.valid & axi.ar.ready
    val rDone = axi.r.valid & axi.r.ready & axi.r.bits.last
    val awFire = axi.aw.valid & axi.aw.ready
    val awExpectsR = axi.aw.bits.atop.map(a => a.asBits.bit(5)).getOrElse(false.B)
    val awRFire = awFire & awExpectsR
    val wFire = axi.w.valid & axi.w.ready
    val bDone = axi.b.valid & axi.b.ready
    when(wFire) { wInBurst := !axi.w.bits.last }
    val rdCount = RegInit(0.U(6))
    val rdAdd = (arFire & awRFire).?(2.U(6), (arFire | awRFire).?(1.U(6), 0.U(6)))
    val rdSub = rDone.?(1.U(6), 0.U(6))
    val rdWouldOverflow = ((rdAdd === 2.U(6)) & !rDone & (rdCount >= 62.U(6))) |
      ((rdAdd === 1.U(6)) & !rDone & (rdCount === 63.U(6))) |
      ((rdAdd === 2.U(6)) & rDone & (rdCount === 63.U(6)))
    val rdWouldUnderflow = (rdAdd === 0.U(6)) & rDone & (rdCount === 0.U(6))
    when(rdWouldOverflow) {
      overflow := true.B
    }.otherwise {
      when(!rdWouldUnderflow) {
        rdCount := (rdCount + rdAdd - rdSub).asBits.bits(5, 0).asUInt
      }
    }
    def drained(start: Referable[Bool], done: Referable[Bool]): Referable[Bool] =
      val count = RegInit(0.U(6))
      when(start & !done) {
        when(count === 63.U(6)) { overflow := true.B }
          .otherwise { count := (count + 1.U(6)).asBits.bits(5, 0).asUInt }
      }
      when(!start & done & (count =/= 0.U(6))) { count := (count - 1.U(6)).asBits.bits(5, 0).asUInt }
      count === 0.U(6)
    val readsIdle = rdCount === 0.U(6)
    val addressesIdle = drained(awFire, bDone)
    val dataIdle = drained(wFire & !wInBurst, bDone)
    val wakeIdle = axi.awakeup.map(!_).getOrElse(true.B)
    readsIdle & addressesIdle & dataIdle & !wInBurst & !overflow & wakeIdle &
      !axi.ar.valid & !axi.aw.valid & !axi.w.valid & !axi.r.valid & !axi.b.valid

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1PowerCtrlIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val state = RegInit((if parameter.enableChiSysco then QSyscoConn else QRun).U(3))
    val syscoConnFromStop = Option.when(parameter.enableChiSysco)(RegInit(false.B))
    val canStop = io.allHartsSleep & io.fabricIdle & !io.wakePending
    val hartsSleepNoWake = io.allHartsSleep & !io.wakePending
    val qreqn = io.qchannel.qreqn
    val nextAfterFlush = (if parameter.enableChiSysco then QSyscoDisconn else QStopped).U(3)

    when(state === QRun.U(3)) {
      when(!qreqn) { state := QRequest.U(3) }
    }
    when(state === QRequest.U(3)) {
      when(qreqn) {
        state := QRun.U(3)
      }.otherwise {
        when(canStop) {
          state := io.needL2Flush.?(QFlush.U(3), nextAfterFlush)
        }.otherwise {
          state := QDenied.U(3)
        }
      }
    }
    when(state === QFlush.U(3)) {
      when(qreqn) {
        state := QRun.U(3)
      }.otherwise {
        when(!hartsSleepNoWake) {
          state := QDenied.U(3)
        }.otherwise {
          when(io.qchannel.l2FlushDone & canStop) { state := nextAfterFlush }
        }
      }
    }
    if parameter.enableChiSysco then
      val syscoAck = io.syscoAck.get
      val fromStop = syscoConnFromStop.get
      when(state === QSyscoDisconn.U(3)) {
        when(!syscoAck) {
          when(!qreqn & canStop) {
            state := QStopped.U(3)
          }.otherwise {
            fromStop := false.B
            state := QSyscoConn.U(3)
          }
        }
      }
      when(state === QSyscoConn.U(3)) {
        when(syscoAck) {
          fromStop := false.B
          state := QRun.U(3)
        }
      }
    when(state === QStopped.U(3)) {
      when(qreqn) {
        if parameter.enableChiSysco then
          syscoConnFromStop.get := true.B
          state := QSyscoConn.U(3)
        else
          state := QRun.U(3)
      }
    }
    when(state === QDenied.U(3)) {
      when(qreqn) { state := QRun.U(3) }
    }

    val isStopped = state === QStopped.U(3)
    val isRequest = state === QRequest.U(3)
    val isFlush = state === QFlush.U(3)
    val isDenied = state === QDenied.U(3)
    val isSyscoDisconn: Referable[Bool] = if parameter.enableChiSysco then state === QSyscoDisconn.U(3) else false.B
    val isSyscoConn: Referable[Bool] = if parameter.enableChiSysco then state === QSyscoConn.U(3) else false.B
    val holdAcceptLow = isStopped | (isSyscoConn & syscoConnFromStop.getOrElse(false.B))

    io.qchannel.qacceptn := !holdAcceptLow
    io.qchannel.qdeny := isDenied
    io.qchannel.qactive := !canStop | isFlush | isSyscoConn
    io.qchannel.l2FlushReq := isFlush
    io.qchannel.quiesceReq := isRequest | isFlush | isSyscoDisconn | holdAcceptLow
    io.qchannel.clockGateEn := isStopped & !io.dftClockBypass
    io.syscoReq.foreach(_ := !isStopped & !isSyscoDisconn)

    DitDahA1RasFormal.powerCtrl(parameter, io, state, canStop)

class DitDahA1HartResetFenceIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val hartResetReq = Flipped(Bool())
  val coreResetOut = Aligned(Bool())
  val upInst = Flipped(new MemoryPort(parameter))
  val downInst = Aligned(new MemoryPort(parameter))
  val upData = Flipped(new MemoryPort(parameter))
  val downData = Aligned(new MemoryPort(parameter))
  val upWide = Option.when(parameter.hasNativeVectorMemory)(Flipped(new VectorWideMemPort(parameter)))
  val downWide = Option.when(parameter.hasNativeVectorMemory)(Aligned(new VectorWideMemPort(parameter)))

/** Per-hart reset drain/fence shim preserving Decoupled request stability and sinking
  * all pre-reset downstream responses before releasing the hart from synchronous reset.
  *
  * FSM states:
  * - 0: RUN        - normal pass-through
  * - 1: WAIT_STALL - finish stalled headers and all write beats owed to the fabric
  * - 2: DRAIN      - assert coreResetOut, block all downstream requests, force down.response.ready=1
  *                   to sink pre-reset responses until !hartResetReq and all inflight counts == 0
  */
@generator
object DitDahA1HartResetFence extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1HartResetFenceIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1HartResetFence"

  val FRun = 0
  val FWaitStall = 1
  val FDrain = 2

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1HartResetFenceIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val state = RegInit(FRun.U(2))
    val instInflight = RegInit(0.U(4))
    val dataInflight = RegInit(0.U(4))
    val wideInflight = Option.when(parameter.hasNativeVectorMemory)(RegInit(0.U(4)))
    val instStalled = RegInit(false.B)
    val dataStalled = RegInit(false.B)
    val wideStalled = Option.when(parameter.hasNativeVectorMemory)(RegInit(false.B))
    val wideWriteBeatsLeft = io.downWide.flatMap(_.writeBeat).map(_ => RegInit(0.U(3)))
    val wideWritePending = wideWriteBeatsLeft.map(_ =/= 0.U(3)).getOrElse(false.B)

    val anyStalled = instStalled | dataStalled | wideStalled.getOrElse(false.B)
    val inRun = state === FRun.U(2)
    val inWaitStall = state === FWaitStall.U(2)
    val inDrain = state === FDrain.U(2)

    // Enter drain immediately when hartResetReq asserts with no stalled downstream request
    // (including boot-time hartResetReq=1 right after global reset deasserts).
    val enterDrainNow = inRun & io.hartResetReq & !anyStalled & !wideWritePending
    val coreInReset = inDrain | enterDrainNow
    val wantFence = !inRun | io.hartResetReq

    def allowHeader(inflight: Reg[UInt], stalled: Reg[Bool], done: Referable[Bool]): Referable[Bool] =
      ((inRun & !io.hartResetReq) | (wantFence & !coreInReset & stalled)) & ((inflight =/= 15.U(4)) | done)

    def account(inflight: Reg[UInt], issued: Referable[Bool], done: Referable[Bool]): Unit =
      when(issued & !done) { inflight := (inflight + 1.U(4)).asBits.bits(3, 0).asUInt }
      when(!issued & done & (inflight =/= 0.U(4))) { inflight := (inflight - 1.U(4)).asBits.bits(3, 0).asUInt }

    def wireMemPort(
      up: Referable[MemoryPort],
      down: Referable[MemoryPort],
      inflight: Reg[UInt],
      stalled: Reg[Bool]
    ): Unit =
      val respDone = down.response.valid & down.response.ready & down.response.bits.last
      val allowReq = allowHeader(inflight, stalled, respDone)
      down.request.valid := allowReq & up.request.valid
      down.request.bits :<= up.request.bits
      up.request.ready := allowReq & down.request.ready

      up.response.valid := !coreInReset & down.response.valid
      up.response.bits :<= down.response.bits
      down.response.ready := coreInReset | up.response.ready

      stalled := down.request.valid & !down.request.ready
      account(inflight, down.request.valid & down.request.ready, respDone)

    wireMemPort(io.upInst, io.downInst, instInflight, instStalled)
    wireMemPort(io.upData, io.downData, dataInflight, dataStalled)

    val nextWideWritePending = Wire(Bool())
    nextWideWritePending := false.B
    if parameter.hasNativeVectorMemory then
      val up = io.upWide.get
      val down = io.downWide.get
      val inf = wideInflight.get
      val st = wideStalled.get
      val respDone = down.response.valid & down.response.ready & down.response.bits.last.getOrElse(true.B)
      val allowReq = !wideWritePending & allowHeader(inf, st, respDone)
      down.request.valid := allowReq & up.request.valid
      down.request.bits :<= up.request.bits
      up.request.ready := allowReq & down.request.ready
      val reqFire = down.request.valid & down.request.ready
      down.writeBeat.foreach { db =>
        val ub = up.writeBeat.get
        val left = wideWriteBeatsLeft.get
        val len = down.request.bits.writeLen.get
        val start = reqFire & down.request.bits.write & (len =/= 0.U(3))
        val allowBeat = !coreInReset & wideWritePending
        db.valid := allowBeat & ub.valid
        db.bits := ub.bits
        ub.ready := allowBeat & db.ready
        val beatFire = db.valid & db.ready
        when(start) { left := len }
        when(beatFire) { left := (left - 1.U(3)).asBits.bits(2, 0).asUInt }
        nextWideWritePending := start | (wideWritePending & !(beatFire & (left === 1.U(3))))
      }
      up.response.valid := !coreInReset & down.response.valid
      up.response.bits :<= down.response.bits
      down.response.ready := coreInReset | up.response.ready
      st := down.request.valid & !down.request.ready
      account(inf, reqFire, respDone)

    val nextInstStalled = io.downInst.request.valid & !io.downInst.request.ready
    val nextDataStalled = io.downData.request.valid & !io.downData.request.ready
    val nextWideStalled = io.downWide.map(w => w.request.valid & !w.request.ready).getOrElse(false.B)
    val nextAnyStalled = nextInstStalled | nextDataStalled | nextWideStalled | nextWideWritePending
    val allDrained = (instInflight === 0.U(4)) & (dataInflight === 0.U(4)) & wideInflight.map(_ === 0.U(4)).getOrElse(true.B)

    when(inRun) {
      when(io.hartResetReq) {
        state := nextAnyStalled.?(FWaitStall.U(2), FDrain.U(2))
      }
    }
    when(inWaitStall) {
      when(!nextAnyStalled) {
        state := FDrain.U(2)
      }
    }
    when(inDrain) {
      when(!io.hartResetReq & allDrained) {
        state := FRun.U(2)
      }
    }

    io.coreResetOut := coreInReset

    DitDahA1RasFormal.hartResetFence(
      parameter, io, state, instInflight, dataInflight, wideInflight, wideWriteBeatsLeft
    )
