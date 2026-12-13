// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1WriteCombinerIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val maintenance = Option.when(parameter.enableZicbom)(Flipped(new Decoupled(UInt(64))))
  val maintenanceOut = Option.when(parameter.enableZicbom && parameter.l2CacheBytes != 0)(Aligned(new Decoupled(UInt(64))))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val upstream = Flipped(new AxiBundle(parameter.axiParameter))
  val downstream = Aligned(new AxiBundle(parameter.axiParameter))
  val idle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))

/** 64B cache-line AXI4 write-combining buffer.
  *
  * Coalesces consecutive modifiable, non-exclusive, single-beat writes to the
  * same 64B line into a single 64B INCR burst write (AWLEN = 64/axiBytes - 1).
  * Flushes atomically before any read, atomic, non-modifiable write, line
  * change, full-line fill, idle timeout, or 32 combined writes.
  */
@generator
object DitDahA1WriteCombiner extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1WriteCombinerIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1WriteCombiner"

  private def mergeWord(oldWord: Referable[UInt], newWord: Referable[UInt], strb: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    (0 until 8).reverse.map { b =>
      val nb = newWord.asBits.bits(b * 8 + 7, b * 8)
      val ob = oldWord.asBits.bits(b * 8 + 7, b * 8)
      strb.asBits.bit(b).?(nb, ob)
    }.reduce(_ ## _).asUInt

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1WriteCombinerIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val up = io.upstream
    val down = io.downstream
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiWords = axiBits / 64
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val axiLineBeats = 64 / axiBytes
    val lineAddrBits = parameter.physicalAddressBits - 6

    // States:
    //  0 = IDLE
    //  1 = SEND_COMB_B    (acknowledge coalesced upstream write)
    //  2 = FLUSH_AW_W     (emit 64B INCR burst on downstream AW/W)
    //  3 = FLUSH_WAIT_B   (wait downstream B for flushed 64B burst)
    //  4 = PASS_WR        (pass-through non-combinable / burst write)
    //  5 = PASS_RD        (pass-through read until RLAST)
    //  6 = WAIT_COMB_W    (wait upstream W beat for combinable write)
    val state = RegInit(0.U(3))
    val bufValid = RegInit(false.B)
    io.idle.foreach(_ := !bufValid & (state === 0.U(3)))
    val bufBase = RegInit(0.U(lineAddrBits))
    val bufId = RegInit(0.U(parameter.axiIdBits))
    val bufCache = RegInit(0.U(4))
    val bufProt = RegInit(0.U(3))
    val bufQos = RegInit(0.U(4))
    val bufRegion = Option.when(parameter.axiParameter.regionBits > 0)(RegInit(0.U(parameter.axiParameter.regionBits)))
    val bufData = Seq.fill(8)(RegInit(0.U(64)))
    val bufStrb = Seq.fill(8)(RegInit(0.U(8)))
    val idleCnt = RegInit(0.U(5))
    val mergeCount = RegInit(0.U(6))
    val mergeLimit = mergeCount === 32.U(6)

    val curAw = Reg(new AxiAddress(parameter.axiParameter))
    val flushAwDone = RegInit(false.B)
    val flushWDone = RegInit(false.B)
    val flushBeat = RegInit(0.U(4))
    val passAwDone = RegInit(false.B)
    val passWDone = RegInit(false.B)
    val passWaitB = RegInit(false.B)
    val pendingErr = RegInit(false.B)
    val pendingErrResp = RegInit(0.U(2))

    val awIn = up.aw.bits
    val awInBase = awIn.addr.asBits.bits(parameter.physicalAddressBits - 1, 6).asUInt
    val inCombinable = (awIn.len === 0.U(8)) & (awIn.burst === 1.U(2)) & !awIn.lock &
      awIn.cache.asBits.bit(0) & awIn.cache.asBits.bit(1) & (awIn.size <= 3.U(3))
    val regionMatch = bufRegion.zip(awIn.region).map { case (br, ar) => ar === br }.getOrElse(true.B)
    val inSameLine = bufValid & (awInBase === bufBase) & (awIn.prot === bufProt) & (awIn.cache === bufCache) & regionMatch
    val canCombineIn = inCombinable & (!bufValid | (inSameLine & !mergeLimit))
    val allFull = bufStrb.map(_ === 255.U(8)).reduce(_ & _)

    val maintValid = io.maintenance.map(_.valid).getOrElse(false.B)
    val arPassLock = RegInit(false.B)
    val maintNeedFlush = (state === 0.U(3)) & maintValid & bufValid & !arPassLock
    val idleFlush = (state === 0.U(3)) & bufValid & (idleCnt === 31.U(5)) & !up.aw.valid & !up.ar.valid & !maintValid & !arPassLock
    val arNeedFlush = (state === 0.U(3)) & !maintValid & up.ar.valid & bufValid & !arPassLock
    val awNeedFlush = (state === 0.U(3)) & !maintValid & !up.ar.valid & up.aw.valid & bufValid & !canCombineIn & !arPassLock
    val startFlush = maintNeedFlush | idleFlush | arNeedFlush | awNeedFlush

    io.maintenance.foreach { mIn =>
      val canForward = (state === 0.U(3)) & !bufValid & !arPassLock
      io.maintenanceOut match
        case Some(mOut) =>
          mOut.valid := mIn.valid & canForward
          mOut.bits := mIn.bits
          mIn.ready := canForward & mOut.ready
        case None =>
          mIn.ready := canForward
    }

    // Upstream AR -> direct pass-through only when buffer is clean (stall-locked against maintenance!)
    val passArNow = (state === 0.U(3)) & !bufValid & (arPassLock | !maintValid) & up.ar.valid
    down.ar.valid := passArNow
    down.ar.bits :<= up.ar.bits
    up.ar.ready := (state === 0.U(3)) & !bufValid & (arPassLock | !maintValid) & down.ar.ready
    when(passArNow) { arPassLock := !down.ar.ready }.otherwise { arPassLock := false.B }

    // Upstream R <- direct pass-through in PASS_RD
    up.r.valid := (state === 5.U(3)) & down.r.valid
    up.r.bits :<= down.r.bits
    down.r.ready := (state === 5.U(3)) & up.r.ready

    // Upstream AW: accept combinable write immediately, or pass-through when buffer is clean
    val acceptCombAw = (state === 0.U(3)) & !arPassLock & !maintValid & !up.ar.valid & up.aw.valid & canCombineIn
    val startPassWr = (state === 0.U(3)) & !arPassLock & !maintValid & !up.ar.valid & up.aw.valid & !bufValid & !inCombinable
    up.aw.ready := acceptCombAw | startPassWr

    // Upstream W: accept simultaneously with combinable AW, in WAIT_COMB_W, or in PASS_WR
    val acceptCombWNow = acceptCombAw & up.w.valid
    val acceptCombWLate = (state === 6.U(3)) & up.w.valid
    up.w.ready := acceptCombAw | (state === 6.U(3)) | ((state === 4.U(3)) & !passWDone & down.w.ready)

    // Downstream AW / W: either 64B flush burst (state 2) or pass-through write (state 4)
    val flushAwValid = (state === 2.U(3)) & !flushAwDone
    val flushWValid = (state === 2.U(3)) & !flushWDone
    val passAwValid = (state === 4.U(3)) & !passAwDone
    val passWValid = (state === 4.U(3)) & !passWDone & up.w.valid

    down.aw.valid := flushAwValid | passAwValid
    down.aw.bits :<= curAw
    when(flushAwValid) {
      down.aw.bits.addr := (bufBase.asBits ## 0.B(6)).asUInt
      down.aw.bits.id := bufId
      down.aw.bits.len := (axiLineBeats - 1).U(8)
      down.aw.bits.size := axiSizeLog.U(3)
      down.aw.bits.burst := 1.U(2)
      down.aw.bits.lock := false.B
      down.aw.bits.cache := bufCache
      down.aw.bits.prot := bufProt
      down.aw.bits.qos := bufQos
      for (dr <- down.aw.bits.region; br <- bufRegion) do dr := br
    }

    val flushBeatData = Wire(UInt(axiBits))
    val flushBeatStrb = Wire(UInt(axiBytes))
    flushBeatData := (0 until axiWords).reverse.map(w => bufData(w).asBits).reduce(_ ## _).asUInt
    flushBeatStrb := (0 until axiWords).reverse.map(w => bufStrb(w).asBits).reduce(_ ## _).asUInt
    for b <- 1 until axiLineBeats do
      when(flushBeat === b.U(4)) {
        flushBeatData := (0 until axiWords).reverse.map(w => bufData(b * axiWords + w).asBits).reduce(_ ## _).asUInt
        flushBeatStrb := (0 until axiWords).reverse.map(w => bufStrb(b * axiWords + w).asBits).reduce(_ ## _).asUInt
      }

    down.w.valid := flushWValid | passWValid
    down.w.bits :<= up.w.bits
    when(flushWValid) {
      down.w.bits.data := flushBeatData
      down.w.bits.strb := flushBeatStrb
      down.w.bits.last := flushBeat === (axiLineBeats - 1).U(4)
    }

    // Upstream B / Downstream B
    up.b.valid := (state === 1.U(3)) | ((state === 4.U(3)) & passWaitB & down.b.valid)
    up.b.bits :<= down.b.bits
    when(state === 1.U(3)) {
      up.b.bits.id := curAw.id
      up.b.bits.resp := pendingErr.?(pendingErrResp, 0.U(2))
    }
    when((state === 4.U(3)) & pendingErr & (down.b.bits.resp === 0.U(2))) {
      up.b.bits.resp := pendingErrResp
    }
    down.b.ready := (state === 3.U(3)) | ((state === 4.U(3)) & passWaitB & up.b.ready)

    // Helper: merge one incoming AXI beat into the 64B line buffer at exact address slice
    def mergeIntoBuffer(awAddr: Referable[UInt], wData: Referable[UInt], wStrb: Referable[UInt])(using Block): Unit =
      val sliceIdx = if axiLineBeats == 1 then 0.U(1) else awAddr.asBits.bits(5, axiSizeLog).asUInt
      for b <- 0 until axiLineBeats do
        val hitSlice = if axiLineBeats == 1 then true.B else sliceIdx === b.U(6 - axiSizeLog)
        when(hitSlice) {
          for w <- 0 until axiWords do
            val slot = b * axiWords + w
            val wd = wData.asBits.bits(w * 64 + 63, w * 64).asUInt
            val ws = wStrb.asBits.bits(w * 8 + 7, w * 8).asUInt
            bufData(slot) := mergeWord(bufData(slot), wd, ws)
            bufStrb(slot) := (bufStrb(slot).asBits | ws.asBits).asUInt
        }

    when((acceptCombWNow | acceptCombWLate) & !mergeLimit) {
      mergeCount := (mergeCount + 1.U(6)).asBits.bits(5, 0).asUInt
    }

    when((state === 0.U(3)) & bufValid & !up.aw.valid & !up.ar.valid) {
      when(idleCnt =/= 31.U(5)) { idleCnt := (idleCnt + 1.U(5)).asBits.bits(4, 0).asUInt }
    }.otherwise {
      idleCnt := 0.U(5)
    }

    // State transitions
    when(passArNow & down.ar.ready) {
      state := 5.U(3)
    }
    when((state === 5.U(3)) & down.r.valid & up.r.ready & down.r.bits.last) {
      state := 0.U(3)
    }

    when(startFlush) {
      flushAwDone := false.B
      flushWDone := false.B
      flushBeat := 0.U(4)
      state := 2.U(3)
    }

    when(acceptCombAw) {
      curAw :<= awIn
      when(!bufValid) {
        bufValid := true.B
        bufBase := awInBase
        bufId := awIn.id
        bufCache := awIn.cache
        bufProt := awIn.prot
        bufQos := awIn.qos
        for (br <- bufRegion; ar <- awIn.region) do br := ar
        for s <- 0 until 8 do { bufData(s) := 0.U(64); bufStrb(s) := 0.U(8) }
      }
      when(up.w.valid) {
        // Note: if !bufValid, old bufData/bufStrb are 0; handle both fresh and existing buffer cleanly
        val sliceIdx = if axiLineBeats == 1 then 0.U(1) else awIn.addr.asBits.bits(5, axiSizeLog).asUInt
        for b <- 0 until axiLineBeats do
          val hitSlice = if axiLineBeats == 1 then true.B else sliceIdx === b.U(6 - axiSizeLog)
          when(hitSlice) {
            for w <- 0 until axiWords do
              val slot = b * axiWords + w
              val wd = up.w.bits.data.asBits.bits(w * 64 + 63, w * 64).asUInt
              val ws = up.w.bits.strb.asBits.bits(w * 8 + 7, w * 8).asUInt
              val prevD = bufValid.?(bufData(slot), 0.U(64))
              val prevS = bufValid.?(bufStrb(slot), 0.U(8))
              bufData(slot) := mergeWord(prevD, wd, ws)
              bufStrb(slot) := (prevS.asBits | ws.asBits).asUInt
          }
        state := 1.U(3)
      }.otherwise {
        state := 6.U(3)
      }
    }

    when(acceptCombWLate) {
      mergeIntoBuffer(curAw.addr, up.w.bits.data, up.w.bits.strb)
      state := 1.U(3)
    }

    when((state === 1.U(3)) & up.b.ready) {
      pendingErr := false.B
      when(allFull | mergeLimit) {
        flushAwDone := false.B
        flushWDone := false.B
        flushBeat := 0.U(4)
        state := 2.U(3)
      }.otherwise {
        idleCnt := 0.U(5)
        state := 0.U(3)
      }
    }

    when(state === 2.U(3)) {
      val awFire = flushAwValid & down.aw.ready
      val wFire = flushWValid & down.w.ready
      val wLastFire = wFire & down.w.bits.last
      when(awFire) { flushAwDone := true.B }
      when(wFire) {
        when(down.w.bits.last) { flushWDone := true.B }
          .otherwise { flushBeat := (flushBeat + 1.U(4)).asBits.bits(3, 0).asUInt }
      }
      when((flushAwDone | awFire) & (flushWDone | wLastFire)) {
        state := 3.U(3)
      }
    }

    when((state === 3.U(3)) & down.b.valid) {
      when(down.b.bits.resp =/= 0.U(2)) {
        pendingErr := true.B
        pendingErrResp := down.b.bits.resp
      }
      bufValid := false.B
      mergeCount := 0.U(6)
      for s <- 0 until 8 do { bufData(s) := 0.U(64); bufStrb(s) := 0.U(8) }
      idleCnt := 0.U(5)
      state := 0.U(3)
    }

    when(startPassWr) {
      curAw :<= awIn
      passAwDone := false.B
      passWDone := false.B
      passWaitB := false.B
      state := 4.U(3)
    }

    when(state === 4.U(3)) {
      val awFire = passAwValid & down.aw.ready
      val wFire = passWValid & down.w.ready
      val wLastFire = wFire & up.w.bits.last
      when(awFire) { passAwDone := true.B }
      when(wLastFire) { passWDone := true.B }
      when(!passWaitB & (passAwDone | awFire) & (passWDone | wLastFire)) {
        passWaitB := true.B
      }
      when(passWaitB & down.b.valid & up.b.ready) {
        pendingErr := false.B
        passWaitB := false.B
        state := 0.U(3)
      }
    }

    DitDahA1InterconnectFormal.writeCombiner(parameter, io, state, bufValid, bufCache, flushBeat, flushAwDone, flushWDone, passAwDone, passWDone, passWaitB)
