// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.{ClockBundle, IrqLinesBundle, ResetBundle}
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.Block
import upickle.default.ReadWriter

case class DitDahA1StressGenParameter(
  addressBits: Int = 34,
  ctrlDataBits: Int = 64,
  ctrlIdBits: Int = 2,
  dmaDataBits: Int = 64,
  dmaIdBits: Int = 2,
  numIrqs: Int = 4,
  maxOutstanding: Int = 4,
  defaultAddrBase: BigInt = BigInt("80080000", 16),
  defaultAddrMask: BigInt = BigInt("00000FFF", 16),
  defaultWeylStride: BigInt = BigInt("00000047", 16),
  enableFormalLayers: Boolean = false
) extends Parameter:
  require(addressBits >= 32 && addressBits <= 56)
  require(Set(64, 128, 256, 512).contains(ctrlDataBits))
  require(ctrlIdBits >= 1)
  require(Set(64, 128, 256, 512).contains(dmaDataBits))
  require(dmaIdBits >= 1)
  require(numIrqs >= 1 && numIrqs <= 16)
  require(maxOutstanding >= 1 && maxOutstanding <= 16)
  require(defaultAddrBase >= 0 && defaultAddrBase < (BigInt(1) << addressBits))
  require(defaultAddrMask >= 0 && defaultAddrMask < (BigInt(1) << addressBits))
  require(defaultWeylStride >= 0 && defaultWeylStride < (BigInt(1) << addressBits))

  def ctrlAxiParameter: AxiParameter = AxiParameter(addressBits, ctrlDataBits, ctrlIdBits)
  def dmaAxiParameter: AxiParameter = AxiParameter(addressBits, dmaDataBits, dmaIdBits)

object DitDahA1StressGenParameter:
  private def parseHexOrDec(v: ujson.Value): BigInt = v match
    case ujson.Str(s) if s.startsWith("0x") || s.startsWith("0X") => BigInt(s.drop(2), 16)
    case ujson.Str(s) => BigInt(s)
    case ujson.Num(n) => BigInt(n.toLong)
    case other => upickle.default.read[BigInt](other)

  given ReadWriter[DitDahA1StressGenParameter] = upickle.default.readwriter[ujson.Value].bimap(
    p => ujson.Obj(
      "addressBits" -> ujson.Num(p.addressBits),
      "ctrlDataBits" -> ujson.Num(p.ctrlDataBits),
      "ctrlIdBits" -> ujson.Num(p.ctrlIdBits),
      "dmaDataBits" -> ujson.Num(p.dmaDataBits),
      "dmaIdBits" -> ujson.Num(p.dmaIdBits),
      "numIrqs" -> ujson.Num(p.numIrqs),
      "maxOutstanding" -> ujson.Num(p.maxOutstanding),
      "defaultAddrBase" -> ujson.Str(f"0x${p.defaultAddrBase}%x"),
      "defaultAddrMask" -> ujson.Str(f"0x${p.defaultAddrMask}%x"),
      "defaultWeylStride" -> ujson.Str(f"0x${p.defaultWeylStride}%x"),
      "enableFormalLayers" -> ujson.Bool(p.enableFormalLayers)
    ),
    v =>
      val o = v.obj
      DitDahA1StressGenParameter(
        addressBits = o("addressBits").num.toInt,
        ctrlDataBits = o("ctrlDataBits").num.toInt,
        ctrlIdBits = o("ctrlIdBits").num.toInt,
        dmaDataBits = o("dmaDataBits").num.toInt,
        dmaIdBits = o("dmaIdBits").num.toInt,
        numIrqs = o("numIrqs").num.toInt,
        maxOutstanding = o("maxOutstanding").num.toInt,
        defaultAddrBase = parseHexOrDec(o("defaultAddrBase")),
        defaultAddrMask = parseHexOrDec(o("defaultAddrMask")),
        defaultWeylStride = parseHexOrDec(o("defaultWeylStride")),
        enableFormalLayers = o.get("enableFormalLayers").exists(_.bool)
      )
  )

class DitDahA1StressGenLayers(parameter: DitDahA1StressGenParameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1StressGenProbe(parameter: DitDahA1StressGenParameter)
    extends DVBundle[DitDahA1StressGenParameter, DitDahA1StressGenLayers](parameter)

class DitDahA1StressGenIO(parameter: DitDahA1StressGenParameter) extends HWBundle(parameter):
  val clock = Flipped(new ClockBundle)
  val reset = Flipped(new ResetBundle)
  val ctrl = Flipped(new AxiBundle(parameter.ctrlAxiParameter))
  val dma = Aligned(new AxiBundle(parameter.dmaAxiParameter))
  val irq = Aligned(new IrqLinesBundle(parameter.numIrqs))

/** FPGA-synthesizable coherent DMA + mathematical interrupt stress generator.
  *
  * Combines a maximal-length Galois LFSR64 (x^64+x^63+x^61+x^60+1), a Weyl
  * coprime-stride covering generator, a 32-entry full-factorial AXI4/coherence
  * corner sweep, programmable BREADY/RREADY backpressure, hardware MISR/latency
  * telemetry, and a 4-mode PLIC-legal interrupt generator.
  */
@generator
object DitDahA1StressGen
    extends Generator[DitDahA1StressGenParameter, DitDahA1StressGenLayers, DitDahA1StressGenIO, DitDahA1StressGenProbe]:
  override def moduleName(parameter: DitDahA1StressGenParameter): String = "DitDahA1StressGen"

  def architecture(parameter: DitDahA1StressGenParameter) =
    val io = summon[Interface[DitDahA1StressGenIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val addrW = parameter.addressBits
    val ctrlDataW = parameter.ctrlDataBits
    val ctrlBytes = ctrlDataW / 8
    val ctrlShift = Integer.numberOfTrailingZeros(ctrlBytes)
    val ctrlWords64 = ctrlDataW / 64
    val ctrlIdW = parameter.ctrlIdBits
    val dmaDataW = parameter.dmaDataBits
    val dmaBytes = dmaDataW / 8
    val dmaSizeLog = Integer.numberOfTrailingZeros(dmaBytes)
    val dmaWords64 = dmaDataW / 64
    val dmaIdW = parameter.dmaIdBits
    val numIrqs = parameter.numIrqs
    val maxOut = parameter.maxOutstanding
    val outW = math.max(2, 32 - Integer.numberOfLeadingZeros(maxOut)) + 1

    def addW(a: Referable[UInt], b: Referable[UInt], w: Int)(using Block): Referable[UInt] =
      (a + b).asBits.bits(w - 1, 0).asUInt
    def subW(a: Referable[UInt], b: Referable[UInt], w: Int)(using Block): Referable[UInt] =
      (a - b).asBits.bits(w - 1, 0).asUInt

    def mergeBytes64(oldVal: Referable[UInt], newVal: Referable[UInt], strb8: Referable[UInt])(using Block): Referable[UInt] =
      (0 until 8).reverse.map { b =>
        val nb = newVal.asBits.bits(b * 8 + 7, b * 8)
        val ob = oldVal.asBits.bits(b * 8 + 7, b * 8)
        strb8.asBits.bit(b).?(nb, ob)
      }.reduce(_ ## _).asUInt

    def extractWord64(data: Referable[UInt], addr: Referable[UInt])(using Block): Wire[UInt] =
      val out = Wire(UInt(64)); out := data.asBits.bits(63, 0).asUInt
      if ctrlWords64 > 1 then
        val wShift = Integer.numberOfTrailingZeros(ctrlWords64)
        val lane = addr.asBits.bits(ctrlShift - 1, 3).asUInt
        for w <- 0 until ctrlWords64 do
          when(lane === w.U(wShift)) {
            out := data.asBits.bits(64 * w + 63, 64 * w).asUInt
          }
      out

    def extractStrb8(strb: Referable[UInt], addr: Referable[UInt])(using Block): Wire[UInt] =
      val out = Wire(UInt(8)); out := strb.asBits.bits(7, 0).asUInt
      if ctrlWords64 > 1 then
        val wShift = Integer.numberOfTrailingZeros(ctrlWords64)
        val lane = addr.asBits.bits(ctrlShift - 1, 3).asUInt
        for w <- 0 until ctrlWords64 do
          when(lane === w.U(wShift)) {
            out := strb.asBits.bits(8 * w + 7, 8 * w).asUInt
          }
      out

    def placeWord64(word: Referable[UInt], addr: Referable[UInt])(using Block): Wire[UInt] =
      val out = Wire(UInt(ctrlDataW)); out := 0.U(ctrlDataW)
      if ctrlWords64 == 1 then
        out := word
      else
        val wShift = Integer.numberOfTrailingZeros(ctrlWords64)
        val lane = addr.asBits.bits(ctrlShift - 1, 3).asUInt
        for w <- 0 until ctrlWords64 do
          when(lane === w.U(wShift)) {
            val hi = ctrlDataW - 64 * (w + 1)
            val lo = 64 * w
            val placed = (hi > 0, lo > 0) match
              case (true, true)   => (0.B(hi) ## word.asBits ## 0.B(lo)).asUInt
              case (true, false)  => (0.B(hi) ## word.asBits).asUInt
              case (false, true)  => (word.asBits ## 0.B(lo)).asUInt
              case (false, false) => word
            out := placed
          }
      out

    def validLaneMask(beatAddr: Referable[UInt], sz: Referable[UInt])(using Block): Wire[UInt] =
      val fullMask = ((BigInt(1) << dmaBytes) - 1).U(dmaBytes)
      val out = Wire(UInt(dmaBytes)); out := fullMask
      val laneOff = beatAddr.asBits.bits(dmaSizeLog - 1, 0)
      for s <- 0 to dmaSizeLog do
        val nBytes = 1 << s
        val baseMask = (BigInt(1) << nBytes) - 1
        when(sz === s.U(3)) {
          if s == dmaSizeLog then
            out := fullMask
          else
            val m = Wire(UInt(dmaBytes)); m := baseMask.U(dmaBytes)
            for pos <- 0 until dmaBytes by nBytes do
              when(laneOff.bits(dmaSizeLog - 1, s) === (pos >> s).U(dmaSizeLog - s).asBits) {
                m := (baseMask << pos).U(dmaBytes)
              }
            out := m
        }
      out

    def alignOffset12(off12: Referable[UInt], sz: Referable[UInt])(using Block): Wire[UInt] =
      val out = Wire(UInt(12)); out := off12
      for s <- 1 to dmaSizeLog do
        val mask = 0xFFF & ~((1 << s) - 1)
        when(sz === s.U(3)) {
          out := (off12.asBits & mask.U(12).asBits).asUInt
        }
      out

    def maxLen4k(alignedOff12: Referable[UInt], sz: Referable[UInt])(using Block): Wire[UInt] =
      // For aligned offset, bytes_to_4k = 4096 - off12, so max legal len = ((4096 - off12) >> sz) - 1 = (~off12) >> sz.
      val inv = ~alignedOff12.asBits
      val out = Wire(UInt(8)); out := 255.U(8)
      for s <- 0 to dmaSizeLog do
        val remW = 12 - s
        when(sz === s.U(3)) {
          if remW > 8 then
            val hiNonZero = inv.bits(11, s + 8) =/= 0.B(remW - 8)
            out := hiNonZero.?(255.U(8), inv.bits(s + 7, s).asUInt)
          else if remW == 8 then
            out := inv.bits(11, s).asUInt
          else
            out := (0.B(8 - remW) ## inv.bits(11, s)).asUInt
        }
      out

    def wrapMask12(sz: Referable[UInt], len: Referable[UInt])(using Block): Wire[UInt] =
      val lenLog = (len === 1.U(8)).?(1.U(4), (len === 3.U(8)).?(2.U(4), (len === 7.U(8)).?(3.U(4), 4.U(4))))
      val wrapBits = addW((0.B(1) ## sz.asBits).asUInt, lenLog, 4)
      val m = Wire(UInt(12)); m := 1.U(12)
      for k <- 2 to math.min(11, dmaSizeLog + 4) do
        when(wrapBits === k.U(4)) { m := ((1 << k) - 1).U(12) }
      m

    def advanceBeatOff12(
      off12: Referable[UInt],
      sz: Referable[UInt],
      burst: Referable[UInt],
      wm12: Referable[UInt]
    )(using Block): Wire[UInt] =
      val step = Wire(UInt(12)); step := 1.U(12)
      for s <- 1 to dmaSizeLog do
        when(sz === s.U(3)) { step := (1 << s).U(12) }
      val aligned = alignOffset12(off12, sz)
      val inc = addW(aligned, step, 12)
      val wrapped = ((inc.asBits & wm12.asBits) | (off12.asBits & ~wm12.asBits)).asUInt
      val out = Wire(UInt(12))
      out := (burst === 2.U(2)).?(wrapped, inc)
      out

    def endBytes14(off12: Referable[UInt], len: Referable[UInt], sz: Referable[UInt])(using Block): Wire[UInt] =
      val beats9 = addW((0.B(1) ## len.asBits).asUInt, 1.U(9), 9)
      val shifted = Wire(UInt(14)); shifted := (0.B(5) ## beats9.asBits).asUInt
      for s <- 1 to dmaSizeLog do
        val hiPad = 14 - 9 - s
        val v = if hiPad > 0 then (0.B(hiPad) ## beats9.asBits ## 0.B(s)).asUInt
          else (beats9.asBits ## 0.B(s)).asBits.bits(13, 0).asUInt
        when(sz === s.U(3)) { shifted := v }
      val out = Wire(UInt(14))
      out := addW((0.B(2) ## off12.asBits).asUInt, shifted, 14)
      out

    // -------------------------------------------------------------------------
    // MMIO Control/Status Registers (0x00 .. 0x80)
    // -------------------------------------------------------------------------
    val defaultCtrl = (BigInt(1) << 20) | (BigInt(4) << 16) // enable_wrap=1, max_len_log2=4 (16 beats)
    val defaultIrqEn = (BigInt(1) << numIrqs) - 1
    val defaultIrqCfg = (BigInt(0x10) << 24) | (defaultIrqEn << 20) | (defaultIrqEn << 16) | BigInt(0x00FF)
    val defaultSeed = BigInt("D17DA4A15712E551", 16)

    val ctrlReg = RegInit(defaultCtrl.U(64))
    val addrBaseReg = RegInit(parameter.defaultAddrBase.U(64))
    val addrMaskReg = RegInit(parameter.defaultAddrMask.U(64))
    val weylStrideReg = RegInit(parameter.defaultWeylStride.U(64))
    val lfsrReg = RegInit(defaultSeed.U(64))
    val maxTxnsReg = RegInit(0.U(64))
    val irqCfgReg = RegInit(defaultIrqCfg.U(64))
    val irqPendingReg = RegInit(0.U(numIrqs))

    val statWrTxns = RegInit(0.U(64))
    val statRdTxns = RegInit(0.U(64))
    val statWrBeats = RegInit(0.U(64))
    val statRdBeats = RegInit(0.U(64))
    val statErrCount = RegInit(0.U(64))
    val statMaxLatency = RegInit(0.U(64))
    val statRdataMisr = RegInit(0.U(64))
    val statIrqFired = RegInit(0.U(64))
    val txnsIssued = RegInit(0.U(64))

    val errFlagsReg = RegInit(0.U(8))
    val cornerSweepDone = RegInit(false.B)
    val cornerIdx = RegInit(0.U(5))
    val interleaveToggle = RegInit(false.B)
    val weylOffset = RegInit(0.U(64))
    val idRotate = RegInit(0.U(dmaIdW))
    val throttleTick = RegInit(0.U(4))
    val wrAgeCnt = RegInit(0.U(32))
    val rdAgeCnt = RegInit(0.U(32))

    // Decoded CTRL fields
    val enableDma = ctrlReg.asBits.bit(0)
    val enableIrq = ctrlReg.asBits.bit(1)
    val softStop = ctrlReg.asBits.bit(2)
    val dmaMode = ctrlReg.asBits.bits(5, 4).asUInt
    val irqMode = ctrlReg.asBits.bits(7, 6).asUInt
    val breadyStallMask = ctrlReg.asBits.bits(11, 8).asUInt
    val rreadyStallMask = ctrlReg.asBits.bits(15, 12).asUInt
    val maxLenLog2 = ctrlReg.asBits.bits(19, 16).asUInt
    val enableWrap = ctrlReg.asBits.bit(20)
    val dmaCoupledIrqBit = ctrlReg.asBits.bit(21)

    // Decoded IRQ_CFG fields
    val irqRateMask = irqCfgReg.asBits.bits(15, 0).asUInt
    val irqEnableMask = irqCfgReg.asBits.bits(16 + numIrqs - 1, 16).asUInt
    val irqStickyMask = irqCfgReg.asBits.bits(20 + numIrqs - 1, 20).asUInt
    val irqBurstPeriod = irqCfgReg.asBits.bits(31, 24).asUInt

    // -------------------------------------------------------------------------
    // AXI4 MMIO Control Slave (ctrl, 4 KiB window, 32-bit and 64-bit safe)
    // -------------------------------------------------------------------------
    val ctrlAwCap = RegInit(false.B)
    val ctrlWCap = RegInit(false.B)
    val ctrlBValid = RegInit(false.B)
    val ctrlAwAddr = RegInit(0.U(addrW))
    val ctrlAwId = RegInit(0.U(ctrlIdW))
    val ctrlAwBurstErr = RegInit(false.B)
    val ctrlWData = RegInit(0.U(ctrlDataW))
    val ctrlWStrb = RegInit(0.U(ctrlBytes))
    val ctrlBId = RegInit(0.U(ctrlIdW))
    val ctrlBRespErr = RegInit(false.B)

    io.ctrl.aw.ready := !ctrlAwCap & !ctrlBValid
    io.ctrl.w.ready := !ctrlWCap & !ctrlBValid
    io.ctrl.b.valid := ctrlBValid
    io.ctrl.b.bits.id := ctrlBId
    io.ctrl.b.bits.resp := ctrlBRespErr.?(2.U(2), 0.U(2))

    val ctrlAwFire = io.ctrl.aw.valid & io.ctrl.aw.ready
    val ctrlWFire = io.ctrl.w.valid & io.ctrl.w.ready
    val effCtrlAwAddr = ctrlAwCap.?(ctrlAwAddr, io.ctrl.aw.bits.addr)
    val effCtrlAwId = ctrlAwCap.?(ctrlAwId, io.ctrl.aw.bits.id)
    val effCtrlAwBurstErr = ctrlAwCap.?(ctrlAwBurstErr, io.ctrl.aw.bits.len =/= 0.U(8))
    val effCtrlWData = ctrlWCap.?(ctrlWData, io.ctrl.w.bits.data)
    val effCtrlWStrb = ctrlWCap.?(ctrlWStrb, io.ctrl.w.bits.strb)
    val ctrlWrCommit = (ctrlAwCap | ctrlAwFire) & (ctrlWCap | (ctrlWFire & io.ctrl.w.bits.last)) & !ctrlBValid
    val ctrlWrOk = ctrlWrCommit & !effCtrlAwBurstErr
    val ctrlWrWord = extractWord64(effCtrlWData, effCtrlAwAddr)
    val ctrlWrStrb = extractStrb8(effCtrlWStrb, effCtrlAwAddr)
    val ctrlWrInWindow = effCtrlAwAddr.asBits.bits(11, 8) === 0.B(4)
    val ctrlWrIdx = effCtrlAwAddr.asBits.bits(7, 3).asUInt

    when(io.ctrl.b.valid & io.ctrl.b.ready) { ctrlBValid := false.B }
    when(ctrlWrCommit) {
      ctrlAwCap := false.B
      ctrlWCap := false.B
      ctrlAwBurstErr := false.B
      ctrlBValid := true.B
      ctrlBId := effCtrlAwId
      ctrlBRespErr := effCtrlAwBurstErr
    }.otherwise {
      when(ctrlAwFire) {
        ctrlAwCap := true.B
        ctrlAwAddr := io.ctrl.aw.bits.addr
        ctrlAwId := io.ctrl.aw.bits.id
        ctrlAwBurstErr := io.ctrl.aw.bits.len =/= 0.U(8)
      }
      when(ctrlWFire) {
        ctrlWData := io.ctrl.w.bits.data
        ctrlWStrb := io.ctrl.w.bits.strb
        when(io.ctrl.w.bits.last) { ctrlWCap := true.B }
      }
    }

    val ctrlRValid = RegInit(false.B)
    val ctrlRData = RegInit(0.U(ctrlDataW))
    val ctrlRId = RegInit(0.U(ctrlIdW))
    val ctrlRBeatsLeft = RegInit(0.U(8))
    val ctrlRRespErr = RegInit(false.B)

    io.ctrl.ar.ready := !ctrlRValid
    io.ctrl.r.valid := ctrlRValid
    io.ctrl.r.bits.data := ctrlRData
    io.ctrl.r.bits.id := ctrlRId
    io.ctrl.r.bits.resp := ctrlRRespErr.?(2.U(2), 0.U(2))
    io.ctrl.r.bits.last := ctrlRBeatsLeft === 0.U(8)

    val ctrlArFire = io.ctrl.ar.valid & io.ctrl.ar.ready
    val ctrlArBurstErr = io.ctrl.ar.bits.len =/= 0.U(8)
    val ctrlRdInWindow = io.ctrl.ar.bits.addr.asBits.bits(11, 8) === 0.B(4)
    val ctrlRdIdx = io.ctrl.ar.bits.addr.asBits.bits(7, 3).asUInt

    // -------------------------------------------------------------------------
    // DMA Master State (Independent AW/W and AR Channels)
    // -------------------------------------------------------------------------
    val awValid = RegInit(false.B)
    val awAddrReg = RegInit(0.U(addrW))
    val awLenReg = RegInit(0.U(8))
    val awSizeReg = RegInit(0.U(3))
    val awBurstReg = RegInit(1.U(2))
    val awIdReg = RegInit(0.U(dmaIdW))

    // W channel starts strictly after AW handshake to prevent W-before-AW desync
    val wPendingAw = RegInit(false.B)
    val wActive = RegInit(false.B)
    val wBeatsRem = RegInit(0.U(4))
    val wBeatOff12 = RegInit(0.U(12))
    val wSizeReg = RegInit(0.U(3))
    val wBurstReg = RegInit(1.U(2))
    val wWrapMaskReg = RegInit(1.U(12))
    val wStrbKindReg = RegInit(0.U(3)) // 0=full, 1=zero, 2=single, 3=half, 4=word, 5=sparse55, 6=sparseAA, 7=lfsr
    val wDataReg = RegInit(0.U(dmaDataW))
    val wStrbReg = RegInit(0.U(dmaBytes))

    val arValid = RegInit(false.B)
    val arAddrReg = RegInit(0.U(addrW))
    val arLenReg = RegInit(0.U(8))
    val arSizeReg = RegInit(0.U(3))
    val arBurstReg = RegInit(1.U(2))
    val arIdReg = RegInit(0.U(dmaIdW))

    val awOutstanding = RegInit(0.U(outW))
    val arOutstanding = RegInit(0.U(outW))

    val dmaBusy = awValid | wPendingAw | wActive | arValid | (awOutstanding =/= 0.U(outW)) | (arOutstanding =/= 0.U(outW))
    val maxTxnsReached = (maxTxnsReg =/= 0.U(64)) & (txnsIssued >= maxTxnsReg)
    val dmaRunActive = enableDma & !softStop & !maxTxnsReached

    // Galois LFSR64: x^64 + x^63 + x^61 + x^60 + 1 (poly tap mask 0xD800_0000_0000_0000)
    val lfsrPoly = BigInt("D800000000000000", 16).U(64)
    val lfsrShift = (0.B(1) ## lfsrReg.asBits.bits(63, 1)).asUInt
    val lfsrStepRaw = lfsrReg.asBits.bit(0).?((lfsrShift.asBits ^ lfsrPoly.asBits).asUInt, lfsrShift)
    val lfsrNext = (lfsrStepRaw === 0.U(64)).?(1.U(64), lfsrStepRaw)

    val ctrlWriteEn = ctrlWrOk & ctrlWrInWindow
    val clearStatsPulse = ctrlWriteEn & (ctrlWrIdx === 0.U(5)) & ctrlWrStrb.asBits.bit(0) & ctrlWrWord.asBits.bit(3)
    val writeSeedPulse = ctrlWriteEn & (ctrlWrIdx === 5.U(5))
    val irqW1cPulse = ctrlWriteEn & (ctrlWrIdx === 8.U(5))
    val irqW1cMask = Wire(UInt(numIrqs))
    val w1cMaskedBits = (0 until numIrqs).reverse.map { i =>
      (ctrlWrStrb.asBits.bit(i / 8) & ctrlWrWord.asBits.bit(i)).asBits
    }.reduce(_ ## _)
    irqW1cMask := irqW1cPulse.?(w1cMaskedBits.asUInt, 0.U(numIrqs))

    // Advance LFSR every cycle unless explicitly seeded via MMIO write
    when(writeSeedPulse) {
      val mergedSeed = mergeBytes64(lfsrReg, ctrlWrWord, ctrlWrStrb)
      lfsrReg := (mergedSeed === 0.U(64)).?(1.U(64), mergedSeed)
    }.otherwise {
      lfsrReg := lfsrNext
    }
    throttleTick := addW(throttleTick, 1.U(4), 4)

    // Programmable BREADY / RREADY backpressure with guaranteed forward progress (tick == 0)
    // Open drain immediately when softStop is asserted so shutdown drains cleanly.
    val breadyWire = Wire(Bool())
    breadyWire := softStop | (breadyStallMask === 0.U(4)).?(
      true.B,
      (breadyStallMask === 1.U(4)).?(
        !throttleTick.asBits.bit(0),
        (breadyStallMask === 15.U(4)).?(
          throttleTick === 0.U(4),
          (lfsrReg.asBits.bits(3, 0).asUInt >= breadyStallMask) | (throttleTick === 0.U(4))
        )
      )
    )
    val rreadyWire = Wire(Bool())
    rreadyWire := softStop | (rreadyStallMask === 0.U(4)).?(
      true.B,
      (rreadyStallMask === 1.U(4)).?(
        !throttleTick.asBits.bit(0),
        (rreadyStallMask === 15.U(4)).?(
          throttleTick === 0.U(4),
          (lfsrReg.asBits.bits(7, 4).asUInt >= rreadyStallMask) | (throttleTick === 0.U(4))
        )
      )
    )

    io.dma.aw.valid := awValid
    io.dma.aw.bits.id := awIdReg
    io.dma.aw.bits.addr := awAddrReg
    io.dma.aw.bits.len := awLenReg
    io.dma.aw.bits.size := awSizeReg
    io.dma.aw.bits.burst := awBurstReg
    io.dma.aw.bits.lock := false.B
    io.dma.aw.bits.cache := 3.U(4) // Modifiable, bufferable normal coherent DMA
    io.dma.aw.bits.prot := 0.U(3)
    io.dma.aw.bits.qos := 0.U(4)
    io.dma.aw.bits.region.foreach(_ := 0.U(4))

    io.dma.w.valid := wActive
    io.dma.w.bits.data := wDataReg
    io.dma.w.bits.strb := wStrbReg
    io.dma.w.bits.last := wBeatsRem === 0.U(4)

    io.dma.b.ready := breadyWire

    io.dma.ar.valid := arValid
    io.dma.ar.bits.id := arIdReg
    io.dma.ar.bits.addr := arAddrReg
    io.dma.ar.bits.len := arLenReg
    io.dma.ar.bits.size := arSizeReg
    io.dma.ar.bits.burst := arBurstReg
    io.dma.ar.bits.lock := false.B
    io.dma.ar.bits.cache := 3.U(4)
    io.dma.ar.bits.prot := 0.U(3)
    io.dma.ar.bits.qos := 0.U(4)
    io.dma.ar.bits.region.foreach(_ := 0.U(4))

    io.dma.r.ready := rreadyWire

    val dmaAwFire = io.dma.aw.valid & io.dma.aw.ready
    val dmaWFire = io.dma.w.valid & io.dma.w.ready
    val dmaBFire = io.dma.b.valid & io.dma.b.ready
    val dmaArFire = io.dma.ar.valid & io.dma.ar.ready
    val dmaRFire = io.dma.r.valid & io.dma.r.ready
    val dmaRLastFire = dmaRFire & io.dma.r.bits.last

    // -------------------------------------------------------------------------
    // Deterministic 32-Entry Full-Factorial Corner Sweep + LFSR + Weyl Generator
    // -------------------------------------------------------------------------
    val cornerShape = cornerIdx.asBits.bits(4, 1).asUInt
    val cornerIsWrite = cornerIdx.asBits.bit(0)

    val cLen = Wire(UInt(8)); cLen := 0.U(8)
    val cSize = Wire(UInt(3)); cSize := 3.U(3)
    val cBurst = Wire(UInt(2)); cBurst := 1.U(2)
    val cOff12 = Wire(UInt(12)); cOff12 := 0.U(12)
    val cStrbKind = Wire(UInt(3)); cStrbKind := 0.U(3)

    // 16 distinct shapes x {RD, WR} = 32 corners covering all AXI4 & coherence corners
    when(cornerShape === 0.U(4))  { cLen := 0.U(8);  cSize := 0.U(3); cBurst := 1.U(2); cOff12 := 0x001.U(12); cStrbKind := 2.U(3) }
    when(cornerShape === 1.U(4))  { cLen := 0.U(8);  cSize := 1.U(3); cBurst := 1.U(2); cOff12 := 0x002.U(12); cStrbKind := 3.U(3) }
    when(cornerShape === 2.U(4))  { cLen := 0.U(8);  cSize := 2.U(3); cBurst := 1.U(2); cOff12 := 0x004.U(12); cStrbKind := 4.U(3) }
    when(cornerShape === 3.U(4))  { cLen := 0.U(8);  cSize := 3.U(3); cBurst := 1.U(2); cOff12 := 0x000.U(12); cStrbKind := 1.U(3) } // zero-strobe
    when(cornerShape === 4.U(4))  { cLen := 1.U(8);  cSize := 0.U(3); cBurst := 1.U(2); cOff12 := 0x003.U(12); cStrbKind := 2.U(3) }
    when(cornerShape === 5.U(4))  { cLen := 1.U(8);  cSize := 3.U(3); cBurst := 1.U(2); cOff12 := 0x038.U(12); cStrbKind := 5.U(3) } // 64B line cross + sparse
    when(cornerShape === 6.U(4))  { cLen := 3.U(8);  cSize := 1.U(3); cBurst := 1.U(2); cOff12 := 0x006.U(12); cStrbKind := 3.U(3) }
    when(cornerShape === 7.U(4))  { cLen := 3.U(8);  cSize := 2.U(3); cBurst := 1.U(2); cOff12 := 0x03C.U(12); cStrbKind := 4.U(3) } // 64B line cross
    when(cornerShape === 8.U(4))  { cLen := 7.U(8);  cSize := 3.U(3); cBurst := 1.U(2); cOff12 := 0x000.U(12); cStrbKind := 0.U(3) } // full 64B line
    when(cornerShape === 9.U(4))  { cLen := 15.U(8); cSize := 3.U(3); cBurst := 1.U(2); cOff12 := 0x000.U(12); cStrbKind := 0.U(3) } // 2 lines = 16 beats
    when(cornerShape === 10.U(4)) { cLen := 15.U(8); cSize := 3.U(3); cBurst := 1.U(2); cOff12 := 0xFE0.U(12); cStrbKind := 5.U(3) } // 4K boundary clamp
    when(cornerShape === 11.U(4)) { cLen := 7.U(8);  cSize := 2.U(3); cBurst := 1.U(2); cOff12 := 0xFF4.U(12); cStrbKind := 4.U(3) } // 4K boundary clamp
    when(cornerShape === 12.U(4)) { cLen := 1.U(8);  cSize := 1.U(3); cBurst := 2.U(2); cOff12 := 0x002.U(12); cStrbKind := 3.U(3) } // WRAP 2-beat
    when(cornerShape === 13.U(4)) { cLen := 3.U(8);  cSize := 2.U(3); cBurst := 2.U(2); cOff12 := 0x004.U(12); cStrbKind := 4.U(3) } // WRAP 4-beat
    when(cornerShape === 14.U(4)) { cLen := 7.U(8);  cSize := 3.U(3); cBurst := 2.U(2); cOff12 := 0x018.U(12); cStrbKind := 0.U(3) } // WRAP 8-beat mid-line
    when(cornerShape === 15.U(4)) { cLen := 15.U(8); cSize := 3.U(3); cBurst := 2.U(2); cOff12 := 0x038.U(12); cStrbKind := 6.U(3) } // WRAP 16-beat multi-line

    // Select corner vs LFSR/Weyl transaction parameters
    val useCorner = (dmaMode === 0.U(2)) | ((dmaMode === 2.U(2)) & !interleaveToggle)
    val isHotMode = dmaMode === 3.U(2)

    val maxAllowedLen = Wire(UInt(8)); maxAllowedLen := 15.U(8)
    when(maxLenLog2 === 0.U(4)) { maxAllowedLen := 0.U(8) }
    when(maxLenLog2 === 1.U(4)) { maxAllowedLen := 1.U(8) }
    when(maxLenLog2 === 2.U(4)) { maxAllowedLen := 3.U(8) }
    when(maxLenLog2 === 3.U(4)) { maxAllowedLen := 7.U(8) }

    val lfsrLenRaw = (0.B(4) ## lfsrReg.asBits.bits(11, 8)).asUInt
    val lfsrSizeRaw = (0.B(1) ## lfsrReg.asBits.bits(13, 12)).asUInt
    val lfsrWantWrap = lfsrReg.asBits.bit(14) & enableWrap
    val lfsrWrapLen = Wire(UInt(8)); lfsrWrapLen := 1.U(8)
    when(lfsrReg.asBits.bits(16, 15) === 1.B(2)) { lfsrWrapLen := 3.U(8) }
    when(lfsrReg.asBits.bits(16, 15) === 2.B(2)) { lfsrWrapLen := 7.U(8) }
    when(lfsrReg.asBits.bits(16, 15) === 3.B(2)) { lfsrWrapLen := 15.U(8) }

    val rawSize = useCorner.?(cSize, lfsrSizeRaw)
    val candSize = (rawSize > dmaSizeLog.U(3)).?(dmaSizeLog.U(3), rawSize)
    val rawLenPre = useCorner.?(cLen, lfsrWantWrap.?(lfsrWrapLen, lfsrLenRaw))
    val rawBurst = useCorner.?(
      (enableWrap & (cBurst === 2.U(2))).?(2.U(2), 1.U(2)),
      lfsrWantWrap.?(2.U(2), 1.U(2))
    )
    val candStrbKind = useCorner.?(cStrbKind, lfsrReg.asBits.bits(19, 17).asUInt)

    // Compute candidate offset within [ADDR_BASE, ADDR_BASE + ADDR_MASK]
    val cornerMaskedOff = (cOff12.asBits & addrMaskReg.asBits.bits(11, 0)).asUInt
    val weylMaskedOff = (weylOffset.asBits & addrMaskReg.asBits).asUInt
    val rawOff64 = useCorner.?(
      (0.B(52) ## cornerMaskedOff.asBits).asUInt,
      isHotMode.?(
        (weylMaskedOff.asBits.bits(63, 6) ## (weylMaskedOff.asBits.bits(5, 0) ^ (lfsrReg.asBits.bits(25, 20) & addrMaskReg.asBits.bits(5, 0)))).asUInt,
        weylMaskedOff
      )
    )
    val rawFullAddr = addW(addrBaseReg, rawOff64, 64)
    val rawAddrTrunc = rawFullAddr.asBits.bits(addrW - 1, 0).asUInt
    val alignedOff12 = alignOffset12(rawAddrTrunc.asBits.bits(11, 0).asUInt, candSize)
    val candAddr = (rawAddrTrunc.asBits.bits(addrW - 1, 12) ## alignedOff12.asBits).asUInt

    // HARD 4 KiB BOUNDARY CLAMP + LEGAL WRAP ENFORCEMENT
    val lenLimitByCfg = (rawLenPre > maxAllowedLen).?(maxAllowedLen, rawLenPre)
    val lim4k = maxLen4k(alignedOff12, candSize)
    val clampedLen = (lenLimitByCfg > lim4k).?(lim4k, lenLimitByCfg)
    val wrapLenLegal = (clampedLen === 1.U(8)) | (clampedLen === 3.U(8)) | (clampedLen === 7.U(8)) | (clampedLen === 15.U(8))
    val candBurst = ((rawBurst === 2.U(2)) & enableWrap & wrapLenLegal).?(2.U(2), 1.U(2))
    val candLen = clampedLen

    // Direction selection & concurrent AW + AR scheduling
    val wrPathFree = !awValid & !wPendingAw & !wActive & (awOutstanding < maxOut.U(outW))
    val rdPathFree = !arValid & (arOutstanding < maxOut.U(outW))
    val wantWrite = useCorner.?(cornerIsWrite, lfsrReg.asBits.bit(26))

    // In corner mode, strictly follow corner direction so every corner fires;
    // in random/hot modes, allow the opposite channel to launch if preferred channel is busy.
    val launchWr = dmaRunActive & wrPathFree & (wantWrite | (!useCorner & !rdPathFree))
    val launchRd = dmaRunActive & !launchWr & rdPathFree & (!wantWrite | (!useCorner & !wrPathFree))
    val anyLaunch = launchWr | launchRd

    def computeWStrb(kind: Referable[UInt], off12: Referable[UInt], sz: Referable[UInt], lfsrBits: Referable[Bits])(using Block): Wire[UInt] =
      val laneMask = validLaneMask(off12, sz)
      val pat = Wire(UInt(dmaBytes))
      pat := laneMask
      when(kind === 1.U(3)) { pat := 0.U(dmaBytes) }
      val p55Val = (0 until dmaBytes).filter(i => (i & 1) == 0).foldLeft(BigInt(0))((acc, i) => acc | (BigInt(1) << i))
      val pAAVal = (0 until dmaBytes).filter(i => (i & 1) == 1).foldLeft(BigInt(0))((acc, i) => acc | (BigInt(1) << i))
      when(kind === 5.U(3)) {
        pat := (p55Val.U(dmaBytes).asBits & laneMask.asBits).asUInt
      }
      when(kind === 6.U(3)) {
        pat := (pAAVal.U(dmaBytes).asBits & laneMask.asBits).asUInt
      }
      when(kind === 7.U(3)) {
        val rnd = lfsrBits.bits(dmaBytes - 1, 0)
        pat := (rnd & laneMask.asBits).asUInt
      }
      pat

    def replicateData64(word64: Referable[UInt])(using Block): Referable[UInt] =
      if dmaWords64 == 1 then word64
      else (0 until dmaWords64).map[Referable[Bits]](_ => word64.asBits).reduce(_ ## _).asUInt

    // Update AW channel
    when(dmaAwFire) {
      awValid := false.B
    }
    when(launchWr) {
      awValid := true.B
      awAddrReg := candAddr
      awLenReg := candLen
      awSizeReg := candSize
      awBurstReg := candBurst
      awIdReg := idRotate
      wPendingAw := true.B
      wBeatsRem := candLen.asBits.bits(3, 0).asUInt
      wBeatOff12 := alignedOff12
      wSizeReg := candSize
      wBurstReg := candBurst
      wWrapMaskReg := wrapMask12(candSize, candLen)
      wStrbKindReg := candStrbKind
      val addrLo32 = candAddr.asBits.bits(31, 0)
      val initWord = (lfsrReg.asBits ^ (addrLo32 ## lfsrReg.asBits.bits(31, 0))).asUInt
      wDataReg := replicateData64(initWord)
      wStrbReg := computeWStrb(candStrbKind, alignedOff12, candSize, lfsrReg.asBits)
    }

    // W channel activates on the cycle after AW handshake (strict AW-before-W order)
    when(dmaAwFire & wPendingAw) {
      wPendingAw := false.B
      wActive := true.B
    }
    when(dmaWFire) {
      when(wBeatsRem === 0.U(4)) {
        wActive := false.B
      }.otherwise {
        val nextOff12 = advanceBeatOff12(wBeatOff12, wSizeReg, wBurstReg, wWrapMaskReg)
        wBeatsRem := subW(wBeatsRem, 1.U(4), 4)
        wBeatOff12 := nextOff12
        wDataReg := replicateData64(lfsrNext)
        wStrbReg := computeWStrb(wStrbKindReg, nextOff12, wSizeReg, lfsrNext.asBits)
      }
    }

    // Update AR channel
    when(dmaArFire) {
      arValid := false.B
    }
    when(launchRd) {
      arValid := true.B
      arAddrReg := candAddr
      arLenReg := candLen
      arSizeReg := candSize
      arBurstReg := candBurst
      arIdReg := idRotate
    }

    // Advance corner table, Weyl coprime stride, ID rotation, and issued txn counter
    when(clearStatsPulse) {
      cornerIdx := 0.U(5)
      cornerSweepDone := false.B
      interleaveToggle := false.B
      weylOffset := 0.U(64)
      txnsIssued := 0.U(64)
    }.otherwise {
      when(anyLaunch) {
        idRotate := addW(idRotate, 1.U(dmaIdW), dmaIdW)
        txnsIssued := addW(txnsIssued, 1.U(64), 64)
        when(dmaMode === 2.U(2)) {
          interleaveToggle := !interleaveToggle
        }
        when(useCorner) {
          when(cornerIdx === 31.U(5)) {
            cornerIdx := 0.U(5)
            cornerSweepDone := true.B
          }.otherwise {
            cornerIdx := addW(cornerIdx, 1.U(5), 5)
          }
        }.otherwise {
          val nextWeyl = addW(weylOffset, weylStrideReg, 64)
          weylOffset := (nextWeyl.asBits & addrMaskReg.asBits).asUInt
        }
      }
    }

    // Outstanding counters with guarded increments/decrements
    val awInc = dmaAwFire
    val awDec = dmaBFire & (awOutstanding =/= 0.U(outW))
    when(awInc & !awDec) { awOutstanding := addW(awOutstanding, 1.U(outW), outW) }
    when(!awInc & awDec) { awOutstanding := subW(awOutstanding, 1.U(outW), outW) }

    val arInc = dmaArFire
    val arDec = dmaRLastFire & (arOutstanding =/= 0.U(outW))
    when(arInc & !arDec) { arOutstanding := addW(arOutstanding, 1.U(outW), outW) }
    when(!arInc & arDec) { arOutstanding := subW(arOutstanding, 1.U(outW), outW) }

    // -------------------------------------------------------------------------
    // Self-Checking Telemetry: Txn/Beat Counters, Errors, Latency, MISR64
    // -------------------------------------------------------------------------
    val bIsErr = dmaBFire & (io.dma.b.bits.resp =/= 0.U(2))
    val rIsErr = dmaRFire & (io.dma.r.bits.resp =/= 0.U(2))
    val errInc = (bIsErr & rIsErr).?(2.U(64), (bIsErr | rIsErr).?(1.U(64), 0.U(64)))

    // Fold full dmaDataW RDATA into 64-bit word for Galois MISR64
    val rdataFold64: Referable[Bits] = (0 until dmaWords64)
      .map(w => io.dma.r.bits.data.asBits.bits(64 * w + 63, 64 * w))
      .reduce(_ ^ _)
    val misrShift = (statRdataMisr.asBits.bits(62, 0) ## 0.B(1)).asUInt
    val misrPoly = BigInt("000000000000001B", 16).U(64) // x^64 + x^4 + x^3 + x + 1
    val misrNext = ((statRdataMisr.asBits.bit(63).?((misrShift.asBits ^ misrPoly.asBits), misrShift.asBits)) ^ rdataFold64).asUInt

    val wrLatNext = (awOutstanding =/= 0.U(outW)).?(
      (wrAgeCnt === BigInt("FFFFFFFF", 16).U(32)).?(wrAgeCnt, addW(wrAgeCnt, 1.U(32), 32)),
      0.U(32)
    )
    val rdLatNext = (arOutstanding =/= 0.U(outW)).?(
      (rdAgeCnt === BigInt("FFFFFFFF", 16).U(32)).?(rdAgeCnt, addW(rdAgeCnt, 1.U(32), 32)),
      0.U(32)
    )
    val curSampleLat = Wire(UInt(64)); curSampleLat := 0.U(64)
    val wrAge64 = (0.B(32) ## wrAgeCnt.asBits).asUInt
    val rdAge64 = (0.B(32) ## rdAgeCnt.asBits).asUInt
    when(dmaBFire & dmaRLastFire) {
      curSampleLat := (wrAge64 >= rdAge64).?(wrAge64, rdAge64)
    }.otherwise {
      when(dmaBFire) { curSampleLat := wrAge64 }
      when(dmaRLastFire) { curSampleLat := rdAge64 }
    }

    when(clearStatsPulse) {
      statWrTxns := 0.U(64)
      statRdTxns := 0.U(64)
      statWrBeats := 0.U(64)
      statRdBeats := 0.U(64)
      statErrCount := 0.U(64)
      statMaxLatency := 0.U(64)
      statRdataMisr := 0.U(64)
      errFlagsReg := 0.U(8)
      wrAgeCnt := 0.U(32)
      rdAgeCnt := 0.U(32)
    }.otherwise {
      when(dmaBFire) { statWrTxns := addW(statWrTxns, 1.U(64), 64) }
      when(dmaRLastFire) { statRdTxns := addW(statRdTxns, 1.U(64), 64) }
      when(dmaWFire) { statWrBeats := addW(statWrBeats, 1.U(64), 64) }
      when(dmaRFire) {
        statRdBeats := addW(statRdBeats, 1.U(64), 64)
        statRdataMisr := misrNext
      }
      when(bIsErr | rIsErr) {
        statErrCount := addW(statErrCount, errInc, 64)
        errFlagsReg := (errFlagsReg.asBits | (0.B(6) ## rIsErr.asBits ## bIsErr.asBits)).asUInt
      }
      when((dmaBFire | dmaRLastFire) & (curSampleLat > statMaxLatency)) {
        statMaxLatency := curSampleLat
      }
      wrAgeCnt := dmaBFire.?(0.U(32), wrLatNext)
      rdAgeCnt := dmaRLastFire.?(0.U(32), rdLatNext)
    }

    // -------------------------------------------------------------------------
    // Mathematical Interrupt Generator (4 Modes, FPGA + PLIC Level-High Legal)
    // -------------------------------------------------------------------------
    val irqTimer = RegInit(0.U(8))
    val collIdx = RegInit(0.U(5))
    val irqInterleave = RegInit(false.B)
    val dmaIrqRot = RegInit(0.U(2))

    // Deterministic collision sweep table (20 patterns: single, pairwise, triple, all-4, staggered)
    val collPat4 = Wire(UInt(4)); collPat4 := 1.U(4)
    when(collIdx === 0.U(5))  { collPat4 := 0x1.U(4) } // single 0
    when(collIdx === 1.U(5))  { collPat4 := 0x2.U(4) } // single 1
    when(collIdx === 2.U(5))  { collPat4 := 0x4.U(4) } // single 2
    when(collIdx === 3.U(5))  { collPat4 := 0x8.U(4) } // single 3
    when(collIdx === 4.U(5))  { collPat4 := 0x3.U(4) } // pair 0+1
    when(collIdx === 5.U(5))  { collPat4 := 0x5.U(4) } // pair 0+2
    when(collIdx === 6.U(5))  { collPat4 := 0x9.U(4) } // pair 0+3
    when(collIdx === 7.U(5))  { collPat4 := 0x6.U(4) } // pair 1+2
    when(collIdx === 8.U(5))  { collPat4 := 0xA.U(4) } // pair 1+3
    when(collIdx === 9.U(5))  { collPat4 := 0xC.U(4) } // pair 2+3
    when(collIdx === 10.U(5)) { collPat4 := 0x7.U(4) } // triple 0+1+2
    when(collIdx === 11.U(5)) { collPat4 := 0xB.U(4) } // triple 0+1+3
    when(collIdx === 12.U(5)) { collPat4 := 0xD.U(4) } // triple 0+2+3
    when(collIdx === 13.U(5)) { collPat4 := 0xE.U(4) } // triple 1+2+3
    when(collIdx === 14.U(5)) { collPat4 := 0xF.U(4) } // all-4 simultaneous
    // Staggered priority-inversion arrival burst (1..4 cycle spacing: 3 -> 2 -> 1 -> 0 -> all)
    when(collIdx === 15.U(5)) { collPat4 := 0x8.U(4) }
    when(collIdx === 16.U(5)) { collPat4 := 0x4.U(4) }
    when(collIdx === 17.U(5)) { collPat4 := 0x2.U(4) }
    when(collIdx === 18.U(5)) { collPat4 := 0x1.U(4) }
    when(collIdx === 19.U(5)) { collPat4 := 0xF.U(4) }

    val inStaggerPhase = collIdx >= 15.U(5)
    val collPeriodEff = inStaggerPhase.?(
      (0.B(5) ## subW(collIdx, 14.U(5), 5).asBits.bits(2, 0)).asUInt, // 1, 2, 3, 4, 5 cycle stagger
      irqBurstPeriod
    )

    val collFire = enableIrq & ((irqMode === 0.U(2)) | ((irqMode === 2.U(2)) & !irqInterleave)) & (irqTimer === 0.U(8))
    val poissonHit = (lfsrReg.asBits.bits(47, 32) & irqRateMask.asBits) === 0.B(16)
    val poissonFire = enableIrq & ((irqMode === 1.U(2)) | ((irqMode === 2.U(2)) & irqInterleave)) & poissonHit
    val dmaComplEvt = dmaBFire | dmaRLastFire
    val dmaCoupledFire = enableIrq & dmaComplEvt & ((irqMode === 3.U(2)) | dmaCoupledIrqBit)

    def truncToIrqs(x4: Referable[UInt])(using Block): Referable[UInt] =
      if numIrqs == 4 then x4
      else if numIrqs < 4 then x4.asBits.bits(numIrqs - 1, 0).asUInt
      else (0.B(numIrqs - 4) ## x4.asBits).asUInt

    val poissonMaskRaw = Wire(UInt(numIrqs))
    val lfsrIrqSlice = lfsrReg.asBits.bits(48 + numIrqs - 1, 48).asUInt
    poissonMaskRaw := (lfsrIrqSlice === 0.U(numIrqs)).?(1.U(numIrqs), lfsrIrqSlice)

    val dmaMask4 = Wire(UInt(4)); dmaMask4 := 1.U(4)
    when(dmaBFire & dmaRLastFire) {
      dmaMask4 := 0x3.U(4)
    }.otherwise {
      for k <- 0 until 4 do when(dmaIrqRot === k.U(2)) { dmaMask4 := (1 << k).U(4) }
    }

    val rawTrigMask = (
      (collFire.?(truncToIrqs(collPat4).asBits, 0.B(numIrqs))) |
      (poissonFire.?(poissonMaskRaw.asBits, 0.B(numIrqs))) |
      (dmaCoupledFire.?(truncToIrqs(dmaMask4).asBits, 0.B(numIrqs)))
    ).asUInt
    val effTrigMask = (rawTrigMask.asBits & irqEnableMask.asBits & ~irqW1cMask.asBits).asUInt

    when(clearStatsPulse) {
      irqTimer := 0.U(8)
      collIdx := 0.U(5)
      irqInterleave := false.B
      dmaIrqRot := 0.U(2)
      statIrqFired := 0.U(64)
    }.otherwise {
      when(enableIrq & ((irqMode === 0.U(2)) | ((irqMode === 2.U(2)) & !irqInterleave))) {
        when(irqTimer === 0.U(8)) {
          irqTimer := collPeriodEff
          when(collIdx === 19.U(5)) { collIdx := 0.U(5) }
            .otherwise { collIdx := addW(collIdx, 1.U(5), 5) }
          when(irqMode === 2.U(2)) { irqInterleave := true.B }
        }.otherwise {
          irqTimer := subW(irqTimer, 1.U(8), 8)
        }
      }
      when(poissonFire & (irqMode === 2.U(2))) {
        irqInterleave := false.B
      }
      when(dmaCoupledFire) {
        dmaIrqRot := addW(dmaIrqRot, 1.U(2), 2)
      }
      val newEdgeMask = effTrigMask.asBits & (~irqPendingReg.asBits | ~irqStickyMask.asBits)
      val edgeCount = (0 until numIrqs)
        .map[Referable[UInt]](i => (0.B(63) ## newEdgeMask.bit(i).asBits).asUInt)
        .reduce((a, b) => addW(a, b, 64))
      when(newEdgeMask =/= 0.B(numIrqs)) {
        statIrqFired := addW(statIrqFired, edgeCount, 64)
      }
    }

    val nextPendingBits = (0 until numIrqs).reverse.map { i =>
      val sticky = irqStickyMask.asBits.bit(i)
      val cur = irqPendingReg.asBits.bit(i)
      val clr = irqW1cMask.asBits.bit(i)
      val trig = effTrigMask.asBits.bit(i)
      sticky.?((cur & !clr) | trig, trig).asBits
    }.reduce(_ ## _)
    irqPendingReg := nextPendingBits.asUInt
    io.irq.lines := irqPendingReg

    // -------------------------------------------------------------------------
    // MMIO Register Writes & Reads
    // -------------------------------------------------------------------------
    when(ctrlWriteEn) {
      when(ctrlWrIdx === 0.U(5)) {
        // Bit 3 (clear_stats) self-clears so it always reads 0
        val merged = mergeBytes64(ctrlReg, ctrlWrWord, ctrlWrStrb)
        val clearBit3Mask = ((BigInt(1) << 64) - 1 - (BigInt(1) << 3)).U(64)
        val clearedBit3 = (merged.asBits & clearBit3Mask.asBits).asUInt
        ctrlReg := clearedBit3
      }
      when(ctrlWrIdx === 2.U(5)) { addrBaseReg := mergeBytes64(addrBaseReg, ctrlWrWord, ctrlWrStrb) }
      when(ctrlWrIdx === 3.U(5)) { addrMaskReg := mergeBytes64(addrMaskReg, ctrlWrWord, ctrlWrStrb) }
      when(ctrlWrIdx === 4.U(5)) { weylStrideReg := mergeBytes64(weylStrideReg, ctrlWrWord, ctrlWrStrb) }
      // idx 5 = LFSR_SEED handled above
      when(ctrlWrIdx === 6.U(5)) { maxTxnsReg := mergeBytes64(maxTxnsReg, ctrlWrWord, ctrlWrStrb) }
      when(ctrlWrIdx === 7.U(5)) { irqCfgReg := mergeBytes64(irqCfgReg, ctrlWrWord, ctrlWrStrb) }
      // idx 8 = IRQ_PENDING W1C handled above
    }

    val awOut8 = if outW >= 8 then awOutstanding.asBits.bits(7, 0) else (0.B(8 - outW) ## awOutstanding.asBits)
    val arOut8 = if outW >= 8 then arOutstanding.asBits.bits(7, 0) else (0.B(8 - outW) ## arOutstanding.asBits)
    val statusVal = (0.B(32) ## errFlagsReg.asBits ## arOut8 ## awOut8 ## 0.B(5) ##
      cornerSweepDone.asBits ## (irqPendingReg =/= 0.U(numIrqs)).asBits ## dmaBusy.asBits).asUInt
    val irqPending64 = (0.B(64 - numIrqs) ## irqPendingReg.asBits).asUInt

    val rdWord64 = Wire(UInt(64)); rdWord64 := 0.U(64)
    when(ctrlRdInWindow) {
      when(ctrlRdIdx === 0.U(5))  { rdWord64 := ctrlReg }
      when(ctrlRdIdx === 1.U(5))  { rdWord64 := statusVal }
      when(ctrlRdIdx === 2.U(5))  { rdWord64 := addrBaseReg }
      when(ctrlRdIdx === 3.U(5))  { rdWord64 := addrMaskReg }
      when(ctrlRdIdx === 4.U(5))  { rdWord64 := weylStrideReg }
      when(ctrlRdIdx === 5.U(5))  { rdWord64 := lfsrReg }
      when(ctrlRdIdx === 6.U(5))  { rdWord64 := maxTxnsReg }
      when(ctrlRdIdx === 7.U(5))  { rdWord64 := irqCfgReg }
      when(ctrlRdIdx === 8.U(5))  { rdWord64 := irqPending64 }
      when(ctrlRdIdx === 9.U(5))  { rdWord64 := statWrTxns }
      when(ctrlRdIdx === 10.U(5)) { rdWord64 := statRdTxns }
      when(ctrlRdIdx === 11.U(5)) { rdWord64 := statWrBeats }
      when(ctrlRdIdx === 12.U(5)) { rdWord64 := statRdBeats }
      when(ctrlRdIdx === 13.U(5)) { rdWord64 := statErrCount }
      when(ctrlRdIdx === 14.U(5)) { rdWord64 := statMaxLatency }
      when(ctrlRdIdx === 15.U(5)) { rdWord64 := statRdataMisr }
      when(ctrlRdIdx === 16.U(5)) { rdWord64 := statIrqFired }
    }

    when(io.ctrl.r.valid & io.ctrl.r.ready) {
      when(ctrlRBeatsLeft === 0.U(8)) { ctrlRValid := false.B }
        .otherwise { ctrlRBeatsLeft := subW(ctrlRBeatsLeft, 1.U(8), 8) }
    }
    when(ctrlArFire) {
      ctrlRValid := true.B
      ctrlRId := io.ctrl.ar.bits.id
      ctrlRBeatsLeft := io.ctrl.ar.bits.len
      ctrlRRespErr := ctrlArBurstErr
      ctrlRData := ctrlArBurstErr.?(0.U(ctrlDataW), placeWord64(rdWord64, io.ctrl.ar.bits.addr))
    }

    // -------------------------------------------------------------------------
    // DV Formal Layers (Formal/{Assume, Safety, Cover, Liveness})
    // -------------------------------------------------------------------------
    val ctrlAxiP = parameter.ctrlAxiParameter
    val dmaAxiP = parameter.dmaAxiParameter

    DitDahA1Formal.assumeEnabled(parameter.enableFormalLayers):
      val (cAwB, cAwW) = DitDahA1InterconnectFormal.packAxiAddress(ctrlAxiP, io.ctrl.aw.bits)
      DitDahA1Formal.assumeDecoupledStable(io.ctrl.aw.valid, io.ctrl.aw.ready, cAwB, cAwW, "stress_assume_ctrl_aw_stable")
      DitDahA1Formal.assumeDecoupledStable(io.ctrl.w.valid, io.ctrl.w.ready, io.ctrl.w.bits.last.asBits, 1, "stress_assume_ctrl_w_last_stable")
      val cWDataB = io.ctrl.w.bits.data.asBits ## io.ctrl.w.bits.strb.asBits
      DitDahA1Formal.assumeDecoupledStable(io.ctrl.w.valid, io.ctrl.w.ready, cWDataB, ctrlDataW + ctrlBytes, "stress_assume_ctrl_w_data_stable")
      val (cArB, cArW) = DitDahA1InterconnectFormal.packAxiAddress(ctrlAxiP, io.ctrl.ar.bits)
      DitDahA1Formal.assumeDecoupledStable(io.ctrl.ar.valid, io.ctrl.ar.ready, cArB, cArW, "stress_assume_ctrl_ar_stable")
      val dBB = io.dma.b.bits.id.asBits ## io.dma.b.bits.resp.asBits
      DitDahA1Formal.assumeDecoupledStable(io.dma.b.valid, io.dma.b.ready, dBB, dmaIdW + 2, "stress_assume_dma_b_stable")
      val dRB = io.dma.r.bits.id.asBits ## io.dma.r.bits.data.asBits ## io.dma.r.bits.resp.asBits ## io.dma.r.bits.last.asBits
      DitDahA1Formal.assumeDecoupledStable(io.dma.r.valid, io.dma.r.ready, dRB, dmaIdW + dmaDataW + 3, "stress_assume_dma_r_stable")
      // Compliant AXI4 slave never emits unsolicited B or R without an outstanding request
      DitDahA1Formal.assumeActive(!io.dma.b.valid | (awOutstanding =/= 0.U(outW)), "stress_assume_dma_b_has_aw")
      DitDahA1Formal.assumeActive(!io.dma.r.valid | (arOutstanding =/= 0.U(outW)), "stress_assume_dma_r_has_ar")

    DitDahA1Formal.safetyEnabled(parameter.enableFormalLayers):
      // 1. DMA master AW/W/AR Decoupled stability until READY
      val (dAwB, dAwW) = DitDahA1InterconnectFormal.packAxiAddress(dmaAxiP, io.dma.aw.bits)
      DitDahA1Formal.assertDecoupledStable(io.dma.aw.valid, io.dma.aw.ready, dAwB, dAwW, "stress_dma_aw_stable")
      val dWB = io.dma.w.bits.data.asBits ## io.dma.w.bits.strb.asBits ## io.dma.w.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(io.dma.w.valid, io.dma.w.ready, dWB, dmaDataW + dmaBytes + 1, "stress_dma_w_stable")
      val (dArB, dArW) = DitDahA1InterconnectFormal.packAxiAddress(dmaAxiP, io.dma.ar.bits)
      DitDahA1Formal.assertDecoupledStable(io.dma.ar.valid, io.dma.ar.ready, dArB, dArW, "stress_dma_ar_stable")

      // 2. Zero 4 KiB boundary crossing on AW and AR
      val awEnd = endBytes14(io.dma.aw.bits.addr.asBits.bits(11, 0).asUInt, io.dma.aw.bits.len, io.dma.aw.bits.size)
      val arEnd = endBytes14(io.dma.ar.bits.addr.asBits.bits(11, 0).asUInt, io.dma.ar.bits.len, io.dma.ar.bits.size)
      DitDahA1Formal.assertActive(!io.dma.aw.valid | (awEnd <= 4096.U(14)), "stress_dma_aw_no_4k_cross")
      DitDahA1Formal.assertActive(!io.dma.ar.valid | (arEnd <= 4096.U(14)), "stress_dma_ar_no_4k_cross")

      // 3. Exact WLAST beat count matching accepted AWLEN & no W-before-AW desync
      val fWExpected = RegInit(false.B)
      val fWRem = RegInit(0.U(8))
      val fWOff12 = RegInit(0.U(12))
      val fWSize = RegInit(0.U(3))
      val fWBurst = RegInit(1.U(2))
      val fWWrapMask = RegInit(1.U(12))
      when(dmaAwFire) {
        fWExpected := true.B
        fWRem := io.dma.aw.bits.len
        fWOff12 := io.dma.aw.bits.addr.asBits.bits(11, 0).asUInt
        fWSize := io.dma.aw.bits.size
        fWBurst := io.dma.aw.bits.burst
        fWWrapMask := wrapMask12(io.dma.aw.bits.size, io.dma.aw.bits.len)
      }
      when(dmaWFire) {
        when(io.dma.w.bits.last) {
          fWExpected := false.B
        }.otherwise {
          fWRem := subW(fWRem, 1.U(8), 8)
          fWOff12 := advanceBeatOff12(fWOff12, fWSize, fWBurst, fWWrapMask)
        }
      }
      DitDahA1Formal.assertActive(!io.dma.w.valid | fWExpected, "stress_dma_w_no_before_aw")
      DitDahA1Formal.assertActive(!io.dma.w.valid | (io.dma.w.bits.last === (fWRem === 0.U(8))), "stress_dma_w_exact_last")

      // 4. Legal WRAP bursts (len in {1, 3, 7, 15} and addr aligned to 1 << size) + legal size/burst
      val awAligned = alignOffset12(io.dma.aw.bits.addr.asBits.bits(11, 0).asUInt, io.dma.aw.bits.size) === io.dma.aw.bits.addr.asBits.bits(11, 0).asUInt
      val arAligned = alignOffset12(io.dma.ar.bits.addr.asBits.bits(11, 0).asUInt, io.dma.ar.bits.size) === io.dma.ar.bits.addr.asBits.bits(11, 0).asUInt
      val awWrapOk = (io.dma.aw.bits.len === 1.U(8)) | (io.dma.aw.bits.len === 3.U(8)) | (io.dma.aw.bits.len === 7.U(8)) | (io.dma.aw.bits.len === 15.U(8))
      val arWrapOk = (io.dma.ar.bits.len === 1.U(8)) | (io.dma.ar.bits.len === 3.U(8)) | (io.dma.ar.bits.len === 7.U(8)) | (io.dma.ar.bits.len === 15.U(8))
      DitDahA1Formal.assertActive(!(io.dma.aw.valid & (io.dma.aw.bits.burst === 2.U(2))) | (awWrapOk & awAligned), "stress_dma_aw_wrap_legal")
      DitDahA1Formal.assertActive(!(io.dma.ar.valid & (io.dma.ar.bits.burst === 2.U(2))) | (arWrapOk & arAligned), "stress_dma_ar_wrap_legal")
      DitDahA1Formal.assertActive(!io.dma.aw.valid | ((io.dma.aw.bits.size <= dmaSizeLog.U(3)) & ((io.dma.aw.bits.burst === 1.U(2)) | (io.dma.aw.bits.burst === 2.U(2)))), "stress_dma_aw_size_burst_legal")
      DitDahA1Formal.assertActive(!io.dma.ar.valid | ((io.dma.ar.bits.size <= dmaSizeLog.U(3)) & ((io.dma.ar.bits.burst === 1.U(2)) | (io.dma.ar.bits.burst === 2.U(2)))), "stress_dma_ar_size_burst_legal")

      // 5. Legal WSTRB: nonzero strobe bits strictly within valid transfer byte lanes
      val fValidStrb = validLaneMask(fWOff12, fWSize)
      DitDahA1Formal.assertActive(!io.dma.w.valid | ((io.dma.w.bits.strb.asBits & ~fValidStrb.asBits) === 0.B(dmaBytes)), "stress_dma_w_strb_legal")

      // 6. Outstanding counter safety & LFSR non-zero lockup immunity
      DitDahA1Formal.assertActive(awOutstanding <= maxOut.U(outW), "stress_aw_outstanding_bounded")
      DitDahA1Formal.assertActive(arOutstanding <= maxOut.U(outW), "stress_ar_outstanding_bounded")
      DitDahA1Formal.assertActive(lfsrReg =/= 0.U(64), "stress_lfsr_nonzero")

      // 7. PLIC sticky IRQ stability: stays high unless cleared by IRQ_PENDING W1C or reset
      val fPrevIrq = RegInit(0.U(numIrqs))
      val fPrevSticky = RegInit(0.U(numIrqs))
      val fPrevW1c = RegInit(0.U(numIrqs))
      fPrevIrq := io.irq.lines
      fPrevSticky := irqStickyMask
      fPrevW1c := irqW1cMask
      val stickyHoldViolation = (fPrevSticky.asBits & fPrevIrq.asBits & ~fPrevW1c.asBits & ~io.irq.lines.asBits) =/= 0.B(numIrqs)
      DitDahA1Formal.assertActive(!stickyHoldViolation, "stress_irq_sticky_stable")

      // 8. Ctrl slave AXI4 compliance (BVALID/RVALID stability and no drop)
      val cBB = io.ctrl.b.bits.id.asBits ## io.ctrl.b.bits.resp.asBits
      DitDahA1Formal.assertDecoupledStable(io.ctrl.b.valid, io.ctrl.b.ready, cBB, ctrlIdW + 2, "stress_ctrl_b_stable")
      val cRB = io.ctrl.r.bits.id.asBits ## io.ctrl.r.bits.data.asBits ## io.ctrl.r.bits.resp.asBits ## io.ctrl.r.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(io.ctrl.r.valid, io.ctrl.r.ready, cRB, ctrlIdW + ctrlDataW + 3, "stress_ctrl_r_stable")

    DitDahA1Formal.coverEnabled(parameter.enableFormalLayers):
      // Burst lengths 0, 1, 3, 7, 15
      for l <- Seq(0, 1, 3, 7, 15) do
        DitDahA1Formal.coverActive((dmaAwFire & (io.dma.aw.bits.len === l.U(8))) | (dmaArFire & (io.dma.ar.bits.len === l.U(8))), s"stress_cover_len_$l")
      // Transfer sizes 0, 1, 2, 3
      for s <- 0 to math.min(3, dmaSizeLog) do
        DitDahA1Formal.coverActive((dmaAwFire & (io.dma.aw.bits.size === s.U(3))) | (dmaArFire & (io.dma.ar.bits.size === s.U(3))), s"stress_cover_size_$s")
      // INCR and WRAP
      DitDahA1Formal.coverActive((dmaAwFire & (io.dma.aw.bits.burst === 1.U(2))) | (dmaArFire & (io.dma.ar.bits.burst === 1.U(2))), "stress_cover_burst_incr")
      DitDahA1Formal.coverActive((dmaAwFire & (io.dma.aw.bits.burst === 2.U(2))) | (dmaArFire & (io.dma.ar.bits.burst === 2.U(2))), "stress_cover_burst_wrap")
      // Zero-strobe write corner
      DitDahA1Formal.coverActive(dmaWFire & (io.dma.w.bits.strb === 0.U(dmaBytes)), "stress_cover_zero_strb")
      // Simultaneous AW + AR active & concurrent in-flight
      DitDahA1Formal.coverActive(io.dma.aw.valid & io.dma.ar.valid, "stress_cover_simultaneous_aw_ar")
      DitDahA1Formal.coverActive((awOutstanding =/= 0.U(outW)) & (arOutstanding =/= 0.U(outW)), "stress_cover_concurrent_inflight")
      // All-N simultaneous IRQ assertion & DMA-coupled IRQ
      DitDahA1Formal.coverActive(io.irq.lines === ((1 << numIrqs) - 1).U(numIrqs), "stress_cover_all_irqs_simultaneous")
      DitDahA1Formal.coverActive(dmaCoupledFire & (effTrigMask =/= 0.U(numIrqs)), "stress_cover_dma_coupled_irq")
      // Corner sweep completion
      DitDahA1Formal.coverActive(cornerSweepDone, "stress_cover_corner_sweep_done")

    DitDahA1Formal.livenessEnabled(parameter.enableFormalLayers):
      DitDahA1Formal.assertEventually(dmaAwFire, dmaBFire, "stress_live_dma_aw_to_b")
      DitDahA1Formal.assertEventually(dmaArFire, dmaRLastFire, "stress_live_dma_ar_to_rlast")
      DitDahA1Formal.assertEventually(softStop & dmaBusy, !dmaBusy | !softStop, "stress_live_soft_stop_drains")
      DitDahA1Formal.assertEventually(ctrlAwFire, io.ctrl.b.valid, "stress_live_ctrl_write_resp")
      DitDahA1Formal.assertEventually(ctrlArFire, io.ctrl.r.valid & io.ctrl.r.bits.last, "stress_live_ctrl_read_last")
