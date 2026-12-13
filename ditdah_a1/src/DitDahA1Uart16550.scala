// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.{ClockBundle, IrqLinesBundle, ResetBundle, UartProtocol, UartSerialBundle}
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import upickle.default.ReadWriter

case class DitDahA1Uart16550Parameter(
  addressBits: Int = 34,
  dataBits: Int = 64,
  idBits: Int = 2,
  clockHz: Long = 40000000L,
  defaultBaud: Int = 115200,
  regShift: Int = 2,
  enableFormalLayers: Boolean = false
) extends Parameter derives ReadWriter:
  require(addressBits >= 32 && addressBits <= 56)
  require(Set(64, 128, 256, 512).contains(dataBits))
  require(idBits >= 1)
  require(clockHz > 0L && defaultBaud > 0)
  require(regShift >= 0 && regShift <= 3)

  def axiParameter: AxiParameter = AxiParameter(addressBits, dataBits, idBits)
  def resetDivisor: Int = UartProtocol.computeDivisor(clockHz, defaultBaud)

class DitDahA1Uart16550Layers(parameter: DitDahA1Uart16550Parameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1Uart16550Probe(parameter: DitDahA1Uart16550Parameter)
    extends DVBundle[DitDahA1Uart16550Parameter, DitDahA1Uart16550Layers](parameter)

class DitDahA1Uart16550IO(parameter: DitDahA1Uart16550Parameter) extends HWBundle(parameter):
  val clock = Flipped(new ClockBundle)
  val reset = Flipped(new ResetBundle)
  val axi = Flipped(new AxiBundle(parameter.axiParameter))
  val serial = Aligned(new UartSerialBundle(flowControl = false))
  val irq = Aligned(new IrqLinesBundle(1))

@generator
object DitDahA1Uart16550
    extends Generator[DitDahA1Uart16550Parameter, DitDahA1Uart16550Layers, DitDahA1Uart16550IO, DitDahA1Uart16550Probe]:
  override def moduleName(parameter: DitDahA1Uart16550Parameter): String = "DitDahA1Uart16550"

  def architecture(parameter: DitDahA1Uart16550Parameter) =
    val io = summon[Interface[DitDahA1Uart16550IO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    def addW(a: Referable[UInt], b: Referable[UInt], w: Int)(using org.llvm.mlir.scalalib.capi.ir.Block): Referable[UInt] =
      (a + b).asBits.bits(w - 1, 0).asUInt
    def subW(a: Referable[UInt], b: Referable[UInt], w: Int)(using org.llvm.mlir.scalalib.capi.ir.Block): Referable[UInt] =
      (a - b).asBits.bits(w - 1, 0).asUInt
    def readFifo(slots: Seq[Referable[UInt]], idx: Referable[UInt], w: Int)(using org.llvm.mlir.scalalib.capi.ir.Block): Wire[UInt] =
      val out = Wire(UInt(w)); out := 0.U(w)
      for i <- 0 until slots.size do when(idx === i.U(4)) { out := slots(i) }
      out
    def readBoolSlot(slots: Seq[Referable[Bool]], idx: Referable[UInt])(using org.llvm.mlir.scalalib.capi.ir.Block): Wire[Bool] =
      val out = Wire(Bool()); out := false.B
      for i <- 0 until slots.size do when(idx === i.U(4)) { out := slots(i) }
      out
    def parityBit(data: Referable[UInt], wls: Referable[UInt], eps: Referable[Bool], sp: Referable[Bool])(using org.llvm.mlir.scalalib.capi.ir.Block): Wire[Bool] =
      val bits = data.asBits
      val b0 = bits.bit(0); val b1 = bits.bit(1); val b2 = bits.bit(2); val b3 = bits.bit(3)
      val b4 = bits.bit(4); val b5 = bits.bit(5); val b6 = bits.bit(6); val b7 = bits.bit(7)
      val p5 = b0 ^ b1 ^ b2 ^ b3 ^ b4
      val p6 = p5 ^ b5
      val p7 = p6 ^ b6
      val p8 = p7 ^ b7
      val xorVal = Wire(Bool()); xorVal := p8
      when(wls === 0.U(2)) { xorVal := p5 }
      when(wls === 1.U(2)) { xorVal := p6 }
      when(wls === 2.U(2)) { xorVal := p7 }
      val out = Wire(Bool())
      out := sp.?(!eps, xorVal ^ !eps)
      out

    val busBytes = parameter.dataBits / 8
    val busShift = Integer.numberOfTrailingZeros(busBytes)

    // AXI4 write channel state (AW and W accepted independently or together)
    val awCaptured = RegInit(false.B)
    val wCaptured = RegInit(false.B)
    val bValid = RegInit(false.B)
    val awAddrReg = RegInit(0.U(parameter.addressBits))
    val awIdReg = RegInit(0.U(parameter.idBits))
    val awBurstErr = RegInit(false.B)
    val wDataReg = RegInit(0.U(parameter.dataBits))
    val wStrbReg = RegInit(0.U(busBytes))
    val bIdReg = RegInit(0.U(parameter.idBits))
    val bRespErr = RegInit(false.B)

    io.axi.aw.ready := !awCaptured & !bValid
    io.axi.w.ready := !wCaptured & !bValid
    io.axi.b.valid := bValid
    io.axi.b.bits.id := bIdReg
    io.axi.b.bits.resp := bRespErr.?(2.U(2), 0.U(2))

    val awFire = io.axi.aw.valid & io.axi.aw.ready
    val wFire = io.axi.w.valid & io.axi.w.ready
    val effAwAddr = awCaptured.?(awAddrReg, io.axi.aw.bits.addr)
    val effAwId = awCaptured.?(awIdReg, io.axi.aw.bits.id)
    val effAwBurstErr = awCaptured.?(awBurstErr, io.axi.aw.bits.len =/= 0.U(8))
    val effWData = wCaptured.?(wDataReg, io.axi.w.bits.data)
    val effWStrb = wCaptured.?(wStrbReg, io.axi.w.bits.strb)
    val wrComplete = (awCaptured | awFire) & (wCaptured | (wFire & io.axi.w.bits.last)) & !bValid

    when(io.axi.b.valid & io.axi.b.ready) { bValid := false.B }
    when(wrComplete) {
      awCaptured := false.B
      wCaptured := false.B
      awBurstErr := false.B
      bValid := true.B
      bIdReg := effAwId
      bRespErr := effAwBurstErr
    }.otherwise {
      when(awFire) {
        awCaptured := true.B
        awAddrReg := io.axi.aw.bits.addr
        awIdReg := io.axi.aw.bits.id
        awBurstErr := io.axi.aw.bits.len =/= 0.U(8)
      }
      when(wFire) {
        wDataReg := io.axi.w.bits.data
        wStrbReg := io.axi.w.bits.strb
        when(io.axi.w.bits.last) { wCaptured := true.B }
      }
    }

    // AXI4 read channel state
    val rValid = RegInit(false.B)
    val rDataReg = RegInit(0.U(parameter.dataBits))
    val rIdReg = RegInit(0.U(parameter.idBits))
    val rBeatsLeft = RegInit(0.U(8))
    val rRespErr = RegInit(false.B)
    io.axi.ar.ready := !rValid
    io.axi.r.valid := rValid
    io.axi.r.bits.data := rDataReg
    io.axi.r.bits.id := rIdReg
    io.axi.r.bits.resp := rRespErr.?(2.U(2), 0.U(2))
    io.axi.r.bits.last := rBeatsLeft === 0.U(8)
    val doRead = io.axi.ar.valid & io.axi.ar.ready
    val arBurstErr = io.axi.ar.bits.len =/= 0.U(8)

    // Register address decode (supports regShift = 0..3)
    val wrLane = effAwAddr.asBits.bits(busShift - 1, 0).asUInt
    val rdLane = io.axi.ar.bits.addr.asBits.bits(busShift - 1, 0).asUInt
    val wrReg = effAwAddr.asBits.bits(parameter.regShift + 2, parameter.regShift).asUInt
    val rdReg = io.axi.ar.bits.addr.asBits.bits(parameter.regShift + 2, parameter.regShift).asUInt
    val wrAligned = if parameter.regShift == 0 then true.B
      else effAwAddr.asBits.bits(parameter.regShift - 1, 0) === 0.B(parameter.regShift)
    val rdAligned = if parameter.regShift == 0 then true.B
      else io.axi.ar.bits.addr.asBits.bits(parameter.regShift - 1, 0) === 0.B(parameter.regShift)
    val wrInWindow = effAwAddr.asBits.bits(11, parameter.regShift + 3) === 0.B(12 - (parameter.regShift + 3))
    val rdInWindow = io.axi.ar.bits.addr.asBits.bits(11, parameter.regShift + 3) === 0.B(12 - (parameter.regShift + 3))

    val wrByte = Wire(UInt(8)); wrByte := 0.U(8)
    val wrStrbHit = Wire(Bool()); wrStrbHit := false.B
    for b <- 0 until busBytes do
      when(wrLane === b.U(busShift)) {
        wrByte := effWData.asBits.bits(8 * b + 7, 8 * b).asUInt
        wrStrbHit := effWStrb.asBits.bit(b)
      }
    val wrRegEn = wrComplete & !effAwBurstErr & wrAligned & wrInWindow & wrStrbHit
    val rdRegEn = doRead & !arBurstErr & rdAligned & rdInWindow

    // NS16550A registers
    val divisor = RegInit(parameter.resetDivisor.U(16))
    val lcr = RegInit(3.U(8))
    val mcr = RegInit(0.U(5))
    val ier = RegInit(0.U(4))
    val scr = RegInit(0.U(8))
    val fifoEnabled = RegInit(false.B)
    val rxTriggerSel = RegInit(0.U(2))

    val dlab = lcr.asBits.bit(7)
    val writeFcr = wrRegEn & (wrReg === 2.U(3))
    val flushRx = writeFcr & (wrByte.asBits.bit(1) | (wrByte.asBits.bit(0) =/= fifoEnabled))
    val flushTx = writeFcr & (wrByte.asBits.bit(2) | (wrByte.asBits.bit(0) =/= fifoEnabled))
    val writeThr = wrRegEn & (wrReg === 0.U(3)) & !dlab
    val writeIer = wrRegEn & (wrReg === 1.U(3)) & !dlab
    val readRbr = rdRegEn & (rdReg === 0.U(3)) & !dlab
    val readIir = rdRegEn & (rdReg === 2.U(3))
    val readLsr = rdRegEn & (rdReg === 5.U(3))
    val readMsr = rdRegEn & (rdReg === 6.U(3))

    // FIFOs (16-byte TX and RX)
    val txFifo = Seq.fill(16)(RegInit(0.U(8)))
    val txHead = RegInit(0.U(4))
    val txTail = RegInit(0.U(4))
    val txCount = RegInit(0.U(5))
    val threInterrupt = RegInit(true.B)

    val rxFifo = Seq.fill(16)(RegInit(0.U(8)))
    val rxErrors = Seq.fill(16)(RegInit(0.U(3)))
    val rxErrSlot = Seq.fill(16)(RegInit(false.B))
    val rxHead = RegInit(0.U(4))
    val rxTail = RegInit(0.U(4))
    val rxCount = RegInit(0.U(5))
    val rxOverrun = RegInit(false.B)

    // TX engine state: 0=IDLE, 1=START, 2=DATA, 3=PARITY, 4=STOP
    val txState = RegInit(0.U(3))
    val txTimer = RegInit(0.U(21))
    val txBitTicks = RegInit(16.U(20))
    val txStopTicks = RegInit(16.U(21))
    val txShift = RegInit(0.U(8))
    val txBitsLeft = RegInit(0.U(3))
    val txParityEn = RegInit(false.B)
    val txParityBit = RegInit(false.B)

    // RX engine state: 0=IDLE, 1=START, 2=DATA, 3=PARITY, 4=STOP, 5=WAIT_HIGH
    val rxState = RegInit(0.U(3))
    val rxTimer = RegInit(0.U(20))
    val rxBitTicks = RegInit(16.U(20))
    val rxShiftBits = Seq.fill(8)(RegInit(false.B))
    val rxIndex = RegInit(0.U(3))
    val rxLast = RegInit(7.U(3))
    val rxFormat = RegInit(0.U(3))
    val rxParityErr = RegInit(false.B)
    val rxParitySample = RegInit(false.B)
    val rxIdleTicks = RegInit(0.U(26))

    val effDiv = (divisor === 0.U(16)).?(1.U(16), divisor)
    val bitTicks = (effDiv.asBits ## 0.B(4)).asUInt
    val wls = lcr.asBits.bits(1, 0).asUInt
    val dataLast = addW(4.U(3), (0.B(1) ## wls.asBits).asUInt, 3)
    val stopTicks = Wire(UInt(21))
    stopTicks := (0.B(1) ## bitTicks.asBits).asUInt
    when(lcr.asBits.bit(2)) {
      stopTicks := (wls === 0.U(2)).?(
        addW((0.B(1) ## bitTicks.asBits).asUInt, (0.B(2) ## bitTicks.asBits.bits(19, 1)).asUInt, 21),
        (bitTicks.asBits ## 0.B(1)).asUInt
      )
    }

    val fifoCapacity = fifoEnabled.?(16.U(5), 1.U(5))
    val rxTrigger = Wire(UInt(5)); rxTrigger := 1.U(5)
    when(fifoEnabled) {
      when(rxTriggerSel === 1.U(2)) { rxTrigger := 4.U(5) }
      when(rxTriggerSel === 2.U(2)) { rxTrigger := 8.U(5) }
      when(rxTriggerSel === 3.U(2)) { rxTrigger := 14.U(5) }
    }

    // Serial TX & loopback / RX synchronizer
    val txBit = Wire(Bool()); txBit := true.B
    when(txState === 1.U(3)) { txBit := false.B }
    when(txState === 2.U(3)) { txBit := txShift.asBits.bit(0) }
    when(txState === 3.U(3)) { txBit := txParityBit }
    val serialTx = txBit & !lcr.asBits.bit(6)
    val loopback = mcr.asBits.bit(4)
    val serialRx = loopback.?(serialTx, io.serial.rx)
    io.serial.tx := loopback | serialTx

    val rxdSync1 = RegInit(true.B)
    val rxdSync2 = RegInit(true.B)
    rxdSync1 := serialRx
    rxdSync2 := rxdSync1
    val rxSample = rxdSync2

    // Modem status (CTS=1, DSR=1, RI=0, DCD=1 when not in loopback)
    val modemStatus = loopback.?(
      (mcr.asBits.bit(3).asBits ## mcr.asBits.bit(2).asBits ## mcr.asBits.bit(0).asBits ## mcr.asBits.bit(1).asBits).asUInt,
      11.U(4)
    )
    val modemPrev = RegInit(11.U(4))
    val modemDelta = RegInit(0.U(4))
    modemPrev := modemStatus
    val newDelta = ((modemStatus.asBits.bit(3) ^ modemPrev.asBits.bit(3)).asBits ##
      (modemPrev.asBits.bit(2) & !modemStatus.asBits.bit(2)).asBits ##
      (modemStatus.asBits.bit(1) ^ modemPrev.asBits.bit(1)).asBits ##
      (modemStatus.asBits.bit(0) ^ modemPrev.asBits.bit(0)).asBits).asUInt
    modemDelta := (readMsr.?(0.U(4), modemDelta).asBits | newDelta.asBits).asUInt

    // LSR, MSR, IIR, IRQ
    val anyRxErr = rxErrSlot.reduce[Referable[Bool]](_ | _)
    val headRxErrSlot = readBoolSlot(rxErrSlot, rxHead)
    val headRxErrBits = readFifo(rxErrors, rxHead, 3)
    val rxHeadData = readFifo(rxFifo, rxHead, 8)
    val txHeadData = readFifo(txFifo, txHead, 8)
    val lsrErrBits = ((rxCount =/= 0.U(5)) & headRxErrSlot).?(headRxErrBits, 0.U(3))
    val lsr = ((fifoEnabled & anyRxErr).asBits ##
      ((txCount === 0.U(5)) & (txState === 0.U(3))).asBits ##
      (txCount === 0.U(5)).asBits ##
      lsrErrBits.asBits ##
      rxOverrun.asBits ##
      (rxCount =/= 0.U(5)).asBits).asUInt
    val msr = (modemStatus.asBits ## modemDelta.asBits).asUInt

    // Character timeout threshold = 40 bit-times (~4 full 10-bit frames)
    val rxTimeoutTicks = ((0.B(1) ## bitTicks.asBits ## 0.B(5)).asUInt + (0.B(3) ## bitTicks.asBits ## 0.B(3)).asUInt)
      .asBits.bits(25, 0).asUInt

    val iirCode = Wire(UInt(4)); iirCode := 1.U(4)
    when(ier.asBits.bit(3) & (modemDelta =/= 0.U(4))) { iirCode := 0.U(4) }
    when(ier.asBits.bit(1) & threInterrupt) { iirCode := 2.U(4) }
    when(ier.asBits.bit(0) & fifoEnabled & (rxCount =/= 0.U(5)) & (rxIdleTicks >= rxTimeoutTicks)) { iirCode := 12.U(4) }
    when(ier.asBits.bit(0) & (rxCount >= rxTrigger)) { iirCode := 4.U(4) }
    when(ier.asBits.bit(2) & (lsr.asBits.bits(4, 1) =/= 0.B(4))) { iirCode := 6.U(4) }
    val iir = (fifoEnabled.asBits ## fifoEnabled.asBits ## 0.B(2) ## iirCode.asBits).asUInt

    io.irq.lines := (!iir.asBits.bit(0)).asBits.asUInt

    // Read register mux
    val rdByte = Wire(UInt(8)); rdByte := 0.U(8)
    when(rdReg === 0.U(3)) { rdByte := dlab.?(divisor.asBits.bits(7, 0).asUInt, (rxCount =/= 0.U(5)).?(rxHeadData, 0.U(8))) }
    when(rdReg === 1.U(3)) { rdByte := dlab.?(divisor.asBits.bits(15, 8).asUInt, (0.B(4) ## ier.asBits).asUInt) }
    when(rdReg === 2.U(3)) { rdByte := iir }
    when(rdReg === 3.U(3)) { rdByte := lcr }
    when(rdReg === 4.U(3)) { rdByte := (0.B(3) ## mcr.asBits).asUInt }
    when(rdReg === 5.U(3)) { rdByte := lsr }
    when(rdReg === 6.U(3)) { rdByte := msr }
    when(rdReg === 7.U(3)) { rdByte := scr }

    val rdWord = Wire(UInt(parameter.dataBits)); rdWord := 0.U(parameter.dataBits)
    for b <- 0 until busBytes do
      when(rdLane === b.U(busShift)) {
        val hiBits = parameter.dataBits - 8 * (b + 1)
        val loBits = 8 * b
        val placed = (hiBits > 0, loBits > 0) match
          case (true, true)   => (0.B(hiBits) ## rdByte.asBits ## 0.B(loBits)).asUInt
          case (true, false)  => (0.B(hiBits) ## rdByte.asBits).asUInt
          case (false, true)  => (rdByte.asBits ## 0.B(loBits)).asUInt
          case (false, false) => rdByte
        rdWord := placed
      }

    when(io.axi.r.valid & io.axi.r.ready) {
      when(rBeatsLeft === 0.U(8)) { rValid := false.B }
        .otherwise { rBeatsLeft := subW(rBeatsLeft, 1.U(8), 8) }
    }
    when(doRead) {
      rValid := true.B
      rDataReg := rdRegEn.?(rdWord, 0.U(parameter.dataBits))
      rIdReg := io.axi.ar.bits.id
      rBeatsLeft := io.axi.ar.bits.len
      rRespErr := arBurstErr
    }

    // Register writes
    when(wrRegEn) {
      when((wrReg === 0.U(3)) & dlab) { divisor := (divisor.asBits.bits(15, 8) ## wrByte.asBits).asUInt }
      when((wrReg === 1.U(3)) & dlab) { divisor := (wrByte.asBits ## divisor.asBits.bits(7, 0)).asUInt }
      when((wrReg === 1.U(3)) & !dlab) { ier := wrByte.asBits.bits(3, 0).asUInt }
      when(wrReg === 2.U(3)) {
        fifoEnabled := wrByte.asBits.bit(0)
        rxTriggerSel := wrByte.asBits.bits(7, 6).asUInt
      }
      when(wrReg === 3.U(3)) { lcr := wrByte }
      when(wrReg === 4.U(3)) { mcr := wrByte.asBits.bits(4, 0).asUInt }
      when(wrReg === 7.U(3)) { scr := wrByte }
    }

    // TX FIFO control & THRE interrupt
    val txTake = !flushTx & (txCount =/= 0.U(5)) &
      ((txState === 0.U(3)) | ((txState === 4.U(3)) & (txTimer === 0.U(21))))
    val txPush = writeThr & ((txCount < fifoCapacity) | txTake)

    when(flushTx) {
      txHead := 0.U(4)
      txTail := 0.U(4)
      txCount := 0.U(5)
      threInterrupt := true.B
    }.otherwise {
      for i <- 0 until 16 do when(txPush & (txTail === i.U(4))) { txFifo(i) := wrByte }
      when(txPush) { txTail := addW(txTail, 1.U(4), 4) }
      when(txTake) { txHead := addW(txHead, 1.U(4), 4) }
      when(txPush & !txTake) { txCount := addW(txCount, 1.U(5), 5) }
      when(!txPush & txTake) { txCount := subW(txCount, 1.U(5), 5) }
      when(writeThr | (readIir & (iirCode === 2.U(4)))) { threInterrupt := false.B }
      when((txTake & (txCount === 1.U(5)) & !txPush) |
        (writeIer & wrByte.asBits.bit(1) & !ier.asBits.bit(1) & (txCount === 0.U(5)))) {
        threInterrupt := true.B
      }
    }

    // TX shift state machine
    when(txTake) {
      txState := 1.U(3)
      txTimer := subW((0.B(1) ## bitTicks.asBits).asUInt, 1.U(21), 21)
      txBitTicks := bitTicks
      txStopTicks := stopTicks
      txShift := txHeadData
      txBitsLeft := dataLast
      txParityEn := lcr.asBits.bit(3)
      txParityBit := parityBit(txHeadData, wls, lcr.asBits.bit(4), lcr.asBits.bit(5))
    }.otherwise {
      when(txTimer =/= 0.U(21)) {
        txTimer := subW(txTimer, 1.U(21), 21)
      }.otherwise {
        when(txState === 1.U(3)) {
          txState := 2.U(3)
          txTimer := subW((0.B(1) ## txBitTicks.asBits).asUInt, 1.U(21), 21)
        }
        when(txState === 2.U(3)) {
          when(txBitsLeft =/= 0.U(3)) {
            txShift := (0.B(1) ## txShift.asBits.bits(7, 1)).asUInt
            txBitsLeft := subW(txBitsLeft, 1.U(3), 3)
            txTimer := subW((0.B(1) ## txBitTicks.asBits).asUInt, 1.U(21), 21)
          }.otherwise {
            when(txParityEn) {
              txState := 3.U(3)
              txTimer := subW((0.B(1) ## txBitTicks.asBits).asUInt, 1.U(21), 21)
            }.otherwise {
              txState := 4.U(3)
              txTimer := subW(txStopTicks, 1.U(21), 21)
            }
          }
        }
        when(txState === 3.U(3)) {
          txState := 4.U(3)
          txTimer := subW(txStopTicks, 1.U(21), 21)
        }
        when(txState === 4.U(3)) {
          txState := 0.U(3)
        }
      }
    }

    // RX FIFO control
    val rxShiftWord = rxShiftBits.reverse.map(_.asBits).reduce(_ ## _).asUInt
    val rxReceived = (rxState === 4.U(3)) & (rxTimer === 0.U(20))
    val rxNewErr = ((!rxSample & (rxShiftWord === 0.U(8)) & !rxParitySample).asBits ##
      (!rxSample).asBits ## rxParityErr.asBits).asUInt
    val rxPop = readRbr & (rxCount =/= 0.U(5))
    val rxPush = rxReceived & ((rxCount < fifoCapacity) | rxPop)

    when(flushRx) {
      rxHead := 0.U(4)
      rxTail := 0.U(4)
      rxCount := 0.U(5)
      rxOverrun := false.B
      rxIdleTicks := 0.U(26)
      for i <- 0 until 16 do rxErrSlot(i) := false.B
    }.otherwise {
      when(readLsr) { rxOverrun := false.B }
      for i <- 0 until 16 do when((readLsr | rxPop) & (rxHead === i.U(4))) { rxErrSlot(i) := false.B }
      when(rxPop) { rxHead := addW(rxHead, 1.U(4), 4) }
      for i <- 0 until 16 do
        when(rxPush & (rxTail === i.U(4))) {
          rxFifo(i) := rxShiftWord
          rxErrors(i) := rxNewErr
          rxErrSlot(i) := rxNewErr =/= 0.U(3)
        }
      when(rxPush) { rxTail := addW(rxTail, 1.U(4), 4) }
      when(rxReceived & !rxPush) { rxOverrun := true.B }
      when(rxPush & !rxPop) { rxCount := addW(rxCount, 1.U(5), 5) }
      when(!rxPush & rxPop) { rxCount := subW(rxCount, 1.U(5), 5) }
      when(rxReceived | rxPop | (rxCount === 0.U(5))) {
        rxIdleTicks := 0.U(26)
      }.otherwise {
        when(rxIdleTicks < rxTimeoutTicks) {
          rxIdleTicks := addW(rxIdleTicks, 1.U(26), 26)
        }
      }
    }

    // RX shift state machine
    when(rxTimer =/= 0.U(20)) {
      rxTimer := subW(rxTimer, 1.U(20), 20)
    }.otherwise {
      when(rxState === 0.U(3)) {
        when(!rxSample) {
          rxState := 1.U(3)
          rxTimer := subW((0.B(1) ## bitTicks.asBits.bits(19, 1)).asUInt, 1.U(20), 20)
          rxBitTicks := bitTicks
          rxLast := dataLast
          rxFormat := lcr.asBits.bits(5, 3).asUInt
        }
      }
      when(rxState === 1.U(3)) {
        when(rxSample) {
          rxState := 0.U(3)
        }.otherwise {
          rxState := 2.U(3)
          rxTimer := subW(rxBitTicks, 1.U(20), 20)
          for b <- 0 until 8 do rxShiftBits(b) := false.B
          rxIndex := 0.U(3)
          rxParityErr := false.B
          rxParitySample := false.B
        }
      }
      when(rxState === 2.U(3)) {
        for b <- 0 until 8 do when(rxIndex === b.U(3)) { rxShiftBits(b) := rxSample }
        rxTimer := subW(rxBitTicks, 1.U(20), 20)
        when(rxIndex === rxLast) {
          rxState := rxFormat.asBits.bit(0).?(3.U(3), 4.U(3))
        }.otherwise {
          rxIndex := addW(rxIndex, 1.U(3), 3)
        }
      }
      when(rxState === 3.U(3)) {
        rxParitySample := rxSample
        val expectedP = parityBit(rxShiftWord, rxLast.asBits.bits(1, 0).asUInt, rxFormat.asBits.bit(1), rxFormat.asBits.bit(2))
        rxParityErr := rxSample =/= expectedP
        rxState := 4.U(3)
        rxTimer := subW(rxBitTicks, 1.U(20), 20)
      }
      when(rxState === 4.U(3)) {
        rxState := rxSample.?(0.U(3), 5.U(3))
      }
      when(rxState === 5.U(3)) {
        when(rxSample) { rxState := 0.U(3) }
      }
    }

    DitDahA1Formal.safetyEnabled(parameter.enableFormalLayers):
      // FIFO count bounds match active capacity (1 in 16450 mode, 16 in 16550A FIFO mode)
      DitDahA1Formal.assertActive(txCount <= fifoCapacity, "uart_tx_count_bounded")
      DitDahA1Formal.assertActive(rxCount <= fifoCapacity, "uart_rx_count_bounded")
      // Multi-beat bursts return SLVERR and suppress register side effects
      DitDahA1Formal.assertActive(!(wrComplete & effAwBurstErr & wrRegEn), "uart_burst_write_no_side_effect")
      DitDahA1Formal.assertActive(!(doRead & arBurstErr & rdRegEn), "uart_burst_read_no_side_effect")
      // AXI4 channel mutual exclusion and response stability
      DitDahA1Formal.assertActive(!(io.axi.b.valid & io.axi.aw.ready), "uart_b_excludes_aw_ready")
      DitDahA1Formal.assertActive(!(io.axi.b.valid & io.axi.w.ready), "uart_b_excludes_w_ready")
      DitDahA1Formal.assertActive(!(io.axi.r.valid & io.axi.ar.ready), "uart_r_excludes_ar_ready")
      val bBits = io.axi.b.bits.id.asBits ## io.axi.b.bits.resp.asBits
      DitDahA1Formal.assertDecoupledStable(io.axi.b.valid, io.axi.b.ready, bBits, parameter.idBits + 2, "uart_axi_b_stable")
      val rBits = io.axi.r.bits.id.asBits ## io.axi.r.bits.data.asBits ## io.axi.r.bits.resp.asBits ## io.axi.r.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(io.axi.r.valid, io.axi.r.ready, rBits, parameter.idBits + parameter.dataBits + 3, "uart_axi_r_stable")
      // TX line idles high when idle, not sending break, or in loopback
      DitDahA1Formal.assertActive(!(txState === 0.U(3) & !lcr.asBits.bit(6)) | io.serial.tx, "uart_tx_idle_high")
      // IRQ matches !IIR[0]
      DitDahA1Formal.assertActive(io.irq.lines.asBits.bit(0) === !iir.asBits.bit(0), "uart_irq_matches_iir")

    DitDahA1Formal.coverEnabled(parameter.enableFormalLayers):
      DitDahA1Formal.coverActive(wrComplete, "uart_cover_axi_write")
      DitDahA1Formal.coverActive(io.axi.b.valid & io.axi.b.ready & (io.axi.b.bits.resp === 2.U(2)), "uart_cover_write_slverr")
      DitDahA1Formal.coverActive(io.axi.r.valid & io.axi.r.ready, "uart_cover_axi_read")
      DitDahA1Formal.coverActive(io.axi.r.valid & io.axi.r.ready & (io.axi.r.bits.resp === 2.U(2)), "uart_cover_read_slverr")
      DitDahA1Formal.coverActive(io.irq.lines.asBits.bit(0), "uart_cover_irq_asserted")
      DitDahA1Formal.coverActive(txState =/= 0.U(3), "uart_cover_tx_active")

    DitDahA1Formal.livenessEnabled(parameter.enableFormalLayers):
      DitDahA1Formal.assertEventually(awFire, io.axi.b.valid, "uart_live_write_response")
      DitDahA1Formal.assertEventually(doRead, io.axi.r.valid & io.axi.r.bits.last, "uart_live_read_last")
