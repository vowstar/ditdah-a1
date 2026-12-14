// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.{ClockBundle, IrqLinesBundle, ResetBundle}
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import upickle.default.ReadWriter

case class DitDahA1SynthekePlicParameter(
  addressBits: Int = 34,
  dataBits: Int = 64,
  idBits: Int = 2,
  hartCount: Int = 1,
  enableSupervisorExternalInterrupt: Boolean = false,
  plicBase: BigInt = BigInt("0c000000", 16),
  plicSources: Int = 16,
  plicPriorityBits: Int = 3,
  stressIrqCount: Int = 0,
  enableFormalLayers: Boolean = false
) extends Parameter:
  require(addressBits >= 32 && addressBits <= 56)
  require(Set(64, 128, 256, 512).contains(dataBits))
  require(idBits >= 1)
  require(hartCount >= 1 && hartCount <= 16)
  require(plicSources >= 1 && plicSources <= 1023)
  require(plicPriorityBits >= 1 && plicPriorityBits <= 8)
  require(stressIrqCount >= 0 && (1 + stressIrqCount) <= plicSources)
  require(
    plicBase >= 0 && plicBase < (BigInt(1) << addressBits) && (plicBase & 3) == 0,
    f"plicBase 0x$plicBase%x must be 4-byte aligned and within $addressBits-bit address space"
  )

  def axiParameter: AxiParameter = AxiParameter(addressBits, dataBits, idBits)
  def plicParameter: DitDahA1Parameter = DitDahA1Parameter.uncached.copy(
    hartCount = hartCount,
    enableUserMode = enableSupervisorExternalInterrupt,
    enableSupervisorMode = enableSupervisorExternalInterrupt,
    enableInterrupts = true,
    plicSources = plicSources,
    plicPriorityBits = plicPriorityBits,
    enableFormalLayers = enableFormalLayers
  )

object DitDahA1SynthekePlicParameter:
  given ReadWriter[DitDahA1SynthekePlicParameter] = upickle.default.readwriter[ujson.Value].bimap(
    p => ujson.Obj(
      "addressBits" -> ujson.Num(p.addressBits),
      "dataBits" -> ujson.Num(p.dataBits),
      "idBits" -> ujson.Num(p.idBits),
      "hartCount" -> ujson.Num(p.hartCount),
      "enableSupervisorExternalInterrupt" -> ujson.Bool(p.enableSupervisorExternalInterrupt),
      "plicBase" -> ujson.Str(f"0x${p.plicBase}%x"),
      "plicSources" -> ujson.Num(p.plicSources),
      "plicPriorityBits" -> ujson.Num(p.plicPriorityBits),
      "stressIrqCount" -> ujson.Num(p.stressIrqCount),
      "enableFormalLayers" -> ujson.Bool(p.enableFormalLayers)
    ),
    v =>
      val o = v.obj
      val baseStr = o("plicBase").str
      val base = if baseStr.startsWith("0x") || baseStr.startsWith("0X") then BigInt(baseStr.drop(2), 16) else BigInt(baseStr)
      DitDahA1SynthekePlicParameter(
        addressBits = o("addressBits").num.toInt,
        dataBits = o("dataBits").num.toInt,
        idBits = o("idBits").num.toInt,
        hartCount = o("hartCount").num.toInt,
        enableSupervisorExternalInterrupt = o("enableSupervisorExternalInterrupt").bool,
        plicBase = base,
        plicSources = o("plicSources").num.toInt,
        plicPriorityBits = o("plicPriorityBits").num.toInt,
        stressIrqCount = o.get("stressIrqCount").map(_.num.toInt).getOrElse(0),
        enableFormalLayers = o.get("enableFormalLayers").exists(_.bool)
      )
  )

class DitDahA1SynthekePlicLayers(parameter: DitDahA1SynthekePlicParameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1SynthekePlicProbe(parameter: DitDahA1SynthekePlicParameter)
    extends DVBundle[DitDahA1SynthekePlicParameter, DitDahA1SynthekePlicLayers](parameter)

class DitDahA1SynthekePlicIO(parameter: DitDahA1SynthekePlicParameter) extends HWBundle(parameter):
  val clock = Flipped(new ClockBundle)
  val reset = Flipped(new ResetBundle)
  val axi = Flipped(new AxiBundle(parameter.axiParameter))
  val uartIrq = Flipped(new IrqLinesBundle(1))
  val stressIrq = Option.when(parameter.stressIrqCount > 0)(Flipped(new IrqLinesBundle(parameter.stressIrqCount)))
  val meip = Aligned(new IrqLinesBundle(parameter.hartCount))
  val seip = Option.when(parameter.enableSupervisorExternalInterrupt)(Aligned(new IrqLinesBundle(parameter.hartCount)))

@generator
object DitDahA1SynthekePlic
    extends Generator[DitDahA1SynthekePlicParameter, DitDahA1SynthekePlicLayers, DitDahA1SynthekePlicIO, DitDahA1SynthekePlicProbe]:
  override def moduleName(parameter: DitDahA1SynthekePlicParameter): String = "DitDahA1SynthekePlic"

  def architecture(parameter: DitDahA1SynthekePlicParameter) =
    val io = summon[Interface[DitDahA1SynthekePlicIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val plic = DitDahA1Plic.instantiate(parameter.plicParameter)
    plic.io.clock := io.clock.clock
    plic.io.reset := io.reset.reset

    val usedSources = 1 + parameter.stressIrqCount
    val lowBits: Referable[Bits] = io.stressIrq match
      case Some(sIrq) => sIrq.lines.asBits ## io.uartIrq.lines.asBits
      case None       => io.uartIrq.lines.asBits
    val srcBits = if parameter.plicSources == usedSources then lowBits
      else (0.B(parameter.plicSources - usedSources) ## lowBits)
    plic.io.sourceIrq := srcBits.asUInt
    plic.io.edgeTriggered := 0.U(parameter.plicSources)

    val meipPacked = (0 until parameter.hartCount).reverse.map(h => plic.io.meip(h).asBits).reduce(_ ## _).asUInt
    io.meip.lines := meipPacked
    io.seip.foreach { sOut =>
      val seipPacked = (0 until parameter.hartCount).reverse.map(h => plic.io.seip.get(h).asBits).reduce(_ ## _).asUInt
      sOut.lines := seipPacked
    }

    val busBytes = parameter.dataBits / 8
    val busShift = Integer.numberOfTrailingZeros(busBytes)
    val wordCount = parameter.dataBits / 32
    val wordShift = math.max(1, Integer.numberOfTrailingZeros(wordCount))

    // State: 0=IDLE, 1=WAIT_W, 2=SEND_REQ, 3=WAIT_RESP, 4=SEND_B, 5=SEND_R
    val state = RegInit(0.U(3))
    val isWrite = RegInit(false.B)
    val addrReg = RegInit(0.U(parameter.addressBits))
    val idReg = RegInit(0.U(parameter.idBits))
    val sizeReg = RegInit(2.U(3))
    val beatsLeft = RegInit(0.U(8))
    val burstErr = RegInit(false.B)
    val wWordReg = RegInit(0.U(32))
    val wStrbReg = RegInit(0.U(4))
    val rDataReg = RegInit(0.U(parameter.dataBits))
    val respErr = RegInit(false.B)

    def subW(a: Referable[UInt], b: Referable[UInt], w: Int)(using org.llvm.mlir.scalalib.capi.ir.Block): Referable[UInt] =
      (a - b).asBits.bits(w - 1, 0).asUInt

    def extractWord32(data: Referable[UInt], addr: Referable[UInt])(using org.llvm.mlir.scalalib.capi.ir.Block): Wire[UInt] =
      val lane = addr.asBits.bits(busShift - 1, 2).asUInt
      val out = Wire(UInt(32)); out := 0.U(32)
      for w <- 0 until wordCount do
        when(lane === w.U(wordShift)) {
          out := data.asBits.bits(32 * w + 31, 32 * w).asUInt
        }
      out

    def extractStrb4(strb: Referable[UInt], addr: Referable[UInt])(using org.llvm.mlir.scalalib.capi.ir.Block): Wire[UInt] =
      val lane = addr.asBits.bits(busShift - 1, 2).asUInt
      val out = Wire(UInt(4)); out := 0.U(4)
      for w <- 0 until wordCount do
        when(lane === w.U(wordShift)) {
          out := strb.asBits.bits(4 * w + 3, 4 * w).asUInt
        }
      out

    def placeWord32(word: Referable[UInt], addr: Referable[UInt])(using org.llvm.mlir.scalalib.capi.ir.Block): Wire[UInt] =
      val lane = addr.asBits.bits(busShift - 1, 2).asUInt
      val out = Wire(UInt(parameter.dataBits)); out := 0.U(parameter.dataBits)
      for w <- 0 until wordCount do
        when(lane === w.U(wordShift)) {
          val hiBits = parameter.dataBits - 32 * (w + 1)
          val loBits = 32 * w
          val placed = (hiBits > 0, loBits > 0) match
            case (true, true)   => (0.B(hiBits) ## word.asBits ## 0.B(loBits)).asUInt
            case (true, false)  => (0.B(hiBits) ## word.asBits).asUInt
            case (false, true)  => (word.asBits ## 0.B(loBits)).asUInt
            case (false, false) => word
          out := placed
        }
      out

    // Prioritize read or write cleanly when IDLE
    val acceptWrite = (state === 0.U(3)) & io.axi.aw.valid
    val acceptRead = (state === 0.U(3)) & !io.axi.aw.valid & io.axi.ar.valid
    io.axi.aw.ready := state === 0.U(3)
    io.axi.ar.ready := (state === 0.U(3)) & !io.axi.aw.valid
    io.axi.w.ready := (state === 1.U(3)) | acceptWrite

    val offsetAddr = subW(addrReg, parameter.plicBase.U(parameter.addressBits), parameter.addressBits)
    val fullAddr64 = if parameter.addressBits == 64 then offsetAddr
      else (0.B(64 - parameter.addressBits) ## offsetAddr.asBits).asUInt

    plic.io.memory.request.valid := state === 2.U(3)
    plic.io.memory.request.bits.cacheOperation := 0.U(2)
    plic.io.memory.request.bits.address := fullAddr64
    plic.io.memory.request.bits.data := (0.B(32) ## wWordReg.asBits).asUInt
    plic.io.memory.request.bits.size := sizeReg
    plic.io.memory.request.bits.mask := isWrite.?((0.B(4) ## wStrbReg.asBits).asUInt, 0.U(8))
    plic.io.memory.request.bits.tag := 0.U(8)
    plic.io.memory.request.bits.write := isWrite
    plic.io.memory.request.bits.fetch := false.B
    plic.io.memory.request.bits.privileged := true.B
    plic.io.memory.request.bits.atomic := false.B
    plic.io.memory.request.bits.atomicOperation := 0.U(5)
    plic.io.memory.request.bits.scEligible := false.B
    plic.io.memory.request.bits.refillSize := 0.U(3)
    plic.io.memory.response.ready := state === 3.U(3)

    io.axi.b.valid := state === 4.U(3)
    io.axi.b.bits.id := idReg
    io.axi.b.bits.resp := respErr.?(2.U(2), 0.U(2))

    io.axi.r.valid := state === 5.U(3)
    io.axi.r.bits.data := rDataReg
    io.axi.r.bits.id := idReg
    io.axi.r.bits.resp := respErr.?(2.U(2), 0.U(2))
    io.axi.r.bits.last := beatsLeft === 0.U(8)

    when(state === 0.U(3)) {
      when(acceptWrite) {
        val wBurst = io.axi.aw.bits.len =/= 0.U(8)
        isWrite := true.B
        addrReg := io.axi.aw.bits.addr
        idReg := io.axi.aw.bits.id
        sizeReg := io.axi.aw.bits.size
        burstErr := wBurst
        when(io.axi.w.valid) {
          wWordReg := extractWord32(io.axi.w.bits.data, io.axi.aw.bits.addr)
          wStrbReg := extractStrb4(io.axi.w.bits.strb, io.axi.aw.bits.addr)
          when(io.axi.w.bits.last) {
            when(wBurst) {
              respErr := true.B
              state := 4.U(3)
            }.otherwise {
              state := 2.U(3)
            }
          }.otherwise {
            state := 1.U(3)
          }
        }.otherwise {
          state := 1.U(3)
        }
      }.otherwise {
        when(acceptRead) {
          val rBurst = io.axi.ar.bits.len =/= 0.U(8)
          isWrite := false.B
          addrReg := io.axi.ar.bits.addr
          idReg := io.axi.ar.bits.id
          sizeReg := io.axi.ar.bits.size
          beatsLeft := io.axi.ar.bits.len
          burstErr := rBurst
          when(rBurst) {
            respErr := true.B
            rDataReg := 0.U(parameter.dataBits)
            state := 5.U(3)
          }.otherwise {
            state := 2.U(3)
          }
        }
      }
    }
    when(state === 1.U(3)) {
      when(io.axi.w.valid) {
        wWordReg := extractWord32(io.axi.w.bits.data, addrReg)
        wStrbReg := extractStrb4(io.axi.w.bits.strb, addrReg)
        when(io.axi.w.bits.last) {
          when(burstErr) {
            respErr := true.B
            state := 4.U(3)
          }.otherwise {
            state := 2.U(3)
          }
        }
      }
    }
    when(state === 2.U(3)) {
      when(plic.io.memory.request.ready) { state := 3.U(3) }
    }
    when(state === 3.U(3)) {
      when(plic.io.memory.response.valid) {
        respErr := plic.io.memory.response.bits.fault
        rDataReg := placeWord32(plic.io.memory.response.bits.data.asBits.bits(31, 0).asUInt, addrReg)
        state := isWrite.?(4.U(3), 5.U(3))
      }
    }
    when(state === 4.U(3)) {
      when(io.axi.b.ready) { state := 0.U(3) }
    }
    when(state === 5.U(3)) {
      when(io.axi.r.ready) {
        when(beatsLeft === 0.U(8)) { state := 0.U(3) }
          .otherwise { beatsLeft := subW(beatsLeft, 1.U(8), 8) }
      }
    }

    DitDahA1Formal.assumeEnabled(parameter.enableFormalLayers):
      val (awB, awW) = DitDahA1InterconnectFormal.packAxiAddress(parameter.axiParameter, io.axi.aw.bits)
      DitDahA1Formal.assumeDecoupledStable(io.axi.aw.valid, io.axi.aw.ready, awB, awW, "plic_assume_aw_stable")
      val (arB, arW) = DitDahA1InterconnectFormal.packAxiAddress(parameter.axiParameter, io.axi.ar.bits)
      DitDahA1Formal.assumeDecoupledStable(io.axi.ar.valid, io.axi.ar.ready, arB, arW, "plic_assume_ar_stable")

    DitDahA1Formal.safetyEnabled(parameter.enableFormalLayers):
      DitDahA1Formal.assertActive(state <= 5.U(3), "plic_state_legal")
      DitDahA1Formal.assertActive(!(burstErr & plic.io.memory.request.valid), "plic_burst_never_accesses_regs")
      DitDahA1Formal.assertActive(!(io.axi.b.valid & burstErr) | (io.axi.b.bits.resp === 2.U(2)), "plic_burst_write_slverr")
      DitDahA1Formal.assertActive(!(io.axi.r.valid & burstErr) | (io.axi.r.bits.resp === 2.U(2)), "plic_burst_read_slverr")
      DitDahA1Formal.assertActive(!(io.axi.b.valid & io.axi.aw.ready), "plic_b_excludes_aw_ready")
      DitDahA1Formal.assertActive(!(io.axi.r.valid & io.axi.ar.ready), "plic_r_excludes_ar_ready")
      val bBits = io.axi.b.bits.id.asBits ## io.axi.b.bits.resp.asBits
      DitDahA1Formal.assertDecoupledStable(io.axi.b.valid, io.axi.b.ready, bBits, parameter.idBits + 2, "plic_axi_b_stable")
      val rBits = io.axi.r.bits.id.asBits ## io.axi.r.bits.data.asBits ## io.axi.r.bits.resp.asBits ## io.axi.r.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(io.axi.r.valid, io.axi.r.ready, rBits, parameter.idBits + parameter.dataBits + 3, "plic_axi_r_stable")

    DitDahA1Formal.coverEnabled(parameter.enableFormalLayers):
      DitDahA1Formal.coverActive(io.axi.b.valid & io.axi.b.ready & (io.axi.b.bits.resp === 0.U(2)), "plic_cover_write_okay")
      DitDahA1Formal.coverActive(io.axi.b.valid & io.axi.b.ready & (io.axi.b.bits.resp === 2.U(2)), "plic_cover_write_slverr")
      DitDahA1Formal.coverActive(io.axi.r.valid & io.axi.r.ready & io.axi.r.bits.last & (io.axi.r.bits.resp === 0.U(2)), "plic_cover_read_okay")
      DitDahA1Formal.coverActive(io.axi.r.valid & io.axi.r.ready & io.axi.r.bits.last & (io.axi.r.bits.resp === 2.U(2)), "plic_cover_read_slverr")

    DitDahA1Formal.livenessEnabled(parameter.enableFormalLayers):
      DitDahA1Formal.assertEventually(io.axi.aw.valid & io.axi.aw.ready, io.axi.b.valid, "plic_live_write_response")
      DitDahA1Formal.assertEventually(io.axi.ar.valid & io.axi.ar.ready, io.axi.r.valid & io.axi.r.bits.last, "plic_live_read_last")
