// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.{AddressRange, ClockBundle, ResetBundle, given}
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import upickle.default.ReadWriter

case class DitDahA1AxiRouterParameter(
  addressBits: Int = 34,
  dataBits: Int = 64,
  idBits: Int = 2,
  uartRegion: AddressRange = AddressRange("uart", BigInt("10000000", 16), BigInt("1000", 16)),
  plicRegion: AddressRange = AddressRange("plic", BigInt("0c000000", 16), BigInt("04000000", 16)),
  memRegions: Vector[AddressRange] = Vector(
    AddressRange("bootrom", BigInt("00010000", 16), BigInt("00010000", 16)),
    AddressRange("ram", BigInt("80000000", 16), BigInt("02800000", 16))
  ),
  stressRegion: Option[AddressRange] = None,
  enableFormalLayers: Boolean = false
) extends Parameter derives ReadWriter:
  require(addressBits >= 32 && addressBits <= 56)
  require(Set(64, 128, 256, 512).contains(dataBits))
  require(idBits >= 1)
  private val addrSpaceLimit = BigInt(1) << addressBits
  private val allRegions = Vector(uartRegion, plicRegion) ++ stressRegion.toVector ++ memRegions
  for r <- allRegions do
    require(r.size > 0 && r.base >= 0 && r.end <= addrSpaceLimit, s"invalid router region $r for $addressBits-bit address")
  for i <- allRegions.indices; j <- (i + 1) until allRegions.size do
    require(!allRegions(i).overlaps(allRegions(j)), s"overlapping router regions ${allRegions(i)} and ${allRegions(j)}")
  def axiParameter: AxiParameter = AxiParameter(addressBits, dataBits, idBits)

class DitDahA1AxiRouterLayers(parameter: DitDahA1AxiRouterParameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1AxiRouterProbe(parameter: DitDahA1AxiRouterParameter)
    extends DVBundle[DitDahA1AxiRouterParameter, DitDahA1AxiRouterLayers](parameter)

class DitDahA1AxiRouterIO(parameter: DitDahA1AxiRouterParameter) extends HWBundle(parameter):
  val clock = Flipped(new ClockBundle)
  val reset = Flipped(new ResetBundle)
  val cpu = Flipped(new AxiBundle(parameter.axiParameter))
  val mem = Aligned(new AxiBundle(parameter.axiParameter))
  val uart = Aligned(new AxiBundle(parameter.axiParameter))
  val plic = Aligned(new AxiBundle(parameter.axiParameter))
  val stress = Option.when(parameter.stressRegion.nonEmpty)(Aligned(new AxiBundle(parameter.axiParameter)))

@generator
object DitDahA1AxiRouter
    extends Generator[DitDahA1AxiRouterParameter, DitDahA1AxiRouterLayers, DitDahA1AxiRouterIO, DitDahA1AxiRouterProbe]:
  override def moduleName(parameter: DitDahA1AxiRouterParameter): String = "DitDahA1AxiRouter"

  def architecture(parameter: DitDahA1AxiRouterParameter) =
    val io = summon[Interface[DitDahA1AxiRouterIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val addrW = parameter.addressBits
    val idW = parameter.idBits
    val dataW = parameter.dataBits

    val slaves = Seq(io.mem, io.uart, io.plic) ++ io.stress.toSeq
    val targetW = 3
    val errTarget = slaves.size.U(targetW)

    // Targets: 0=MEM, 1=UART, 2=PLIC, [3=STRESS], errTarget=ERROR
    def inRange(addr: Referable[UInt], r: AddressRange)(using org.llvm.mlir.scalalib.capi.ir.Block): Referable[Bool] =
      (addr >= r.base.U(addrW)) & (addr <= (r.end - 1).U(addrW))

    def decodeTarget(addr: Referable[UInt])(using org.llvm.mlir.scalalib.capi.ir.Block): Wire[UInt] =
      val t = Wire(UInt(targetW)); t := errTarget
      val hitMem = parameter.memRegions.foldLeft[Referable[Bool]](false.B)((acc, r) => acc | inRange(addr, r))
      when(hitMem) { t := 0.U(targetW) }
      when(inRange(addr, parameter.uartRegion)) { t := 1.U(targetW) }
      when(inRange(addr, parameter.plicRegion)) { t := 2.U(targetW) }
      parameter.stressRegion.foreach { sr =>
        when(inRange(addr, sr)) { t := 3.U(targetW) }
      }
      t

    def subW(a: Referable[UInt], b: Referable[UInt], w: Int)(using org.llvm.mlir.scalalib.capi.ir.Block): Referable[UInt] =
      (a - b).asBits.bits(w - 1, 0).asUInt

    // Write channel FSM: 0=IDLE, 1=ADDR, 2=DATA, 3=RESP
    val wState = RegInit(0.U(2))
    val wTarget = RegInit(errTarget)
    val wAddr = Reg(new AxiAddress(parameter.axiParameter))

    // Read channel FSM: 0=IDLE, 1=ADDR, 2=DATA
    val rState = RegInit(0.U(2))
    val rTarget = RegInit(errTarget)
    val rAddr = Reg(new AxiAddress(parameter.axiParameter))
    val rErrRem = RegInit(0.U(8))

    // Write path routing
    io.cpu.aw.ready := wState === 0.U(2)
    for (s, idx) <- slaves.zipWithIndex do
      s.aw.valid := (wState === 1.U(2)) & (wTarget === idx.U(targetW))
      s.aw.bits :<= wAddr
      s.w.valid := (wState === 2.U(2)) & (wTarget === idx.U(targetW)) & io.cpu.w.valid
      s.w.bits :<= io.cpu.w.bits
      s.b.ready := (wState === 3.U(2)) & (wTarget === idx.U(targetW)) & io.cpu.b.ready

    val selAwReady = Wire(Bool()); selAwReady := true.B
    val selWReady = Wire(Bool()); selWReady := true.B
    val selBValid = Wire(Bool()); selBValid := true.B
    val selBId = Wire(UInt(idW)); selBId := wAddr.id
    val selBResp = Wire(UInt(2)); selBResp := 3.U(2) // DECERR for unmapped
    for (s, idx) <- slaves.zipWithIndex do
      when(wTarget === idx.U(targetW)) {
        selAwReady := s.aw.ready
        selWReady := s.w.ready
        selBValid := s.b.valid
        selBId := s.b.bits.id
        selBResp := s.b.bits.resp
      }

    io.cpu.w.ready := (wState === 2.U(2)) & selWReady
    io.cpu.b.valid := (wState === 3.U(2)) & selBValid
    io.cpu.b.bits.id := selBId
    io.cpu.b.bits.resp := selBResp

    when(wState === 0.U(2)) {
      when(io.cpu.aw.valid) {
        wAddr :<= io.cpu.aw.bits
        wTarget := decodeTarget(io.cpu.aw.bits.addr)
        wState := 1.U(2)
      }
    }
    when(wState === 1.U(2)) {
      when(selAwReady) { wState := 2.U(2) }
    }
    when(wState === 2.U(2)) {
      when(io.cpu.w.valid & io.cpu.w.ready & io.cpu.w.bits.last) { wState := 3.U(2) }
    }
    when(wState === 3.U(2)) {
      when(io.cpu.b.valid & io.cpu.b.ready) { wState := 0.U(2) }
    }

    // Read path routing
    io.cpu.ar.ready := rState === 0.U(2)
    for (s, idx) <- slaves.zipWithIndex do
      s.ar.valid := (rState === 1.U(2)) & (rTarget === idx.U(targetW))
      s.ar.bits :<= rAddr
      s.r.ready := (rState === 2.U(2)) & (rTarget === idx.U(targetW)) & io.cpu.r.ready

    val selArReady = Wire(Bool()); selArReady := true.B
    val selRValid = Wire(Bool()); selRValid := true.B
    val selRData = Wire(UInt(dataW)); selRData := 0.U(dataW)
    val selRId = Wire(UInt(idW)); selRId := rAddr.id
    val selRResp = Wire(UInt(2)); selRResp := 3.U(2) // DECERR for unmapped
    val selRLast = Wire(Bool()); selRLast := rErrRem === 0.U(8)
    for (s, idx) <- slaves.zipWithIndex do
      when(rTarget === idx.U(targetW)) {
        selArReady := s.ar.ready
        selRValid := s.r.valid
        selRData := s.r.bits.data
        selRId := s.r.bits.id
        selRResp := s.r.bits.resp
        selRLast := s.r.bits.last
      }

    io.cpu.r.valid := (rState === 2.U(2)) & selRValid
    io.cpu.r.bits.data := selRData
    io.cpu.r.bits.id := selRId
    io.cpu.r.bits.resp := selRResp
    io.cpu.r.bits.last := selRLast

    when(rState === 0.U(2)) {
      when(io.cpu.ar.valid) {
        rAddr :<= io.cpu.ar.bits
        rTarget := decodeTarget(io.cpu.ar.bits.addr)
        rErrRem := io.cpu.ar.bits.len
        rState := 1.U(2)
      }
    }
    when(rState === 1.U(2)) {
      when(selArReady) { rState := 2.U(2) }
    }
    when(rState === 2.U(2)) {
      when(io.cpu.r.valid & io.cpu.r.ready) {
        when(selRLast) { rState := 0.U(2) }
          .otherwise { rErrRem := subW(rErrRem, 1.U(8), 8) }
      }
    }

    val axiParam = parameter.axiParameter
    DitDahA1Formal.assumeEnabled(parameter.enableFormalLayers):
      val (cpuAwBits, cpuAwW) = DitDahA1InterconnectFormal.packAxiAddress(axiParam, io.cpu.aw.bits)
      DitDahA1Formal.assumeDecoupledStable(io.cpu.aw.valid, io.cpu.aw.ready, cpuAwBits, cpuAwW, "router_assume_cpu_aw_stable")
      val (cpuArBits, cpuArW) = DitDahA1InterconnectFormal.packAxiAddress(axiParam, io.cpu.ar.bits)
      DitDahA1Formal.assumeDecoupledStable(io.cpu.ar.valid, io.cpu.ar.ready, cpuArBits, cpuArW, "router_assume_cpu_ar_stable")
      val cpuWBits = io.cpu.w.bits.data.asBits ## io.cpu.w.bits.strb.asBits ## io.cpu.w.bits.last.asBits
      DitDahA1Formal.assumeDecoupledStable(io.cpu.w.valid, io.cpu.w.ready, cpuWBits, dataW + dataW / 8 + 1, "router_assume_cpu_w_stable")
      for (s, idx) <- slaves.zipWithIndex do
        val bBits = s.b.bits.id.asBits ## s.b.bits.resp.asBits
        DitDahA1Formal.assumeDecoupledStable(s.b.valid, s.b.ready, bBits, idW + 2, s"router_assume_slave${idx}_b_stable")
        val rBits = s.r.bits.id.asBits ## s.r.bits.data.asBits ## s.r.bits.resp.asBits ## s.r.bits.last.asBits
        DitDahA1Formal.assumeDecoupledStable(s.r.valid, s.r.ready, rBits, idW + dataW + 3, s"router_assume_slave${idx}_r_stable")

    DitDahA1Formal.safetyEnabled(parameter.enableFormalLayers):
      // One-hot slave channel selection (never select two slaves simultaneously)
      val awOh = (for i <- slaves.indices; j <- (i + 1) until slaves.size yield !(slaves(i).aw.valid & slaves(j).aw.valid)).reduce(_ & _)
      val arOh = (for i <- slaves.indices; j <- (i + 1) until slaves.size yield !(slaves(i).ar.valid & slaves(j).ar.valid)).reduce(_ & _)
      val wOh = (for i <- slaves.indices; j <- (i + 1) until slaves.size yield !(slaves(i).w.valid & slaves(j).w.valid)).reduce(_ & _)
      DitDahA1Formal.assertActive(awOh, "router_aw_onehot")
      DitDahA1Formal.assertActive(arOh, "router_ar_onehot")
      DitDahA1Formal.assertActive(wOh, "router_w_onehot")

      // Address decode correctness for routed AW/AR requests
      val memAwHit = parameter.memRegions.foldLeft[Referable[Bool]](false.B)((acc, r) => acc | inRange(io.mem.aw.bits.addr, r))
      val memArHit = parameter.memRegions.foldLeft[Referable[Bool]](false.B)((acc, r) => acc | inRange(io.mem.ar.bits.addr, r))
      DitDahA1Formal.assertActive(!io.mem.aw.valid | memAwHit, "router_mem_aw_in_range")
      DitDahA1Formal.assertActive(!io.uart.aw.valid | inRange(io.uart.aw.bits.addr, parameter.uartRegion), "router_uart_aw_in_range")
      DitDahA1Formal.assertActive(!io.plic.aw.valid | inRange(io.plic.aw.bits.addr, parameter.plicRegion), "router_plic_aw_in_range")
      DitDahA1Formal.assertActive(!io.mem.ar.valid | memArHit, "router_mem_ar_in_range")
      DitDahA1Formal.assertActive(!io.uart.ar.valid | inRange(io.uart.ar.bits.addr, parameter.uartRegion), "router_uart_ar_in_range")
      DitDahA1Formal.assertActive(!io.plic.ar.valid | inRange(io.plic.ar.bits.addr, parameter.plicRegion), "router_plic_ar_in_range")
      for sr <- parameter.stressRegion; sp <- io.stress do
        DitDahA1Formal.assertActive(!sp.aw.valid | inRange(sp.aw.bits.addr, sr), "router_stress_aw_in_range")
        DitDahA1Formal.assertActive(!sp.ar.valid | inRange(sp.ar.bits.addr, sr), "router_stress_ar_in_range")

      // Unmapped targets return DECERR (2'b11) with matching transaction ID
      DitDahA1Formal.assertActive(!(io.cpu.b.valid & (wTarget === errTarget)) | ((io.cpu.b.bits.resp === 3.U(2)) & (io.cpu.b.bits.id === wAddr.id)), "router_unmapped_write_decerr")
      DitDahA1Formal.assertActive(!(io.cpu.r.valid & (rTarget === errTarget)) | ((io.cpu.r.bits.resp === 3.U(2)) & (io.cpu.r.bits.id === rAddr.id)), "router_unmapped_read_decerr")
      DitDahA1Formal.assertActive(rState =/= 3.U(2), "router_rstate_legal")

      // Downstream & upstream AXI4 channel stability under backpressure
      for (s, idx) <- slaves.zipWithIndex do
        val (awB, awW) = DitDahA1InterconnectFormal.packAxiAddress(axiParam, s.aw.bits)
        DitDahA1Formal.assertDecoupledStable(s.aw.valid, s.aw.ready, awB, awW, s"router_slave${idx}_aw_stable")
        val wB = s.w.bits.data.asBits ## s.w.bits.strb.asBits ## s.w.bits.last.asBits
        DitDahA1Formal.assertDecoupledStable(s.w.valid, s.w.ready, wB, dataW + dataW / 8 + 1, s"router_slave${idx}_w_stable")
        val (arB, arW) = DitDahA1InterconnectFormal.packAxiAddress(axiParam, s.ar.bits)
        DitDahA1Formal.assertDecoupledStable(s.ar.valid, s.ar.ready, arB, arW, s"router_slave${idx}_ar_stable")
      val cpuBBits = io.cpu.b.bits.id.asBits ## io.cpu.b.bits.resp.asBits
      DitDahA1Formal.assertDecoupledStable(io.cpu.b.valid, io.cpu.b.ready, cpuBBits, idW + 2, "router_cpu_b_stable")
      val cpuRBits = io.cpu.r.bits.id.asBits ## io.cpu.r.bits.data.asBits ## io.cpu.r.bits.resp.asBits ## io.cpu.r.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(io.cpu.r.valid, io.cpu.r.ready, cpuRBits, idW + dataW + 3, "router_cpu_r_stable")

    DitDahA1Formal.coverEnabled(parameter.enableFormalLayers):
      for t <- 0 to slaves.size do
        DitDahA1Formal.coverActive(io.cpu.b.valid & io.cpu.b.ready & (wTarget === t.U(targetW)), s"router_cover_write_target_$t")
        DitDahA1Formal.coverActive(io.cpu.r.valid & io.cpu.r.ready & io.cpu.r.bits.last & (rTarget === t.U(targetW)), s"router_cover_read_target_$t")

    DitDahA1Formal.livenessEnabled(parameter.enableFormalLayers):
      DitDahA1Formal.assertEventually(io.cpu.aw.valid & io.cpu.aw.ready, io.cpu.b.valid, "router_live_write_response")
      DitDahA1Formal.assertEventually(io.cpu.ar.valid & io.cpu.ar.ready, io.cpu.r.valid & io.cpu.r.bits.last, "router_live_read_last")
