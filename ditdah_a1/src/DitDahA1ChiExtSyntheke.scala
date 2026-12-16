// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.*
import java.nio.file.{Files, Path}
import me.jiuyang.syntheke.{generator as synGenerator, *}
import me.jiuyang.syntheke.circt.Elaborator
import me.jiuyang.syntheke.zaozi.zaozi
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import upickle.default.{ReadWriter, writeJs}

// -----------------------------------------------------------------------------
// Syntheke-ready Clock/Reset Fanout and AXI5 / CHI-E Boundary Adapters
// -----------------------------------------------------------------------------

case class DitDahA1ChiExtClkParam(frequencyHz: Long = 100000000L) extends Parameter derives ReadWriter
class DitDahA1ChiExtClkLayers(p: DitDahA1ChiExtClkParam) extends LayerInterface(p):
  def layers = Seq.empty
class DitDahA1ChiExtClkProbe(p: DitDahA1ChiExtClkParam) extends DVBundle[DitDahA1ChiExtClkParam, DitDahA1ChiExtClkLayers](p)
class DitDahA1ChiExtClkIO(p: DitDahA1ChiExtClkParam) extends HWBundle(p):
  val in = Flipped(new ClockBundle)
  val a  = Aligned(new ClockBundle)
  val b  = Aligned(new ClockBundle)

@generator
object DitDahA1ChiExtClkDist
    extends Generator[DitDahA1ChiExtClkParam, DitDahA1ChiExtClkLayers, DitDahA1ChiExtClkIO, DitDahA1ChiExtClkProbe]:
  override def moduleName(p: DitDahA1ChiExtClkParam): String = "DitDahA1ChiExtClkDist"
  def architecture(p: DitDahA1ChiExtClkParam) =
    val io = summon[Interface[DitDahA1ChiExtClkIO]]
    io.a.clock := io.in.clock
    io.b.clock := io.in.clock

case class DitDahA1ChiExtRstParam(activeHigh: Boolean = true, synchronous: Boolean = true) extends Parameter derives ReadWriter
class DitDahA1ChiExtRstLayers(p: DitDahA1ChiExtRstParam) extends LayerInterface(p):
  def layers = Seq.empty
class DitDahA1ChiExtRstProbe(p: DitDahA1ChiExtRstParam) extends DVBundle[DitDahA1ChiExtRstParam, DitDahA1ChiExtRstLayers](p)
class DitDahA1ChiExtRstIO(p: DitDahA1ChiExtRstParam) extends HWBundle(p):
  val in = Flipped(new ResetBundle)
  val a  = Aligned(new ResetBundle)
  val b  = Aligned(new ResetBundle)

@generator
object DitDahA1ChiExtRstDist
    extends Generator[DitDahA1ChiExtRstParam, DitDahA1ChiExtRstLayers, DitDahA1ChiExtRstIO, DitDahA1ChiExtRstProbe]:
  override def moduleName(p: DitDahA1ChiExtRstParam): String = "DitDahA1ChiExtRstDist"
  def architecture(p: DitDahA1ChiExtRstParam) =
    val io = summon[Interface[DitDahA1ChiExtRstIO]]
    io.a.reset := io.in.reset
    io.b.reset := io.in.reset

/** Syntheke wrapper around DitDahA1ChiSnfAxiBridge with protocol-typed CHI-E and AXI5 ports. */
class DitDahA1ChiSnfAxi5PortLayers(p: DitDahA1ChiSnfAxiBridgeParameter) extends LayerInterface(p):
  def layers = if p.formalEnabled then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty
class DitDahA1ChiSnfAxi5PortProbe(p: DitDahA1ChiSnfAxiBridgeParameter)
    extends DVBundle[DitDahA1ChiSnfAxiBridgeParameter, DitDahA1ChiSnfAxi5PortLayers](p)
class DitDahA1ChiSnfAxi5PortIO(p: DitDahA1ChiSnfAxiBridgeParameter) extends HWBundle(p):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val chi    = Flipped(new ChiELinkPort(p.chi, hasSnp = false))
  val axi5   = Aligned(new Axi5Bundle(p.axi5Parameter))
  val status = Aligned(new PulseBundle)

@generator
object DitDahA1ChiSnfAxi5Port
    extends Generator[
      DitDahA1ChiSnfAxiBridgeParameter,
      DitDahA1ChiSnfAxi5PortLayers,
      DitDahA1ChiSnfAxi5PortIO,
      DitDahA1ChiSnfAxi5PortProbe
    ]:
  override def moduleName(p: DitDahA1ChiSnfAxiBridgeParameter): String = "DitDahA1ChiSnfAxi5Port"
  def architecture(p: DitDahA1ChiSnfAxiBridgeParameter) =
    require(p.enableAxi5, "DitDahA1ChiSnfAxi5Port requires enableAxi5 = true")
    val io = summon[Interface[DitDahA1ChiSnfAxi5PortIO]]
    val br = DitDahA1ChiSnfAxiBridge.instantiate(p)
    br.io.clock.clock := io.clock.clock
    br.io.reset.reset := io.reset.reset
    br.io.txEnable    := true.B
    br.io.chi         :<>= io.chi
    io.axi5           :<>= br.io.axi5.get
    io.status.tick    := br.io.idle

    if p.formalEnabled then
      val formalClk = io.clock.clock
      val formalRst = io.reset.reset
      val fAwPay = io.axi5.aw.bits.addr.asBits ## io.axi5.aw.bits.id.asBits ## io.axi5.aw.bits.len.asBits ##
        io.axi5.aw.bits.size.asBits ## io.axi5.aw.bits.burst.asBits
      val fArPay = io.axi5.ar.bits.addr.asBits ## io.axi5.ar.bits.id.asBits ## io.axi5.ar.bits.len.asBits ##
        io.axi5.ar.bits.size.asBits ## io.axi5.ar.bits.burst.asBits
      val fWPay = io.axi5.w.bits.data.asBits ## io.axi5.w.bits.strb.asBits ## io.axi5.w.bits.last.asBits
      layer("Formal"):
        given ClockScope = ClockScope.posedge(formalClk)
        given ResetScope = ResetScope.syncActiveHigh(formalRst)
        layer("Assume"):
          val prevRStall = RegInit(false.B)
          val prevBStall = RegInit(false.B)
          prevRStall := io.axi5.r.valid & !io.axi5.r.ready
          prevBStall := io.axi5.b.valid & !io.axi5.b.ready
          DitDahA1Formal.assumeActive(!prevRStall | io.axi5.r.valid, "chi_snf_port_assume_r_valid_stable")
          DitDahA1Formal.assumeActive(!prevBStall | io.axi5.b.valid, "chi_snf_port_assume_b_valid_stable")
        layer("Safety"):
          DitDahA1Formal.assertActive(
            !(io.axi5.aw.valid | io.axi5.ar.valid | io.axi5.w.valid) | !io.status.tick,
            "chi_snf_port_not_idle_during_axi_req"
          )
          DitDahA1Formal.assertActive(!io.axi5.aw.valid | !io.axi5.aw.bits.lock, "chi_snf_port_aw_no_lock")
          DitDahA1Formal.assertActive(!io.axi5.ar.valid | !io.axi5.ar.bits.lock, "chi_snf_port_ar_no_lock")
          DitDahA1Formal.assertDecoupledStable(io.axi5.aw.valid, io.axi5.aw.ready, fAwPay, p.axiAddressBits + p.axiIdBits + 13, "chi_snf_port_aw_stable")
          DitDahA1Formal.assertDecoupledStable(io.axi5.ar.valid, io.axi5.ar.ready, fArPay, p.axiAddressBits + p.axiIdBits + 13, "chi_snf_port_ar_stable")
          DitDahA1Formal.assertDecoupledStable(io.axi5.w.valid, io.axi5.w.ready, fWPay, p.axiDataBits + (p.axiDataBits / 8) + 1, "chi_snf_port_w_stable")
          io.axi5.awakeup.foreach { wake =>
            DitDahA1Formal.assertActive(!(io.axi5.aw.valid | io.axi5.ar.valid) | wake, "chi_snf_port_awakeup_guards_req")
          }
        layer("Cover"):
          DitDahA1Formal.coverActive(io.status.tick, "chi_snf_port_cover_idle")
          DitDahA1Formal.coverActive(io.chi.rxLinkActiveReq, "chi_snf_port_cover_link_req")
          DitDahA1Formal.coverActive(io.axi5.ar.valid & io.axi5.ar.ready, "chi_snf_port_cover_ar_fire")
          DitDahA1Formal.coverActive(io.axi5.aw.valid & io.axi5.aw.ready, "chi_snf_port_cover_aw_fire")

/** Minimal AXI5 protocol endpoint stub for Axi5Protocol negotiation and AXI4 degradation checks. */
case class DitDahA1Axi5StubParam(
  addressBits: Int = 48,
  dataBits: Int = 128,
  idBits: Int = 4,
  regionBits: Int = 4,
  userBits: Int = 0,
  atomicTransactions: Boolean = true,
  wakeup: Boolean = true,
  poison: Boolean = false,
  enableFormalLayers: Boolean = false
) extends Parameter derives ReadWriter:
  def axi5Parameter: Axi5Parameter = Axi5Parameter(
    addressBits = addressBits,
    dataBits = dataBits,
    idBits = idBits,
    regionBits = regionBits,
    userBits = userBits,
    atomicTransactions = atomicTransactions,
    wakeup = wakeup,
    poison = poison
  )

class DitDahA1Axi5StubLayers(p: DitDahA1Axi5StubParam) extends LayerInterface(p):
  def layers = if p.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty
class DitDahA1Axi5StubProbe(p: DitDahA1Axi5StubParam) extends DVBundle[DitDahA1Axi5StubParam, DitDahA1Axi5StubLayers](p)
class DitDahA1Axi5MasterStubIO(p: DitDahA1Axi5StubParam) extends HWBundle(p):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val axi5   = Aligned(new Axi5Bundle(p.axi5Parameter))
  val status = Aligned(new PulseBundle)

class DitDahA1Axi5SlaveStubIO(p: DitDahA1Axi5StubParam) extends HWBundle(p):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val axi5   = Flipped(new Axi5Bundle(p.axi5Parameter))
  val status = Aligned(new PulseBundle)

@generator
object DitDahA1Axi5MasterStub
    extends Generator[DitDahA1Axi5StubParam, DitDahA1Axi5StubLayers, DitDahA1Axi5MasterStubIO, DitDahA1Axi5StubProbe]:
  override def moduleName(p: DitDahA1Axi5StubParam): String = "DitDahA1Axi5MasterStub"
  def architecture(p: DitDahA1Axi5StubParam) =
    val io = summon[Interface[DitDahA1Axi5MasterStubIO]]
    val a = io.axi5
    a.aw.valid := false.B
    a.aw.bits.id := 0.U(p.idBits)
    a.aw.bits.addr := 0.U(p.addressBits)
    a.aw.bits.len := 0.U(8)
    a.aw.bits.size := 0.U(3)
    a.aw.bits.burst := 1.U(2)
    a.aw.bits.lock := false.B
    a.aw.bits.cache := 0.U(4)
    a.aw.bits.prot := 0.U(3)
    a.aw.bits.qos := 0.U(4)
    a.aw.bits.region.foreach(_ := 0.U(p.regionBits))
    a.aw.bits.user.foreach(_ := 0.U(p.userBits))
    a.aw.bits.atop.foreach(_ := 0.U(6))
    a.w.valid := false.B
    a.w.bits.data := 0.U(p.dataBits)
    a.w.bits.strb := 0.U(p.dataBits / 8)
    a.w.bits.last := true.B
    a.w.bits.user.foreach(_ := 0.U(p.userBits))
    a.w.bits.poison.foreach(_ := 0.U(p.axi5Parameter.poisonBits))
    a.b.ready := true.B
    a.ar.valid := false.B
    a.ar.bits.id := 0.U(p.idBits)
    a.ar.bits.addr := 0.U(p.addressBits)
    a.ar.bits.len := 0.U(8)
    a.ar.bits.size := 0.U(3)
    a.ar.bits.burst := 1.U(2)
    a.ar.bits.lock := false.B
    a.ar.bits.cache := 0.U(4)
    a.ar.bits.prot := 0.U(3)
    a.ar.bits.qos := 0.U(4)
    a.ar.bits.region.foreach(_ := 0.U(p.regionBits))
    a.ar.bits.user.foreach(_ := 0.U(p.userBits))
    a.r.ready := true.B
    a.awakeup.foreach(_ := false.B)
    val statusPulse = Wire(Bool())
    statusPulse := a.r.valid | a.b.valid
    io.status.tick := statusPulse

    if p.enableFormalLayers then
      val formalClk = io.clock.clock
      val formalRst = io.reset.reset
      layer("Formal"):
        given ClockScope = ClockScope.posedge(formalClk)
        given ResetScope = ResetScope.syncActiveHigh(formalRst)
        layer("Assume"):
          // Non-exclusive reads (ar.bits.lock == 0) never receive EXOKAY (2'b01) per AXI5 A3.4.4.
          DitDahA1Formal.assumeActive(!a.r.valid | (a.r.bits.resp =/= 1.U(2)), "axi5_mstub_assume_r_resp_no_exokay")
        layer("Safety"):
          DitDahA1Formal.assertActive(!a.aw.valid & !a.w.valid & !a.ar.valid, "axi5_mstub_quiescent_outputs")
          DitDahA1Formal.assertActive(a.b.ready & a.r.ready, "axi5_mstub_resp_ready")
          a.aw.bits.atop.foreach(atop => DitDahA1Formal.assertActive(atop === 0.U(6), "axi5_mstub_atop_zero"))
          a.awakeup.foreach(wake => DitDahA1Formal.assertActive(!wake, "axi5_mstub_wakeup_low"))
          DitDahA1Formal.assertActive(io.status.tick === (a.r.valid | a.b.valid), "axi5_mstub_status_exact")
        layer("Cover"):
          DitDahA1Formal.coverActive(io.status.tick, "axi5_mstub_cover_resp_seen")
          DitDahA1Formal.coverActive(!io.status.tick, "axi5_mstub_cover_idle")

@generator
object DitDahA1Axi5SlaveStub
    extends Generator[DitDahA1Axi5StubParam, DitDahA1Axi5StubLayers, DitDahA1Axi5SlaveStubIO, DitDahA1Axi5StubProbe]:
  override def moduleName(p: DitDahA1Axi5StubParam): String = "DitDahA1Axi5SlaveStub"
  def architecture(p: DitDahA1Axi5StubParam) =
    val io = summon[Interface[DitDahA1Axi5SlaveStubIO]]
    val a = io.axi5
    a.aw.ready := true.B
    a.w.ready := true.B
    a.b.valid := false.B
    a.b.bits.id := 0.U(p.idBits)
    a.b.bits.resp := 0.U(2)
    a.b.bits.user.foreach(_ := 0.U(p.userBits))
    a.ar.ready := true.B
    a.r.valid := false.B
    a.r.bits.id := 0.U(p.idBits)
    a.r.bits.data := 0.U(p.dataBits)
    a.r.bits.resp := 0.U(2)
    a.r.bits.last := true.B
    a.r.bits.user.foreach(_ := 0.U(p.userBits))
    a.r.bits.poison.foreach(_ := 0.U(p.axi5Parameter.poisonBits))
    val statusPulse = Wire(Bool())
    statusPulse := a.aw.valid | a.ar.valid | a.awakeup.getOrElse(false.B)
    io.status.tick := statusPulse

    if p.enableFormalLayers then
      val formalClk = io.clock.clock
      val formalRst = io.reset.reset
      layer("Formal"):
        given ClockScope = ClockScope.posedge(formalClk)
        given ResetScope = ResetScope.syncActiveHigh(formalRst)
        layer("Assume"):
          DitDahA1Formal.assumeActive(!a.aw.valid | (a.aw.bits.burst =/= 3.U(2)), "axi5_sstub_assume_aw_burst_legal")
        layer("Safety"):
          DitDahA1Formal.assertActive(!a.b.valid & !a.r.valid, "axi5_sstub_quiescent_responses")
          DitDahA1Formal.assertActive(a.aw.ready & a.w.ready & a.ar.ready, "axi5_sstub_req_ready")
          DitDahA1Formal.assertActive(
            io.status.tick === (a.aw.valid | a.ar.valid | a.awakeup.getOrElse(false.B)),
            "axi5_sstub_status_exact"
          )
        layer("Cover"):
          DitDahA1Formal.coverActive(io.status.tick, "axi5_sstub_cover_req_seen")
          DitDahA1Formal.coverActive(!io.status.tick, "axi5_sstub_cover_idle")

// -----------------------------------------------------------------------------
// Syntheke Wrappers: Axi5Protocol, Dual-Cluster External CHI-E, External SN-F
// -----------------------------------------------------------------------------

final case class DitDahA1Axi5HarnessPorts(
  clock: InwardBoundary[ClockProtocol.type],
  reset: InwardBoundary[ResetProtocol.type],
  mStatus: OutwardBoundary[PulseProtocol.type],
  sStatus: OutwardBoundary[PulseProtocol.type]
)

final case class DitDahA1ChiDualClusterPorts(
  clock: InwardBoundary[ClockProtocol.type],
  reset: InwardBoundary[ResetProtocol.type],
  axi5: OutwardBoundary[Axi5Protocol.type],
  peerStatus: OutwardBoundary[StatusProtocol.type],
  rnfStatus: OutwardBoundary[StatusProtocol.type]
)

final case class DitDahA1ChiExtSnfPorts(
  clock: InwardBoundary[ClockProtocol.type],
  reset: InwardBoundary[ResetProtocol.type],
  axi5: OutwardBoundary[Axi5Protocol.type],
  cpuStatus: OutwardBoundary[StatusProtocol.type],
  snfStatus: OutwardBoundary[PulseProtocol.type]
)

/** Distinctly named DitDahA1 RN-F cluster tile for multi-chiplet Syntheke wrappers. */
@generator
object DitDahA1ExtRnfTile extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1IO, DitDahA1SystemProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = s"DitDahA1ExtRnf_n${parameter.externalChiNodeId}"
  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.isExternalChiRnf, "DitDahA1ExtRnfTile requires externalChiMode == ExposeRnf")
    DitDahA1Module.architecture(parameter)

object DitDahA1ChiExtSyntheke:
  private val clkDef: GeneratorDefinition[DitDahA1ChiExtClkParam]           = zaozi(DitDahA1ChiExtClkDist)
  private val rstDef: GeneratorDefinition[DitDahA1ChiExtRstParam]           = zaozi(DitDahA1ChiExtRstDist)
  private val cpuDef: GeneratorDefinition[DitDahA1Parameter]                = zaozi(DitDahA1Module)
  private val extRnfCpuDef: GeneratorDefinition[DitDahA1Parameter]          = zaozi(DitDahA1ExtRnfTile)
  private val snfDef: GeneratorDefinition[DitDahA1ChiSnfAxiBridgeParameter] = zaozi(DitDahA1ChiSnfAxi5Port)
  private val mAxi5Def: GeneratorDefinition[DitDahA1Axi5StubParam]          = zaozi(DitDahA1Axi5MasterStub)
  private val sAxi5Def: GeneratorDefinition[DitDahA1Axi5StubParam]          = zaozi(DitDahA1Axi5SlaveStub)

  private def minimalChiCpuParam(
    externalChiMode: String,
    hartCount: Int = 1,
    chiTopology: String = "Crossbar",
    externalChiPeerRnf: Boolean = false,
    externalChiNodeId: Int = 0,
    externalAxi5: Boolean = false,
    axi5Atomic: Boolean = true,
    axi5Wakeup: Boolean = true,
    axi5Poison: Boolean = false,
    axiDataBits: Int = 128
  ): DitDahA1Parameter =
    val p = DitDahA1Parameter.uncached.copy(
      hartCount = hartCount,
      physicalAddressBits = 48,
      iCacheBytes = 8192,
      dCacheBytes = 8192,
      dCacheWays = 2,
      dCacheRefillBytes = 64,
      dCacheWriteback = true,
      l2CacheBytes = 131072,
      clusterInterconnect = true,
      chiInterconnect = true,
      chiTopology = chiTopology,
      chiPipelineStages = 1,
      chiLCreditDepth = 4,
      externalChiMode = externalChiMode,
      externalChiPeerRnf = externalChiPeerRnf,
      externalChiNodeId = externalChiNodeId,
      externalAxi5 = externalAxi5,
      axi5Atomic = axi5Atomic,
      axi5Wakeup = axi5Wakeup,
      axi5Poison = axi5Poison,
      coherentDataBits = 256,
      axiDataBits = axiDataBits,
      memoryRegions = Seq(
        MemoryRegion(
          base = BigInt(0),
          size = BigInt(16 * 1024 * 1024),
          readable = true,
          writable = true,
          executable = true,
          atomic = true,
          device = false,
          dataCacheable = true
        )
      )
    )
    p.validateRtl()
    p

  def buildAxi5Harness(
    moduleName: String = "DitDahA1Axi5Harness",
    mAtomic: Boolean = true,
    sAtomic: Boolean = true,
    mWakeup: Boolean = true,
    sWakeup: Boolean = true,
    mPoison: Boolean = true,
    sPoison: Boolean = true,
    mShapeAtomic: Option[Boolean] = None,
    sShapeAtomic: Option[Boolean] = None,
    mShapeWakeup: Option[Boolean] = None,
    sShapeWakeup: Option[Boolean] = None,
    mShapePoison: Option[Boolean] = None,
    sShapePoison: Option[Boolean] = None,
    mMca: Boolean = true,
    sMca: Boolean = true,
    slaveSeparateClockHz: Option[Long] = None,
    enableFormalLayers: Boolean = false
  ): Wrapper[DitDahA1Axi5HarnessPorts] =
    wrapper(moduleName) {
      val sysClk = ClockDomain.Properties(frequencyHz = 100000000L).declare
      val sysRst = ResetDomain.Properties(activeHigh = true, synchronous = true, clock = sysClk).declare
      val sClkOpt = slaveSeparateClockHz.map(hz => ClockDomain.Properties(frequencyHz = hz).declare)
      val sRstOpt = sClkOpt.map(c => ResetDomain.Properties(activeHigh = true, synchronous = true, clock = c).declare)
      val sClk = sClkOpt.getOrElse(sysClk)
      val sRst = sRstOpt.getOrElse(sysRst)
      val rstShape = ResetProtocol.Shape(activeHigh = true, synchronous = true)

      val mShape = Axi5Protocol.Shape(
        addressBits = 48,
        dataBits = 128,
        idBits = 4,
        atomicTransactions = mShapeAtomic.getOrElse(mAtomic),
        wakeup = mShapeWakeup.getOrElse(mWakeup),
        poison = mShapePoison.getOrElse(mPoison)
      )
      val sShape = Axi5Protocol.Shape(
        addressBits = 48,
        dataBits = 128,
        idBits = 4,
        atomicTransactions = sShapeAtomic.getOrElse(sAtomic),
        wakeup = sShapeWakeup.getOrElse(sWakeup),
        poison = sShapePoison.getOrElse(sPoison)
      )

      val clkDist = synGenerator(clkDef) {
        val in = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val a  = outward(ClockProtocol).derive(in)(Right(_))
        val b  = outward(ClockProtocol).derive(in)(_ => Right(Endpoint((), sClk)))
        parameters { edge => edge(in).frequencyHz.toRight("missing clock").map(DitDahA1ChiExtClkParam(_)) }
        (in = in, a = a, b = b)
      }
      val rstDist = synGenerator(rstDef) {
        val in = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val a  = outward(ResetProtocol).derive(in)(Right(_))
        val b  = outward(ResetProtocol).derive(in)(_ => Right(Endpoint(rstShape, sRst)))
        parameters { edge => val r = edge(in); Right(DitDahA1ChiExtRstParam(r.activeHigh, r.synchronous)) }
        (in = in, a = a, b = b)
      }
      val master = synGenerator(mAxi5Def) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val axi5 = outward(Axi5Protocol).fixed(
          Endpoint(
            mShape,
            Axi5Protocol.MasterFacts(
              clock = sysClk,
              reset = sysRst,
              supportsAtomicTransactions = mAtomic,
              drivesWakeup = mWakeup,
              supportsPoison = mPoison,
              multiCopyAtomicity = mMca
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val e = edge(axi5)
          Right(DitDahA1Axi5StubParam(
            addressBits = e.addressBits, dataBits = e.dataBits, idBits = e.idBits,
            regionBits = e.regionBits, userBits = e.userBits,
            atomicTransactions = e.atomicTransactions, wakeup = e.wakeup, poison = e.poison,
            enableFormalLayers = enableFormalLayers
          ))
        }
        (clock = clock, reset = reset, axi5 = axi5, status = status)
      }
      val slave = synGenerator(sAxi5Def) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sRst))
        val axi5 = inward(Axi5Protocol).fixed(
          Endpoint(
            sShape,
            Axi5Protocol.SlaveFacts(
              clock = sClk,
              reset = sRst,
              regions = Vector(AddressRange("ram", BigInt(0), BigInt(16 * 1024 * 1024))),
              supportsAtomicTransactions = sAtomic,
              acceptsWakeup = sWakeup,
              supportsPoison = sPoison,
              multiCopyAtomicity = sMca
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sClk, sRst, 1000000L)))
        parameters { edge =>
          val e = edge(axi5)
          Right(DitDahA1Axi5StubParam(
            addressBits = e.addressBits, dataBits = e.dataBits, idBits = e.idBits,
            regionBits = e.regionBits, userBits = e.userBits,
            atomicTransactions = e.atomicTransactions, wakeup = e.wakeup, poison = e.poison,
            enableFormalLayers = enableFormalLayers
          ))
        }
        (clock = clock, reset = reset, axi5 = axi5, status = status)
      }

      master.clock <-- clkDist.a
      slave.clock  <-- clkDist.b
      master.reset <-- rstDist.a
      slave.reset  <-- rstDist.b
      slave.axi5   <-- master.axi5

      val clkB = clkDist.in.boundary(Endpoint((), sysClk))(using name = "clock")
      val rstB = rstDist.in.boundary(Endpoint(rstShape, sysRst))(using name = "reset")
      val mSt  = master.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "mStatus")
      val sSt  = slave.status.boundary(Endpoint((), PulseProtocol.Facts(sClk, sRst, 1000000L)))(using name = "sStatus")
      DitDahA1Axi5HarnessPorts(clkB, rstB, mSt, sSt)
    }

  def buildDualClusterWrapper(
    moduleName: String = "DitDahA1ChiDualCluster",
    chiTopology: String = "Crossbar",
    rnfNodeId: Int = 1,
    rnfDataBits: Int = 256,
    samRanges: Vector[AddressRange] = Vector(AddressRange("ram", BigInt(0), BigInt(16 * 1024 * 1024))),
    rnfSeparateClockHz: Option[Long] = None
  ): Wrapper[DitDahA1ChiDualClusterPorts] =
    wrapper(moduleName) {
      val sysClk = ClockDomain.Properties(frequencyHz = 100000000L).declare
      val sysRst = ResetDomain.Properties(activeHigh = true, synchronous = true, clock = sysClk).declare
      val rnfClkOpt = rnfSeparateClockHz.map(hz => ClockDomain.Properties(frequencyHz = hz).declare)
      val rnfRstOpt = rnfClkOpt.map(c => ResetDomain.Properties(activeHigh = true, synchronous = true, clock = c).declare)
      val rnfClk = rnfClkOpt.getOrElse(sysClk)
      val rnfRst = rnfRstOpt.getOrElse(sysRst)
      val rstShape = ResetProtocol.Shape(activeHigh = true, synchronous = true)

      val peerCpu = minimalChiCpuParam(
        externalChiMode = "ExposeCoherentPeer",
        chiTopology = chiTopology,
        externalChiPeerRnf = true,
        externalAxi5 = true,
        axi5Atomic = true,
        axi5Wakeup = true,
        axi5Poison = true
      )
      val rnfCpu = minimalChiCpuParam(
        externalChiMode = "ExposeRnf",
        chiTopology = chiTopology,
        externalChiNodeId = rnfNodeId
      )

      val peerChiShape = ChiLinkProtocol.Shape(
        role = ChiLinkRole.RnfIcn,
        nodeIdBits = 7,
        txnIdBits = 12,
        addrBits = 48,
        dataBits = 256,
        lCreditDepth = 4,
        reqRsvdcBits = peerCpu.externalChiParameter.reqRsvdcBits,
        enableSysco = peerCpu.enableChiSysco
      )
      val rnfChiShape = peerChiShape.copy(dataBits = rnfDataBits)
      val axi5Shape = Axi5Protocol.Shape(
        addressBits = peerCpu.physicalAddressBits,
        dataBits = peerCpu.axiDataBits,
        idBits = peerCpu.axiIdBits,
        atomicTransactions = true,
        wakeup = true,
        poison = true
      )
      val peerNodes = Vector("cluster0_rnf" -> 0, "hnf0" -> 16, "snf0" -> 32)
      val rnfNodes  = Vector("ext_cluster1_rnf" -> rnfNodeId)

      val clkDist = synGenerator(clkDef) {
        val in = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val a  = outward(ClockProtocol).derive(in)(Right(_))
        val b  = outward(ClockProtocol).derive(in)(_ => Right(Endpoint((), rnfClk)))
        parameters { edge => edge(in).frequencyHz.toRight("missing clock").map(DitDahA1ChiExtClkParam(_)) }
        (in = in, a = a, b = b)
      }
      val rstDist = synGenerator(rstDef) {
        val in = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val a  = outward(ResetProtocol).derive(in)(Right(_))
        val b  = outward(ResetProtocol).derive(in)(_ => Right(Endpoint(rstShape, rnfRst)))
        parameters { edge => val r = edge(in); Right(DitDahA1ChiExtRstParam(r.activeHigh, r.synchronous)) }
        (in = in, a = a, b = b)
      }
      val peerCluster = synGenerator(cpuDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val axi5 = outward(Axi5Protocol).fixed(
          Endpoint(
            axi5Shape,
            Axi5Protocol.MasterFacts(
              clock = sysClk, reset = sysRst, maxBurstLen = 4,
              supportsAtomicTransactions = true, drivesWakeup = true, supportsPoison = true
            )
          )
        )
        val extChiPeerRnf = inward(ChiLinkProtocol).fixed(
          Endpoint(
            peerChiShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = 16, devType = ChiDevType.Icn,
              samRanges = samRanges, lCreditDepth = 4, dctEnabled = true, dmtEnabled = true,
              knownNodes = peerNodes
            )
          )
        )
        val status = outward(StatusProtocol).fixed(Endpoint((), StatusProtocol.Facts(sysClk)))
        parameters { edge =>
          val _ = (edge(axi5), edge(extChiPeerRnf))
          Right(peerCpu)
        }
        (clock = clock, reset = reset, axi5 = axi5, extChiPeerRnf = extChiPeerRnf, status = status)
      }
      val rnfCluster = synGenerator(extRnfCpuDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), rnfClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, rnfRst))
        val extChiRnf = outward(ChiLinkProtocol).fixed(
          Endpoint(
            rnfChiShape,
            ChiLinkProtocol.Facts(
              clock = rnfClk, reset = rnfRst, nodeId = rnfNodeId, devType = ChiDevType.Rnf,
              lCreditDepth = 4, dctEnabled = true, dmtEnabled = true,
              knownNodes = rnfNodes
            )
          )
        )
        val status = outward(StatusProtocol).fixed(Endpoint((), StatusProtocol.Facts(rnfClk)))
        parameters { edge =>
          val _ = edge(extChiRnf)
          Right(rnfCpu)
        }
        (clock = clock, reset = reset, extChiRnf = extChiRnf, status = status)
      }

      peerCluster.clock         <-- clkDist.a
      rnfCluster.clock          <-- clkDist.b
      peerCluster.reset         <-- rstDist.a
      rnfCluster.reset          <-- rstDist.b
      peerCluster.extChiPeerRnf <-- rnfCluster.extChiRnf

      val clkB = clkDist.in.boundary(Endpoint((), sysClk))(using name = "clock")
      val rstB = rstDist.in.boundary(Endpoint(rstShape, sysRst))(using name = "reset")
      val memB = peerCluster.axi5.boundary(
        Endpoint(
          axi5Shape,
          Axi5Protocol.SlaveFacts(
            clock = sysClk, reset = sysRst, regions = Vector(AddressRange("ram", BigInt(0), BigInt(16 * 1024 * 1024))),
            supportsAtomicTransactions = true, acceptsWakeup = true, supportsPoison = true
          )
        )
      )(using name = "axi5")
      val pSt = peerCluster.status.boundary(Endpoint((), StatusProtocol.Facts(sysClk)))(using name = "peerStatus")
      val rSt = rnfCluster.status.boundary(Endpoint((), StatusProtocol.Facts(rnfClk)))(using name = "rnfStatus")
      DitDahA1ChiDualClusterPorts(clkB, rstB, memB, pSt, rSt)
    }

  def buildExtSnfWrapper(
    moduleName: String = "DitDahA1ChiExtSnfSystem",
    enableFormalLayers: Boolean = false
  ): Wrapper[DitDahA1ChiExtSnfPorts] =
    wrapper(moduleName) {
      val sysClk = ClockDomain.Properties(frequencyHz = 100000000L).declare
      val sysRst = ResetDomain.Properties(activeHigh = true, synchronous = true, clock = sysClk).declare
      val rstShape = ResetProtocol.Shape(activeHigh = true, synchronous = true)

      val cpu = minimalChiCpuParam(externalChiMode = "ExposeSnf", hartCount = 2)
      val snfChiShape = ChiLinkProtocol.Shape(
        role = ChiLinkRole.IcnSnf,
        nodeIdBits = 7,
        txnIdBits = 12,
        addrBits = 48,
        dataBits = 256,
        lCreditDepth = 4,
        reqRsvdcBits = cpu.externalChiParameter.reqRsvdcBits,
        enableSysco = cpu.enableChiSysco
      )
      val axi5Shape = Axi5Protocol.Shape(
        addressBits = 48,
        dataBits = 128,
        idBits = 4,
        atomicTransactions = true,
        wakeup = true,
        poison = true
      )

      val clkDist = synGenerator(clkDef) {
        val in = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val a  = outward(ClockProtocol).derive(in)(Right(_))
        val b  = outward(ClockProtocol).derive(in)(Right(_))
        parameters { edge => edge(in).frequencyHz.toRight("missing clock").map(DitDahA1ChiExtClkParam(_)) }
        (in = in, a = a, b = b)
      }
      val rstDist = synGenerator(rstDef) {
        val in = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val a  = outward(ResetProtocol).derive(in)(Right(_))
        val b  = outward(ResetProtocol).derive(in)(Right(_))
        parameters { edge => val r = edge(in); Right(DitDahA1ChiExtRstParam(r.activeHigh, r.synchronous)) }
        (in = in, a = a, b = b)
      }
      val cpuUnit = synGenerator(cpuDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val extChiSnf = outward(ChiLinkProtocol).fixed(
          Endpoint(
            snfChiShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = 16, devType = ChiDevType.Icn,
              lCreditDepth = 4, dctEnabled = true, dmtEnabled = true,
              knownNodes = Vector("cluster0_rnf" -> 0, "hnf0" -> 16)
            )
          )
        )
        val status = outward(StatusProtocol).fixed(Endpoint((), StatusProtocol.Facts(sysClk)))
        parameters { edge => val _ = edge(extChiSnf); Right(cpu) }
        (clock = clock, reset = reset, extChiSnf = extChiSnf, status = status)
      }
      val snfUnit = synGenerator(snfDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val chi = inward(ChiLinkProtocol).fixed(
          Endpoint(
            snfChiShape,
            ChiLinkProtocol.Facts(
              clock = sysClk, reset = sysRst, nodeId = 32, devType = ChiDevType.Snf,
              lCreditDepth = 4, dctEnabled = true, dmtEnabled = true,
              knownNodes = Vector("ext_snf0" -> 32)
            )
          )
        )
        val axi5 = outward(Axi5Protocol).fixed(
          Endpoint(
            axi5Shape,
            Axi5Protocol.MasterFacts(
              clock = sysClk, reset = sysRst, maxBurstLen = 4,
              supportsAtomicTransactions = true, drivesWakeup = true, supportsPoison = true
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val c = edge(chi)
          val a = edge(axi5)
          Right(DitDahA1ChiSnfAxiBridgeParameter(
            chi = ChiEParameter(c.nodeIdBits, c.txnIdBits, c.addrBits, c.dataBits, c.lCreditDepth, 1,
              reqRsvdcBits = c.reqRsvdcBits, enableSysco = c.enableSysco),
            axiAddressBits = a.addressBits, axiDataBits = a.dataBits, axiIdBits = a.idBits,
            axiRegionBits = a.regionBits, slots = 4, nodeId = 32,
            enableAxi5 = true, enableAxi5Atomic = a.atomicTransactions,
            enableAxi5Wakeup = a.wakeup, enableAxi5Poison = a.poison,
            enableFormalLayers = enableFormalLayers
          ))
        }
        (clock = clock, reset = reset, chi = chi, axi5 = axi5, status = status)
      }

      cpuUnit.clock <-- clkDist.a
      snfUnit.clock <-- clkDist.b
      cpuUnit.reset <-- rstDist.a
      snfUnit.reset <-- rstDist.b
      snfUnit.chi   <-- cpuUnit.extChiSnf

      val clkB = clkDist.in.boundary(Endpoint((), sysClk))(using name = "clock")
      val rstB = rstDist.in.boundary(Endpoint(rstShape, sysRst))(using name = "reset")
      val memB = snfUnit.axi5.boundary(
        Endpoint(
          axi5Shape,
          Axi5Protocol.SlaveFacts(
            clock = sysClk, reset = sysRst, regions = Vector(AddressRange("ram", BigInt(0), BigInt(16 * 1024 * 1024))),
            supportsAtomicTransactions = true, acceptsWakeup = true, supportsPoison = true
          )
        )
      )(using name = "axi5")
      val cSt = cpuUnit.status.boundary(Endpoint((), StatusProtocol.Facts(sysClk)))(using name = "cpuStatus")
      val sSt = snfUnit.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "snfStatus")
      DitDahA1ChiExtSnfPorts(clkB, rstB, memB, cSt, sSt)
    }

object DitDahA1ChiExtAxi5Main:
  def main(args: Array[String]): Unit =
    var mode = "axi5-protocol"
    var negativeTest = Option.empty[String]
    var outputDir = Path.of("result", "chi-ext-axi5")
    var doElaborate = false
    var enableFormalLayers = false

    var i = 0
    while i < args.length do
      args(i) match
        case "--mode" if i + 1 < args.length          => mode = args(i + 1); i += 2
        case "--negative-test" if i + 1 < args.length => negativeTest = Some(args(i + 1)); i += 2
        case "--output" if i + 1 < args.length        => outputDir = Path.of(args(i + 1)); i += 2
        case "--elaborate"                            => doElaborate = true; i += 1
        case "--formal-layers"                        => enableFormalLayers = true; i += 1
        case other => throw IllegalArgumentException(s"Unknown argument: $other")

    if mode == "axi4-degrade" then
      // Verify Axi5Protocol with all three flags false degrades to exact Axi4Protocol wire layout
      val a5Edge = Axi5Protocol.EdgeValue(
        addressBits = 48, dataBits = 128, idBits = 4, regionBits = 4, userBits = 0,
        atomicTransactions = false, wakeup = false, poison = false,
        maxBurstLen = 256, supportsExclusive = false, regions = Vector.empty
      )
      val a4Edge = Axi4Protocol.EdgeValue(
        addressBits = 48, dataBits = 128, idBits = 4, regionBits = 4, userBits = 0,
        maxBurstLen = 256, supportsExclusive = false, regions = Vector.empty
      )
      require(a5Edge.isAxi4Compatible, "Expected AXI4 compatibility when all AXI5 flags are false")
      require(
        Axi5Protocol.portType(a5Edge) == Axi4Protocol.portType(a4Edge),
        s"Axi5Protocol AXI4 degradation mismatch:\n${Axi5Protocol.portType(a5Edge)}\nvs\n${Axi4Protocol.portType(a4Edge)}"
      )
      val w = DitDahA1ChiExtSyntheke.buildAxi5Harness(
        moduleName = "DitDahA1Axi5DegradedAxi4",
        mAtomic = false, sAtomic = false,
        mWakeup = false, sWakeup = false,
        mPoison = false, sPoison = false
      )
      val resolved = w.negotiate
      require(resolved.pendingConnections.isEmpty, s"Pending connections: ${resolved.pendingConnections}")
      println("PASS axi4-degrade: Axi5Protocol wire layout matches Axi4Protocol exactly")
      return

    val built: Wrapper[?] = (mode, negativeTest) match
      case ("axi5-protocol", None) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(enableFormalLayers = enableFormalLayers)
      case ("axi5-protocol", Some("atomic-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mAtomic = true, sAtomic = false, sShapeAtomic = Some(true))
      case ("axi5-protocol", Some("wakeup-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mWakeup = true, sWakeup = false)
      case ("axi5-protocol", Some("poison-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mPoison = true, sPoison = false, sShapePoison = Some(true))
      case ("axi5-protocol", Some("shape-atomic-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mAtomic = true, sAtomic = false)
      case ("axi5-protocol", Some("shape-poison-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mPoison = true, sPoison = false)
      case ("axi5-protocol", Some("no-mca")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mMca = false)
      case ("axi5-protocol", Some("slave-atomic-no-shape")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mAtomic = false, sAtomic = true, mShapeAtomic = Some(false), sShapeAtomic = Some(false))
      case ("axi5-protocol", Some("slave-wakeup-no-shape")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mWakeup = false, sWakeup = true, mShapeWakeup = Some(false), sShapeWakeup = Some(false))
      case ("axi5-protocol", Some("slave-poison-no-shape")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mPoison = false, sPoison = true, mShapePoison = Some(false), sShapePoison = Some(false))
      case ("axi5-protocol", Some("slave-poison-master-no")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mPoison = false, sPoison = true, mShapePoison = Some(true), sShapePoison = Some(true))
      case ("axi5-protocol", Some("slave-wakeup-master-no")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(mWakeup = false, sWakeup = true, mShapeWakeup = Some(true), sShapeWakeup = Some(true))
      case ("axi5-protocol", Some("clock-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildAxi5Harness(slaveSeparateClockHz = Some(50000000L))
      case ("dual-cluster", None) =>
        DitDahA1ChiExtSyntheke.buildDualClusterWrapper()
      case ("dual-cluster-ring", None) =>
        DitDahA1ChiExtSyntheke.buildDualClusterWrapper(moduleName = "DitDahA1ChiDualClusterRing", chiTopology = "Ring")
      case ("dual-cluster", Some("duplicate-node-id")) =>
        DitDahA1ChiExtSyntheke.buildDualClusterWrapper(rnfNodeId = 0)
      case ("dual-cluster", Some("data-bits-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildDualClusterWrapper(rnfDataBits = 128)
      case ("dual-cluster", Some("sam-overlap")) =>
        DitDahA1ChiExtSyntheke.buildDualClusterWrapper(
          samRanges = Vector(
            AddressRange("r0", BigInt(0), BigInt(0x100000)),
            AddressRange("r1", BigInt(0x80000), BigInt(0x100000))
          )
        )
      case ("dual-cluster", Some("clock-mismatch")) =>
        DitDahA1ChiExtSyntheke.buildDualClusterWrapper(rnfSeparateClockHz = Some(50000000L))
      case ("ext-snf", None) =>
        DitDahA1ChiExtSyntheke.buildExtSnfWrapper(enableFormalLayers = enableFormalLayers)
      case (m, neg) =>
        throw IllegalArgumentException(s"Unsupported mode=$m negativeTest=$neg")

    val resolved = built.negotiate
    require(
      resolved.pendingConnections.isEmpty,
      s"Unresolved pending connections: ${resolved.pendingConnections.map(_.checks.mkString("; ")).mkString(", ")}"
    )

    val outPath = outputDir.toAbsolutePath.normalize()
    Files.createDirectories(outPath)
    val specJson = ujson.Obj(
      "mode" -> mode,
      "topologySpec" -> writeJs(resolved.spec),
      "domains" -> Export.domains(resolved),
      "edges" -> ujson.Arr.from(resolved.edges.map(writeJs(_))),
      "generators" -> ujson.Arr.from(resolved.generatorModules.map(writeJs(_)))
    )
    Files.writeString(outPath.resolve("syntheke_spec.json"), ujson.write(specJson, indent = 2) + "\n")

    if doElaborate then
      val mlirDir = os.Path(outPath.resolve("mlirbc"))
      os.makeDir.all(mlirDir)
      val units = os.dynamicPwd.withValue(mlirDir)(Elaborator.elaborate(Seq(resolved)))
      println(s"Elaborated ${units.size} unit(s) for $mode into $outPath")
    else
      println(s"Negotiated $mode into ${outPath.resolve("syntheke_spec.json")}")
