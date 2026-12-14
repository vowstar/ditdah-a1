// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.*
import java.nio.file.{Files, Path}
import me.jiuyang.syntheke.*
import me.jiuyang.syntheke.circt.Elaborator
import me.jiuyang.syntheke.zaozi.zaozi
import upickle.default.{writeJs, Writer}

object StatusProtocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  final case class Facts(clock: ClockRef) derives Writer

  type Down = Endpoint[Unit, Facts]
  type Up   = Endpoint[Unit, Facts]
  type Edge = Unit

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    for d <- down.facts; u <- up.facts do
      check(
        for _ <- d.clock.properties; _ <- u.clock.properties yield d.clock == u.clock,
        s"status clock domain mismatch: ${d.clock} vs ${u.clock}"
      )
    ()

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (down.map(identity, x => Facts(f(x.clock))), up.map(identity, x => Facts(f(x.clock))), edge)

  def portType(edge: Edge): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(
      Vector(
        ProtocolInterface.Field("trap", ProtocolInterface.Bool),
        ProtocolInterface.Field("busy", ProtocolInterface.Bool),
        ProtocolInterface.Field("sleep", ProtocolInterface.Bool)
      )
    )

final case class DitDahA1SynthekeFpgaConfig(
  moduleName: String = "DitDahA1SynthekeFpga",
  cpu: DitDahA1Parameter,
  clockHz: Long = 40000000L,
  timebaseHz: Long = 1000000L,
  baudRate: Int = 115200,
  boardTargetBaud: Option[Int] = None,
  maxBaudErrorPpm: Int = 30000,
  uartRegion: AddressRange = AddressRange("uart", BigInt("10000000", 16), BigInt("1000", 16)),
  plicRegion: AddressRange = AddressRange("plic", BigInt("0c000000", 16), BigInt("04000000", 16)),
  memRegions: Vector[AddressRange] = Vector(
    AddressRange("bootrom", BigInt("00010000", 16), BigInt("00010000", 16)),
    AddressRange("ram", BigInt("80000000", 16), BigInt("00100000", 16))
  ),
  enableStressGen: Boolean = false,
  stressRegion: AddressRange = AddressRange("stress", BigInt("10010000", 16), BigInt("1000", 16)),
  stressIrqCount: Int = 4,
  stressDmaDataBits: Option[Int] = None,
  memBoundaryDataBits: Option[Int] = None,
  memBoundaryMaxBurstLen: Int = 256,
  uartSeparateClockHz: Option[Long] = None,
  uartIrqTrigger: IrqTrigger = IrqTrigger.LevelHigh,
  enableFormalLayers: Boolean = false
)

final case class DitDahA1SynthekeFpgaPorts(
  clock: InwardBoundary[ClockProtocol.type],
  reset: InwardBoundary[ResetProtocol.type],
  mem: OutwardBoundary[Axi4Protocol.type],
  dma: Vector[InwardBoundary[Axi4Protocol.type]],
  uart: OutwardBoundary[UartProtocol.type],
  status: OutwardBoundary[StatusProtocol.type]
)

object DitDahA1SynthekeFpga:
  val defaultBootRomBase: BigInt = BigInt("00010000", 16)
  val defaultBootRomSize: BigInt = BigInt("00010000", 16)
  val defaultClintBase: BigInt   = BigInt("02000000", 16)
  val defaultClintSize: BigInt   = BigInt("00010000", 16)
  val defaultPlicBase: BigInt    = BigInt("0c000000", 16)
  val defaultPlicSize: BigInt    = BigInt("04000000", 16)
  val defaultUartBase: BigInt    = BigInt("10000000", 16)
  val defaultUartSize: BigInt    = BigInt("00001000", 16)
  val defaultStressBase: BigInt  = BigInt("10010000", 16)
  val defaultStressSize: BigInt  = BigInt("00001000", 16)
  val defaultRamBase: BigInt     = BigInt("80000000", 16)

  def standardMemoryRegions(ramBytes: BigInt, enableStressGen: Boolean = false): Seq[MemoryRegion] = Seq(
    MemoryRegion(
      base = defaultBootRomBase,
      size = defaultBootRomSize,
      readable = true,
      writable = false,
      executable = true,
      device = false,
      atomic = false,
      dataCacheable = false
    ),
    MemoryRegion(
      base = defaultClintBase,
      size = defaultClintSize,
      readable = true,
      writable = true,
      executable = false,
      device = true,
      atomic = false,
      dataCacheable = false
    ),
    MemoryRegion(
      base = defaultPlicBase,
      size = defaultPlicSize,
      readable = true,
      writable = true,
      executable = false,
      device = true,
      atomic = false,
      dataCacheable = false
    ),
    MemoryRegion(
      base = defaultUartBase,
      size = defaultUartSize,
      readable = true,
      writable = true,
      executable = false,
      device = true,
      atomic = false,
      dataCacheable = false
    )
  ) ++ Option.when(enableStressGen)(
    MemoryRegion(
      base = defaultStressBase,
      size = defaultStressSize,
      readable = true,
      writable = true,
      executable = false,
      device = true,
      atomic = false,
      dataCacheable = false
    )
  ) ++ Seq(
    MemoryRegion(
      base = defaultRamBase,
      size = ramBytes,
      readable = true,
      writable = true,
      executable = true,
      device = false,
      atomic = true,
      dataCacheable = true
    )
  )

  def sim1hConfig(
    clockHz: Long = 40000000L,
    baudRate: Int = 115200,
    ramBytes: BigInt = BigInt("00100000", 16)
  ): DitDahA1SynthekeFpgaConfig =
    val cpu = DitDahA1Parameter.uncached.copy(
      resetVector = defaultRamBase,
      hartCount = 1,
      physicalAddressBits = 34,
      virtualAddressBits = 39,
      tlbEntries = 2,
      iTlbEntries = 2,
      dTlbEntries = 2,
      asidBits = 4,
      iCacheBytes = 8192,
      dCacheBytes = 8192,
      dCacheRefillBytes = 64,
      dCacheWriteback = true,
      enableBurstRefill = true,
      axiDataBits = 64,
      pmpEntries = 16,
      issueWidth = 1,
      enableM = true,
      enableA = true,
      enableC = true,
      enableCounters = true,
      enableInterrupts = true,
      enableUserMode = true,
      enableSupervisorMode = true,
      enableSupervisorExternalInterrupt = true,
      localInterruptBase = Some(defaultClintBase),
      memoryRegions = standardMemoryRegions(ramBytes)
    )
    DitDahA1SynthekeFpgaConfig(
      cpu = cpu,
      clockHz = clockHz,
      baudRate = baudRate,
      memRegions = Vector(
        AddressRange("bootrom", defaultBootRomBase, defaultBootRomSize),
        AddressRange("ram", defaultRamBase, ramBytes)
      )
    )

  def vu13p4hConfig(
    clockHz: Long = 40000000L,
    baudRate: Int = 115200,
    ramBytes: BigInt = BigInt("02800000", 16)
  ): DitDahA1SynthekeFpgaConfig =
    val cpu = DitDahA1Parameter(
      resetVector = defaultBootRomBase,
      hartCount = 4,
      fabricReadSlots = Some(4),
      physicalAddressBits = 34,
      virtualAddressBits = 48,
      tlbEntries = 4,
      iTlbEntries = 4,
      dTlbEntries = 4,
      l2TlbEntries = 32,
      asidBits = 4,
      iCacheBytes = 16384,
      iCacheWays = 2,
      dCacheBytes = 16384,
      dCacheWays = 2,
      dCacheRefillBytes = 64,
      dCacheWriteback = true,
      dCacheWriteAllocate = true,
      dCacheMshrs = 2,
      storeBufferEntries = 4,
      l2CacheBytes = 131072,
      clusterInterconnect = true,
      coherentDataBits = 256,
      axiDataBits = 64,
      enableAxiWriteCombine = false,
      axiMemPorts = 1,
      axiWriteSlots = 1,
      enableCoherentDmaPort = true,
      dmaMaxOutstanding = 1,
      enableL2Prefetch = true,
      pmpEntries = 16,
      issueWidth = 2,
      loadQueueEntries = 2,
      enableM = true,
      enableA = true,
      enableZawrs = true,
      enableZicboz = true,
      enableZicbom = true,
      enableMisaligned = true,
      enableC = true,
      floatingPointBits = 64,
      enableZba = true,
      enableZbb = true,
      enableZbc = true,
      enableZbs = true,
      enableZicond = true,
      enableZimop = true,
      enableZcb = true,
      enableZcmop = true,
      enableZfa = true,
      enableZfhmin = true,
      enableZfh = true,
      enableZfbfmin = true,
      enableVector = true,
      vectorVlen = 256,
      vectorDlen = 128,
      vectorQueueEntries = 4,
      vectorMemBits = 128,
      vectorFmaPipes = 1,
      enableZvfhmin = true,
      enableZvfh = true,
      enableZvfbfmin = true,
      enableZvfbfwma = true,
      enableZvbb = true,
      enableCounters = true,
      hpmCounters = 17,
      enableSstc = true,
      enableInterrupts = true,
      enableUserMode = true,
      enableSupervisorMode = true,
      enableHypervisorMode = true,
      enableSvinval = true,
      enableSvpbmt = true,
      enableSvnapot = true,
      enableSsnpm = true,
      enableBurstRefill = true,
      enableBranchPrediction = true,
      branchPredictorEntries = 16,
      localInterruptBase = Some(defaultClintBase),
      enableSupervisorExternalInterrupt = true,
      enableAclintSswi = true,
      memoryRegions = standardMemoryRegions(ramBytes)
    )
    cpu.validateRtl()
    DitDahA1SynthekeFpgaConfig(
      cpu = cpu,
      clockHz = clockHz,
      baudRate = baudRate,
      memRegions = Vector(
        AddressRange("bootrom", defaultBootRomBase, defaultBootRomSize),
        AddressRange("ram", defaultRamBase, ramBytes)
      )
    )

  def vu13p16hConfig(
    clockHz: Long = 50000000L,
    baudRate: Int = 115200,
    ramBytes: BigInt = BigInt("02800000", 16)
  ): DitDahA1SynthekeFpgaConfig =
    val cpu = DitDahA1Parameter(
      resetVector = defaultBootRomBase,
      hartCount = 16,
      fabricReadSlots = Some(4),
      physicalAddressBits = 34,
      virtualAddressBits = 48,
      tlbEntries = 4,
      iTlbEntries = 4,
      dTlbEntries = 4,
      l2TlbEntries = 32,
      asidBits = 4,
      iCacheBytes = 16384,
      iCacheWays = 2,
      dCacheBytes = 16384,
      dCacheWays = 2,
      dCacheRefillBytes = 64,
      dCacheWriteback = true,
      dCacheWriteAllocate = true,
      dCacheMshrs = 2,
      storeBufferEntries = 4,
      l2CacheBytes = 131072,
      clusterInterconnect = true,
      coherentDataBits = 256,
      axiDataBits = 64,
      enableAxiWriteCombine = false,
      axiMemPorts = 1,
      axiWriteSlots = 1,
      enableCoherentDmaPort = false,
      dmaMaxOutstanding = 1,
      enableL2Prefetch = true,
      pmpEntries = 16,
      issueWidth = 2,
      loadQueueEntries = 2,
      enableM = true,
      enableA = true,
      enableZawrs = true,
      enableZicboz = true,
      enableZicbom = true,
      enableMisaligned = true,
      enableC = true,
      floatingPointBits = 64,
      enableZba = true,
      enableZbb = true,
      enableZbc = true,
      enableZbs = true,
      enableZicond = true,
      enableZimop = true,
      enableZcb = true,
      enableZcmop = true,
      enableZfa = true,
      enableZfhmin = true,
      enableVector = false,
      enableCounters = true,
      hpmCounters = 17,
      enableSstc = true,
      enableInterrupts = true,
      enableUserMode = true,
      enableSupervisorMode = true,
      enableHypervisorMode = true,
      enableSvinval = true,
      enableSvpbmt = true,
      enableSvnapot = true,
      enableSsnpm = true,
      enableBurstRefill = true,
      enableBranchPrediction = true,
      branchPredictorEntries = 16,
      localInterruptBase = Some(defaultClintBase),
      enableSupervisorExternalInterrupt = true,
      enableAclintSswi = true,
      memoryRegions = standardMemoryRegions(ramBytes)
    )
    cpu.validateRtl()
    DitDahA1SynthekeFpgaConfig(
      cpu = cpu,
      clockHz = clockHz,
      baudRate = baudRate,
      memRegions = Vector(
        AddressRange("bootrom", defaultBootRomBase, defaultBootRomSize),
        AddressRange("ram", defaultRamBase, ramBytes)
      )
    )

  def simStressConfig(
    hartCount: Int = 1,
    clockHz: Long = 40000000L,
    baudRate: Int = 115200,
    ramBytes: BigInt = BigInt("00100000", 16)
  ): DitDahA1SynthekeFpgaConfig =
    val cpu = DitDahA1Parameter.uncached.copy(
      resetVector = defaultRamBase,
      hartCount = hartCount,
      fabricReadSlots = Some(math.max(2, hartCount * 2)),
      physicalAddressBits = 34,
      virtualAddressBits = 39,
      tlbEntries = 2,
      iTlbEntries = 2,
      dTlbEntries = 2,
      asidBits = 4,
      iCacheBytes = 8192,
      dCacheBytes = 8192,
      dCacheRefillBytes = 64,
      dCacheWriteback = true,
      l2CacheBytes = 131072,
      clusterInterconnect = true,
      coherentDataBits = 128,
      axiDataBits = 64,
      enableAxiWriteCombine = false,
      axiMemPorts = 1,
      axiWriteSlots = 1,
      enableCoherentDmaPort = true,
      dmaMaxOutstanding = 4,
      enableBurstRefill = true,
      pmpEntries = 16,
      issueWidth = 1,
      enableM = true,
      enableA = true,
      enableC = true,
      enableCounters = true,
      enableInterrupts = true,
      enableUserMode = true,
      enableSupervisorMode = true,
      enableSupervisorExternalInterrupt = true,
      enableAclintSswi = hartCount > 1,
      localInterruptBase = Some(defaultClintBase),
      memoryRegions = standardMemoryRegions(ramBytes, enableStressGen = true)
    )
    cpu.validateRtl()
    DitDahA1SynthekeFpgaConfig(
      cpu = cpu,
      clockHz = clockHz,
      baudRate = baudRate,
      memRegions = Vector(
        AddressRange("bootrom", defaultBootRomBase, defaultBootRomSize),
        AddressRange("ram", defaultRamBase, ramBytes)
      ),
      enableStressGen = true,
      stressIrqCount = 4
    )

  def withChiInterconnect(
    cfg: DitDahA1SynthekeFpgaConfig,
    topology: String = "Crossbar",
    pipelineStages: Int = 1,
    lCreditDepth: Int = 4
  ): DitDahA1SynthekeFpgaConfig =
    val effCred = math.max(lCreditDepth, 2 * pipelineStages + 2)
    val cpu = cfg.cpu.copy(
      clusterInterconnect = true,
      chiInterconnect = true,
      chiTopology = topology,
      chiPipelineStages = pipelineStages,
      chiLCreditDepth = effCred,
      coherentDataBits = 256,
      dCacheWriteback = true,
      axiMemPorts = 1,
      l3CacheBytes = 0,
      enableJtag = false
    )
    cpu.validateRtl()
    cfg.copy(cpu = cpu)

  def vu13p4hStressConfig(
    clockHz: Long = 40000000L,
    baudRate: Int = 115200,
    ramBytes: BigInt = BigInt("02800000", 16)
  ): DitDahA1SynthekeFpgaConfig =
    val base = vu13p4hConfig(clockHz, baudRate, ramBytes)
    val cpu = base.cpu.copy(
      enableCoherentDmaPort = true,
      dmaMaxOutstanding = 2,
      memoryRegions = standardMemoryRegions(ramBytes, enableStressGen = true)
    )
    cpu.validateRtl()
    base.copy(
      cpu = cpu,
      enableStressGen = true,
      stressIrqCount = 4
    )

  private val clkDistDef: GeneratorDefinition[DitDahA1SynthekeClkDistParameter]   = zaozi(DitDahA1SynthekeClkDist)
  private val rstDistDef: GeneratorDefinition[DitDahA1SynthekeRstDistParameter]   = zaozi(DitDahA1SynthekeRstDist)
  private val timebaseDef: GeneratorDefinition[DitDahA1TimebaseDividerParameter]  = zaozi(DitDahA1TimebaseDivider)
  private val cpuDef: GeneratorDefinition[DitDahA1Parameter]                      = zaozi(DitDahA1Module)
  private val routerDef: GeneratorDefinition[DitDahA1AxiRouterParameter]          = zaozi(DitDahA1AxiRouter)
  private val uartDef: GeneratorDefinition[DitDahA1Uart16550Parameter]            = zaozi(DitDahA1Uart16550)
  private val plicDef: GeneratorDefinition[DitDahA1SynthekePlicParameter]         = zaozi(DitDahA1SynthekePlic)
  private val stressGenDef: GeneratorDefinition[DitDahA1StressGenParameter]       = zaozi(DitDahA1StressGen)

  def build(cfg: DitDahA1SynthekeFpgaConfig): Wrapper[DitDahA1SynthekeFpgaPorts] =
    wrapper(cfg.moduleName) {
      val sysClk = ClockDomain.Properties(frequencyHz = cfg.clockHz).declare
      val sysRst = ResetDomain.Properties(activeHigh = true, synchronous = true, clock = sysClk).declare
      val uartClkOpt = cfg.uartSeparateClockHz.map(hz => ClockDomain.Properties(frequencyHz = hz).declare)
      val uartRstOpt = uartClkOpt.map(c => ResetDomain.Properties(activeHigh = true, synchronous = true, clock = c).declare)
      val uartClk: DomainRef[ClockDomain.type] = uartClkOpt.getOrElse(sysClk)
      val uartRst: DomainRef[ResetDomain.type] = uartRstOpt.getOrElse(sysRst)

      val rstShape = ResetProtocol.Shape(activeHigh = true, synchronous = true)
      val axiShape = Axi4Protocol.Shape(
        addressBits = cfg.cpu.physicalAddressBits,
        dataBits = cfg.cpu.axiDataBits,
        idBits = cfg.cpu.axiIdBits
      )
      val memAxiShape = axiShape.copy(dataBits = cfg.memBoundaryDataBits.getOrElse(axiShape.dataBits))
      val stressDmaShape = axiShape.copy(dataBits = cfg.stressDmaDataBits.getOrElse(axiShape.dataBits))
      val hartCount = cfg.cpu.hartCount
      val hasSeip = cfg.cpu.enableSupervisorExternalInterrupt
      val hasDma = cfg.cpu.enableCoherentDmaPort
      val hasStress = cfg.enableStressGen
      require(!hasStress || hasDma, "Syntheke StressGen requires cpu.enableCoherentDmaPort")
      val cpuBurstLen = math.max(1, 512 / cfg.cpu.axiDataBits)
      val cpuExclusive = cfg.cpu.enableA && !cfg.cpu.clusterInterconnect

      val clkDist = generator(clkDistDef) {
        val in = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val cpu = outward(ClockProtocol).derive(in)(Right(_))
        val router = outward(ClockProtocol).derive(in)(Right(_))
        val uart = outward(ClockProtocol).derive(in)(_ => Right(Endpoint((), uartClk)))
        val plic = outward(ClockProtocol).derive(in)(Right(_))
        val timebase = outward(ClockProtocol).derive(in)(Right(_))
        val stress = Option.when(hasStress)(outward(ClockProtocol).derive(in)(Right(_)))
        parameters { edge =>
          edge(in).frequencyHz.toRight("clock distributor requires bound clock frequency")
            .map(hz => DitDahA1SynthekeClkDistParameter(hz, enableStress = hasStress))
        }
        (in = in, cpu = cpu, router = router, uart = uart, plic = plic, timebase = timebase, stress = stress)
      }

      val rstDist = generator(rstDistDef) {
        val in = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val cpu = outward(ResetProtocol).derive(in)(Right(_))
        val router = outward(ResetProtocol).derive(in)(Right(_))
        val uart = outward(ResetProtocol).derive(in)(_ => Right(Endpoint(rstShape, uartRst)))
        val plic = outward(ResetProtocol).derive(in)(Right(_))
        val timebase = outward(ResetProtocol).derive(in)(Right(_))
        val stress = Option.when(hasStress)(outward(ResetProtocol).derive(in)(Right(_)))
        parameters { edge =>
          val r = edge(in)
          Right(DitDahA1SynthekeRstDistParameter(r.activeHigh, r.synchronous, enableStress = hasStress))
        }
        (in = in, cpu = cpu, router = router, uart = uart, plic = plic, timebase = timebase, stress = stress)
      }

      val timebase = generator(timebaseDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val pulse = outward(PulseProtocol).derive((clock, reset)) { case (c, r) =>
          (c.facts, r.facts) match
            case (Some(cf), Some(rf)) =>
              Right(Endpoint((), PulseProtocol.Facts(cf, rf, cfg.timebaseHz)))
            case _ => Left("timebase divider requires bound clock and reset domain facts")
        }
        parameters { edge =>
          val p = edge(pulse)
          for
            clkHz <- p.clockHz.toRight("timebase divider requires bound clock frequency")
            _ <- Either.cond(clkHz >= p.targetHz, (), s"clock $clkHz Hz < timebase ${p.targetHz} Hz")
          yield DitDahA1TimebaseDividerParameter(clkHz, p.targetHz)
        }
        (clock = clock, reset = reset, pulse = pulse)
      }

      val cpu = generator(cpuDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val timeTick = inward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, cfg.timebaseHz)))
        val meip = inward(InterruptProtocol).fixed(
          Endpoint(hartCount, InterruptProtocol.SinkFacts(sysClk, sysRst, Set(IrqTrigger.LevelHigh)))
        )
        val seip = Option.when(hasSeip)(
          inward(InterruptProtocol).fixed(
            Endpoint(hartCount, InterruptProtocol.SinkFacts(sysClk, sysRst, Set(IrqTrigger.LevelHigh)))
          )
        )
        val axi = outward(Axi4Protocol).derive((clock, reset)) { case (c, r) =>
          (c.facts, r.facts) match
            case (Some(cf), Some(rf)) =>
              Right(Endpoint(axiShape, Axi4Protocol.MasterFacts(cf, rf, maxBurstLen = cpuBurstLen, supportsExclusive = cpuExclusive)))
            case _ => Left("CPU AXI master requires bound clock and reset domain facts")
        }
        val dmaAxi = Option.when(hasDma)(
          inward(Axi4Protocol).fixed(
            Endpoint(
              axiShape,
              Axi4Protocol.SlaveFacts(sysClk, sysRst, cfg.memRegions, maxBurstLen = 256, supportsExclusive = false)
            )
          )
        )
        val status = outward(StatusProtocol).derive(clock) { c =>
          c.facts.toRight("CPU status requires bound clock domain")
            .map(cf => Endpoint((), StatusProtocol.Facts(cf)))
        }
        parameters { edge =>
          val axiEdge = edge(axi)
          val tickEdge = edge(timeTick)
          for
            _ <- edge(clock).frequencyHz.toRight("CPU requires bound clock frequency")
            _ <- Either.cond(cfg.cpu.enableInterrupts, (), "Syntheke FPGA SoC requires cpu.enableInterrupts")
            _ <- Either.cond(cfg.cpu.localInterruptBase.nonEmpty, (), "Syntheke FPGA SoC requires cpu.localInterruptBase")
            _ <- Either.cond(cfg.cpu.axiMemPorts == 1, (), "Syntheke FPGA SoC requires cpu.axiMemPorts == 1")
            _ <- Either.cond(!cfg.cpu.enableSplitMmioAxi, (), "Syntheke FPGA SoC routes MMIO through unified AXI")
            _ <- Either.cond(
              !cfg.cpu.enableJtag && !cfg.cpu.enableHwTrace && !cfg.cpu.enableExternalResetVector &&
                !cfg.cpu.enableHartStatusPins && !cfg.cpu.enableSmrnmi && !cfg.cpu.enableCacheEcc &&
                cfg.cpu.reriRecords == 0 && !cfg.cpu.enablePowerControl && !cfg.cpu.enablePerHartReset && !cfg.cpu.enableDft,
              (),
              "Syntheke FPGA SoC does not bind optional debug/RAS/power/DFT CPU pins"
            )
            _ <- Either.cond(
              Set(64, 128, 256, 512).contains(axiEdge.dataBits),
              (),
              s"DitDah-A1 CPU supports AXI4 data widths 64..512, got ${axiEdge.dataBits}"
            )
            _ <- Either.cond(tickEdge.targetHz > 0L, (), "CPU timeTick target frequency must be positive")
          yield cfg.cpu
        }
        (clock = clock, reset = reset, timeTick = timeTick, meip = meip, seip = seip, axi = axi, dmaAxi = dmaAxi, status = status)
      }

      val router = generator(routerDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val cpu = inward(Axi4Protocol)
        val mem = outward(Axi4Protocol)
        val uart = outward(Axi4Protocol)
        val plic = outward(Axi4Protocol)
        val stress = Option.when(hasStress)(outward(Axi4Protocol))

        val memPort = mem.derive(cpu)(Axi4Protocol.forwardMaster)
        // Device regions (UART/PLIC/StressGen) have PMA atomic=false, so exclusive transfers target RAM only.
        val uartPort = uart.derive(cpu)(m => Right(m.map(identity, _.copy(supportsExclusive = false))))
        val plicPort = plic.derive(cpu)(m => Right(m.map(identity, _.copy(supportsExclusive = false))))
        val stressPort = stress.map(_.derive(cpu)(m => Right(m.map(identity, _.copy(supportsExclusive = false)))))
        val clintRegions = cfg.cpu.localInterruptBase.map(b => AddressRange("clint", b, defaultClintSize)).toVector
        val cpuPort = stressPort match
          case Some(sp) =>
            cpu.derive((memPort, uartPort, plicPort, sp)) { case (m, u, p, s) =>
              Axi4Protocol.mergeSlaveFacts(axiShape, sysClk, sysRst, Seq(m, u, p, s), clintRegions)
            }
          case None =>
            cpu.derive((memPort, uartPort, plicPort)) { case (m, u, p) =>
              Axi4Protocol.mergeSlaveFacts(axiShape, sysClk, sysRst, Seq(m, u, p), clintRegions)
            }
        parameters { edge =>
          val c = edge(cpuPort)
          val uRegs = edge(uartPort).regions
          val pRegs = edge(plicPort).regions
          val mRegs = edge(memPort).regions
          val sRegsOpt = stressPort.map(sp => edge(sp).regions)
          for
            _ <- Either.cond(uRegs.size == 1, (), s"router expects exactly 1 UART region, got ${uRegs.size}")
            _ <- Either.cond(pRegs.size == 1, (), s"router expects exactly 1 PLIC region, got ${pRegs.size}")
            _ <- Either.cond(mRegs.nonEmpty, (), "router expects at least 1 memory region")
            _ <- Either.cond(sRegsOpt.forall(_.size == 1), (), "router expects exactly 1 StressGen region when enabled")
          yield DitDahA1AxiRouterParameter(
            addressBits = c.addressBits,
            dataBits = c.dataBits,
            idBits = c.idBits,
            uartRegion = uRegs.head,
            plicRegion = pRegs.head,
            memRegions = mRegs,
            stressRegion = sRegsOpt.map(_.head),
            enableFormalLayers = cfg.enableFormalLayers
          )
        }
        (clock = clock, reset = reset, cpu = cpuPort, mem = memPort, uart = uartPort, plic = plicPort, stress = stressPort)
      }

      val uart = generator(uartDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), uartClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, uartRst))
        val axi = inward(Axi4Protocol).fixed(
          Endpoint(axiShape, Axi4Protocol.SlaveFacts(uartClk, uartRst, Vector(cfg.uartRegion), maxBurstLen = 256))
        )
        val serial = outward(UartProtocol).derive((clock, reset)) { case (c, r) =>
          (c.facts, r.facts) match
            case (Some(cf), Some(rf)) =>
              Right(Endpoint(UartProtocol.Shape(8, UartParity.None, 1, flowControl = false), UartProtocol.DeviceFacts(cf, rf, cfg.baudRate, oversample = 16)))
            case _ => Left("UART serial requires bound clock and reset domain facts")
        }
        val irq = outward(InterruptProtocol).derive((clock, reset)) { case (c, r) =>
          (c.facts, r.facts) match
            case (Some(cf), Some(rf)) =>
              Right(Endpoint(1, InterruptProtocol.SourceFacts(cf, rf, trigger = cfg.uartIrqTrigger)))
            case _ => Left("UART IRQ requires bound clock and reset domain facts")
        }
        parameters { edge =>
          val a = edge(axi)
          val s = edge(serial)
          for
            clkHz <- s.clockHz.toRight("DitDahA1Uart16550 requires a bound clock frequency")
            _ <- Either.cond(s.oversample == 16, (), s"DitDahA1Uart16550 requires 16x oversampling, got ${s.oversample}")
            _ <- Either.cond(!s.flowControl, (), "DitDahA1Uart16550 Syntheke wrapper does not expose RTS/CTS pins")
          yield DitDahA1Uart16550Parameter(
            addressBits = a.addressBits,
            dataBits = a.dataBits,
            idBits = a.idBits,
            clockHz = clkHz,
            defaultBaud = s.baudRate,
            regShift = 2,
            enableFormalLayers = cfg.enableFormalLayers
          )
        }
        (clock = clock, reset = reset, axi = axi, serial = serial, irq = irq)
      }

      val plic = generator(plicDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val axi = inward(Axi4Protocol).fixed(
          Endpoint(axiShape, Axi4Protocol.SlaveFacts(sysClk, sysRst, Vector(cfg.plicRegion), maxBurstLen = 256))
        )
        val uartIrq = inward(InterruptProtocol).fixed(
          Endpoint(1, InterruptProtocol.SinkFacts(sysClk, sysRst, Set(IrqTrigger.LevelHigh)))
        )
        val stressIrq = Option.when(hasStress && cfg.stressIrqCount > 0)(
          inward(InterruptProtocol).fixed(
            Endpoint(cfg.stressIrqCount, InterruptProtocol.SinkFacts(sysClk, sysRst, Set(IrqTrigger.LevelHigh)))
          )
        )
        val meip = outward(InterruptProtocol).derive((clock, reset)) { case (c, r) =>
          (c.facts, r.facts) match
            case (Some(cf), Some(rf)) =>
              Right(Endpoint(hartCount, InterruptProtocol.SourceFacts(cf, rf, trigger = IrqTrigger.LevelHigh)))
            case _ => Left("PLIC MEIP requires bound clock and reset domain facts")
        }
        val seip = Option.when(hasSeip)(
          outward(InterruptProtocol).derive((clock, reset)) { case (c, r) =>
            (c.facts, r.facts) match
              case (Some(cf), Some(rf)) =>
                Right(Endpoint(hartCount, InterruptProtocol.SourceFacts(cf, rf, trigger = IrqTrigger.LevelHigh)))
              case _ => Left("PLIC SEIP requires bound clock and reset domain facts")
          }
        )
        parameters { edge =>
          val a = edge(axi)
          for
            _ <- Either.cond(a.regions.size == 1, (), s"PLIC expects exactly 1 address region, got ${a.regions.size}")
          yield DitDahA1SynthekePlicParameter(
            addressBits = a.addressBits,
            dataBits = a.dataBits,
            idBits = a.idBits,
            hartCount = edge(meip).lines,
            enableSupervisorExternalInterrupt = hasSeip,
            plicBase = a.regions.head.base,
            plicSources = cfg.cpu.plicSources,
            plicPriorityBits = cfg.cpu.plicPriorityBits,
            stressIrqCount = if hasStress then cfg.stressIrqCount else 0,
            enableFormalLayers = cfg.enableFormalLayers
          )
        }
        (clock = clock, reset = reset, axi = axi, uartIrq = uartIrq, stressIrq = stressIrq, meip = meip, seip = seip)
      }

      val stressGen = Option.when(hasStress) {
        generator(stressGenDef) {
          val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
          val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
          val ctrl = inward(Axi4Protocol).fixed(
            Endpoint(axiShape, Axi4Protocol.SlaveFacts(sysClk, sysRst, Vector(cfg.stressRegion), maxBurstLen = 256))
          )
          val dma = outward(Axi4Protocol).derive((clock, reset)) { case (c, r) =>
            (c.facts, r.facts) match
              case (Some(cf), Some(rf)) =>
                Right(Endpoint(stressDmaShape, Axi4Protocol.MasterFacts(cf, rf, maxBurstLen = 16, supportsExclusive = false)))
              case _ => Left("StressGen DMA master requires bound clock and reset domain facts")
          }
          val irq = outward(InterruptProtocol).derive((clock, reset)) { case (c, r) =>
            (c.facts, r.facts) match
              case (Some(cf), Some(rf)) =>
                Right(Endpoint(cfg.stressIrqCount, InterruptProtocol.SourceFacts(cf, rf, trigger = IrqTrigger.LevelHigh)))
              case _ => Left("StressGen IRQ source requires bound clock and reset domain facts")
          }
          parameters { edge =>
            val c = edge(ctrl)
            val d = edge(dma)
            val q = edge(irq)
            for
              _ <- Either.cond(c.regions.size == 1, (), s"StressGen expects exactly 1 MMIO region, got ${c.regions.size}")
              _ <- Either.cond(c.addressBits == d.addressBits, (), s"StressGen address width mismatch: ${c.addressBits} vs ${d.addressBits}")
            yield DitDahA1StressGenParameter(
              addressBits = c.addressBits,
              ctrlDataBits = c.dataBits,
              ctrlIdBits = c.idBits,
              dmaDataBits = d.dataBits,
              dmaIdBits = d.idBits,
              numIrqs = q.lines,
              maxOutstanding = math.max(1, cfg.cpu.dmaMaxOutstanding),
              enableFormalLayers = cfg.enableFormalLayers
            )
          }
          (clock = clock, reset = reset, ctrl = ctrl, dma = dma, irq = irq)
        }
      }

      // Wire standard clocks and resets separately through their distributors
      cpu.clock <-- clkDist.cpu
      router.clock <-- clkDist.router
      uart.clock <-- clkDist.uart
      plic.clock <-- clkDist.plic
      timebase.clock <-- clkDist.timebase

      cpu.reset <-- rstDist.cpu
      router.reset <-- rstDist.router
      uart.reset <-- rstDist.uart
      plic.reset <-- rstDist.plic
      timebase.reset <-- rstDist.timebase

      // Wire 1 MHz CLINT timebase pulse from divider into native DitDahA1 CPU
      cpu.timeTick <-- timebase.pulse

      // Wire AMBA AXI4 fabric
      router.cpu <-- cpu.axi
      uart.axi <-- router.uart
      plic.axi <-- router.plic

      // Wire standard trigger-aware interrupts: UART (+ optional StressGen) -> PLIC -> CPU
      plic.uartIrq <-- uart.irq
      cpu.meip <-- plic.meip
      for sIn <- cpu.seip; sOut <- plic.seip do sIn <-- sOut

      // Wire optional FPGA-synthesizable coherent DMA + IRQ stress generator
      stressGen.foreach { sg =>
        sg.clock <-- clkDist.stress.get
        sg.reset <-- rstDist.stress.get
        sg.ctrl <-- router.stress.get
        cpu.dmaAxi.get <-- sg.dma
        plic.stressIrq.foreach(_ <-- sg.irq)
      }

      // Expose top-level FPGA SoC boundaries
      val clockBoundary = clkDist.in.boundary(Endpoint((), sysClk))(using name = "clock")
      val resetBoundary = rstDist.in.boundary(Endpoint(rstShape, sysRst))(using name = "reset")
      val memBoundary = router.mem.boundary(
        Endpoint(
          memAxiShape,
          Axi4Protocol.SlaveFacts(
            sysClk,
            sysRst,
            cfg.memRegions,
            maxBurstLen = cfg.memBoundaryMaxBurstLen,
            supportsExclusive = cpuExclusive
          )
        )
      )(using name = "mem")
      val dmaBoundaries = if hasStress then Vector.empty else
        cpu.dmaAxi.map { dmaPort =>
          dmaPort.boundary(
            Endpoint(axiShape, Axi4Protocol.MasterFacts(sysClk, sysRst, maxBurstLen = cpuBurstLen))
          )(using name = "dma")
        }.toVector
      val uartBoundary = uart.serial.boundary(
        Endpoint(
          UartProtocol.Shape(8, UartParity.None, 1, flowControl = false),
          UartProtocol.PeerFacts(cfg.boardTargetBaud.getOrElse(cfg.baudRate), cfg.maxBaudErrorPpm)
        )
      )(using name = "uart")
      val statusBoundary = cpu.status.boundary(Endpoint((), StatusProtocol.Facts(sysClk)))(using name = "status")

      DitDahA1SynthekeFpgaPorts(clockBoundary, resetBoundary, memBoundary, dmaBoundaries, uartBoundary, statusBoundary)
    }

  def exportSpec(
    cfg: DitDahA1SynthekeFpgaConfig,
    resolved: ResolvedDesign[DitDahA1SynthekeFpgaPorts]
  ): ujson.Obj =
    val uartEdge = resolved.edge(_.uart).value
    val memEdge = resolved.edge(_.mem).value
    ujson.Obj(
      "topModule"      -> ujson.Str(cfg.moduleName),
      "clockHz"        -> ujson.Num(cfg.clockHz.toDouble),
      "baudRate"       -> ujson.Num(uartEdge.baudRate),
      "defaultDivisor" -> ujson.Num(uartEdge.defaultDivisor.getOrElse(0)),
      "hasCoherentDma" -> ujson.Bool(resolved.ports.dma.nonEmpty),
      "hasStressGen"   -> ujson.Bool(cfg.enableStressGen),
      "chiInterconnect" -> ujson.Bool(cfg.cpu.chiInterconnect),
      "chiTopology"    -> ujson.Str(if cfg.cpu.chiInterconnect then cfg.cpu.chiTopology else ""),
      "chiPipelineStages" -> ujson.Num(if cfg.cpu.chiInterconnect then cfg.cpu.chiPipelineStages else 0),
      "chiLCreditDepth" -> ujson.Num(if cfg.cpu.chiInterconnect then cfg.cpu.chiLCreditDepth else 0),
      "axi" -> ujson.Obj(
        "addressBits" -> ujson.Num(memEdge.addressBits),
        "dataBits"    -> ujson.Num(memEdge.dataBits),
        "idBits"      -> ujson.Num(memEdge.idBits),
        "regionBits"  -> ujson.Num(memEdge.regionBits),
        "maxBurstLen" -> ujson.Num(memEdge.maxBurstLen)
      ),
      "memoryMap" -> writeJs(
        cfg.memRegions ++ Vector(cfg.plicRegion, cfg.uartRegion) ++
          Option.when(cfg.enableStressGen)(cfg.stressRegion).toVector ++
          cfg.cpu.localInterruptBase.map(b => AddressRange("clint", b, defaultClintSize)).toVector
      ),
      "topology"     -> writeJs(resolved.spec),
      "domains"      -> Export.domains(resolved),
      "edges"        -> ujson.Arr.from(resolved.edges.map(writeJs(_))),
      "plan"         -> Export.plan(resolved),
      "generators"   -> ujson.Arr.from(resolved.generatorModules.map(writeJs(_))),
      "cpuParameter" -> writeJs(cfg.cpu)
    )

object DitDahA1SynthekeFpgaMain:
  private def usage(): Nothing =
    throw IllegalArgumentException(
      "Usage: syntheke-ditdah-a1-fpga [--profile 1h-sim|1h-stress-sim|2h-stress-sim|4h-rvv-vu13p|4h-rvv-stress-vu13p|4h-vu13p|16h-vu13p] [--config cpu.json] " +
        "[--chi] [--chi-topology Crossbar|Ring] [--chi-stages 0..4] [--chi-lcredit 2..15] " +
        "[--clock-hz HZ] [--baud 115200] [--ram-bytes N] [--mode negotiate|elaborate] [--formal-layers] " +
        "[--negative-test axi-width-mismatch|address-overlap|clock-domain-mismatch|baud-clock-mismatch|axi-burst-mismatch|irq-trigger-mismatch|stress-address-overlap|stress-dma-width-mismatch] " +
        "[--output dir]"
    )

  def main(args: Array[String]): Unit =
    var profile = "1h-sim"
    var configPath = Option.empty[Path]
    var enableChi = false
    var chiTopology = "Crossbar"
    var chiStages = 1
    var chiLCreditOpt = Option.empty[Int]
    var clockHzOpt = Option.empty[Long]
    var baudRate = 115200
    var ramBytesOpt = Option.empty[BigInt]
    var mode = "elaborate"
    var negativeTest = Option.empty[String]
    var formalLayers = false
    var outputDir = Path.of("result", "syntheke-fpga")

    var i = 0
    while i < args.length do
      args(i) match
        case "--profile" if i + 1 < args.length =>
          profile = args(i + 1); i += 2
        case "--config" if i + 1 < args.length =>
          configPath = Some(Path.of(args(i + 1))); i += 2
        case "--chi" =>
          enableChi = true; i += 1
        case "--chi-topology" if i + 1 < args.length =>
          chiTopology = args(i + 1); i += 2
        case "--chi-stages" if i + 1 < args.length =>
          chiStages = args(i + 1).toInt; i += 2
        case "--chi-lcredit" if i + 1 < args.length =>
          chiLCreditOpt = Some(args(i + 1).toInt); i += 2
        case "--clock-hz" if i + 1 < args.length =>
          clockHzOpt = Some(args(i + 1).toLong); i += 2
        case "--baud" if i + 1 < args.length =>
          baudRate = args(i + 1).toInt; i += 2
        case "--ram-bytes" if i + 1 < args.length =>
          val raw = args(i + 1)
          ramBytesOpt = Some(if raw.startsWith("0x") || raw.startsWith("0X") then BigInt(raw.drop(2), 16) else BigInt(raw))
          i += 2
        case "--mode" if i + 1 < args.length =>
          mode = args(i + 1); i += 2
        case "--negative-test" if i + 1 < args.length =>
          negativeTest = Some(args(i + 1)); i += 2
        case "--formal-layers" =>
          formalLayers = true; i += 1
        case "--output" if i + 1 < args.length =>
          outputDir = Path.of(args(i + 1)); i += 2
        case _ => usage()

    val baseCfg = configPath match
      case Some(path) =>
        val cpuParam = DitDahA1Config.parameter(ujson.read(Files.readString(path)))
        val ramBytes = ramBytesOpt.getOrElse(BigInt("00100000", 16))
        DitDahA1SynthekeFpgaConfig(
          cpu = cpuParam,
          clockHz = clockHzOpt.getOrElse(40000000L),
          baudRate = baudRate,
          memRegions = Vector(
            AddressRange("bootrom", DitDahA1SynthekeFpga.defaultBootRomBase, DitDahA1SynthekeFpga.defaultBootRomSize),
            AddressRange("ram", DitDahA1SynthekeFpga.defaultRamBase, ramBytes)
          )
        )
      case None =>
        profile match
          case "1h-sim" =>
            DitDahA1SynthekeFpga.sim1hConfig(clockHzOpt.getOrElse(40000000L), baudRate, ramBytesOpt.getOrElse(BigInt("00100000", 16)))
          case "1h-stress-sim" =>
            DitDahA1SynthekeFpga.simStressConfig(1, clockHzOpt.getOrElse(40000000L), baudRate, ramBytesOpt.getOrElse(BigInt("00100000", 16)))
          case "2h-stress-sim" =>
            DitDahA1SynthekeFpga.simStressConfig(2, clockHzOpt.getOrElse(40000000L), baudRate, ramBytesOpt.getOrElse(BigInt("00100000", 16)))
          case "4h-rvv-vu13p" | "4h-vu13p" =>
            DitDahA1SynthekeFpga.vu13p4hConfig(clockHzOpt.getOrElse(40000000L), baudRate, ramBytesOpt.getOrElse(BigInt("02800000", 16)))
          case "4h-rvv-stress-vu13p" =>
            DitDahA1SynthekeFpga.vu13p4hStressConfig(clockHzOpt.getOrElse(40000000L), baudRate, ramBytesOpt.getOrElse(BigInt("02800000", 16)))
          case "16h-vu13p" =>
            DitDahA1SynthekeFpga.vu13p16hConfig(clockHzOpt.getOrElse(50000000L), baudRate, ramBytesOpt.getOrElse(BigInt("02800000", 16)))
          case other =>
            throw IllegalArgumentException(s"Unknown profile: $other")

    val cfgChi = if enableChi then
      DitDahA1SynthekeFpga.withChiInterconnect(
        baseCfg,
        topology = chiTopology,
        pipelineStages = chiStages,
        lCreditDepth = chiLCreditOpt.getOrElse(math.max(4, 2 * chiStages + 2))
      )
    else baseCfg

    val cfgBase = if formalLayers then
      cfgChi.copy(enableFormalLayers = true, cpu = cfgChi.cpu.copy(enableFormalLayers = true))
    else cfgChi

    val cfg = negativeTest match
      case None => cfgBase
      case Some("axi-width-mismatch") =>
        cfgBase.copy(memBoundaryDataBits = Some(if cfgBase.cpu.axiDataBits == 64 then 128 else 64))
      case Some("address-overlap") =>
        cfgBase.copy(uartRegion = AddressRange("uart", BigInt("0f000000", 16), BigInt("1000", 16)))
      case Some("clock-domain-mismatch") =>
        cfgBase.copy(uartSeparateClockHz = Some(25000000L))
      case Some("baud-clock-mismatch") =>
        cfgBase.copy(clockHz = 100000L, baudRate = 115200, boardTargetBaud = Some(115200))
      case Some("axi-burst-mismatch") =>
        cfgBase.copy(memBoundaryMaxBurstLen = 1)
      case Some("irq-trigger-mismatch") =>
        cfgBase.copy(uartIrqTrigger = IrqTrigger.EdgeRising)
      case Some("stress-address-overlap") =>
        cfgBase.copy(stressRegion = AddressRange("stress", BigInt("10000000", 16), BigInt("1000", 16)))
      case Some("stress-dma-width-mismatch") =>
        cfgBase.copy(stressDmaDataBits = Some(if cfgBase.cpu.axiDataBits == 64 then 128 else 64))
      case Some(other) =>
        throw IllegalArgumentException(s"Unknown negative test: $other")

    val resolved = DitDahA1SynthekeFpga.build(cfg).negotiate
    require(
      resolved.pendingConnections.isEmpty,
      s"Unresolved pending connections: ${resolved.pendingConnections.map(_.checks.mkString("; ")).mkString(", ")}"
    )

    val outPath = outputDir.toAbsolutePath.normalize()
    Files.createDirectories(outPath)
    val specJson = DitDahA1SynthekeFpga.exportSpec(cfg, resolved)
    Files.writeString(outPath.resolve("syntheke_spec.json"), ujson.write(specJson, indent = 2) + "\n")

    if mode == "elaborate" then
      val mlirDir = os.Path(outPath.resolve("mlirbc"))
      os.makeDir.all(mlirDir)
      val units = os.dynamicPwd.withValue(mlirDir)(Elaborator.elaborate(Seq(resolved)))
      println(s"Elaborated ${units.size} Syntheke unit(s) into $outPath")
    else if mode == "negotiate" then
      println(s"Negotiated ${cfg.moduleName} into ${outPath.resolve("syntheke_spec.json")}")
    else
      usage()
