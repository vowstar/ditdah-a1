// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.protocol

import mainargs.TokensReader
import me.jiuyang.syntheke.*
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.valuetpe.*
import scala.util.Try
import upickle.default.{ReadWriter, Writer}

class ClockBundle extends Bundle:
  val clock = Aligned(Clock())

class ResetBundle extends Bundle:
  val reset = Aligned(Reset())

class UartSerialBundle(flowControl: Boolean = false) extends Bundle:
  val tx = Aligned(Bool())
  val rx = Flipped(Bool())
  val rts = Option.when(flowControl)(Aligned(Bool()))
  val cts = Option.when(flowControl)(Flipped(Bool()))

class IrqLinesBundle(linesCount: Int) extends Bundle:
  require(linesCount > 0, s"IrqLinesBundle requires positive line count, got $linesCount")
  val lines = Aligned(UInt(linesCount))

class PulseBundle extends Bundle:
  val tick = Aligned(Bool())

class TimeValueBundle extends Bundle:
  val value = Aligned(UInt(64))

class ResetRequestBundle extends Bundle:
  val req = Aligned(Bool())

class ResetActiveBundle extends Bundle:
  val active = Aligned(Bool())

final case class AddressRange(name: String, base: BigInt, size: BigInt):
  def end: BigInt = base + size
  def overlaps(other: AddressRange): Boolean =
    size > 0 && other.size > 0 && base < other.end && other.base < end

object AddressRange:
  given ReadWriter[AddressRange] = upickle.default.readwriter[ujson.Value].bimap[AddressRange](
    r => ujson.Obj(
      "name" -> ujson.Str(r.name),
      "base" -> ujson.Str(f"0x${r.base}%x"),
      "size" -> ujson.Str(f"0x${r.size}%x")
    ),
    v =>
      val o = v.obj
      def parseHexOrDec(x: ujson.Value): BigInt = x match
        case ujson.Str(s) if s.startsWith("0x") || s.startsWith("0X") => BigInt(s.drop(2), 16)
        case ujson.Str(s) => BigInt(s)
        case ujson.Num(n) => BigInt(n.toLong)
        case other => upickle.default.read[BigInt](other)
      AddressRange(o("name").str, parseHexOrDec(o("base")), parseHexOrDec(o("size")))
  )

given TokensReader.Simple[AddressRange] with
  def shortName: String = "address-range"
  def read(values: Seq[String]): Either[String, AddressRange] =
    Try(upickle.default.read[AddressRange](values.head)).toEither.left.map(_.getMessage)

given TokensReader.Simple[Vector[AddressRange]] with
  def shortName: String = "address-ranges"
  def read(values: Seq[String]): Either[String, Vector[AddressRange]] =
    Try(upickle.default.read[Vector[AddressRange]](values.head)).toEither.left.map(_.getMessage)

object ClockDomain extends DomainKind("clock"):
  final case class Properties(frequencyHz: Long) extends DomainProperties derives Writer

object ResetDomain extends DomainKind("reset"):
  final case class Properties(
    activeHigh: Boolean,
    synchronous: Boolean,
    clock: DomainRef[ClockDomain.type]
  ) extends DomainProperties derives Writer

  override def mapDomains(properties: Properties)(f: DomainMap): Properties =
    properties.copy(clock = f(properties.clock))

object ClockProtocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]

  final case class EdgeValue(frequencyHz: Option[Long]) derives Writer

  type Down = Endpoint[Unit, ClockRef]
  type Up   = Endpoint[Unit, ClockRef]
  type Edge = EdgeValue

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    for d <- down.facts do
      check(d.properties.map(_.frequencyHz > 0L), s"clock frequency must be positive on $d")
    for u <- up.facts do
      check(u.properties.map(_.frequencyHz > 0L), s"clock frequency must be positive on $u")
    for d <- down.facts; u <- up.facts do
      check(
        for _ <- d.properties; _ <- u.properties yield d == u,
        s"clock domain mismatch: source $d vs sink $u"
      )
    val freq = down.facts.flatMap(_.properties).orElse(up.facts.flatMap(_.properties)).map(_.frequencyHz)
    EdgeValue(freq)

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (down.map(identity, f(_)), up.map(identity, f(_)), edge)

  def portType(edge: Edge): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(Vector(ProtocolInterface.Field("clock", ProtocolInterface.Clock)))

object ResetProtocol extends Protocol:
  type ResetRef = DomainRef[ResetDomain.type]

  final case class Shape(activeHigh: Boolean = true, synchronous: Boolean = true) derives Writer
  final case class EdgeValue(
    activeHigh: Boolean,
    synchronous: Boolean,
    releaseClockHz: Option[Long]
  ) derives Writer

  type Down = Endpoint[Shape, ResetRef]
  type Up   = Endpoint[Shape, ResetRef]
  type Edge = EdgeValue

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    check(down.params == up.params, s"reset shape mismatch: ${down.params} vs ${up.params}")
    for r <- down.facts ++ up.facts do
      check(
        r.properties.map(p => p.activeHigh == down.params.activeHigh && p.synchronous == down.params.synchronous),
        s"reset polarity/sync mismatch on $r"
      )
      check(
        r.properties.flatMap(_.clock.properties).map(_.frequencyHz > 0L),
        s"reset release clock frequency must be positive on $r"
      )
    for d <- down.facts; u <- up.facts do
      check(
        for _ <- d.properties; _ <- u.properties yield d == u,
        s"reset domain mismatch: source $d vs sink $u"
      )
    val relFreq = down.facts.orElse(up.facts).flatMap(_.properties).flatMap(_.clock.properties).map(_.frequencyHz)
    EdgeValue(down.params.activeHigh, down.params.synchronous, relFreq)

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (down.map(identity, f(_)), up.map(identity, f(_)), edge)

  def portType(edge: Edge): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(Vector(ProtocolInterface.Field("reset", ProtocolInterface.Reset)))

object Axi4Protocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  type ResetRef = DomainRef[ResetDomain.type]

  val validDataBits: Set[Int] = Set(32, 64, 128, 256, 512, 1024)

  final case class Shape(
    addressBits: Int,
    dataBits: Int,
    idBits: Int,
    regionBits: Int = 4,
    userBits: Int = 0
  ) derives Writer

  final case class MasterFacts(
    clock: ClockRef,
    reset: ResetRef,
    maxBurstLen: Int = 256,
    supportsExclusive: Boolean = false
  ) derives Writer

  final case class SlaveFacts(
    clock: ClockRef,
    reset: ResetRef,
    regions: Vector[AddressRange],
    maxBurstLen: Int = 256,
    supportsExclusive: Boolean = false
  ) derives Writer

  final case class EdgeValue(
    addressBits: Int,
    dataBits: Int,
    idBits: Int,
    regionBits: Int,
    userBits: Int,
    maxBurstLen: Int,
    supportsExclusive: Boolean,
    regions: Vector[AddressRange]
  ) derives Writer

  type Down = Endpoint[Shape, MasterFacts]
  type Up   = Endpoint[Shape, SlaveFacts]
  type Edge = EdgeValue

  def mergeAddressRanges(lists: Seq[Vector[AddressRange]]): Vector[AddressRange] =
    lists.iterator.flatten.toVector

  def mergeSlaveFacts(
    shape: Shape,
    clock: ClockRef,
    reset: ResetRef,
    slaves: Seq[Up],
    extraRegions: Vector[AddressRange] = Vector.empty
  ): Either[String, Up] =
    val facts = slaves.flatMap(_.facts)
    if facts.isEmpty && extraRegions.isEmpty then
      Right(Endpoint.open(shape))
    else
      facts.find(_.clock != clock) match
        case Some(bad) =>
          Left(s"AXI4 slave merge clock domain mismatch: expected $clock, got ${bad.clock}")
        case None =>
          facts.find(_.reset != reset) match
            case Some(bad) =>
              Left(s"AXI4 slave merge reset domain mismatch: expected $reset, got ${bad.reset}")
            case None =>
              val regions = mergeAddressRanges(facts.map(_.regions) :+ extraRegions)
              val maxBurst = if facts.nonEmpty then facts.map(_.maxBurstLen).min else 256
              val exclusive = facts.exists(_.supportsExclusive)
              Right(Endpoint(shape, SlaveFacts(clock, reset, regions, maxBurst, exclusive)))

  def forwardMaster(master: Down): Either[String, Down] = Right(master)

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    val m = down.params
    val s = up.params
    check(m.addressBits >= 12 && m.addressBits <= 64, s"AXI4 address width ${m.addressBits} out of [12, 64]")
    check(m.addressBits == s.addressBits, s"AXI4 address width mismatch: master ${m.addressBits} vs slave ${s.addressBits}")
    check(validDataBits.contains(m.dataBits), s"unsupported AXI4 data width ${m.dataBits}")
    check(m.dataBits == s.dataBits, s"AXI4 data width mismatch: master ${m.dataBits} vs slave ${s.dataBits}")
    check(m.idBits >= 1 && m.idBits == s.idBits, s"AXI4 ID width mismatch: master ${m.idBits} vs slave ${s.idBits}")
    check(m.regionBits == 0 || m.regionBits == 4, s"AXI4 region width must be 0 or 4, got ${m.regionBits}")
    check(m.regionBits == s.regionBits, s"AXI4 region width mismatch: master ${m.regionBits} vs slave ${s.regionBits}")
    check(m.userBits >= 0 && m.userBits == s.userBits, s"AXI4 user width mismatch: master ${m.userBits} vs slave ${s.userBits}")

    for mf <- down.facts do
      check(mf.maxBurstLen >= 1 && mf.maxBurstLen <= 256, s"AXI4 master maxBurstLen ${mf.maxBurstLen} out of [1, 256]")
      check(
        for rp <- mf.reset.properties; _ <- mf.clock.properties yield rp.clock == mf.clock,
        s"AXI4 master reset ${mf.reset} is not synchronized to clock ${mf.clock}"
      )
    for sf <- up.facts do
      check(sf.maxBurstLen >= 1 && sf.maxBurstLen <= 256, s"AXI4 slave maxBurstLen ${sf.maxBurstLen} out of [1, 256]")
      check(
        for rp <- sf.reset.properties; _ <- sf.clock.properties yield rp.clock == sf.clock,
        s"AXI4 slave reset ${sf.reset} is not synchronized to clock ${sf.clock}"
      )

    for mf <- down.facts; sf <- up.facts do
      check(
        for _ <- mf.clock.properties; _ <- sf.clock.properties yield mf.clock == sf.clock,
        s"AXI4 clock domain mismatch: master ${mf.clock} vs slave ${sf.clock}"
      )
      check(
        for _ <- mf.reset.properties; _ <- sf.reset.properties yield mf.reset == sf.reset,
        s"AXI4 reset domain mismatch: master ${mf.reset} vs slave ${sf.reset}"
      )
      check(
        mf.maxBurstLen <= sf.maxBurstLen,
        s"AXI4 burst length mismatch: master maxBurstLen ${mf.maxBurstLen} exceeds slave ${sf.maxBurstLen}"
      )
      if mf.supportsExclusive then
        check(sf.supportsExclusive, "AXI4 exclusive access required by master but unsupported by slave")

    val addrLimitOpt = Option.when(m.addressBits >= 12 && m.addressBits <= 64)(BigInt(1) << m.addressBits)
    val regions = up.facts.map(_.regions).getOrElse(Vector.empty)
    for r <- regions do
      check(r.size > 0, s"AXI4 region '${r.name}' must have positive size")
      for addrLimit <- addrLimitOpt do
        check(r.base >= 0 && r.end <= addrLimit, f"AXI4 region '${r.name}' [0x${r.base}%x, 0x${r.end}%x) exceeds ${m.addressBits}-bit address space")
    for i <- regions.indices; j <- (i + 1) until regions.size do
      val a = regions(i)
      val b = regions(j)
      check(!a.overlaps(b), f"overlapping AXI4 address regions '${a.name}' [0x${a.base}%x, 0x${a.end}%x) and '${b.name}' [0x${b.base}%x, 0x${b.end}%x)")

    val negotiatedBurst = (down.facts.map(_.maxBurstLen), up.facts.map(_.maxBurstLen)) match
      case (Some(mb), Some(sb)) => math.min(mb, sb)
      case (Some(mb), None)     => mb
      case (None, Some(sb))     => sb
      case (None, None)         => 256
    val negotiatedExcl = down.facts.exists(_.supportsExclusive) && up.facts.forall(_.supportsExclusive)

    EdgeValue(
      addressBits = m.addressBits,
      dataBits = m.dataBits,
      idBits = m.idBits,
      regionBits = m.regionBits,
      userBits = m.userBits,
      maxBurstLen = negotiatedBurst,
      supportsExclusive = negotiatedExcl,
      regions = regions
    )

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (
      down.map(identity, m => m.copy(clock = f(m.clock), reset = f(m.reset))),
      up.map(identity, s => s.copy(clock = f(s.clock), reset = f(s.reset))),
      edge
    )

  private def decoupled(bits: ProtocolInterface.BaseType): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(
      Vector(
        ProtocolInterface.Field("ready", ProtocolInterface.Bool, flipped = true),
        ProtocolInterface.Field("valid", ProtocolInterface.Bool),
        ProtocolInterface.Field("bits", bits)
      )
    )

  def portType(edge: Edge): ProtocolInterface.Bundle =
    import ProtocolInterface.*
    val regionOpt = Option.when(edge.regionBits > 0)(Field("region", UInt(edge.regionBits))).toVector
    val userOpt = Option.when(edge.userBits > 0)(Field("user", UInt(edge.userBits))).toVector
    val axiAddr = Bundle(
      Vector(
        Field("id", UInt(edge.idBits)),
        Field("addr", UInt(edge.addressBits)),
        Field("len", UInt(8)),
        Field("size", UInt(3)),
        Field("burst", UInt(2)),
        Field("lock", Bool),
        Field("cache", UInt(4)),
        Field("prot", UInt(3)),
        Field("qos", UInt(4))
      ) ++ regionOpt ++ userOpt
    )
    val axiWrite = Bundle(
      Vector(
        Field("data", UInt(edge.dataBits)),
        Field("strb", UInt(edge.dataBits / 8)),
        Field("last", Bool)
      ) ++ userOpt
    )
    val axiResp = Bundle(
      Vector(
        Field("id", UInt(edge.idBits)),
        Field("resp", UInt(2))
      ) ++ userOpt
    )
    val axiRead = Bundle(
      Vector(
        Field("id", UInt(edge.idBits)),
        Field("data", UInt(edge.dataBits)),
        Field("resp", UInt(2)),
        Field("last", Bool)
      ) ++ userOpt
    )
    Bundle(
      Vector(
        Field("aw", decoupled(axiAddr)),
        Field("w", decoupled(axiWrite)),
        Field("b", decoupled(axiResp), flipped = true),
        Field("ar", decoupled(axiAddr)),
        Field("r", decoupled(axiRead), flipped = true)
      )
    )

enum UartParity derives CanEqual:
  case None, Even, Odd

object UartParity:
  given Writer[UartParity] = upickle.default.writer[String].comap(_.toString.toLowerCase)

object UartProtocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  type ResetRef = DomainRef[ResetDomain.type]

  final case class Shape(
    dataBits: Int = 8,
    parity: UartParity = UartParity.None,
    stopBits: Int = 1,
    flowControl: Boolean = false
  ) derives Writer

  final case class DeviceFacts(
    clock: ClockRef,
    reset: ResetRef,
    defaultBaud: Int,
    oversample: Int = 16
  ) derives Writer

  final case class PeerFacts(
    targetBaud: Int,
    maxBaudErrorPpm: Int = 30000
  ) derives Writer

  final case class EdgeValue(
    dataBits: Int,
    parity: UartParity,
    stopBits: Int,
    flowControl: Boolean,
    baudRate: Int,
    oversample: Int,
    clockHz: Option[Long],
    defaultDivisor: Option[Int]
  ) derives Writer

  type Down = Endpoint[Shape, DeviceFacts]
  type Up   = Endpoint[Shape, PeerFacts]
  type Edge = EdgeValue

  def computeDivisor(clockHz: Long, baudRate: Int, oversample: Int = 16): Int =
    require(oversample > 0 && baudRate > 0, s"UART oversample ($oversample) and baudRate ($baudRate) must be positive")
    val denom = oversample.toLong * baudRate.toLong
    val raw = (clockHz + denom / 2L) / denom
    math.max(1L, math.min(65535L, raw)).toInt

  def baudErrorPpm(clockHz: Long, baudRate: Int, divisor: Int, oversample: Int = 16): Long =
    require(oversample > 0 && baudRate > 0 && divisor > 0, s"UART oversample ($oversample), baudRate ($baudRate), and divisor ($divisor) must be positive")
    val actual = clockHz.toDouble / (oversample.toDouble * divisor.toDouble)
    math.round(math.abs(actual - baudRate.toDouble) / baudRate.toDouble * 1e6)

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    val p = down.params
    check(p == up.params, s"UART frame shape mismatch: $p vs ${up.params}")
    check(p.dataBits >= 5 && p.dataBits <= 8, s"UART dataBits must be in [5, 8], got ${p.dataBits}")
    check(p.stopBits == 1 || p.stopBits == 2, s"UART stopBits must be 1 or 2, got ${p.stopBits}")

    for df <- down.facts do
      check(df.defaultBaud > 0, s"UART device defaultBaud must be positive, got ${df.defaultBaud}")
      check(df.oversample >= 1, s"UART oversample must be positive, got ${df.oversample}")
      check(
        for rp <- df.reset.properties; _ <- df.clock.properties yield rp.clock == df.clock,
        s"UART reset ${df.reset} is not synchronized to clock ${df.clock}"
      )
    for pf <- up.facts do
      check(pf.targetBaud > 0, s"UART peer targetBaud must be positive, got ${pf.targetBaud}")
      check(pf.maxBaudErrorPpm >= 0, s"UART maxBaudErrorPpm must be non-negative, got ${pf.maxBaudErrorPpm}")

    for df <- down.facts; pf <- up.facts do
      check(
        df.defaultBaud == pf.targetBaud,
        s"UART baud contract mismatch: device ${df.defaultBaud} bps vs peer ${pf.targetBaud} bps"
      )
      if df.oversample > 0 && pf.targetBaud > 0 then
        check(
          df.clock.properties.map(_.frequencyHz >= df.oversample.toLong * pf.targetBaud.toLong),
          s"UART clock frequency on ${df.clock} is too slow for ${pf.targetBaud} bps at ${df.oversample}x oversampling"
        )
        check(
          df.clock.properties.map { cp =>
            val denom = df.oversample.toLong * pf.targetBaud.toLong
            val raw = (cp.frequencyHz + denom / 2L) / denom
            val div = computeDivisor(cp.frequencyHz, pf.targetBaud, df.oversample)
            raw >= 1L && raw <= 65535L && baudErrorPpm(cp.frequencyHz, pf.targetBaud, div, df.oversample) <= pf.maxBaudErrorPpm
          },
          s"UART baud rate ${pf.targetBaud} bps exceeds ${pf.maxBaudErrorPpm} ppm tolerance on ${df.clock}"
        )

    val baud = up.facts.map(_.targetBaud).orElse(down.facts.map(_.defaultBaud)).getOrElse(115200)
    val oversample = down.facts.map(_.oversample).getOrElse(16)
    val clockHz = down.facts.flatMap(_.clock.properties).map(_.frequencyHz)
    val divisor = if baud > 0 && oversample > 0 then clockHz.map(hz => computeDivisor(hz, baud, oversample)) else None

    EdgeValue(
      dataBits = p.dataBits,
      parity = p.parity,
      stopBits = p.stopBits,
      flowControl = p.flowControl,
      baudRate = baud,
      oversample = oversample,
      clockHz = clockHz,
      defaultDivisor = divisor
    )

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (
      down.map(identity, d => d.copy(clock = f(d.clock), reset = f(d.reset))),
      up,
      edge
    )

  def portType(edge: Edge): ProtocolInterface.Bundle =
    val base = Vector(
      ProtocolInterface.Field("tx", ProtocolInterface.Bool),
      ProtocolInterface.Field("rx", ProtocolInterface.Bool, flipped = true)
    )
    val flow = if edge.flowControl then
      Vector(
        ProtocolInterface.Field("rts", ProtocolInterface.Bool),
        ProtocolInterface.Field("cts", ProtocolInterface.Bool, flipped = true)
      )
    else Vector.empty
    ProtocolInterface.Bundle(base ++ flow)

enum IrqTrigger derives CanEqual:
  case LevelHigh, LevelLow, EdgeRising, EdgeFalling

object IrqTrigger:
  given Writer[IrqTrigger] = upickle.default.writer[String].comap(_.toString)

object InterruptProtocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  type ResetRef = DomainRef[ResetDomain.type]

  final case class SourceFacts(
    clock: ClockRef,
    reset: ResetRef,
    trigger: IrqTrigger = IrqTrigger.LevelHigh
  ) derives Writer

  final case class SinkFacts(
    clock: ClockRef,
    reset: ResetRef,
    acceptedTriggers: Set[IrqTrigger] = Set(IrqTrigger.LevelHigh)
  ) derives Writer

  final case class EdgeValue(lines: Int, trigger: IrqTrigger) derives Writer

  type Down = Endpoint[Int, SourceFacts]
  type Up   = Endpoint[Int, SinkFacts]
  type Edge = EdgeValue

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    check(down.params > 0 && down.params == up.params, s"IRQ width mismatch: source ${down.params} vs sink ${up.params}")
    for sf <- down.facts do
      check(
        for rp <- sf.reset.properties; _ <- sf.clock.properties yield rp.clock == sf.clock,
        s"IRQ source reset ${sf.reset} is not synchronized to clock ${sf.clock}"
      )
    for kf <- up.facts do
      check(kf.acceptedTriggers.nonEmpty, "IRQ sink must accept at least one trigger mode")
      check(
        for rp <- kf.reset.properties; _ <- kf.clock.properties yield rp.clock == kf.clock,
        s"IRQ sink reset ${kf.reset} is not synchronized to clock ${kf.clock}"
      )
    for sf <- down.facts; kf <- up.facts do
      check(
        for _ <- sf.clock.properties; _ <- kf.clock.properties yield sf.clock == kf.clock,
        s"IRQ clock domain mismatch: source ${sf.clock} vs sink ${kf.clock}"
      )
      check(
        for _ <- sf.reset.properties; _ <- kf.reset.properties yield sf.reset == kf.reset,
        s"IRQ reset domain mismatch: source ${sf.reset} vs sink ${kf.reset}"
      )
      check(
        kf.acceptedTriggers.contains(sf.trigger),
        s"IRQ trigger mismatch: source ${sf.trigger} not accepted by sink (${kf.acceptedTriggers.mkString(", ")})"
      )
    val trigger = down.facts.map(_.trigger)
      .orElse(up.facts.flatMap(_.acceptedTriggers.headOption))
      .getOrElse(IrqTrigger.LevelHigh)
    EdgeValue(down.params, trigger)

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (
      down.map(identity, s => s.copy(clock = f(s.clock), reset = f(s.reset))),
      up.map(identity, k => k.copy(clock = f(k.clock), reset = f(k.reset))),
      edge
    )

  def portType(edge: Edge): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(Vector(ProtocolInterface.Field("lines", ProtocolInterface.UInt(edge.lines))))

object PulseProtocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  type ResetRef = DomainRef[ResetDomain.type]

  final case class Facts(clock: ClockRef, reset: ResetRef, targetHz: Long) derives Writer
  final case class EdgeValue(clockHz: Option[Long], targetHz: Long) derives Writer

  type Down = Endpoint[Unit, Facts]
  type Up   = Endpoint[Unit, Facts]
  type Edge = EdgeValue

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    for f <- down.facts ++ up.facts do
      check(f.targetHz > 0L, s"pulse target frequency must be positive, got ${f.targetHz}")
      check(
        f.clock.properties.map(_.frequencyHz >= f.targetHz),
        s"clock ${f.clock} is slower than pulse target ${f.targetHz} Hz"
      )
      check(
        for rp <- f.reset.properties; _ <- f.clock.properties yield rp.clock == f.clock,
        s"pulse reset ${f.reset} is not synchronized to clock ${f.clock}"
      )
    for d <- down.facts; u <- up.facts do
      check(
        for _ <- d.clock.properties; _ <- u.clock.properties yield d.clock == u.clock,
        s"pulse clock domain mismatch: source ${d.clock} vs sink ${u.clock}"
      )
      check(
        for _ <- d.reset.properties; _ <- u.reset.properties yield d.reset == u.reset,
        s"pulse reset domain mismatch: source ${d.reset} vs sink ${u.reset}"
      )
      check(d.targetHz == u.targetHz, s"pulse rate mismatch: source ${d.targetHz} Hz vs sink ${u.targetHz} Hz")
    val target = down.facts.orElse(up.facts).map(_.targetHz).getOrElse(1000000L)
    val clkHz = down.facts.orElse(up.facts).flatMap(_.clock.properties).map(_.frequencyHz)
    EdgeValue(clkHz, target)

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (
      down.map(identity, x => x.copy(clock = f(x.clock), reset = f(x.reset))),
      up.map(identity, x => x.copy(clock = f(x.clock), reset = f(x.reset))),
      edge
    )

  def portType(edge: Edge): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(Vector(ProtocolInterface.Field("tick", ProtocolInterface.Bool)))
