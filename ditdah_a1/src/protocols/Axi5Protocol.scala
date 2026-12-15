// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.protocol

import me.jiuyang.syntheke.*
import upickle.default.Writer

/** Native Syntheke AMBA AXI5 L1 practical-subset protocol (backward-compatible with AXI4).
  *
  * Supports optional AWATOP[5:0] atomic transactions, manager-driven AWAKEUP sideband,
  * and 64-bit granule WPOISON/RPOISON signaling. When all three optional capabilities are
  * disabled in Shape, the wire interface degrades identically to Axi4Protocol.
  */
object Axi5Protocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  type ResetRef = DomainRef[ResetDomain.type]

  val validDataBits: Set[Int] = Set(32, 64, 128, 256, 512, 1024)

  def poisonBits(dataBits: Int): Int = (dataBits + 63) / 64

  final case class Shape(
    addressBits: Int,
    dataBits: Int,
    idBits: Int,
    regionBits: Int = 4,
    userBits: Int = 0,
    atomicTransactions: Boolean = false,
    wakeup: Boolean = false,
    poison: Boolean = false
  ) derives Writer:
    def poisonWidth: Int = if poison then Axi5Protocol.poisonBits(dataBits) else 0
    def isAxi4Compatible: Boolean = !atomicTransactions && !wakeup && !poison

  final case class MasterFacts(
    clock: ClockRef,
    reset: ResetRef,
    maxBurstLen: Int = 256,
    supportsExclusive: Boolean = false,
    supportsAtomicTransactions: Boolean = false,
    drivesWakeup: Boolean = false,
    supportsPoison: Boolean = false,
    multiCopyAtomicity: Boolean = true
  ) derives Writer

  final case class SlaveFacts(
    clock: ClockRef,
    reset: ResetRef,
    regions: Vector[AddressRange],
    maxBurstLen: Int = 256,
    supportsExclusive: Boolean = false,
    supportsAtomicTransactions: Boolean = false,
    acceptsWakeup: Boolean = false,
    supportsPoison: Boolean = false,
    multiCopyAtomicity: Boolean = true
  ) derives Writer

  final case class EdgeValue(
    addressBits: Int,
    dataBits: Int,
    idBits: Int,
    regionBits: Int,
    userBits: Int,
    atomicTransactions: Boolean,
    wakeup: Boolean,
    poison: Boolean,
    maxBurstLen: Int,
    supportsExclusive: Boolean,
    regions: Vector[AddressRange]
  ) derives Writer:
    def poisonWidth: Int = if poison then Axi5Protocol.poisonBits(dataBits) else 0
    def isAxi4Compatible: Boolean = !atomicTransactions && !wakeup && !poison

  type Down = Endpoint[Shape, MasterFacts]
  type Up   = Endpoint[Shape, SlaveFacts]
  type Edge = EdgeValue

  def forwardMaster(master: Down): Either[String, Down] = Right(master)

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    val m = down.params
    val s = up.params
    val usesAxi5 = m.atomicTransactions || m.wakeup || m.poison

    check(m.addressBits >= 12 && m.addressBits <= 64, s"AXI5 address width ${m.addressBits} out of [12, 64]")
    check(m.addressBits == s.addressBits, s"AXI5 address width mismatch: master ${m.addressBits} vs slave ${s.addressBits}")
    check(validDataBits.contains(m.dataBits), s"unsupported AXI5 data width ${m.dataBits}")
    check(m.dataBits == s.dataBits, s"AXI5 data width mismatch: master ${m.dataBits} vs slave ${s.dataBits}")
    check(m.idBits >= 1 && m.idBits == s.idBits, s"AXI5 ID width mismatch: master ${m.idBits} vs slave ${s.idBits}")
    check(m.regionBits == 0 || m.regionBits == 4, s"AXI5 region width must be 0 or 4, got ${m.regionBits}")
    check(m.regionBits == s.regionBits, s"AXI5 region width mismatch: master ${m.regionBits} vs slave ${s.regionBits}")
    check(m.userBits >= 0 && m.userBits == s.userBits, s"AXI5 user width mismatch: master ${m.userBits} vs slave ${s.userBits}")
    check(
      m.atomicTransactions == s.atomicTransactions,
      s"AXI5 AWATOP shape mismatch: master ${m.atomicTransactions} vs slave ${s.atomicTransactions}"
    )
    check(
      m.wakeup == s.wakeup,
      s"AXI5 AWAKEUP shape mismatch: master ${m.wakeup} vs slave ${s.wakeup}"
    )
    check(
      m.poison == s.poison,
      s"AXI5 POISON shape mismatch: master ${m.poison} vs slave ${s.poison}"
    )

    for mf <- down.facts do
      check(mf.maxBurstLen >= 1 && mf.maxBurstLen <= 256, s"AXI5 master maxBurstLen ${mf.maxBurstLen} out of [1, 256]")
      check(
        !mf.supportsAtomicTransactions || m.atomicTransactions,
        "AXI5 master advertises atomic transactions without AWATOP enabled in Shape"
      )
      check(
        !mf.drivesWakeup || m.wakeup,
        "AXI5 master drives AWAKEUP without wakeup enabled in Shape"
      )
      check(
        !mf.supportsPoison || m.poison,
        "AXI5 master advertises poison without WPOISON/RPOISON enabled in Shape"
      )
      if usesAxi5 then
        check(mf.multiCopyAtomicity, "AXI5 requires multi-copy atomicity on master")
      check(
        for rp <- mf.reset.properties; _ <- mf.clock.properties yield rp.clock == mf.clock,
        s"AXI5 master reset ${mf.reset} is not synchronized to clock ${mf.clock}"
      )

    for sf <- up.facts do
      check(sf.maxBurstLen >= 1 && sf.maxBurstLen <= 256, s"AXI5 slave maxBurstLen ${sf.maxBurstLen} out of [1, 256]")
      check(
        !sf.supportsAtomicTransactions || s.atomicTransactions,
        "AXI5 slave advertises atomic transactions without AWATOP enabled in Shape"
      )
      check(
        !sf.acceptsWakeup || s.wakeup,
        "AXI5 slave accepts AWAKEUP without wakeup enabled in Shape"
      )
      check(
        !sf.supportsPoison || s.poison,
        "AXI5 slave advertises poison without WPOISON/RPOISON enabled in Shape"
      )
      if usesAxi5 then
        check(sf.multiCopyAtomicity, "AXI5 requires multi-copy atomicity on slave")
      check(
        for rp <- sf.reset.properties; _ <- sf.clock.properties yield rp.clock == sf.clock,
        s"AXI5 slave reset ${sf.reset} is not synchronized to clock ${sf.clock}"
      )

    for mf <- down.facts; sf <- up.facts do
      check(
        for _ <- mf.clock.properties; _ <- sf.clock.properties yield mf.clock == sf.clock,
        s"AXI5 clock domain mismatch: master ${mf.clock} vs slave ${sf.clock}"
      )
      check(
        for _ <- mf.reset.properties; _ <- sf.reset.properties yield mf.reset == sf.reset,
        s"AXI5 reset domain mismatch: master ${mf.reset} vs slave ${sf.reset}"
      )
      check(
        mf.maxBurstLen <= sf.maxBurstLen,
        s"AXI5 burst length mismatch: master maxBurstLen ${mf.maxBurstLen} exceeds slave ${sf.maxBurstLen}"
      )
      if mf.supportsExclusive then
        check(sf.supportsExclusive, "AXI5 exclusive access required by master but unsupported by slave")
      if mf.supportsAtomicTransactions then
        check(sf.supportsAtomicTransactions, "AXI5 atomic transactions required by master but unsupported by slave")
      if mf.drivesWakeup then
        check(sf.acceptsWakeup, "AXI5 AWAKEUP signaling driven by master but unaccepted by slave")
      if m.wakeup && sf.acceptsWakeup then
        check(mf.drivesWakeup, "AXI5 AWAKEUP expected by slave with wakeup enabled in Shape, but master does not drive AWAKEUP")
      check(
        mf.supportsPoison == sf.supportsPoison,
        s"AXI5 data poison capability mismatch: master ${mf.supportsPoison} vs slave ${sf.supportsPoison}"
      )

    val addrLimitOpt = Option.when(m.addressBits >= 12 && m.addressBits <= 64)(BigInt(1) << m.addressBits)
    val regions = up.facts.map(_.regions).getOrElse(Vector.empty)
    for r <- regions do
      check(r.size > 0, s"AXI5 region '${r.name}' must have positive size")
      for addrLimit <- addrLimitOpt do
        check(
          r.base >= 0 && r.end <= addrLimit,
          f"AXI5 region '${r.name}' [0x${r.base}%x, 0x${r.end}%x) exceeds ${m.addressBits}-bit address space"
        )
    for i <- regions.indices; j <- (i + 1) until regions.size do
      val a = regions(i)
      val b = regions(j)
      check(
        !a.overlaps(b),
        f"overlapping AXI5 address regions '${a.name}' [0x${a.base}%x, 0x${a.end}%x) and '${b.name}' [0x${b.base}%x, 0x${b.end}%x)"
      )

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
      atomicTransactions = m.atomicTransactions,
      wakeup = m.wakeup,
      poison = m.poison,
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
    val userOpt   = Option.when(edge.userBits > 0)(Field("user", UInt(edge.userBits))).toVector
    val atopOpt   = Option.when(edge.atomicTransactions)(Field("atop", UInt(6))).toVector
    val poisonOpt = Option.when(edge.poison)(Field("poison", UInt(edge.poisonWidth))).toVector
    val wakeupOpt = Option.when(edge.wakeup)(Field("awakeup", Bool)).toVector

    val axiAddrBase = Vector(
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

    val axiAw = Bundle(axiAddrBase ++ atopOpt)
    val axiAr = Bundle(axiAddrBase)
    val axiWrite = Bundle(
      Vector(
        Field("data", UInt(edge.dataBits)),
        Field("strb", UInt(edge.dataBits / 8)),
        Field("last", Bool)
      ) ++ userOpt ++ poisonOpt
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
      ) ++ userOpt ++ poisonOpt
    )
    Bundle(
      Vector(
        Field("aw", decoupled(axiAw)),
        Field("w", decoupled(axiWrite)),
        Field("b", decoupled(axiResp), flipped = true),
        Field("ar", decoupled(axiAr)),
        Field("r", decoupled(axiRead), flipped = true)
      ) ++ wakeupOpt
    )
