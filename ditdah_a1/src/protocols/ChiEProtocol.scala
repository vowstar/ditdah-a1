// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.protocol

import me.jiuyang.syntheke.*
import upickle.default.Writer

enum ChiLinkRole derives CanEqual:
  case RnfIcn, RniIcn, IcnHnf, IcnSnf

object ChiLinkRole:
  given Writer[ChiLinkRole] = upickle.default.writer[String].comap(_.toString)

enum ChiDevType derives CanEqual:
  case Rnf, Rni, Hnf, Snf, Icn

object ChiDevType:
  given Writer[ChiDevType] = upickle.default.writer[String].comap(_.toString)

object ChiLinkProtocol extends Protocol:
  type ClockRef = DomainRef[ClockDomain.type]
  type ResetRef = DomainRef[ResetDomain.type]

  val specVersionE: String = "CHI_E"
  val validDataBits: Set[Int] = Set(128, 256, 512)
  val maxLCredits: Int = 15

  def reqFlitBits(nodeIdBits: Int, txnIdBits: Int, addrBits: Int, reqRsvdcBits: Int = 0): Int =
    42 + 3 * nodeIdBits + 2 * txnIdBits + addrBits + reqRsvdcBits

  def snpFlitBits(nodeIdBits: Int, txnIdBits: Int, addrBits: Int): Int =
    10 + 2 * nodeIdBits + 2 * txnIdBits + addrBits

  def rspFlitBits(nodeIdBits: Int, txnIdBits: Int): Int =
    27 + 2 * nodeIdBits + 2 * txnIdBits

  def datFlitBits(nodeIdBits: Int, txnIdBits: Int, dataBits: Int): Int =
    27 + 3 * nodeIdBits + 2 * txnIdBits + (dataBits / 32) + (dataBits / 128) + (dataBits / 8) + dataBits

  final case class Shape(
    specVersion: String = specVersionE,
    role: ChiLinkRole = ChiLinkRole.RnfIcn,
    nodeIdBits: Int = 7,
    txnIdBits: Int = 12,
    addrBits: Int = 48,
    dataBits: Int = 256,
    lCreditDepth: Int = 4,
    reqRsvdcBits: Int = 0,
    enableSysco: Boolean = false
  ) derives Writer:
    def hasSnpChannel: Boolean = role == ChiLinkRole.RnfIcn

  final case class Facts(
    clock: ClockRef,
    reset: ResetRef,
    nodeId: Int,
    devType: ChiDevType,
    samRanges: Vector[AddressRange] = Vector.empty,
    lCreditDepth: Int = 4,
    dctEnabled: Boolean = true,
    dmtEnabled: Boolean = true,
    knownNodes: Vector[(String, Int)] = Vector.empty
  ) derives Writer

  final case class EdgeValue(
    specVersion: String,
    role: ChiLinkRole,
    nodeIdBits: Int,
    txnIdBits: Int,
    addrBits: Int,
    dataBits: Int,
    lCreditDepth: Int,
    reqRsvdcBits: Int,
    enableSysco: Boolean,
    downNodeId: Option[Int],
    upNodeId: Option[Int],
    dctEnabled: Boolean,
    dmtEnabled: Boolean,
    samRanges: Vector[AddressRange]
  ) derives Writer:
    def hasSnpChannel: Boolean = role == ChiLinkRole.RnfIcn

  type Down = Endpoint[Shape, Facts]
  type Up   = Endpoint[Shape, Facts]
  type Edge = EdgeValue

  private def roleMatchesDevTypes(role: ChiLinkRole, downDev: ChiDevType, upDev: ChiDevType): Boolean = role match
    case ChiLinkRole.RnfIcn =>
      (downDev == ChiDevType.Rnf || downDev == ChiDevType.Icn) &&
      (upDev == ChiDevType.Icn || upDev == ChiDevType.Hnf)
    case ChiLinkRole.RniIcn =>
      (downDev == ChiDevType.Rni || downDev == ChiDevType.Icn) &&
      (upDev == ChiDevType.Icn || upDev == ChiDevType.Hnf)
    case ChiLinkRole.IcnHnf =>
      (downDev == ChiDevType.Icn || downDev == ChiDevType.Rnf) &&
      upDev == ChiDevType.Hnf
    case ChiLinkRole.IcnSnf =>
      (downDev == ChiDevType.Icn || downDev == ChiDevType.Hnf) &&
      upDev == ChiDevType.Snf

  def forwardDown(down: Down): Either[String, Down] = Right(down)

  def forwardUp(up: Up): Either[String, Up] = Right(up)

  def negotiate(down: Down, up: Up, check: Protocol.Check): Edge =
    val d = down.params
    val u = up.params

    check(d.specVersion == specVersionE, s"CHI spec version must be $specVersionE, got ${d.specVersion}")
    check(u.specVersion == specVersionE, s"CHI peer spec version must be $specVersionE, got ${u.specVersion}")
    check(d.role == u.role, s"CHI link role mismatch: ${d.role} vs ${u.role}")
    check(d.nodeIdBits >= 7 && d.nodeIdBits <= 11, s"CHI nodeIdBits ${d.nodeIdBits} out of [7, 11]")
    check(d.nodeIdBits == u.nodeIdBits, s"CHI nodeIdBits mismatch: ${d.nodeIdBits} vs ${u.nodeIdBits}")
    check(d.txnIdBits == 12, s"CHI-E requires 12-bit txnIdBits, got ${d.txnIdBits}")
    check(d.txnIdBits == u.txnIdBits, s"CHI txnIdBits mismatch: ${d.txnIdBits} vs ${u.txnIdBits}")
    check(d.addrBits >= 44 && d.addrBits <= 52, s"CHI addrBits ${d.addrBits} out of [44, 52]")
    check(d.addrBits == u.addrBits, s"CHI addrBits mismatch: ${d.addrBits} vs ${u.addrBits}")
    check(validDataBits.contains(d.dataBits), s"unsupported CHI dataBits ${d.dataBits}")
    check(d.dataBits == u.dataBits, s"CHI dataBits mismatch: ${d.dataBits} vs ${u.dataBits}")
    check(d.lCreditDepth >= 1 && d.lCreditDepth <= maxLCredits, s"CHI lCreditDepth ${d.lCreditDepth} out of [1, $maxLCredits]")
    check(u.lCreditDepth >= 1 && u.lCreditDepth <= maxLCredits, s"CHI peer lCreditDepth ${u.lCreditDepth} out of [1, $maxLCredits]")
    check(d.lCreditDepth == u.lCreditDepth, s"CHI lCreditDepth mismatch: ${d.lCreditDepth} vs ${u.lCreditDepth}")
    check(Set(0, 4, 8, 12, 16, 24, 32).contains(d.reqRsvdcBits), s"unsupported CHI reqRsvdcBits ${d.reqRsvdcBits}")
    check(d.reqRsvdcBits == u.reqRsvdcBits, s"CHI reqRsvdcBits mismatch: ${d.reqRsvdcBits} vs ${u.reqRsvdcBits}")
    check(d.enableSysco == u.enableSysco, s"CHI enableSysco mismatch: ${d.enableSysco} vs ${u.enableSysco}")

    val maxNodeId = if d.nodeIdBits >= 7 && d.nodeIdBits <= 11 then (1 << d.nodeIdBits) - 1 else 0
    val addrLimitOpt = Option.when(d.addrBits >= 44 && d.addrBits <= 52)(BigInt(1) << d.addrBits)

    for df <- down.facts do
      check(df.nodeId >= 0 && df.nodeId <= maxNodeId, s"CHI down nodeId ${df.nodeId} out of [0, $maxNodeId]")
      check(df.lCreditDepth >= 1 && df.lCreditDepth <= maxLCredits, s"CHI down facts lCreditDepth ${df.lCreditDepth} out of [1, $maxLCredits]")
      check(df.lCreditDepth == d.lCreditDepth, s"CHI down facts lCreditDepth ${df.lCreditDepth} != shape ${d.lCreditDepth}")
      check(
        for rp <- df.reset.properties; _ <- df.clock.properties yield rp.clock == df.clock,
        s"CHI down reset ${df.reset} is not synchronized to clock ${df.clock}"
      )

    for uf <- up.facts do
      check(uf.nodeId >= 0 && uf.nodeId <= maxNodeId, s"CHI up nodeId ${uf.nodeId} out of [0, $maxNodeId]")
      check(uf.lCreditDepth >= 1 && uf.lCreditDepth <= maxLCredits, s"CHI up facts lCreditDepth ${uf.lCreditDepth} out of [1, $maxLCredits]")
      check(uf.lCreditDepth == u.lCreditDepth, s"CHI up facts lCreditDepth ${uf.lCreditDepth} != shape ${u.lCreditDepth}")
      check(
        for rp <- uf.reset.properties; _ <- uf.clock.properties yield rp.clock == uf.clock,
        s"CHI up reset ${uf.reset} is not synchronized to clock ${uf.clock}"
      )

    for df <- down.facts; uf <- up.facts do
      check(
        for _ <- df.clock.properties; _ <- uf.clock.properties yield df.clock == uf.clock,
        s"CHI clock domain mismatch: down ${df.clock} vs up ${uf.clock}"
      )
      check(
        for _ <- df.reset.properties; _ <- uf.reset.properties yield df.reset == uf.reset,
        s"CHI reset domain mismatch: down ${df.reset} vs up ${uf.reset}"
      )
      check(
        df.lCreditDepth == uf.lCreditDepth,
        s"CHI facts lCreditDepth mismatch: down ${df.lCreditDepth} vs up ${uf.lCreditDepth}"
      )
      check(
        df.nodeId != uf.nodeId,
        s"duplicate CHI nodeId ${df.nodeId} across ${df.devType} and ${uf.devType}"
      )
      check(
        roleMatchesDevTypes(d.role, df.devType, uf.devType),
        s"CHI role ${d.role} incompatible with endpoints (${df.devType} -> ${uf.devType})"
      )

    val allNodes = down.facts.map(_.knownNodes).getOrElse(Vector.empty) ++ up.facts.map(_.knownNodes).getOrElse(Vector.empty)
    val distinctByName = allNodes.distinct
    for i <- distinctByName.indices; j <- (i + 1) until distinctByName.size do
      val (na, ida) = distinctByName(i)
      val (nb, idb) = distinctByName(j)
      check(ida != idb, s"duplicate CHI nodeId $ida between '$na' and '$nb'")

    val samRanges = down.facts.map(_.samRanges).getOrElse(Vector.empty) ++ up.facts.map(_.samRanges).getOrElse(Vector.empty)
    for r <- samRanges do
      check(r.size > 0, s"CHI SAM range '${r.name}' must have positive size")
      for addrLimit <- addrLimitOpt do
        check(
          r.base >= 0 && r.end <= addrLimit,
          f"CHI SAM range '${r.name}' [0x${r.base}%x, 0x${r.end}%x) exceeds ${d.addrBits}-bit address space"
        )
    for i <- samRanges.indices; j <- (i + 1) until samRanges.size do
      val a = samRanges(i)
      val b = samRanges(j)
      check(
        !a.overlaps(b),
        f"overlapping CHI SAM ranges '${a.name}' [0x${a.base}%x, 0x${a.end}%x) and '${b.name}' [0x${b.base}%x, 0x${b.end}%x)"
      )

    EdgeValue(
      specVersion = d.specVersion,
      role = d.role,
      nodeIdBits = d.nodeIdBits,
      txnIdBits = d.txnIdBits,
      addrBits = d.addrBits,
      dataBits = d.dataBits,
      lCreditDepth = d.lCreditDepth,
      reqRsvdcBits = d.reqRsvdcBits,
      enableSysco = d.enableSysco,
      downNodeId = down.facts.map(_.nodeId),
      upNodeId = up.facts.map(_.nodeId),
      dctEnabled = down.facts.forall(_.dctEnabled) && up.facts.forall(_.dctEnabled),
      dmtEnabled = down.facts.forall(_.dmtEnabled) && up.facts.forall(_.dmtEnabled),
      samRanges = samRanges
    )

  override def mapDomains(down: Down, up: Up, edge: Edge)(f: DomainMap): (Down, Up, Edge) =
    (
      down.map(identity, x => x.copy(clock = f(x.clock), reset = f(x.reset))),
      up.map(identity, x => x.copy(clock = f(x.clock), reset = f(x.reset))),
      edge
    )

  private def chiChannel(flitBits: Int): ProtocolInterface.Bundle =
    ProtocolInterface.Bundle(
      Vector(
        ProtocolInterface.Field("flitPend", ProtocolInterface.Bool),
        ProtocolInterface.Field("flitV", ProtocolInterface.Bool),
        ProtocolInterface.Field("flit", ProtocolInterface.UInt(flitBits)),
        ProtocolInterface.Field("lcrdv", ProtocolInterface.Bool, flipped = true)
      )
    )

  def portType(edge: Edge): ProtocolInterface.Bundle =
    import ProtocolInterface.*
    val reqW = reqFlitBits(edge.nodeIdBits, edge.txnIdBits, edge.addrBits, edge.reqRsvdcBits)
    val snpW = snpFlitBits(edge.nodeIdBits, edge.txnIdBits, edge.addrBits)
    val rspW = rspFlitBits(edge.nodeIdBits, edge.txnIdBits)
    val datW = datFlitBits(edge.nodeIdBits, edge.txnIdBits, edge.dataBits)
    val base = Vector(
      Field("txSActive", Bool),
      Field("rxSActive", Bool, flipped = true),
      Field("txLinkActiveReq", Bool),
      Field("txLinkActiveAck", Bool, flipped = true),
      Field("rxLinkActiveReq", Bool, flipped = true),
      Field("rxLinkActiveAck", Bool),
      Field("txReq", chiChannel(reqW)),
      Field("txRsp", chiChannel(rspW)),
      Field("txDat", chiChannel(datW)),
      Field("rxRsp", chiChannel(rspW), flipped = true),
      Field("rxDat", chiChannel(datW), flipped = true)
    )
    val snp = Option.when(edge.hasSnpChannel)(Field("rxSnp", chiChannel(snpW), flipped = true)).toVector
    val sysco = if edge.enableSysco && edge.hasSnpChannel then Vector(
      Field("txSyscoReq", Bool),
      Field("txSyscoAck", Bool, flipped = true),
      Field("rxSyscoReq", Bool, flipped = true),
      Field("rxSyscoAck", Bool)
    ) else Vector.empty
    Bundle(base ++ snp ++ sysco)
