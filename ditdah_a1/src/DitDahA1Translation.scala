// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class TranslationEntry(asidBits: Int, hypervisor: Boolean, fastExec: Boolean, fastData: Boolean, vpnBits: Int) extends Bundle:
  val asid = Option.when(asidBits != 0)(Aligned(UInt(asidBits)))
  val vpn = Aligned(UInt(vpnBits))
  val pte = Aligned(UInt(64))
  val level = Aligned(UInt(2))
  val execAllowed = Option.when(fastExec)(Aligned(Bool()))
  val dataReadOk = Option.when(fastData)(Aligned(Bool()))
  val dataWriteOk = Option.when(fastData)(Aligned(Bool()))
  val guest = Option.when(hypervisor)(Aligned(Bool()))
  val vsPaged = Option.when(hypervisor)(Aligned(Bool()))
  val gPaged = Option.when(hypervisor)(Aligned(Bool()))
  val gPte = Option.when(hypervisor)(Aligned(UInt(64)))
  val gLevel = Option.when(hypervisor)(Aligned(UInt(2)))
  val ignore = Option.when(hypervisor)(Aligned(Bits(4)))

class DitDahA1TranslationIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val state = Flipped(new TranslationState(parameter))
  val ports = Flipped(Vec(2, new TranslationPort(parameter)))
  val registeredDataValid = Aligned(Bool())
  val registeredDataResponse = Aligned(new TranslationResponse(parameter))
  val instructionLocalReady = Option.when(parameter.fastFetchLocal)(Aligned(Bool()))
  val instructionLocalResponseValid = Option.when(parameter.fastFetchLocal)(Aligned(Bool()))
  val cancelInstruction = Flipped(Bool())
  val invalidate = Option.when(parameter.hasTranslationCache)(Flipped(Bool()))
  val maintenance = Option.when(parameter.preciseTranslationMaintenance)(Flipped(new TranslationMaintenance(parameter)))
  val pmp = Option.when(parameter.pmpEntries != 0)(Flipped(new PmpState(parameter)))
  val memory = Aligned(new MemoryPort(parameter))
  val iTlbMiss = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Aligned(Bool()))
  val dTlbMiss = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Aligned(Bool()))
  val sTlbMiss = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Aligned(Bool()))

@generator
object DitDahA1Translation extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1TranslationIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Translation"
  def architecture(parameter: DitDahA1Parameter) =
    require(parameter.enableTranslation, "Translation requires paged supervisor mode")
    val io = summon[Interface[DitDahA1TranslationIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val state = RegInit(0.U(3))
    val owner = Reg(Bool())
    val next = RegInit(false.B)
    val request = Reg(new TranslationRequest(parameter))
    val sum = Reg(Bool())
    val mxr = Reg(Bool())
    val pbmte = Option.when(parameter.enableSvpbmt)(Reg(Bool()))
    val pbmt = Option.when(parameter.enableSvpbmt)(Reg(UInt(2)))
    val address = Reg(UInt(64))
    val level = Reg(UInt(2))
    val fault = Reg(Bool())
    val pageFault = Reg(Bool())
    val guestFault = Option.when(parameter.enableHypervisorMode)(Reg(Bool()))
    val walkPhase = Option.when(parameter.enableHypervisorMode)(Reg(UInt(2)))
    val guestRoot = Option.when(parameter.enableHypervisorMode)(Reg(UInt(64)))
    val guestAddress = Option.when(parameter.enableHypervisorMode)(Reg(UInt(64)))
    val vsLevel = Option.when(parameter.enableHypervisorMode)(Reg(UInt(2)))
    val guestMxr = Option.when(parameter.enableHypervisorMode)(Reg(Bool()))
    val guestPbmte = Option.when(parameter.enableHypervisorMode && parameter.enableSvpbmt)(Reg(Bool()))
    val pageTablePbmt = Option.when(parameter.enableHypervisorMode && parameter.enableSvpbmt)(Reg(UInt(2)))
    val vsLeaf = Option.when(parameter.enableHypervisorMode && parameter.hasTranslationCache)(Reg(UInt(64)))
    val walkVsPaged = Option.when(parameter.enableHypervisorMode && parameter.hasTranslationCache)(Reg(Bool()))
    val translatingGuest = walkPhase.map(_ =/= 0.U(2)).getOrElse(false.B)
    val implicitGuest = walkPhase.map(_ === 1.U(2)).getOrElse(false.B)
    val killed = RegInit(false.B)
    val held = Seq.fill(2)(RegInit(false.B))
    val heldResponse = Seq.fill(2)(Reg(new TranslationResponse(parameter)))
    val fastExec = parameter.iCacheBytes != 0
    val fastData = parameter.enableViptFast
    val walkExecAllowed = Option.when(fastExec)(RegInit(false.B))
    val walkDataReadOk = Option.when(fastData)(RegInit(false.B))
    val walkDataWriteOk = Option.when(fastData)(RegInit(false.B))
    val sv48 = parameter.virtualAddressBits == 48
    val vpnBits = if parameter.enableHypervisorMode then 52 else parameter.virtualAddressBits - 12
    val tlb = Option.when(parameter.tlbEntries != 0)(Reg(Vec(parameter.tlbEntries, new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))))
    val tlbValid = Option.when(tlb.isDefined)(RegInit(0.B(parameter.tlbEntries)))
    val replacementBits = if tlb.isDefined then Integer.numberOfTrailingZeros(parameter.tlbEntries) else 1
    val replacement = Option.when(tlb.isDefined)(RegInit(0.U(replacementBits)))
    val localAsidBits = if parameter.enableHypervisorMode then parameter.asidBits else 0
    val instructionTlb = Option.when(parameter.iTlbEntries != 0)(Reg(Vec(parameter.iTlbEntries, new TranslationEntry(localAsidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))))
    val dataTlb = Option.when(parameter.dTlbEntries != 0)(Reg(Vec(parameter.dTlbEntries, new TranslationEntry(localAsidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))))
    val atomicTlb = Option.when(parameter.atomicTranslationEntries != 0)(Reg(Vec(1, new TranslationEntry(localAsidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))))
    val stlb = Option.when(parameter.l2TlbEntries != 0)(Reg(Vec(parameter.l2TlbEntries, new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))))
    val capacities = Seq(parameter.tlbEntries, parameter.iTlbEntries, parameter.dTlbEntries, parameter.atomicTranslationEntries) ++ Option.when(stlb.isDefined)(parameter.l2TlbEntries)
    val banks = Seq(tlb, instructionTlb, dataTlb, atomicTlb) ++ Option.when(stlb.isDefined)(stlb)
    val instructionValid = Option.when(instructionTlb.isDefined)(RegInit(0.B(parameter.iTlbEntries)))
    val dataValid = Option.when(dataTlb.isDefined)(RegInit(0.B(parameter.dTlbEntries)))
    val atomicValid = Option.when(atomicTlb.isDefined)(RegInit(0.B(1)))
    val stlbValid = Option.when(stlb.isDefined)(RegInit(0.B(parameter.l2TlbEntries)))
    val instructionReplacement = Option.when(instructionTlb.isDefined)(RegInit(0.U(Integer.numberOfTrailingZeros(parameter.iTlbEntries))))
    val dataReplacement = Option.when(dataTlb.isDefined)(RegInit(0.U(Integer.numberOfTrailingZeros(parameter.dTlbEntries))))
    val stlbReplacement = Option.when(stlb.isDefined)(RegInit(0.U(Integer.numberOfTrailingZeros(parameter.l2TlbEntries))))
    val valid = Seq(tlbValid, instructionValid, dataValid, atomicValid) ++ Option.when(stlb.isDefined)(stlbValid)
    val positions = Seq(replacement, instructionReplacement, dataReplacement, None) ++ Option.when(stlb.isDefined)(stlbReplacement)
    val stlbHitVec = Option.when(stlb.isDefined)(RegInit(0.B(parameter.l2TlbEntries)))
    val stlbWalkGPaged = Option.when(parameter.enableHypervisorMode && stlb.isDefined)(RegInit(false.B))
    val stlbWalkRootFault = Option.when(parameter.enableHypervisorMode && stlb.isDefined)(RegInit(false.B))
    val refillAllowed = Option.when(parameter.hasTranslationCache)(RegInit(false.B))
    val currentAsid = if parameter.asidBits == 0 then 0.U(1) else io.state.satp.asBits.bits(43 + parameter.asidBits, 44).asUInt
    val walkAsid = Option.when(parameter.asidBits != 0 && parameter.hasTranslationCache)(Reg(UInt(parameter.asidBits)))
    val globalMapping = Option.when(parameter.preciseTranslationMaintenance)(RegInit(false.B))
    val maintaining = io.invalidate.getOrElse(false.B) | io.maintenance.map(_.valid).getOrElse(false.B)
    val cancelled = killed | (io.cancelInstruction & !owner)
    val accessCause = request.fetch.?(1.U(64), request.write.?(7.U(64), 5.U(64)))
    val pageCause = request.fetch.?(12.U(64), request.write.?(15.U(64), 13.U(64)))
    val guestCause = request.fetch.?(20.U(64), request.write.?(23.U(64), 21.U(64)))
    def rootLevel(root: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[UInt] =
      if sv48 then (1.B(1) ## root.asBits.bit(60).asBits).asUInt else 2.U(2)
    def pagedMode(root: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      root.asBits.bits(63, 61) === 4.B(3)
    def canonicalForMode(va: Referable[UInt], root: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      def signExtended(width: Int) = va.asBits.bits(63, width) ===
        va.asBits.bit(width - 1).?(((BigInt(1) << (64 - width)) - 1).B(64 - width), 0.B(64 - width))
      root.asBits.bit(60).?(signExtended(48), signExtended(39))
    def invalidGuestAddress(va: Referable[UInt], root: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
      val high = va.asBits.bits(63, 41) =/= 0.B(23)
      val outOfRange = root.asBits.bit(60).?(va.asBits.bits(63, 50) =/= 0.B(14), high)
      outOfRange | !pagedMode(root) | (root.asBits.bits(1, 0) =/= 0.B(2))
    def rootAddress(root: Referable[UInt], va: Referable[UInt], guest: Boolean)
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
      val indexBits = if guest then 11 else 9
      val index = if sv48 then
        root.asBits.bit(60).?(va.asBits.bits(39 + indexBits - 1, 39), va.asBits.bits(30 + indexBits - 1, 30))
      else if guest then va.asBits.bits(40, 30) else va.asBits.bits(38, 30)
      if sv48 then
        (0.B(8) ## root.asBits.bits(43, if guest then 2 else 0) ## index ## 0.B(3)).asUInt
      else
        val offset = (0.B(if guest then 50 else 52) ## index ## 0.B(3)).asUInt
        ((0.B(8) ## root.asBits.bits(43, 0) ## 0.B(12)).asUInt + offset).asBits.bits(63, 0).asUInt
    def beginGuest(va: Referable[UInt], root: Referable[UInt], implicitRead: Boolean,
      resumeLevel: Referable[UInt], original: Referable[UInt])(using Arena, Context, Block, InstanceContext): Unit =
      guestAddress.get := va
      walkPhase.get := (if implicitRead then 1 else 2).U(2)
      vsLevel.get := resumeLevel
      address := rootAddress(root, va, true)
      level := rootLevel(root)
      pageTablePbmt.foreach(_ := 0.U(2))
      state := 1.U(3)
      when(if sv48 then invalidGuestAddress(va, root) else
        (va.asBits.bits(63, 41) =/= 0.B(23)) | (root.asBits.bits(63, 60) =/= 8.B(4)) |
          (root.asBits.bits(1, 0) =/= 0.B(2))) {
        address := original
        fault := true.B
        pageFault := true.B
        guestFault.get := true.B
        state := 4.U(3)
      }
    def leafDenied(pte: Referable[Bits], access: Referable[TranslationRequest], accessSum: Referable[Bool],
      accessMxr: Referable[Bool])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      val management = access.management.getOrElse(false.B)
      val permitted = access.executeRead.getOrElse(false.B).?(pte.bit(3), management.?(pte.bit(1) | pte.bit(2) | (accessMxr & pte.bit(3)),
        access.fetch.?(pte.bit(3), access.write.?(pte.bit(2), pte.bit(1) | (accessMxr & pte.bit(3))))))
      val user = (access.privilege === 0.U(2)).?(pte.bit(4), !pte.bit(4) | (accessSum & !access.fetch))
      !permitted | !user | !pte.bit(6) | (access.write & !management & !pte.bit(7))
    def mapped(pte: Referable[Bits], pageLevel: Referable[UInt], va: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[UInt] =
      if sv48 then
        val low = va.asBits
        val superpage = pageLevel =/= 0.U(2)
        (0.B(8) ## pte.bits(53, 37) ##
          (pageLevel === 3.U(2)).?(low.bits(38, 30), pte.bits(36, 28)) ##
          pageLevel.asBits.bit(1).?(low.bits(29, 21), pte.bits(27, 19)) ##
          superpage.?(low.bits(20, 16), pte.bits(18, 14)) ##
          (superpage | (parameter.enableSvnapot.B & pte.bit(63))).?(low.bits(15, 12), pte.bits(13, 10)) ##
          low.bits(11, 0)).asUInt
      else
        (parameter.enableSvnapot.B & pte.bit(63)).?((0.B(8) ## pte.bits(53, 14) ## va.asBits.bits(15, 0)).asUInt,
          (pageLevel === 2.U(2)).?((0.B(8) ## pte.bits(53, 28) ## va.asBits.bits(29, 0)).asUInt,
          (pageLevel === 1.U(2)).?((0.B(8) ## pte.bits(53, 19) ## va.asBits.bits(20, 0)).asUInt,
            (0.B(8) ## pte.bits(53, 10) ## va.asBits.bits(11, 0)).asUInt)))
    // Each bit suppresses one VPN comparison, from 64 KiB through 512 GiB.
    def pageMask(pageLevel: Referable[UInt], pte: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bits] =
      val superpage = pageLevel =/= 0.U(2)
      (pageLevel === 3.U(2)).asBits ## pageLevel.asBits.bit(1).asBits ## superpage.asBits ##
        (superpage | (parameter.enableSvnapot.B & pte.asBits.bit(63))).asBits
    def effectiveMask(entry: Referable[TranslationEntry])
      (using Arena, Context, Block, InstanceContext): Referable[Bits] =
      entry.ignore.getOrElse(pageMask(entry.level, entry.pte))
    def matches(left: Referable[UInt], right: Referable[UInt], ignore: Referable[Bits])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
      def equal(high: Int, low: Int) = left.asBits.bits(high, low) === right.asBits.bits(high, low)
      val upper = if sv48 then equal(vpnBits - 1, 27) & (ignore.bit(3) | equal(26, 18)) else equal(vpnBits - 1, 18)
      (upper & (ignore.bit(2) | equal(17, 9))) &
        ((ignore.bit(1) | equal(8, 4)) & (ignore.bit(0) | equal(3, 0)))
    def entryMatches(entry: Referable[TranslationEntry], va: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
      matches(entry.vpn, va.asBits.bits(vpnBits + 11, 12).asUInt, effectiveMask(entry))
    def copyEntry(target: Referable[TranslationEntry], source: Referable[TranslationEntry])
      (using Arena, Context, Block, InstanceContext): Unit =
      target.vpn := source.vpn; target.pte := source.pte; target.level := source.level
      target.asid.foreach(_ := source.asid.getOrElse(currentAsid))
      target.execAllowed.foreach(_ := source.execAllowed.get)
      target.dataReadOk.foreach(_ := source.dataReadOk.get)
      target.dataWriteOk.foreach(_ := source.dataWriteOk.get)
      target.guest.foreach(_ := source.guest.get)
      target.vsPaged.foreach(_ := source.vsPaged.get)
      target.gPaged.foreach(_ := source.gPaged.get)
      target.gPte.foreach(_ := source.gPte.get)
      target.gLevel.foreach(_ := source.gLevel.get)
      target.ignore.foreach(_ := source.ignore.get)
    def update(bank: Int, candidate: Referable[TranslationEntry], allocate: Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Unit =
      banks(bank).foreach { entries =>
        val bits = Integer.numberOfTrailingZeros(capacities(bank)).max(1)
        val retained = (0 until capacities(bank)).reverse.map { n =>
          val selected = allocate & positions(bank).map(_ === n.U(bits)).getOrElse(true.B)
          val sameSpace = (entries(n).guest.getOrElse(false.B) === candidate.guest.getOrElse(false.B)) &
            (entries(n).asid.map(_ === candidate.asid.get).getOrElse(true.B) | entries(n).pte.asBits.bit(5) | candidate.pte.asBits.bit(5))
          val overlap = sameSpace & matches(entries(n).vpn, candidate.vpn, effectiveMask(entries(n)) | effectiveMask(candidate))
          when(selected) { copyEntry(entries(n), candidate) }
          (selected | (valid(bank).get.bit(n) & !overlap)).asBits
        }.reduce(_ ## _)
        when(allocate) {
          valid(bank).get := retained
          positions(bank).foreach(position => position := (position + 1.U(bits)).asBits.bits(bits - 1, 0).asUInt)
        }
      }
    val availableLocal = (0 until 2).map { i =>
      !held(i) & !((state =/= 0.U(3)) & (owner === (i == 1).B)) & (if i == 0 then true.B else !maintaining)
    }
    val available = (0 until 2).map { i =>
      availableLocal(i) & (if i == 0 then !io.cancelInstruction & !maintaining else true.B)
    }
    def balOr(xs: Seq[Referable[Bool]])(using Block): Referable[Bool] =
      if xs.isEmpty then false.B
      else
        var cur = xs
        while cur.size > 1 do
          cur = cur.grouped(2).map(g => if g.size == 2 then g(0) | g(1) else g(0)).toSeq
        cur.head
    def selectEntryTree(hitBits: Seq[Referable[Bool]], candidates: Seq[Referable[TranslationEntry]])
      (using Arena, Context, Block, InstanceContext): Referable[TranslationEntry] =
      def muxEntry(sel: Referable[Bool], a: Referable[TranslationEntry], b: Referable[TranslationEntry])
        (using Arena, Context, Block, InstanceContext): Referable[TranslationEntry] =
        val out = Wire(new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))
        out.vpn := sel.?(a.vpn, b.vpn)
        out.pte := sel.?(a.pte, b.pte)
        out.level := sel.?(a.level, b.level)
        out.asid.foreach(_ := sel.?(a.asid.getOrElse(currentAsid), b.asid.getOrElse(currentAsid)))
        out.execAllowed.foreach(_ := sel.?(a.execAllowed.get, b.execAllowed.get))
        out.dataReadOk.foreach(_ := sel.?(a.dataReadOk.get, b.dataReadOk.get))
        out.dataWriteOk.foreach(_ := sel.?(a.dataWriteOk.get, b.dataWriteOk.get))
        out.guest.foreach(_ := sel.?(a.guest.get, b.guest.get))
        out.vsPaged.foreach(_ := sel.?(a.vsPaged.get, b.vsPaged.get))
        out.gPaged.foreach(_ := sel.?(a.gPaged.get, b.gPaged.get))
        out.gPte.foreach(_ := sel.?(a.gPte.get, b.gPte.get))
        out.gLevel.foreach(_ := sel.?(a.gLevel.get, b.gLevel.get))
        out.ignore.foreach(_ := sel.?(a.ignore.get, b.ignore.get))
        out
      var cur: Seq[(Referable[Bool], Referable[TranslationEntry])] = hitBits.zip(candidates)
      while cur.size > 1 do
        cur = cur.grouped(2).map { g =>
          if g.size == 2 then (g(0)._1 | g(1)._1, muxEntry(g(0)._1, g(0)._2, g(1)._2))
          else g(0)
        }.toSeq
      cur.head._2
    val lookups = (0 until 2).map { i =>
      val incoming = io.ports(i).request.bits
      val guest = incoming.virtualMode.getOrElse(false.B)
      val root = guest.?(io.state.vsatp.getOrElse(0.U(64)), io.state.satp)
      val mode = root.asBits.bits(63, 60).asUInt
      val paged = (incoming.privilege =/= 3.U(2)) & (mode =/= 0.U(4))
      val guestPaged = guest & (io.state.hgatp.getOrElse(0.U(64)).asBits.bits(63, 60) =/= 0.B(4))
      val asid = if parameter.asidBits == 0 then 0.U(1) else root.asBits.bits(43 + parameter.asidBits, 44).asUInt
      val canonical = if sv48 then canonicalForMode(incoming.address, root) else
        incoming.address.asBits.bits(63, 39) === incoming.address.asBits.bit(38).?(((BigInt(1) << 25) - 1).B(25), 0.B(25))
      val invalid = paged & ((if sv48 then !pagedMode(root) else mode =/= 8.U(4)) | !canonical)
      val localBanks = Seq(i + 1) ++ Option.when(i == 1)(3)
      val localCount = localBanks.map(capacities).sum
      val choices = (localBanks :+ 0).flatMap(bank => banks(bank).toSeq.flatMap(entries =>
        (0 until capacities(bank)).map(n => (entries(n), valid(bank).get.bit(n)))))
      val hits = choices.map { (entry, active) => active &
        (entry.guest.getOrElse(false.B) === guest) & (entry.vsPaged.getOrElse(true.B) === paged) &
        (entry.gPaged.getOrElse(false.B) === guestPaged) & entryMatches(entry, incoming.address) &
          (entry.asid.map(_ === asid).getOrElse(true.B) | entry.pte.asBits.bit(5)) }
      val hit = balOr(hits)
      val entry = Wire(new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))
      entry.vpn := 0.U(vpnBits); entry.pte := 0.U(64); entry.level := 0.U(2)
      entry.asid.foreach(_ := asid)
      entry.execAllowed.foreach(_ := false.B)
      entry.dataReadOk.foreach(_ := false.B)
      entry.dataWriteOk.foreach(_ := false.B)
      entry.guest.foreach(_ := false.B); entry.vsPaged.foreach(_ := false.B); entry.gPaged.foreach(_ := false.B)
      entry.gPte.foreach(_ := 0.U(64)); entry.gLevel.foreach(_ := 0.U(2))
      entry.ignore.foreach(_ := 0.B(4))
      if choices.nonEmpty then
        val picked = selectEntryTree(hits, choices.map(_._1))
        when(hit) { copyEntry(entry, picked) }
      val pte = entry.pte.asBits
      val invalidGuest = if sv48 then guestPaged & !paged & invalidGuestAddress(incoming.address, io.state.hgatp.getOrElse(0.U(64))) else
        guestPaged & !paged & ((incoming.address.asBits.bits(63, 41) =/= 0.B(23)) |
        (io.state.hgatp.getOrElse(0.U(64)).asBits.bits(63, 60) =/= 8.B(4)) | (io.state.hgatp.getOrElse(0.U(64)).asBits.bits(1, 0) =/= 0.B(2)))
      val vsDenied = paged & hit & leafDenied(pte, incoming,
        guest.?(io.state.vsSum.getOrElse(false.B), io.state.sum), io.state.mxr | (guest & io.state.vsMxr.getOrElse(false.B)))
      val gAccess = Wire(new TranslationRequest(parameter))
      gAccess :<= incoming
      gAccess.privilege := 0.U(2)
      val gDenied = guestPaged & hit & leafDenied(entry.gPte.getOrElse(0.U(64)).asBits, gAccess, false.B, io.state.mxr)
      val failed = invalid | invalidGuest | vsDenied | gDenied
      val gpa = paged.?(mapped(pte, entry.level, incoming.address), incoming.address)
      val result = Wire(new TranslationResponse(parameter))
      val vsType = paged.?(pte.bits(62, 61).asUInt, 0.U(2))
      val gType = guestPaged.?(entry.gPte.getOrElse(0.U(64)).asBits.bits(62, 61).asUInt, 0.U(2))
      result.pbmt.foreach(_ := (hit & !failed).?((vsType =/= 0.U(2)).?(vsType, gType), 0.U(2)))
      result.translated.foreach(_ := paged | guestPaged)
      result.execAllowed.foreach(_ := (paged | guestPaged) & hit & !failed & (vsType === 0.U(2)) & (gType === 0.U(2)) & entry.execAllowed.get)
      result.dataReadOk.foreach(_ := (paged | guestPaged) & hit & !failed & (vsType === 0.U(2)) & (gType === 0.U(2)) & entry.dataReadOk.get)
      result.dataWriteOk.foreach(_ := (paged | guestPaged) & hit & !failed & (vsType === 0.U(2)) & (gType === 0.U(2)) & entry.dataWriteOk.get)
      result.address := (hit & !failed).?(guestPaged.?(mapped(entry.gPte.getOrElse(0.U(64)).asBits,
        entry.gLevel.getOrElse(0.U(2)), gpa), gpa), incoming.address)
      result.fault := failed
      val ordinaryCause = incoming.fetch.?(12.U(64), incoming.write.?(15.U(64), 13.U(64)))
      val incomingGuestCause = incoming.fetch.?(20.U(64), incoming.write.?(23.U(64), 21.U(64)))
      val guestPageFault = !invalid & !vsDenied & (invalidGuest | gDenied)
      result.cause := failed.?(guestPageFault.?(incomingGuestCause, ordinaryCause), 0.U(64))
      result.guestValue.foreach(_ := guestPageFault.?(gpa.asBits.bits(63, 2).asUInt, 0.U(62)))
      result.implicitRead.foreach(_ := false.B)
      val promote = (paged | guestPaged) & !failed & !hits.take(localCount).reduceOption(_ | _).getOrElse(false.B) &
        hits.drop(localCount).reduceOption(_ | _).getOrElse(false.B)
      ((!paged & !guestPaged) | invalid | invalidGuest | hit, result, promote, entry, asid)
    }
    val misses = (0 until 2).map(i => io.ports(i).request.valid & available(i) & !lookups(i)._1)
    val selected = misses(1) & (!misses(0) | next)
    for i <- 0 until 2 do
      val port = io.ports(i)
      val fast = lookups(i)._1
      val fastResponse = port.request.valid & available(i) & fast
      val walked = (state === 4.U(3)) & (owner === (i == 1).B)
      port.request.ready := available(i) & (fast | ((state === 0.U(3)) & (selected === (i == 1).B)))
      val saved = Wire(new TranslationResponse(parameter))
      saved :<= heldResponse(i)
      when(walked & !held(i)) {
        val portCancelled = if i == 0 then cancelled else killed
        saved.pbmt.foreach(_ := fault.?(0.U(2), pbmt.get))
        saved.translated.foreach(_ := true.B)
        saved.execAllowed.foreach(_ := !portCancelled & !fault & (pbmt.getOrElse(0.U(2)) === 0.U(2)) & walkExecAllowed.get)
        saved.dataReadOk.foreach(_ := !portCancelled & !fault & (pbmt.getOrElse(0.U(2)) === 0.U(2)) & walkDataReadOk.get)
        saved.dataWriteOk.foreach(_ := !portCancelled & !fault & (pbmt.getOrElse(0.U(2)) === 0.U(2)) & walkDataWriteOk.get)
        saved.address := address
        saved.fault := fault
        saved.cause := fault.?(pageFault.?(guestFault.getOrElse(false.B).?(guestCause, pageCause), accessCause), 0.U(64))
        saved.guestValue.foreach(_ := guestFault.get.?(guestAddress.get.asBits.bits(63, 2).asUInt, 0.U(62)))
        saved.implicitRead.foreach(_ := guestFault.get & implicitGuest)
      }
      port.response.valid := held(i) | walked | fastResponse
      port.response.bits :<= lookups(i)._2
      when(held(i) | walked) { port.response.bits :<= saved }
      if i == 0 then
        io.instructionLocalReady.foreach(_ := availableLocal(0) & (fast | ((state === 0.U(3)) & (!misses(1) | !next))))
        io.instructionLocalResponseValid.foreach(_ := held(0) | walked | (availableLocal(0) & fast))
      if i == 1 then
        io.registeredDataValid := held(1)
        io.registeredDataResponse :<= heldResponse(1)
      when(fastResponse & !port.response.ready) {
        held(i) := true.B
        heldResponse(i) :<= lookups(i)._2
      }
      if i == 1 then
        when(walked & !held(1) & !port.response.ready) {
          held(1) := true.B
          heldResponse(1) :<= saved
        }
      when(held(i) & port.response.ready) { held(i) := false.B }
      when(port.request.valid & port.request.ready & lookups(i)._3) {
        for bank <- Seq(i + 1) ++ Option.when(i == 1)(3) do
          update(bank, lookups(i)._4, (bank != 3).B | port.request.bits.atomic)
      }
      when(port.request.valid & port.request.ready & !fast) {
        val incoming = port.request.bits
        val guest = incoming.virtualMode.getOrElse(false.B)
        val root = guest.?(io.state.vsatp.getOrElse(0.U(64)), io.state.satp)
        pbmte.foreach(_ := guest.?(io.state.vsPbmte.getOrElse(false.B), io.state.pbmte.get))
        pbmt.foreach(_ := 0.U(2))
        owner := (i == 1).B
        request :<= incoming
        sum := guest.?(io.state.vsSum.getOrElse(false.B), io.state.sum)
        mxr := io.state.mxr | (guest & io.state.vsMxr.getOrElse(false.B))
        walkAsid.foreach(_ := lookups(i)._5)
        vsLeaf.foreach(_ := 0.U(64))
        walkVsPaged.foreach(_ := root.asBits.bits(63, 60) =/= 0.B(4))
        globalMapping.foreach(_ := false.B)
        address := rootAddress(root, incoming.address, false)
        level := rootLevel(root)
        fault := false.B
        pageFault := false.B
        killed := false.B
        walkExecAllowed.foreach(_ := false.B)
        walkDataReadOk.foreach(_ := false.B)
        walkDataWriteOk.foreach(_ := false.B)
        refillAllowed.foreach(_ := true.B)
        state := (if stlb.isDefined then 5.U(3) else 1.U(3))
        if parameter.enableHypervisorMode then
          walkPhase.get := 0.U(2)
          guestFault.get := false.B
          guestRoot.get := io.state.hgatp.get
          guestMxr.get := io.state.mxr
          guestPbmte.foreach(_ := io.state.pbmte.get)
          pageTablePbmt.foreach(_ := 0.U(2))
          val guestActive = guest & (io.state.hgatp.getOrElse(0.U(64)).asBits.bits(63, 60) =/= 0.B(4))
          stlbWalkGPaged.foreach(_ := guestActive)
          stlbWalkRootFault.foreach(_ := false.B)
          when(guestActive) {
            val vsPaged = root.asBits.bits(63, 60) =/= 0.B(4)
            val initGuestVa = vsPaged.?(rootAddress(root, incoming.address, false), incoming.address)
            val initInvalidGuest = if sv48 then invalidGuestAddress(initGuestVa, io.state.hgatp.get) else
              (initGuestVa.asBits.bits(63, 41) =/= 0.B(23)) | (io.state.hgatp.get.asBits.bits(63, 60) =/= 8.B(4)) |
                (io.state.hgatp.get.asBits.bits(1, 0) =/= 0.B(2))
            when(vsPaged) { beginGuest(rootAddress(root, incoming.address, false), io.state.hgatp.get, true, rootLevel(root), incoming.address) }
              .otherwise { beginGuest(incoming.address, io.state.hgatp.get, false, rootLevel(root), incoming.address) }
            if stlb.isDefined then
              stlbWalkRootFault.get := initInvalidGuest
              fault := false.B
              pageFault := false.B
              guestFault.get := false.B
              state := 5.U(3)
          }
      }
      when(walked & port.response.ready) {
        next := !owner
        state := 0.U(3)
      }
    val ordinary = parameter.memoryRegions.filter(r => r.readable && !r.device && r.size >= 8)
      .foldLeft[Referable[Bool]](false.B) { (permitted, region) =>
        permitted | ((address >= region.base.U(64)) & (address <= (region.base + region.size - 8).U(64)))
      }
    val walkPte = io.memory.response.bits.data.asBits
    val walkNapot = parameter.enableSvnapot.B & walkPte.bit(63)
    val leafPageBase = walkNapot.?((0.B(8) ## walkPte.bits(53, 14) ## 0.B(16)).asUInt,
      (level === 2.U(2)).?((0.B(8) ## walkPte.bits(53, 28) ## 0.B(30)).asUInt,
        (level === 1.U(2)).?((0.B(8) ## walkPte.bits(53, 19) ## 0.B(21)).asUInt,
          (0.B(8) ## walkPte.bits(53, 10) ## 0.B(12)).asUInt)))
    val leafPageCode = walkNapot.?(2.U(3), (level === 2.U(2)).?(4.U(3), (level === 1.U(2)).?(3.U(3), 1.U(3))))
    val checkingLeaf = if fastExec || fastData then state === 3.U(3) else false.B
    if parameter.pmpEntries > 0 then
      DitDahA1Formal.safety(parameter):
        val checkPte = (state === 1.U(3)) | ((state === 5.U(3)) & !stlbWalkRootFault.getOrElse(false.B))
        DitDahA1Formal.assertActive(!checkPte | (address.asBits.bits(2, 0) === 0.B(3)), "translation_pte_aligned")
        if fastExec || fastData then
          for (shift, index) <- Seq(12, 16, 21, 30).zipWithIndex do
            val selected = checkingLeaf & (leafPageCode === (index + 1).U(3))
            DitDahA1Formal.assertActive(!selected | (leafPageBase.asBits.bits(shift - 1, 0) === 0.B(shift)),
              s"translation_leaf_aligned_$shift")
    val pmpPageRw = Wire(UInt(2))
    pmpPageRw := 3.U(2)
    val protectedRead = if parameter.pmpEntries == 0 then true.B else
      val pmp = DitDahA1Pmp.instantiate(parameter)
      pmp.io.state :<= io.pmp.get
      pmp.io.address := checkingLeaf.?(leafPageBase, (address.asBits.bits(63, 3) ## 0.B(3)).asUInt)
      pmp.io.size := 3.U(3)
      pmp.io.pageSize.foreach(_ := checkingLeaf.?(leafPageCode, 0.U(3)))
      pmp.io.write := false.B
      pmp.io.fetch := checkingLeaf
      pmp.io.alignedAccess.foreach(_ := true.B)
      pmp.io.executeRead.foreach(_ := false.B)
      pmp.io.atomic := false.B
      pmp.io.management.foreach(_ := false.B)
      pmp.io.privilege := 1.U(2)
      pmp.io.pageRwAllowed.foreach(pmpPageRw := _)
      pmp.io.allowed
    val leafMemExec = walkNapot.?(DitDahA1Memory.executable(parameter, leafPageBase, 1 << 16),
      (level === 2.U(2)).?(DitDahA1Memory.executable(parameter, leafPageBase, 1 << 30),
        (level === 1.U(2)).?(DitDahA1Memory.executable(parameter, leafPageBase, 1 << 21),
          DitDahA1Memory.executable(parameter, leafPageBase, 1 << 12))))
    val leafMemDataRead = if fastData then
      walkNapot.?(DitDahA1Memory.dataCacheable(parameter, leafPageBase, 1 << 16),
        (level === 2.U(2)).?(DitDahA1Memory.dataCacheable(parameter, leafPageBase, 1 << 30),
          (level === 1.U(2)).?(DitDahA1Memory.dataCacheable(parameter, leafPageBase, 1 << 21),
            DitDahA1Memory.dataCacheable(parameter, leafPageBase, 1 << 12))))
    else false.B
    val leafMemDataWrite = if fastData then
      val writable = parameter.copy(memoryRegions = parameter.memoryRegions.filter(_.writable))
      walkNapot.?(DitDahA1Memory.dataCacheable(writable, leafPageBase, 1 << 16),
        (level === 2.U(2)).?(DitDahA1Memory.dataCacheable(writable, leafPageBase, 1 << 30),
          (level === 1.U(2)).?(DitDahA1Memory.dataCacheable(writable, leafPageBase, 1 << 21),
            DitDahA1Memory.dataCacheable(writable, leafPageBase, 1 << 12))))
    else false.B
    // Fetch checks each demand when a leaf is larger than the PMP/PMA page-size interface.
    val leafSizeOk = if sv48 then level =/= 3.U(2) else true.B
    val leafExecAllowed = leafSizeOk & protectedRead & leafMemExec
    val leafDataReadOk = leafSizeOk & pmpPageRw.asBits.bit(0) & leafMemDataRead
    val leafDataWriteOk = leafSizeOk & pmpPageRw.asBits.bit(1) & leafMemDataWrite
    val allowed = ordinary & protectedRead & (pageTablePbmt.getOrElse(0.U(2)) =/= 2.U(2)) &
      (address <= ((BigInt(1) << parameter.physicalAddressBits) - 8).U(64))
    val read = io.memory.request
    val response = io.memory.response
    read.valid := state === 2.U(3)
    read.bits.address := address
    read.bits.data := 0.U(64)
    read.bits.size := 3.U(3)
    read.bits.mask := 0.U(8)
    read.bits.tag := 0.U(8)
    read.bits.write := false.B
    read.bits.fetch := false.B
    read.bits.privileged := true.B
    read.bits.atomic := false.B
    read.bits.atomicOperation := 0.U(5)
    read.bits.cacheOperation := 0.U(2)
    read.bits.debug.foreach(_ := false.B)
    read.bits.scEligible := false.B
    read.bits.wide.foreach(_ := false.B)
    read.bits.refillSize := 0.U(3)
    read.bits.pbmt.foreach(_ := pageTablePbmt.getOrElse(0.U(2)))
    response.ready := state === 3.U(3)
    val checkRead = Wire(Bool())
    checkRead := state === 1.U(3)
    when(read.valid & read.ready) { state := 3.U(3) }
    when(response.valid & response.ready) {
      address := request.address
      state := 4.U(3)
      when(!cancelled) {
        when(response.bits.fault | (response.bits.tag =/= 0.U(8))) {
          fault := true.B
        }.otherwise {
          val pte = response.bits.data.asBits
          val leaf = pte.bit(1) | pte.bit(3)
          val memoryType = pte.bits(62, 61).asUInt
          val activePbmte = translatingGuest.?(guestPbmte.getOrElse(false.B), pbmte.getOrElse(false.B))
          val invalidType = if parameter.enableSvpbmt then (memoryType === 3.U(2)) |
            ((memoryType =/= 0.U(2)) & (!activePbmte | !leaf)) else memoryType =/= 0.U(2)
          val invalidNapot = if parameter.enableSvnapot then pte.bit(63) &
            (!leaf | (level =/= 0.U(2)) | (pte.bits(13, 10) =/= 8.B(4))) else pte.bit(63)
          val invalid = !pte.bit(0) | (!pte.bit(1) & pte.bit(2)) | invalidNapot |
            (pte.bits(60, 54) =/= 0.B(7)) | invalidType
          val smallerAligned = ((level =/= 2.U(2)) | (pte.bits(27, 10) === 0.B(18))) &
            ((level =/= 1.U(2)) | (pte.bits(18, 10) === 0.B(9)))
          val aligned = if sv48 then smallerAligned & ((level =/= 3.U(2)) | (pte.bits(36, 10) === 0.B(27))) else smallerAligned
          val access = Wire(new TranslationRequest(parameter))
          access :<= request
          when(translatingGuest) {
            access.privilege := 0.U(2)
            when(implicitGuest) {
              access.fetch := false.B
              access.write := false.B
              access.atomic := false.B
              access.executeRead.foreach(_ := false.B)
              access.management.foreach(_ := false.B)
            }
          }
          val leafFault = leafDenied(pte, access, sum, translatingGuest.?(!implicitGuest & guestMxr.getOrElse(false.B), mxr)) | !aligned
          val pointerFault = (level === 0.U(2)) | pte.bit(4) | pte.bit(6) | pte.bit(7)
          when(invalid | leaf.?(leafFault, pointerFault)) {
            fault := true.B
            pageFault := true.B
            guestFault.foreach(_ := translatingGuest)
          }.otherwise {
            when(leaf) {
              pbmt.foreach(_ := memoryType)
              walkExecAllowed.foreach(_ := leafExecAllowed)
              walkDataReadOk.foreach(_ := leafDataReadOk)
              walkDataWriteOk.foreach(_ := leafDataWriteOk)
              address := mapped(pte, level, request.address)
              if parameter.enableHypervisorMode then
                when(translatingGuest) {
                  address := mapped(pte, level, guestAddress.get)
                  when(implicitGuest) {
                    walkPhase.get := 0.U(2)
                    level := vsLevel.get
                    pageTablePbmt.foreach(_ := memoryType)
                    state := 1.U(3)
                  }.otherwise {
                    pbmt.foreach(value => value := (value =/= 0.U(2)).?(value, memoryType))
                  }
                }.otherwise {
                  when(request.virtualMode.get & (guestRoot.get.asBits.bits(63, 60) =/= 0.B(4))) {
                    vsLeaf.foreach(_ := (pte | globalMapping.getOrElse(false.B).?(32.B(64), 0.B(64))).asUInt)
                    beginGuest(mapped(pte, level, request.address), guestRoot.get, false, level, request.address)
                  }
                }
              if parameter.hasTranslationCache then
                val complete = !implicitGuest & (translatingGuest |
                  !(request.virtualMode.getOrElse(false.B) & (guestRoot.getOrElse(0.U(64)).asBits.bits(63, 60) =/= 0.B(4))))
                when(refillAllowed.get & !maintaining & complete) {
                  val entry = Wire(new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))
                  entry.vpn := request.address.asBits.bits(vpnBits + 11, 12).asUInt
                  entry.pte := translatingGuest.?(vsLeaf.getOrElse(0.U(64)),
                    (pte | globalMapping.getOrElse(false.B).?(32.B(64), 0.B(64))).asUInt)
                  entry.level := translatingGuest.?(vsLevel.getOrElse(0.U(2)), level)
                  entry.asid.foreach(_ := walkAsid.get)
                  entry.execAllowed.foreach(_ := leafExecAllowed)
                  entry.dataReadOk.foreach(_ := leafDataReadOk)
                  entry.dataWriteOk.foreach(_ := leafDataWriteOk)
                  entry.guest.foreach(_ := request.virtualMode.get)
                  entry.vsPaged.foreach(_ := walkVsPaged.get)
                  entry.gPaged.foreach(_ := request.virtualMode.get & (guestRoot.get.asBits.bits(63, 60) =/= 0.B(4)))
                  entry.gPte.foreach(_ := translatingGuest.?(pte.asUInt, 0.U(64)))
                  entry.gLevel.foreach(_ := level)
                  entry.ignore.foreach { mask =>
                    val vsMask = entry.vsPaged.get.?(pageMask(entry.level, entry.pte), 15.B(4))
                    val gMask = entry.gPaged.get.?(pageMask(level, pte.asUInt), 15.B(4))
                    mask := vsMask & gMask
                  }
                  for bank <- banks.indices do
                    val allocate = if bank == 3 then owner & request.atomic else (bank == 0 || bank == 4).B | (owner === (bank == 2).B)
                    update(bank, entry, allocate)
                }
            }.otherwise {
              globalMapping.foreach(value => value := value | (!translatingGuest & pte.bit(5)))
              val va = translatingGuest.?(guestAddress.getOrElse(0.U(64)), request.address).asBits
              val vpn = if sv48 then (level === 3.U(2)).?(va.bits(38, 30),
                (level === 2.U(2)).?(va.bits(29, 21), va.bits(20, 12))) else
                (level === 2.U(2)).?(va.bits(29, 21), va.bits(20, 12))
              val nextAddress = (0.B(8) ## pte.bits(53, 10) ## vpn ## 0.B(3)).asUInt
              address := nextAddress
              level := (level - 1.U(2)).asBits.bits(1, 0).asUInt
              state := 1.U(3)
              pageTablePbmt.foreach(_ := 0.U(2))
              if parameter.enableHypervisorMode then
                when(!translatingGuest & request.virtualMode.get & (guestRoot.get.asBits.bits(63, 60) =/= 0.B(4))) {
                  beginGuest(nextAddress, guestRoot.get, true, (level - 1.U(2)).asBits.bits(1, 0).asUInt, request.address)
                }
            }
          }
        }
      }
    }
    val iMissFire = io.ports(0).request.valid & io.ports(0).request.ready & !lookups(0)._1
    val dMissFire = io.ports(1).request.valid & io.ports(1).request.ready & !lookups(1)._1
    val stlbMissFire = Wire(Bool()); stlbMissFire := iMissFire | dMissFire
    stlb.foreach { entries =>
      val reqGuest = request.virtualMode.getOrElse(false.B)
      val reqVsPaged = walkVsPaged.getOrElse(true.B)
      val reqGPaged = stlbWalkGPaged.getOrElse(false.B)
      val rawHits = (0 until parameter.l2TlbEntries).map { n =>
        stlbValid.get.bit(n) &
          (entries(n).guest.getOrElse(false.B) === reqGuest) &
          (entries(n).vsPaged.getOrElse(true.B) === reqVsPaged) &
          (entries(n).gPaged.getOrElse(false.B) === reqGPaged) &
          entryMatches(entries(n), request.address) &
          (entries(n).asid.map(_ === walkAsid.get).getOrElse(true.B) | entries(n).pte.asBits.bit(5))
      }
      val anyHit = balOr(rawHits)
      val hitMask = rawHits.reverse.map(_.asBits).reduce(_ ## _)
      val stlbRootFault = stlbWalkRootFault.getOrElse(false.B)
      stlbMissFire := ((state === 5.U(3)) & !cancelled & (!anyHit | stlbRootFault | maintaining | !refillAllowed.get)) |
        ((state === 6.U(3)) & !cancelled & (maintaining | !refillAllowed.get))
      when(state === 5.U(3)) {
        when(cancelled) {
          address := request.address
          fault := false.B
          state := 4.U(3)
        }.otherwise {
          when(anyHit & !stlbRootFault & !maintaining & refillAllowed.get) {
            stlbHitVec.get := hitMask
            state := 6.U(3)
          }.otherwise {
            when(stlbRootFault) {
              address := request.address
              fault := true.B
              pageFault := true.B
              guestFault.foreach(_ := true.B)
              state := 4.U(3)
            }.otherwise {
              when(maintaining) { state := 1.U(3) }
                .otherwise { checkRead := true.B }
            }
          }
        }
      }
      val hitVecBits = (0 until parameter.l2TlbEntries).map(n => stlbHitVec.get.bit(n))
      val chosen = selectEntryTree(hitVecBits, (0 until parameter.l2TlbEntries).map(n => entries(n)))
      val pte = chosen.pte.asBits
      val vsDenied = reqVsPaged & leafDenied(pte, request, sum, mxr)
      val gAccess = Wire(new TranslationRequest(parameter))
      gAccess :<= request
      gAccess.privilege := 0.U(2)
      val gDenied = reqGPaged & leafDenied(chosen.gPte.getOrElse(0.U(64)).asBits, gAccess, false.B, guestMxr.getOrElse(false.B))
      val stlbFault = vsDenied | gDenied
      val gpa = reqVsPaged.?(mapped(pte, chosen.level, request.address), request.address)
      val finalPa = reqGPaged.?(mapped(chosen.gPte.getOrElse(0.U(64)).asBits, chosen.gLevel.getOrElse(0.U(2)), gpa), gpa)
      val vsType = reqVsPaged.?(pte.bits(62, 61).asUInt, 0.U(2))
      val gType = reqGPaged.?(chosen.gPte.getOrElse(0.U(64)).asBits.bits(62, 61).asUInt, 0.U(2))
      val finalPbmt = (vsType =/= 0.U(2)).?(vsType, gType)
      val isGuestFault = !vsDenied & gDenied
      when(state === 6.U(3)) {
        when(cancelled) {
          address := request.address
          fault := false.B
          state := 4.U(3)
        }.otherwise {
          when(maintaining | !refillAllowed.get) {
            state := 1.U(3)
          }.otherwise {
            address := stlbFault.?(request.address, finalPa)
            fault := stlbFault
            pageFault := stlbFault
            guestFault.foreach(_ := isGuestFault)
            guestAddress.foreach(_ := gpa)
            walkPhase.foreach(_ := isGuestFault.?(2.U(2), 0.U(2)))
            pbmt.foreach(_ := stlbFault.?(0.U(2), finalPbmt))
            walkExecAllowed.foreach(_ := !stlbFault & (finalPbmt === 0.U(2)) & chosen.execAllowed.get)
            walkDataReadOk.foreach(_ := !stlbFault & (finalPbmt === 0.U(2)) & chosen.dataReadOk.get)
            walkDataWriteOk.foreach(_ := !stlbFault & (finalPbmt === 0.U(2)) & chosen.dataWriteOk.get)
            state := 4.U(3)
            when(!stlbFault) {
              update(0, chosen, true.B)
              update(1, chosen, !owner)
              update(2, chosen, owner)
              update(3, chosen, owner & request.atomic)
            }
          }
        }
      }
    }
    when(checkRead) {
      val issue = allowed & !cancelled
      state := issue.?(2.U(3), 4.U(3))
      fault := !allowed & !cancelled
      when(!issue) { address := request.address }
    }
    io.iTlbMiss.foreach(_ := iMissFire)
    io.dTlbMiss.foreach(_ := dMissFire)
    io.sTlbMiss.foreach(_ := stlbMissFire)
    when(io.cancelInstruction & !owner & (state =/= 0.U(3))) {
      killed := true.B
      walkExecAllowed.foreach(_ := false.B)
    }
    io.maintenance.foreach { maintenance =>
      when(maintenance.valid) {
        val hostCanonical = if sv48 then canonicalForMode(maintenance.address, io.state.satp) else
          maintenance.address.asBits.bits(63, 39) ===
            maintenance.address.asBits.bit(38).?(((BigInt(1) << 25) - 1).B(25), 0.B(25))
        val guestCanonical = io.state.vsatp.map { root =>
          pagedMode(root).?(canonicalForMode(maintenance.address, root), !invalidGuestAddress(maintenance.address, io.state.hgatp.get))
        }
        val vpn = maintenance.address.asBits.bits(vpnBits + 11, 12).asUInt
        for bank <- banks.indices do banks(bank).foreach { entries =>
          valid(bank).get := (0 until capacities(bank)).reverse.map { n =>
            val entry = entries(n)
            val canonical = entry.guest.map(_.?(guestCanonical.get, hostCanonical)).getOrElse(hostCanonical)
            // A VS fence covers the entire VS leaf even when G-stage pages are smaller.
            val mask = entry.vsPaged.getOrElse(true.B).?(pageMask(entry.level, entry.pte), effectiveMask(entry))
            val addressMatches = !maintenance.addressValid | (canonical & matches(entry.vpn, vpn, mask))
            val asidMatches = !maintenance.asidValid | (!entries(n).pte.asBits.bit(5) &
              (entries(n).asid.getOrElse(currentAsid) === maintenance.asid))
            val discard = maintenance.fence.?(addressMatches & asidMatches, (bank != 0 && bank != 4).B)
            (valid(bank).get.bit(n) & !discard).asBits
          }.reduce(_ ## _)
        }
        refillAllowed.get := false.B
      }
    }
    io.invalidate.foreach { invalidate =>
      when(invalidate) {
        for bank <- banks.indices if banks(bank).isDefined do
          valid(bank).get := 0.B(capacities(bank))
          positions(bank).foreach(_ := 0.U(Integer.numberOfTrailingZeros(capacities(bank)).max(1)))
        refillAllowed.get := false.B
      }
    }
    DitDahA1CoreFormal.translation(
      parameter, read, response, cancelled, walkPhase, guestMxr, fault, pageFault, guestFault,
      state, maintaining, io.invalidate, io.maintenance, refillAllowed, stlbValid, stlb
    )
