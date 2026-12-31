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

class PwcEntry(asidBits: Int, hypervisor: Boolean, sv48: Boolean, vpnBits: Int) extends Bundle:
  val rootPpn = Aligned(UInt(44))
  val asid = Option.when(asidBits != 0)(Aligned(UInt(asidBits)))
  val sv48Mode = Option.when(sv48)(Aligned(Bool()))
  val guest = Option.when(hypervisor)(Aligned(Bool()))
  val gStage = Option.when(hypervisor)(Aligned(Bool()))
  val level = Aligned(UInt(2))
  val vpnPrefix = Aligned(UInt(vpnBits - 9))
  val nextPpn = Aligned(UInt(44))
  val global = Aligned(Bool())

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
    val sramStlb = parameter.l2TlbEntries >= 512
    val camStlb = parameter.l2TlbEntries > 0 && !sramStlb
    val hasStlb = parameter.l2TlbEntries > 0
    val hasPwc = parameter.pwcEntries > 0
    val stlb = Option.when(camStlb)(Reg(Vec(parameter.l2TlbEntries, new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))))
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
    val stlbWalkGPaged = Option.when(parameter.enableHypervisorMode && hasStlb)(RegInit(false.B))
    val stlbWalkRootFault = Option.when(parameter.enableHypervisorMode && hasStlb)(RegInit(false.B))
    val stlbWays = 4
    val stlbSets = if sramStlb then parameter.l2TlbEntries / stlbWays else 2
    val stlbSetBits = Integer.numberOfTrailingZeros(stlbSets)
    val stlbTagBits = vpnBits - stlbSetBits
    val stlbEntryBits = stlbTagBits + 64 + parameter.asidBits + (if fastExec then 1 else 0) + (if fastData then 2 else 0) + (if parameter.enableHypervisorMode then 69 else 0)
    val stlbRdAddr = Option.when(sramStlb)(Wire(UInt(stlbSetBits)))
    val stlbRdEn = Option.when(sramStlb)(Wire(Bool()))
    val stlbWrAddr = Option.when(sramStlb)(Wire(UInt(stlbSetBits)))
    val stlbWrData = Option.when(sramStlb)(Wire(UInt(stlbEntryBits)))
    val stlbWrWay = Option.when(sramStlb)(Wire(UInt(2)))
    val stlbWrEn = Option.when(sramStlb)(Wire(Bool()))
    stlbRdAddr.foreach(_ := 0.U(stlbSetBits))
    stlbRdEn.foreach(_ := false.B)
    stlbWrAddr.foreach(_ := 0.U(stlbSetBits))
    stlbWrData.foreach(_ := 0.U(stlbEntryBits))
    stlbWrWay.foreach(_ := 0.U(2))
    stlbWrEn.foreach(_ := false.B)
    val stlbSramReads = Option.when(sramStlb)(Seq.tabulate(stlbWays) { w =>
      StorageArray(s"stlb_w$w", stlbSets, stlbEntryBits, stlbRdAddr.get, stlbWrAddr.get, stlbWrData.get,
        stlbWrEn.get & (stlbWrWay.get === w.U(2)), stlbRdEn.get, io.clock)
    })
    val stlbSramValid = Option.when(sramStlb)(Seq.fill(stlbWays)(RegInit(0.B(stlbSets))))
    val stlbSramGlobal = Option.when(sramStlb)(Seq.fill(stlbWays)(RegInit(0.B(stlbSets))))
    val stlbSramRepl = Option.when(sramStlb)(RegInit(0.U(2)))
    val stlbRdSet = Option.when(sramStlb)(RegInit(0.U(stlbSetBits)))
    val stlbRdValidWays = Option.when(sramStlb)(RegInit(0.B(stlbWays)))
    val stlbFillWay = Option.when(sramStlb)(RegInit(0.U(2)))
    val stlbHitEntry = Option.when(sramStlb)(Reg(new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits)))
    val stlbSuperCap = 8
    val stlbSuper = Option.when(sramStlb)(Reg(Vec(stlbSuperCap, new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))))
    val stlbSuperValid = Option.when(sramStlb)(RegInit(0.B(stlbSuperCap)))
    val stlbSuperRepl = Option.when(sramStlb)(RegInit(0.U(3)))
    val pwcN = parameter.pwcEntries
    val pwcIdxBits = if hasPwc then Integer.numberOfTrailingZeros(pwcN) else 1
    val pwc = Option.when(hasPwc)(Reg(Vec(pwcN, new PwcEntry(parameter.asidBits, parameter.enableHypervisorMode, sv48, vpnBits))))
    val pwcValid = Option.when(hasPwc)(RegInit(0.B(pwcN)))
    val pwcRepl = Option.when(hasPwc)(RegInit(0.U(pwcIdxBits)))
    val walkRoot = Option.when(hasPwc)(Reg(UInt(64)))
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
      if sv48 then root.asBits.bits(63, 61) === 4.B(3) else root.asBits.bits(63, 60) === 8.B(4)
    def canonicalForMode(va: Referable[UInt], root: Referable[UInt])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
      def signExtended(width: Int) = va.asBits.bits(63, width) ===
        va.asBits.bit(width - 1).?(((BigInt(1) << (64 - width)) - 1).B(64 - width), 0.B(64 - width))
      if sv48 then root.asBits.bit(60).?(signExtended(48), signExtended(39)) else signExtended(39)
    def invalidGuestAddress(va: Referable[UInt], root: Referable[UInt])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
      val high = va.asBits.bits(63, 41) =/= 0.B(23)
      val outOfRange = if sv48 then root.asBits.bit(60).?(va.asBits.bits(63, 50) =/= 0.B(14), high) else high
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
      state := (if hasPwc then 7.U(3) else 1.U(3))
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
      val localHits = hits.take(localCount)
      val sharedHits = hits.drop(localCount)
      val localHit = balOr(localHits)
      val sharedHit = balOr(sharedHits)
      val sharedFirstHot = sharedHits.indices.map { m =>
        val noEarlier = (0 until m).foldLeft[Referable[Bool]](true.B)((acc, k) => acc & !sharedHits(k))
        noEarlier & sharedHits(m)
      }
      val hit = localHit | sharedHit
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
      val promote = (paged | guestPaged) & !failed & !localHit & sharedHit
      ((!paged & !guestPaged) | invalid | invalidGuest | hit, result, promote, sharedFirstHot, asid)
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
        val sharedFirstHot = lookups(i)._4
        for sharedEntries <- banks(0) do
          val candidate = selectEntryTree(sharedFirstHot, (0 until capacities(0)).map(sharedEntries(_)))
          for bank <- Seq(i + 1) ++ Option.when(i == 1)(3) do
            banks(bank).foreach { entries =>
              val allocate = (bank != 3).B | port.request.bits.atomic
              val bits = Integer.numberOfTrailingZeros(capacities(bank)).max(1)
              val retained = (0 until capacities(bank)).reverse.map { n =>
                val selected = allocate & positions(bank).map(_ === n.U(bits)).getOrElse(true.B)
                // Precompute register-only overlap between bank 0 entries and slot n.
                val overlap = balOr((0 until capacities(0)).map { m =>
                  val cand = sharedEntries(m)
                  val sameSpace = (entries(n).guest.getOrElse(false.B) === cand.guest.getOrElse(false.B)) &
                    (entries(n).asid.map(_ === cand.asid.getOrElse(currentAsid)).getOrElse(true.B) |
                      entries(n).pte.asBits.bit(5) | cand.pte.asBits.bit(5))
                  sharedFirstHot(m) & sameSpace & matches(entries(n).vpn, cand.vpn, effectiveMask(entries(n)) | effectiveMask(cand))
                })
                when(selected) { copyEntry(entries(n), candidate) }
                (selected | (valid(bank).get.bit(n) & !overlap)).asBits
              }.reduce(_ ## _)
              when(allocate) {
                valid(bank).get := retained
                positions(bank).foreach(position => position := (position + 1.U(bits)).asBits.bits(bits - 1, 0).asUInt)
              }
            }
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
        walkRoot.foreach(_ := root)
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
        state := (if hasStlb then 5.U(3) else if hasPwc then 7.U(3) else 1.U(3))
        if sramStlb then
          val reqSet = incoming.address.asBits.bits(12 + stlbSetBits - 1, 12).asUInt
          stlbRdEn.get := true.B
          stlbRdAddr.get := reqSet
          stlbRdSet.get := reqSet
          stlbRdValidWays.get := (0 until stlbWays).reverse.map(w =>
            (stlbSramValid.get(w).asUInt >> reqSet).asBits.bit(0).asBits
          ).reduce(_ ## _)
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
            if hasStlb then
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
                  if sramStlb then
                    val is4k = effectiveMask(entry) === 0.B(4)
                    val wrSet = entry.vpn.asBits.bits(stlbSetBits - 1, 0).asUInt
                    val wrMask = (1.U(stlbSets) << wrSet).asBits.bits(stlbSets - 1, 0)
                    val chunks = scala.collection.mutable.ArrayBuffer[Referable[Bits]](
                      entry.vpn.asBits.bits(vpnBits - 1, stlbSetBits),
                      entry.pte.asBits
                    )
                    entry.asid.foreach(a => chunks += a.asBits)
                    entry.execAllowed.foreach(e => chunks += e.asBits)
                    entry.dataReadOk.foreach(d => chunks += d.asBits)
                    entry.dataWriteOk.foreach(d => chunks += d.asBits)
                    if parameter.enableHypervisorMode then
                      chunks += entry.guest.get.asBits
                      chunks += entry.vsPaged.get.asBits
                      chunks += entry.gPaged.get.asBits
                      chunks += entry.gPte.get.asBits
                      chunks += entry.gLevel.get.asBits
                    val packed = chunks.reverse.reduce(_ ## _).asUInt
                    require(packed.width == stlbEntryBits, s"STLB pack width mismatch: ${packed.width} vs $stlbEntryBits")
                    when(is4k) {
                      stlbWrEn.get := true.B
                      stlbWrAddr.get := wrSet
                      stlbWrWay.get := stlbFillWay.get
                      stlbWrData.get := packed
                      for w <- 0 until stlbWays do
                        when(stlbFillWay.get === w.U(2)) {
                          stlbSramValid.get(w) := stlbSramValid.get(w) | wrMask
                          stlbSramGlobal.get(w) := entry.pte.asBits.bit(5).?(
                            stlbSramGlobal.get(w) | wrMask,
                            stlbSramGlobal.get(w) & ~wrMask
                          )
                        }
                      stlbSramRepl.get := (stlbSramRepl.get + 1.U(2)).asBits.bits(1, 0).asUInt
                    }.otherwise {
                      val sup = stlbSuper.get
                      val retainedSup = (0 until stlbSuperCap).reverse.map { n =>
                        val selected = stlbSuperRepl.get === n.U(3)
                        val sameSpace = (sup(n).guest.getOrElse(false.B) === entry.guest.getOrElse(false.B)) &
                          (sup(n).asid.map(_ === entry.asid.get).getOrElse(true.B) | sup(n).pte.asBits.bit(5) | entry.pte.asBits.bit(5))
                        val overlap = sameSpace & matches(sup(n).vpn, entry.vpn, effectiveMask(sup(n)) | effectiveMask(entry))
                        when(selected) { copyEntry(sup(n), entry) }
                        (selected | (stlbSuperValid.get.bit(n) & !overlap)).asBits
                      }.reduce(_ ## _)
                      stlbSuperValid.get := retainedSup
                      stlbSuperRepl.get := (stlbSuperRepl.get + 1.U(3)).asBits.bits(2, 0).asUInt
                    }
                }
            }.otherwise {
              val nextGlobal = globalMapping.map(_ | (!translatingGuest & pte.bit(5))).getOrElse(!translatingGuest & pte.bit(5))
              globalMapping.foreach(_ := nextGlobal)
              val va = translatingGuest.?(guestAddress.getOrElse(0.U(64)), request.address).asBits
              if hasPwc then
                val activeRoot = translatingGuest.?(guestRoot.getOrElse(0.U(64)), walkRoot.get)
                val activeRootPpn = activeRoot.asBits.bits(43, 0).asUInt
                val activeSv48 = activeRoot.asBits.bit(60)
                val reqGuest = request.virtualMode.getOrElse(false.B)
                val candPref = va.bits(vpnBits + 11, 21).asUInt
                val candNextPpn = pte.bits(53, 10).asUInt
                when(refillAllowed.get & !maintaining) {
                  val entries = pwc.get
                  val sameKeys = (0 until pwcN).map { n =>
                    val e = entries(n)
                    val prefEq = if sv48 then
                      (e.vpnPrefix.asBits.bits(vpnBits - 10, 18) === candPref.asBits.bits(vpnBits - 10, 18)) &
                        ((level === 3.U(2)) | (e.vpnPrefix.asBits.bits(17, 9) === candPref.asBits.bits(17, 9))) &
                        ((level =/= 1.U(2)) | (e.vpnPrefix.asBits.bits(8, 0) === candPref.asBits.bits(8, 0)))
                    else
                      (e.vpnPrefix.asBits.bits(vpnBits - 10, 9) === candPref.asBits.bits(vpnBits - 10, 9)) &
                        ((level =/= 1.U(2)) | (e.vpnPrefix.asBits.bits(8, 0) === candPref.asBits.bits(8, 0)))
                    pwcValid.get.bit(n) &
                      (e.rootPpn === activeRootPpn) &
                      e.sv48Mode.map(_ === activeSv48).getOrElse(true.B) &
                      (e.guest.getOrElse(false.B) === reqGuest) &
                      (e.gStage.getOrElse(false.B) === translatingGuest) &
                      (translatingGuest | e.asid.map(_ === walkAsid.get).getOrElse(true.B) | e.global | nextGlobal) &
                      (e.level === level) & prefEq
                  }
                  val retainedPwc = (0 until pwcN).reverse.map { n =>
                    val sel = pwcRepl.get === n.U(pwcIdxBits)
                    when(sel) {
                      entries(n).rootPpn := activeRootPpn
                      entries(n).asid.foreach(_ := walkAsid.get)
                      entries(n).sv48Mode.foreach(_ := activeSv48)
                      entries(n).guest.foreach(_ := reqGuest)
                      entries(n).gStage.foreach(_ := translatingGuest)
                      entries(n).level := level
                      entries(n).vpnPrefix := candPref
                      entries(n).nextPpn := candNextPpn
                      entries(n).global := !translatingGuest & nextGlobal
                    }
                    (sel | (pwcValid.get.bit(n) & !sameKeys(n))).asBits
                  }.reduce(_ ## _)
                  pwcValid.get := retainedPwc
                  pwcRepl.get := (pwcRepl.get + 1.U(pwcIdxBits)).asBits.bits(pwcIdxBits - 1, 0).asUInt
                }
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
    def completeStlbHit(
      chosen: Referable[TranslationEntry],
      reqVsPaged: Referable[Bool],
      reqGPaged: Referable[Bool]
    )(using Arena, Context, Block, InstanceContext): Unit =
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
                .otherwise {
                  if hasPwc then state := 7.U(3)
                  else checkRead := true.B
                }
            }
          }
        }
      }
      val hitVecBits = (0 until parameter.l2TlbEntries).map(n => stlbHitVec.get.bit(n))
      val chosen = selectEntryTree(hitVecBits, (0 until parameter.l2TlbEntries).map(n => entries(n)))
      completeStlbHit(chosen, reqVsPaged, reqGPaged)
    }
    if sramStlb then
      val reqGuest = request.virtualMode.getOrElse(false.B)
      val reqVsPaged = walkVsPaged.getOrElse(true.B)
      val reqGPaged = stlbWalkGPaged.getOrElse(false.B)
      val reqTag = request.address.asBits.bits(vpnBits + 11, 12 + stlbSetBits).asUInt
      val sramEntries = (0 until stlbWays).map { w =>
        val raw = stlbSramReads.get(w).asBits
        var off = 0
        val tagBits = raw.bits(off + stlbTagBits - 1, off); off += stlbTagBits
        val pteBits = raw.bits(off + 63, off); off += 64
        val asidBitsVal = Option.when(parameter.asidBits != 0) {
          val v = raw.bits(off + parameter.asidBits - 1, off).asUInt; off += parameter.asidBits; v
        }
        val execBitVal = Option.when(fastExec) {
          val v = raw.bit(off); off += 1; v
        }
        val dataReadVal = Option.when(fastData) {
          val v = raw.bit(off); off += 1; v
        }
        val dataWriteVal = Option.when(fastData) {
          val v = raw.bit(off); off += 1; v
        }
        val hFields = Option.when(parameter.enableHypervisorMode) {
          val g = raw.bit(off); off += 1
          val vsp = raw.bit(off); off += 1
          val gp = raw.bit(off); off += 1
          val gpte = raw.bits(off + 63, off).asUInt; off += 64
          val glvl = raw.bits(off + 1, off).asUInt; off += 2
          (g, vsp, gp, gpte, glvl)
        }
        require(off == stlbEntryBits, s"STLB unpack width mismatch: $off vs $stlbEntryBits")
        val e = Wire(new TranslationEntry(parameter.asidBits, parameter.enableHypervisorMode, fastExec, fastData, vpnBits))
        e.vpn := (tagBits ## stlbRdSet.get.asBits).asUInt
        e.pte := pteBits.asUInt
        e.level := 0.U(2)
        e.asid.foreach(_ := asidBitsVal.get)
        e.execAllowed.foreach(_ := execBitVal.get)
        e.dataReadOk.foreach(_ := dataReadVal.get)
        e.dataWriteOk.foreach(_ := dataWriteVal.get)
        hFields.foreach { case (g, vsp, gp, gpte, glvl) =>
          e.guest.get := g
          e.vsPaged.get := vsp
          e.gPaged.get := gp
          e.gPte.get := gpte
          e.gLevel.get := glvl
          e.ignore.get := 0.B(4)
        }
        e
      }
      val sramHits = (0 until stlbWays).map { w =>
        val e = sramEntries(w)
        stlbRdValidWays.get.bit(w) &
          (e.vpn.asBits.bits(vpnBits - 1, stlbSetBits).asUInt === reqTag) &
          (e.guest.getOrElse(false.B) === reqGuest) &
          (e.vsPaged.getOrElse(true.B) === reqVsPaged) &
          (e.gPaged.getOrElse(false.B) === reqGPaged) &
          (e.asid.map(_ === walkAsid.get).getOrElse(true.B) | e.pte.asBits.bit(5))
      }
      val sup = stlbSuper.get
      val superEntries = (0 until stlbSuperCap).map(n => sup(n))
      val superHits = (0 until stlbSuperCap).map { n =>
        val e = sup(n)
        stlbSuperValid.get.bit(n) &
          (e.guest.getOrElse(false.B) === reqGuest) &
          (e.vsPaged.getOrElse(true.B) === reqVsPaged) &
          (e.gPaged.getOrElse(false.B) === reqGPaged) &
          entryMatches(e, request.address) &
          (e.asid.map(_ === walkAsid.get).getOrElse(true.B) | e.pte.asBits.bit(5))
      }
      val allHits = sramHits ++ superHits
      val anyHit = balOr(allHits)
      val stlbRootFault = stlbWalkRootFault.getOrElse(false.B)
      stlbMissFire := ((state === 5.U(3)) & !cancelled & (!anyHit | stlbRootFault | maintaining | !refillAllowed.get)) |
        ((state === 6.U(3)) & !cancelled & (maintaining | !refillAllowed.get))
      val firstInvWay = (!stlbRdValidWays.get.bit(0)).?(0.U(2),
        (!stlbRdValidWays.get.bit(1)).?(1.U(2),
          (!stlbRdValidWays.get.bit(2)).?(2.U(2),
            (!stlbRdValidWays.get.bit(3)).?(3.U(2), stlbSramRepl.get))))
      when(state === 5.U(3)) {
        // The following state consumes the entry only on a valid hit.
        // Match the two banks independently, with SRAM taking priority.
        val small = selectEntryTree(sramHits, sramEntries)
        val large = selectEntryTree(superHits, superEntries)
        val picked = selectEntryTree(Seq(balOr(sramHits), balOr(superHits)),
          Seq(small, large))
        copyEntry(stlbHitEntry.get, picked)
        stlbFillWay.get := firstInvWay
        when(cancelled) {
          address := request.address
          fault := false.B
          state := 4.U(3)
        }.otherwise {
          when(anyHit & !stlbRootFault & !maintaining & refillAllowed.get) {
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
                .otherwise {
                  if hasPwc then state := 7.U(3)
                  else checkRead := true.B
                }
            }
          }
        }
      }
      completeStlbHit(stlbHitEntry.get, reqVsPaged, reqGPaged)
    if hasPwc then
      def pwcPrefixMatch(entry: Referable[PwcEntry], va: Referable[UInt], lvl: Referable[UInt])(using Block): Referable[Bool] =
        val vaPref = va.asBits.bits(vpnBits + 11, 21)
        val ePref = entry.vpnPrefix.asBits
        val hiOk = if sv48 then
          (ePref.bits(vpnBits - 10, 18) === vaPref.bits(vpnBits - 10, 18)) &
            ((lvl === 3.U(2)) | (ePref.bits(17, 9) === vaPref.bits(17, 9)))
        else
          ePref.bits(vpnBits - 10, 9) === vaPref.bits(vpnBits - 10, 9)
        hiOk & ((lvl =/= 1.U(2)) | (ePref.bits(8, 0) === vaPref.bits(8, 0)))

      val activeVa = translatingGuest.?(guestAddress.getOrElse(0.U(64)), request.address)
      val activeRoot = translatingGuest.?(guestRoot.getOrElse(0.U(64)), walkRoot.get)
      val activeRootPpn = activeRoot.asBits.bits(43, 0).asUInt
      val activeSv48 = activeRoot.asBits.bit(60)
      val reqGuest = request.virtualMode.getOrElse(false.B)
      val entries = pwc.get
      val baseMatches = (0 until pwcN).map { n =>
        val e = entries(n)
        pwcValid.get.bit(n) &
          (e.rootPpn === activeRootPpn) &
          e.sv48Mode.map(_ === activeSv48).getOrElse(true.B) &
          (e.guest.getOrElse(false.B) === reqGuest) &
          (e.gStage.getOrElse(false.B) === translatingGuest) &
          (translatingGuest | e.asid.map(_ === walkAsid.get).getOrElse(true.B) | e.global) &
          (e.level <= level) & (e.level =/= 0.U(2))
      }
      val pwcMatches = (0 until pwcN).map(n => baseMatches(n) & pwcPrefixMatch(entries(n), activeVa, entries(n).level))
      val hitsL1 = (0 until pwcN).map(n => pwcMatches(n) & (entries(n).level === 1.U(2)))
      val hitsL2 = (0 until pwcN).map(n => pwcMatches(n) & (entries(n).level === 2.U(2)))
      val hitsL3 = (0 until pwcN).map(n => if sv48 then pwcMatches(n) & (entries(n).level === 3.U(2)) else false.B)
      val anyL1 = balOr(hitsL1)
      val anyL2 = balOr(hitsL2)
      val anyL3 = if sv48 then balOr(hitsL3) else false.B
      val anyPwcHit = anyL1 | anyL2 | anyL3
      // Insertion clears duplicate keys, so each level's hits are one-hot.
      def balOrBits(items: Seq[Referable[Bits]]): Referable[Bits] =
        if items.length == 1 then items.head
        else
          val mid = items.length / 2
          balOrBits(items.take(mid)) | balOrBits(items.drop(mid))
      def pick(hits: Seq[Referable[Bool]])(using Block): Referable[UInt] =
        balOrBits(hits.zipWithIndex.map { case (h, n) => h.?(entries(n).nextPpn.asBits, 0.B(44)) }).asUInt
      def globalHit(hits: Seq[Referable[Bool]])(using Block) =
        balOr(hits.indices.map(n => hits(n) & entries(n).global))
      DitDahA1Formal.safety(parameter):
        def atMostOne(hits: Seq[Referable[Bool]]): Referable[Bool] =
          val cnt = hits.map(h => (0.B(5) ## h.asBits).asUInt).reduce((a, b) => (a + b).asBits.bits(5, 0).asUInt)
          cnt <= 1.U(6)
        DitDahA1Formal.assertActive((state =/= 7.U(3)) | atMostOne(hitsL1), "translation_pwc_l1_onehot")
        DitDahA1Formal.assertActive((state =/= 7.U(3)) | atMostOne(hitsL2), "translation_pwc_l2_onehot")
        if sv48 then DitDahA1Formal.assertActive((state =/= 7.U(3)) | atMostOne(hitsL3), "translation_pwc_l3_onehot")
      val upperPpn = if sv48 then anyL2.?(pick(hitsL2), pick(hitsL3))
        else pick(hitsL2)
      val upperGlobal = if sv48 then
        anyL2.?(globalHit(hitsL2), globalHit(hitsL3))
        else globalHit(hitsL2)
      val hitNextPpn = anyL1.?(pick(hitsL1), upperPpn)
      val hitGlobal = anyL1.?(globalHit(hitsL1), upperGlobal)
      val hitLevel = anyL1.?(1.U(2), anyL2.?(2.U(2), 3.U(2)))
      val nextLvl = (hitLevel - 1.U(2)).asBits.bits(1, 0).asUInt
      val nextVpn = if sv48 then (nextLvl === 2.U(2)).?(activeVa.asBits.bits(38, 30),
        (nextLvl === 1.U(2)).?(activeVa.asBits.bits(29, 21), activeVa.asBits.bits(20, 12)))
      else (nextLvl === 1.U(2)).?(activeVa.asBits.bits(29, 21), activeVa.asBits.bits(20, 12))
      val nextAddr = (0.B(8) ## hitNextPpn.asBits ## nextVpn ## 0.B(3)).asUInt
      when(state === 7.U(3)) {
        when(cancelled) {
          address := request.address
          fault := false.B
          state := 4.U(3)
        }.otherwise {
          when(anyPwcHit & !maintaining & refillAllowed.get) {
            globalMapping.foreach(g => g := g | (!translatingGuest & hitGlobal))
            address := nextAddr
            level := nextLvl
            pageTablePbmt.foreach(_ := 0.U(2))
            state := 1.U(3)
            if parameter.enableHypervisorMode then
              when(!translatingGuest & request.virtualMode.get & (guestRoot.get.asBits.bits(63, 60) =/= 0.B(4))) {
                beginGuest(nextAddr, guestRoot.get, true, nextLvl, request.address)
              }
          }.otherwise {
            state := 1.U(3)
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
        if sramStlb then
          when(maintenance.fence) {
            val anyCanonical = hostCanonical | guestCanonical.getOrElse(false.B)
            val setIdx = maintenance.address.asBits.bits(12 + stlbSetBits - 1, 12).asUInt
            val setMask = (1.U(stlbSets) << setIdx).asBits.bits(stlbSets - 1, 0)
            for w <- 0 until stlbWays do
              val curV = stlbSramValid.get(w)
              val curG = stlbSramGlobal.get(w)
              val nextV = (!maintenance.addressValid & !maintenance.asidValid).?(0.B(stlbSets),
                (!maintenance.addressValid & maintenance.asidValid).?(curV & curG,
                  (maintenance.addressValid & !anyCanonical).?(curV,
                    maintenance.asidValid.?(curV & (~setMask | curG), curV & ~setMask))))
              stlbSramValid.get(w) := nextV
            val sup = stlbSuper.get
            stlbSuperValid.get := (0 until stlbSuperCap).reverse.map { n =>
              val entry = sup(n)
              val canonical = entry.guest.map(_.?(guestCanonical.get, hostCanonical)).getOrElse(hostCanonical)
              val mask = entry.vsPaged.getOrElse(true.B).?(pageMask(entry.level, entry.pte), effectiveMask(entry))
              val addressMatches = !maintenance.addressValid | (canonical & matches(entry.vpn, vpn, mask))
              val asidMatches = !maintenance.asidValid | (!entry.pte.asBits.bit(5) &
                (entry.asid.getOrElse(currentAsid) === maintenance.asid))
              (stlbSuperValid.get.bit(n) & !(addressMatches & asidMatches)).asBits
            }.reduce(_ ## _)
          }
        if hasPwc then
          when(maintenance.fence) {
            val entries = pwc.get
            val maintPref = maintenance.address.asBits.bits(vpnBits + 11, 21)
            pwcValid.get := (0 until pwcN).reverse.map { n =>
              val e = entries(n)
              val canonical = e.guest.map(_.?(guestCanonical.get, hostCanonical)).getOrElse(hostCanonical)
              val ePref = e.vpnPrefix.asBits
              val prefMatch = (if sv48 then
                (ePref.bits(vpnBits - 10, 18) === maintPref.bits(vpnBits - 10, 18)) &
                  ((e.level === 3.U(2)) | (ePref.bits(17, 9) === maintPref.bits(17, 9)))
              else
                ePref.bits(vpnBits - 10, 9) === maintPref.bits(vpnBits - 10, 9)) &
                ((e.level =/= 1.U(2)) | (ePref.bits(8, 0) === maintPref.bits(8, 0)))
              val addrMatches = !maintenance.addressValid | e.gStage.getOrElse(false.B) | (canonical & prefMatch)
              val asidMatches = !maintenance.asidValid | e.gStage.getOrElse(false.B) |
                (!e.global & (e.asid.getOrElse(currentAsid) === maintenance.asid))
              (pwcValid.get.bit(n) & !(addrMatches & asidMatches)).asBits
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
        if sramStlb then
          for w <- 0 until stlbWays do stlbSramValid.get(w) := 0.B(stlbSets)
          stlbSramRepl.get := 0.U(2)
          stlbSuperValid.get := 0.B(stlbSuperCap)
          stlbSuperRepl.get := 0.U(3)
        if hasPwc then
          pwcValid.get := 0.B(pwcN)
          pwcRepl.get := 0.U(pwcIdxBits)
        refillAllowed.get := false.B
      }
    }
    if sramStlb then
      DitDahA1Formal.safety(parameter):
        DitDahA1Formal.assertActive(!(stlbRdEn.get & stlbWrEn.get), "translation_sram_stlb_no_ruw")
        val prevInv = RegInit(false.B)
        val prevSfenceAll = RegInit(false.B)
        val invNow = io.invalidate.getOrElse(false.B)
        val mV = io.maintenance.map(_.valid).getOrElse(false.B)
        val mF = io.maintenance.map(_.fence).getOrElse(false.B)
        val mAV = io.maintenance.map(_.addressValid).getOrElse(false.B)
        val mSV = io.maintenance.map(_.asidValid).getOrElse(false.B)
        prevInv := invNow
        prevSfenceAll := mV & mF & !mAV & !mSV
        for w <- 0 until stlbWays do
          DitDahA1Formal.assertActive(!(prevInv | prevSfenceAll) | (stlbSramValid.get(w) === 0.B(stlbSets)), s"translation_sram_stlb_flush_w$w")
        DitDahA1Formal.assertActive(!(prevInv | prevSfenceAll) | (stlbSuperValid.get === 0.B(stlbSuperCap)), "translation_sram_stlb_super_flush")
    if hasPwc then
      DitDahA1Formal.safety(parameter):
        val prevInvPwc = RegInit(false.B)
        val prevAllPwc = RegInit(false.B)
        val invNow = io.invalidate.getOrElse(false.B)
        val mV = io.maintenance.map(_.valid).getOrElse(false.B)
        val mF = io.maintenance.map(_.fence).getOrElse(false.B)
        val mAV = io.maintenance.map(_.addressValid).getOrElse(false.B)
        val mSV = io.maintenance.map(_.asidValid).getOrElse(false.B)
        prevInvPwc := invNow
        prevAllPwc := mV & mF & !mAV & !mSV
        DitDahA1Formal.assertActive(!(prevInvPwc | prevAllPwc) | (pwcValid.get === 0.B(pwcN)), "translation_pwc_flush_all")
    DitDahA1CoreFormal.translation(
      parameter, read, response, cancelled, walkPhase, guestMxr, fault, pageFault, guestFault,
      state, maintaining, io.invalidate, io.maintenance, refillAllowed, stlbValid, stlb
    )
