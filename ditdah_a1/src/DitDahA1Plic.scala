// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1PlicIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val memory = Flipped(new MemoryPort(parameter))
  val sourceIrq = Flipped(UInt(parameter.plicSources))
  val edgeTriggered = Flipped(UInt(parameter.plicSources))
  val meip = Aligned(Vec(parameter.hartCount, Bool()))
  val seip = Option.when(parameter.enableSupervisorMode)(Aligned(Vec(parameter.hartCount, Bool())))

/** Standard RISC-V Platform-Level Interrupt Controller (PLIC 1.0).
  *
  * Memory map (offset from PLIC base, 26-bit offset):
  * - 0x000000 + 4*s              : source s priority (1..N; 0 hardwired to 0)
  * - 0x001000 + 4*w              : pending bits (read-only)
  * - 0x002000 + 0x80*ctx + 4*w   : context ctx enable bits (bit 0 hardwired to 0)
  * - 0x200000 + 0x1000*ctx       : context ctx priority threshold
  * - 0x200004 + 0x1000*ctx       : context ctx claim (read) / complete (write)
  */
@generator
object DitDahA1Plic extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1PlicIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Plic"

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1PlicIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val numSources = parameter.plicSources
    val prioBits = parameter.plicPriorityBits
    val numHarts = parameter.hartCount
    val hasSup = parameter.enableSupervisorMode
    val numContexts = if hasSup then 2 * numHarts else numHarts
    val enableWords = (numSources / 32) + 1
    val srcIdBits = math.max(1, 32 - Integer.numberOfLeadingZeros(numSources))

    val priorities = Seq.fill(numSources)(RegInit(0.U(prioBits)))
    val thresholds = Seq.fill(numContexts)(RegInit(0.U(prioBits)))
    val enables = Seq.fill(numContexts)(Seq.fill(numSources)(RegInit(false.B)))
    val pending = Seq.fill(numSources)(RegInit(false.B))
    val inService = Seq.fill(numSources)(RegInit(false.B))
    val prevIrq = RegInit(0.U(numSources))
    prevIrq := io.sourceIrq

    val memPending = RegInit(false.B)
    val memResp = Reg(new MemoryResponse)

    // Per-context best enabled pending source (highest priority, lowest ID tie-break)
    val bestPrio = Wire(Vec(numContexts, UInt(prioBits)))
    val bestSrc = Wire(Vec(numContexts, UInt(srcIdBits)))
    val notify = Wire(Vec(numContexts, Bool()))
    // Small priority fields allow each subtree to report all thresholds it exceeds in parallel.
    val levels = if prioBits <= 4 then (1 << prioBits) - 1 else 0
    val above = Option.when(levels > 0)(priorities.map { priority =>
      (0 until levels).reverse.map(t => (priority > t.U(prioBits)).asBits).reduce(_ ## _)
    })
    for ctx <- 0 until numContexts do
      type Winner = (Referable[UInt], Referable[UInt], Referable[Bool], Option[Referable[Bits]])
      def tournament(lo: Int, hi: Int): Winner =
        if hi - lo == 1 then
          val active = pending(lo) & enables(ctx)(lo)
          val eligible = active & (priorities(lo) =/= 0.U(prioBits))
          (active.?(priorities(lo), 0.U(prioBits)), eligible.?((lo + 1).U(srcIdBits), 0.U(srcIdBits)),
            active & (priorities(lo) > thresholds(ctx)), above.map(bits => active.?(bits(lo), 0.B(levels))))
        else
          val mid = (lo + hi) / 2
          val (lp, ls, ln, lm) = tournament(lo, mid)
          val (rp, rs, rn, rm) = tournament(mid, hi)
          val left = lm.map(mask => (rm.get & ~mask) === 0.B(levels)).getOrElse(lp >= rp)
          (left.?(lp, rp), left.?(ls, rs), ln | rn, lm.map(_ | rm.get))
      val (priority, source, aboveThreshold, _) = tournament(0, numSources)
      bestPrio(ctx) := priority
      bestSrc(ctx) := source
      notify(ctx) := aboveThreshold

    for h <- 0 until numHarts do
      if hasSup then
        io.meip(h) := notify(2 * h)
        io.seip.get(h) := notify(2 * h + 1)
      else
        io.meip(h) := notify(h)

    val req = io.memory.request.bits
    val accepted = io.memory.request.valid & io.memory.request.ready
    val permitted = !req.fetch & !req.atomic & (req.size === 2.U(3)) &
      (req.address.asBits.bits(1, 0) === 0.B(2)) & (!req.write | (req.mask === 15.U(8)))
    val offset = req.address.asBits.bits(25, 0).asUInt
    val wWord = req.data.asBits.bits(31, 0).asUInt
    val doRead = accepted & permitted & !req.write
    val doWrite = accepted & permitted & req.write

    io.memory.request.ready := !memPending
    io.memory.response.valid := memPending
    io.memory.response.bits :<= memResp

    val readData = Wire(UInt(32)); readData := 0.U(32)
    val addrValid = Wire(Bool()); addrValid := false.B
    val claimId = Wire(UInt(srcIdBits)); claimId := 0.U(srcIdBits)
    val completeId = Wire(UInt(srcIdBits)); completeId := 0.U(srcIdBits)
    val claimCtx = Wire(UInt(math.max(1, 32 - Integer.numberOfLeadingZeros(numContexts)))); claimCtx := 0.U(math.max(1, 32 - Integer.numberOfLeadingZeros(numContexts)))
    val claimFired = Wire(Bool()); claimFired := false.B

    // Source 0 priority (read-only 0) and sources 1..N priorities
    when(offset === 0.U(26)) { addrValid := true.B; readData := 0.U(32) }
    for s <- 0 until numSources do
      when(offset === (4 * (s + 1)).U(26)) {
        addrValid := true.B
        readData := (0.B(32 - prioBits) ## priorities(s).asBits).asUInt
        when(doWrite) { priorities(s) := wWord.asBits.bits(prioBits - 1, 0).asUInt }
      }

    // Pending bits (read-only, bit 0 hardwired to 0)
    for w <- 0 until enableWords do
      when(offset === (0x001000 + 4 * w).U(26)) {
        addrValid := true.B
        val bits32 = (0 until 32).reverse.map { b =>
          val src = w * 32 + b
          if src >= 1 && src <= numSources then pending(src - 1).asBits else 0.B(1)
        }.reduce(_ ## _)
        readData := bits32.asUInt
      }

    // Context enable bits, threshold, and claim/complete
    for ctx <- 0 until numContexts do
      for w <- 0 until enableWords do
        when(offset === (0x002000 + 0x80 * ctx + 4 * w).U(26)) {
          addrValid := true.B
          val bits32 = (0 until 32).reverse.map { b =>
            val src = w * 32 + b
            if src >= 1 && src <= numSources then enables(ctx)(src - 1).asBits else 0.B(1)
          }.reduce(_ ## _)
          readData := bits32.asUInt
          when(doWrite) {
            for b <- 0 until 32 do
              val src = w * 32 + b
              if src >= 1 && src <= numSources then
                enables(ctx)(src - 1) := wWord.asBits.bit(b)
          }
        }
      when(offset === (0x200000 + 0x1000 * ctx).U(26)) {
        addrValid := true.B
        readData := (0.B(32 - prioBits) ## thresholds(ctx).asBits).asUInt
        when(doWrite) { thresholds(ctx) := wWord.asBits.bits(prioBits - 1, 0).asUInt }
      }
      when(offset === (0x200004 + 0x1000 * ctx).U(26)) {
        addrValid := true.B
        val claimable = bestSrc(ctx)
        readData := (0.B(32 - srcIdBits) ## claimable.asBits).asUInt
        when(doRead & (claimable =/= 0.U(srcIdBits))) {
          claimId := claimable
          claimCtx := ctx.U(math.max(1, 32 - Integer.numberOfLeadingZeros(numContexts)))
          claimFired := true.B
        }
        when(doWrite & (wWord >= 1.U(32)) & (wWord <= numSources.U(32))) {
          val id = wWord.asBits.bits(srcIdBits - 1, 0).asUInt
          val isEnabled = (0 until numSources).map(s => (id === (s + 1).U(srcIdBits)) & enables(ctx)(s)).reduce(_ | _)
          when(isEnabled) { completeId := id }
        }
      }

    // Interrupt gateways: latch pending when triggered and not in-service; claim clears pending & sets inService
    for s <- 0 until numSources do
      val raw = io.sourceIrq.asBits.bit(s)
      val edge = io.edgeTriggered.asBits.bit(s)
      val trig = edge.?(raw & !prevIrq.asBits.bit(s), raw)
      val claimedS = claimFired & (claimId === (s + 1).U(srcIdBits))
      val completedS = completeId === (s + 1).U(srcIdBits)
      val levelRearm = !edge & raw & completedS
      when((trig & !inService(s)) | levelRearm) { pending(s) := true.B }
      when(completedS) { inService(s) := false.B }
      when(claimedS) {
        pending(s) := false.B
        inService(s) := true.B
      }

    when(io.memory.response.valid & io.memory.response.ready) { memPending := false.B }
    when(accepted) {
      memPending := true.B
      memResp.data := (permitted & addrValid & !req.write).?((0.B(32) ## readData.asBits).asUInt, 0.U(64))
      memResp.fault := !(permitted & addrValid)
      memResp.tag := req.tag
      memResp.last := true.B
    }

    DitDahA1PlatformFormal.plic(
      parameter, io, priorities, thresholds, enables, pending, inService,
      bestPrio, bestSrc, notify, claimFired, claimId, claimCtx, completeId
    )
