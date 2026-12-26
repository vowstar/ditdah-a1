// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1CoherenceIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val hartId = Flipped(UInt(4))
  val vectorReadLen = Option.when(parameter.vectorReadBursts && parameter.dCacheWriteback)(Flipped(UInt(3)))
  val vectorWriteLen = Option.when(parameter.vectorReadBursts && parameter.dCacheWriteback)(Flipped(UInt(3)))
  val upstream = Flipped(new MemoryPort(parameter))
  val downstream = Aligned(new MemoryPort(parameter))
  val probe = Aligned(Vec(parameter.hartCount, new CacheProbePort(parameter)))

@generator
object DitDahA1Coherence extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1CoherenceIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Coherence"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1CoherenceIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val up = io.upstream
    val down = io.downstream
    val request = up.request.bits
    val state = RegInit(0.U(3))
    val pending = RegInit(0.B(parameter.hartCount))
    val sent = RegInit(0.B(parameter.hartCount))
    val selected = RegInit(0.B(parameter.hartCount))
    val tag = Reg(UInt(8))
    val fault = Reg(Bool())
    val retries = RegInit(0.U(2))
    val abort = RegInit(false.B)
    val recovering = RegInit(false.B)
    // Acknowledging a probe clears its dirty bytes. Hold failed words until a later drain succeeds.
    val savedBase = Reg(UInt(58))
    val savedData = Seq.fill(8)(Reg(UInt(64)))
    val savedMask = Seq.fill(8)(RegInit(0.U(8)))
    val savedWord = Reg(UInt(3))
    val savedValid = savedMask.map(_ =/= 0.U(8))
    val savedAny = balancedReduce(savedValid)(_ | _)
    val acquire = request.cacheOperation === 1.U(2)
    val release = request.cacheOperation === 2.U(2)
    val special = acquire | release
    val maintenance = parameter.enableZicbom.B & (request.cacheOperation === 3.U(2))
    val cacheable = (request.pbmt.getOrElse(0.U(2)) === 0.U(2)) & DitDahA1Memory.dataCacheable(parameter, request.address, 1)
    val releaseAllowed = parameter.memoryRegions.filter(r => r.readable && r.dataCacheable && !r.device).foldLeft[Referable[Bool]](false.B) { (allowed, region) =>
      allowed | ((request.address >= (region.base & ~BigInt(63)).U(64)) &
        (request.address <= ((region.base + region.size - 1) & ~BigInt(63)).U(64)))
    }
    val authorized = maintenance.?(DitDahA1Memory.managementPermitted(parameter, request),
      (if parameter.dCacheWriteback then release else false.B).?(releaseAllowed,
        cacheable & DitDahA1Memory.permitted(parameter, request)))
    val invalidOperation = (request.cacheOperation =/= 0.U(2)) &
      maintenance.?(!authorized, (if parameter.dCacheWriteback then !special | request.atomic | request.fetch |
        (acquire & !request.write) | (release & (request.write | (request.size =/= 3.U(3)) |
          (request.address.asBits.bits(5, 0) =/= 0.B(6)))) |
        !authorized else true.B))
    val coherent = authorized &
      (maintenance | (if parameter.dCacheWriteback then true.B else request.write))
    val probeLine = io.vectorReadLen.map(_ => RegInit(0.U(3)))
    val burstLen = io.vectorReadLen.map(rLen => request.write.?(io.vectorWriteLen.get, rLen)).getOrElse(0.U(3))
    val burst = io.vectorReadLen.map(_ => request.wide.get & (burstLen =/= 0.U(3))).getOrElse(false.B)
    val base = request.address.asBits
    val probeAddress = probeLine.map { line =>
      val offset = (base.bits(11, 6).asUInt + line).asBits.bits(5, 0)
      (base.bits(63, 12) ## offset ## 0.B(6)).asUInt
    }.getOrElse((base.bits(63, 6) ## 0.B(6)).asUInt)
    val invalidate = request.write | release | request.atomic | maintenance | burst
    val selfReadMiss = !request.fetch & !request.write & !request.atomic & !request.wide.getOrElse(false.B) & (request.cacheOperation === 0.U(2))
    val targets = (0 until parameter.hartCount).reverse.map { hart =>
      val owner = io.hartId === hart.U(4)
      (maintenance | (if parameter.dCacheWriteback then release.?(owner, ((!acquire & !selfReadMiss) | !owner))
        else request.atomic | request.wide.getOrElse(false.B) | !owner)).asBits
    }.reduce(_ ## _)
    val cleanTransfer = io.probe(0).clean.map(clean => clean & !savedAny & request.wide.get & !request.atomic &
      (request.cacheOperation === 0.U(2))).getOrElse(false.B)
    io.probe(0).dropSet.foreach(_ := (state === 0.U(3)) & up.request.valid & coherent & cleanTransfer & request.write)
    io.probe(0).dropLen.foreach(_ := io.vectorWriteLen.get)
    val acknowledged = (0 until parameter.hartCount).reverse.map(hart =>
      (io.probe(hart).request.valid & io.probe(hart).request.ready).asBits).reduce(_ ## _)
    val completed = (0 until parameter.hartCount).reverse.map(hart =>
      (io.probe(hart).response.valid & io.probe(hart).response.ready & io.probe(hart).response.bits.last).asBits).reduce(_ ## _)
    val dirty = (0 until parameter.hartCount).map(hart =>
      pending.bit(hart) & sent.bit(hart) & io.probe(hart).response.valid & (io.probe(hart).response.bits.mask =/= 0.U(8)))
    def first(valid: Seq[Referable[Bool]]): Seq[Referable[Bool]] =
      valid.indices.map(i => if i == 0 then valid(i) else valid(i) & !balancedReduce(valid.take(i))(_ | _))
    val groups = dirty.grouped(4).toSeq
    val groupValid = groups.map(g => balancedReduce(g)(_ | _))
    val choice = first(groupValid).zip(groups).flatMap { (enable, group) =>
      first(group).map(grant => (enable & grant).asBits)
    }.reverse.reduce(_ ## _)
    def probeField(width: Int, field: Int => Referable[UInt]): Referable[UInt] =
      val fields = dirty.indices.map(h => selected.bit(h).?(field(h).asBits, 0.B(width)))
      balancedReduce(fields)(_ | _).asUInt
    val frameWord = probeField(3, h => io.probe(h).response.bits.word)
    val frameData = probeField(64, h => io.probe(h).response.bits.data)
    val frameMask = probeField(8, h => io.probe(h).response.bits.mask)
    def savedField(width: Int, words: Seq[Referable[UInt]]): Referable[UInt] =
      balancedReduce(words.indices.map(i => (savedWord === i.U(3)).?(words(i).asBits, 0.B(width))))(_ | _).asUInt
    val savedChoice = balancedReduce(first(savedValid).zipWithIndex.map { (valid, i) =>
      valid.?(i.B(3), 0.B(3))
    })(_ | _).asUInt
    val retryData = savedField(64, savedData)
    val retryMask = savedField(8, savedMask)
    val writebackFault = fault | down.response.bits.fault | (down.response.bits.tag =/= tag) | !down.response.bits.last
    val writebackDone = (state === 3.U(3)) & down.response.valid & down.response.bits.last
    val exhausted = retries === 2.U(2)
    val saveWord = writebackDone & writebackFault & exhausted & !recovering
    for hart <- 0 until parameter.hartCount do
      val probe = io.probe(hart)
      probe.request.valid := ((state === 1.U(3)) | (state === 2.U(3)) | (state === 3.U(3))) & pending.bit(hart) & !sent.bit(hart)
      probe.request.bits.address := probe.dropSet.map(drop => drop.?(request.address,probeAddress)).getOrElse(probeAddress)
      probe.request.bits.invalidate := invalidate
      probe.response.ready := pending.bit(hart) & sent.bit(hart) &
        (((state === 1.U(3)) & (probe.response.bits.mask === 0.U(8))) |
          (writebackDone & !recovering & selected.bit(hart) & (!writebackFault | exhausted)))
    val forwarding = ((state === 0.U(3)) & (!coherent | cleanTransfer) & !invalidOperation) |
      ((state === 4.U(3)) & !special)
    up.request.ready := (forwarding & down.request.ready) |
      ((state === 0.U(3)) & invalidOperation) | ((state === 4.U(3)) & special) | (state === 7.U(3))
    down.request.valid := ((state === 2.U(3)) | forwarding) & up.request.valid
    down.request.bits :<= request
    down.request.bits.cacheOperation := maintenance.?(3.U(2), 0.U(2))
    when(state === 2.U(3)) {
      down.request.bits.cacheOperation := 0.U(2)
      down.request.bits.debug.foreach(_ := false.B)
      val baseLine = recovering.?(savedBase.asBits, probeAddress.asBits.bits(63, 6))
      down.request.bits.address := (baseLine ## recovering.?(savedWord, frameWord).asBits ## 0.B(3)).asUInt
      down.request.bits.data := recovering.?(retryData, frameData)
      down.request.bits.mask := recovering.?(retryMask, frameMask)
      down.request.bits.size := 3.U(3)
      down.request.bits.tag := tag
      down.request.bits.write := true.B
      down.request.bits.fetch := false.B
      down.request.bits.atomic := false.B
      down.request.bits.atomicOperation := 0.U(5)
      down.request.bits.scEligible := false.B
      down.request.bits.privileged := true.B
      down.request.bits.wide.foreach(_ := false.B)
      down.request.bits.refillSize := 0.U(3)
      down.request.bits.pbmt.foreach(_ := 0.U(2))
    }
    up.response.valid := (state === 5.U(3)) | ((state === 6.U(3)) & down.response.valid)
    up.response.bits :<= down.response.bits
    when(state === 5.U(3)) {
      up.response.bits.data := 0.U(64)
      up.response.bits.fault := fault
      up.response.bits.tag := tag
      up.response.bits.last := true.B
    }
    down.response.ready := (state === 3.U(3)) | ((state === 6.U(3)) & up.response.ready)
    when(state === 0.U(3)) {
      retries := 0.U(2)
      abort := false.B
      recovering := false.B
      when(up.request.valid & invalidOperation) { tag := request.tag; fault := true.B; state := 5.U(3) }
        .otherwise { when(up.request.valid & coherent) {
          pending := savedAny.?(0.B(parameter.hartCount), targets)
          recovering := savedAny
          sent := 0.B(parameter.hartCount)
          tag := request.tag
          fault := false.B
          state := cleanTransfer.?(4.U(3),1.U(3))
        } }
    }
    when(state === 1.U(3)) {
      when(recovering) {
        when(savedAny) {
          savedWord := savedChoice
          state := 2.U(3)
        }.otherwise { state := 0.U(3) }
      }.otherwise {
        when(pending === 0.B(parameter.hartCount)) { state := abort.?(7.U(3), 4.U(3)) }
          .otherwise { when(balancedReduce(groupValid)(_ | _)) { selected := choice; state := 2.U(3) } }
      }
    }
    when((state =/= 0.U(3)) & (state =/= 5.U(3)) & (state =/= 6.U(3))) {
      sent := sent | acknowledged
      pending := pending & ~completed
    }
    probeLine.foreach { line =>
      when(state === 0.U(3)) { line := 0.U(3) }
      when((state === 1.U(3)) & !abort & !recovering & (pending === 0.B(parameter.hartCount)) & burst & (line < burstLen)) {
        line := (line + 1.U(3)).asBits.bits(2, 0).asUInt
        pending := targets
        sent := 0.B(parameter.hartCount)
        state := 1.U(3)
      }
    }
    when(down.request.valid & down.request.ready) {
      when(state === 2.U(3)) { fault := false.B }
      state := (state === 2.U(3)).?(3.U(3), 6.U(3))
    }
    when((state === 3.U(3)) & down.response.valid) {
      fault := writebackFault
      when(down.response.bits.last) {
        val retry = writebackFault & !exhausted
        retries := retry.?((retries + 1.U(2)).asBits.bits(1, 0).asUInt, 0.U(2))
        state := retry.?(2.U(3), (recovering & writebackFault).?(7.U(3), 1.U(3)))
      }
    }
    when(saveWord) {
      abort := true.B
      savedBase := probeAddress.asBits.bits(63, 6).asUInt
      for i <- savedData.indices do
        when(frameWord === i.U(3)) {
          savedData(i) := frameData
          savedMask(i) := frameMask
        }
    }
    when(writebackDone & recovering & !writebackFault) {
      for i <- savedMask.indices do when(savedWord === i.U(3)) { savedMask(i) := 0.U(8) }
    }
    when((state === 7.U(3)) & up.request.valid) { fault := true.B; state := 5.U(3) }
    when((state === 4.U(3)) & special & up.request.valid) { state := 5.U(3) }
    when(up.response.valid & up.response.ready & up.response.bits.last) { state := 0.U(3) }

    DitDahA1CoreFormal.coherence(parameter, io, state, coherent)
