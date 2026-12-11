// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

class DitDahA1DataCacheIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val earlyLoad = Option.when(parameter.enableEarlyLoad)(Flipped(new EarlyLoadPort))
  val writeEvent = Option.when(parameter.enableA && parameter.dCacheWriteback && !parameter.clusterInterconnect)(Aligned(new MemoryWriteEvent(parameter)))
  val reservationWatch = Option.when(parameter.enableA && parameter.clusterInterconnect)(Aligned(new ReservationWatchPort))
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val upstream = Flipped(new MemoryPort(parameter))
  val downstream = Aligned(new MemoryPort(parameter))
  val probe = Flipped(new CacheProbePort(parameter))

class DataCacheContext(parameter: DitDahA1Parameter) extends Bundle:
  val way = Option.when(parameter.dCacheWays == 2)(Aligned(UInt(1)))
  val request = Aligned(new MemoryRequest(parameter))
  val fault = Aligned(Bool())
  val invalidated = Aligned(Bool())
  val sameTag = Aligned(Bool())
  val expanded = Aligned(Bool())
  val data = Option.when(parameter.enableDataBurstRefill)(Aligned(UInt(64)))
  val line = Option.when(parameter.enableDataBurstRefill)(Aligned(Bool()))
  val beat = Option.when(parameter.enableDataBurstRefill)(Aligned(UInt(3)))
  val draining = Option.when(parameter.enableDataBurstRefill)(Aligned(Bool()))
  val releasing = Option.when(parameter.dCacheWriteback)(Aligned(Bool()))
  val victim = Option.when(parameter.dCacheWriteback)(Aligned(UInt(64)))

class DitDahA1DataCacheProbe(parameter: DitDahA1Parameter) extends DVBundle[DitDahA1Parameter, DitDahA1Layers](parameter):
  private def dv = layers("DV")
  val sampleValid = ProbeRead(Bool(), dv)
  val sampleAddress = ProbeRead(UInt(64), dv)
  val sampleData = ProbeRead(UInt(64), dv)
  val sampleSize = ProbeRead(UInt(3), dv)
  val sampleTag = ProbeRead(UInt(8), dv)

@generator
object DitDahA1DataCache extends Generator[DitDahA1Parameter, DitDahA1Layers, DitDahA1DataCacheIO, DitDahA1DataCacheProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1DataCache"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateDataCache()
    require(parameter.dCacheBytes != 0, "Data cache requires nonzero capacity")
    val io = summon[Interface[DitDahA1DataCacheIO]]
    val probe = summon[ProbeInterface[DitDahA1DataCacheProbe]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val ways = parameter.dCacheWays
    val indexBits = Integer.numberOfTrailingZeros(parameter.dCacheBytes / ways) - 6
    val words = parameter.dCacheBytes / 8
    val wayWords = words / ways
    val way = Option.when(ways == 2)(Reg(UInt(1)))
    val selectedWay = Wire(UInt(1))
    selectedWay := way.getOrElse(0.U(1))
    val lru = Option.when(ways == 2)(RegInit(0.B(wayWords / 8)))
    val probeWay = Option.when(ways == 2 && parameter.dCacheWriteback)(Reg(UInt(1)))
    val probeSelection = Wire(UInt(1))
    probeSelection := probeWay.getOrElse(0.U(1))
    val tagBits = parameter.physicalAddressBits - indexBits - 6
    val state = RegInit(0.U(3))
    val request = Reg(new MemoryRequest(parameter))
    val data = Reg(UInt(64))
    val fault = Reg(Bool())
    val valid = RegInit(0.B(words))
    val readWordValid = Option.when(ways == 1)(RegInit(false.B))
    val invalidated = RegInit(false.B)
    val sameTag = Reg(Bool())
    val storeHit = Reg(Bool())
    val acquiring = Option.when(parameter.dCacheWriteback)(Reg(Bool()))
    val releasing = Option.when(parameter.dCacheWriteback)(Reg(Bool()))
    val victim = Option.when(parameter.dCacheWriteback)(Reg(UInt(64)))
    val storedDirty = Option.when(parameter.dCacheWriteback)(Reg(UInt(8)))
    val dirtyLines = Option.when(parameter.dCacheWriteback)(RegInit(0.B(words / 8)))
    val probeState = Option.when(parameter.dCacheWriteback)(RegInit(0.U(3)))
    val probeRequest = Option.when(parameter.dCacheWriteback)(Reg(new CacheProbeRequest))
    val probeWord = Option.when(parameter.dCacheWriteback)(Reg(UInt(3)))
    val probeWords = parameter.probeDataBits / 64
    val probeData = Option.when(parameter.dCacheWriteback)(Reg(UInt(parameter.probeDataBits)))
    val probeMask = Option.when(parameter.dCacheWriteback)(Reg(UInt(parameter.probeDataBits / 8)))
    val probeMatch = Option.when(parameter.dCacheWriteback)(Reg(Bool()))
    val probeActive = probeState.map(_ =/= 0.U(3)).getOrElse(false.B)
    val releaseActive = releasing.getOrElse(false.B)
    val acquireActive = acquiring.getOrElse(false.B)
    val expanded = RegInit(false.B)
    val line = Option.when(parameter.enableDataBurstRefill)(RegInit(false.B))
    val beat = Option.when(parameter.enableDataBurstRefill)(RegInit(0.U(3)))
    val lineActive = line.getOrElse(false.B)
    val lastWord = beat.map(_ === 7.U(3)).getOrElse(false.B)
    val up = io.upstream
    val down = io.downstream
    val concurrent = parameter.loadQueueEntries == 2
    val parked = Option.when(concurrent)(Reg(new DataCacheContext(parameter)))
    val parkedValid = Option.when(concurrent)(RegInit(false.B))
    val replayValid = Option.when(concurrent)(RegInit(false.B))
    val replayReq = Option.when(concurrent)(Reg(new MemoryRequest(parameter)))
    val replayFire = Wire(Bool()); replayFire := false.B
    val offered = Option.when(concurrent)(RegInit(false.B))
    val offerTag = Option.when(concurrent)(Reg(UInt(8)))
    val poisoned = Option.when(concurrent)(RegInit(false.B))
    val earlyPending = Option.when(parameter.enableEarlyLoad)(RegInit(false.B))
    val earlyWordValid = Option.when(parameter.enableEarlyLoad)(RegInit(false.B))
    val earlyLineIdx = Option.when(parameter.enableEarlyLoad)(Reg(UInt(indexBits)))
    val earlyFire = Wire(Bool()); earlyFire := false.B
    io.probe.clean.foreach { clean =>
      clean := (dirtyLines.get === 0.B(words / 8)) & (state === 0.U(3)) & !probeActive &
        !up.request.valid & !parkedValid.getOrElse(false.B) & !replayValid.getOrElse(false.B) &
        !earlyPending.getOrElse(false.B)
    }
    val waiting = (state === 3.U(3)) | (if parameter.enableDataBurstRefill then state === 5.U(3) else false.B)
    val currentMatch = down.response.bits.tag === request.tag
    val capture = if concurrent then (state === 2.U(3)) & !offered.get & !poisoned.get else
      down.request.valid & down.request.ready
    val index = request.address.asBits.bits(indexBits + 5, 6).asUInt
    val arrayWord = request.address.asBits.bits(indexBits + 5, 3).asUInt
    val word = if ways == 1 then arrayWord else (selectedWay.asBits ## arrayWord.asBits).asUInt
    val lineIndex = if ways == 1 then index else (selectedWay.asBits ## index.asBits).asUInt
    val mask = (1.U(words) << word).asBits.bits(words - 1, 0)
    val lineShift = (lineIndex.asBits ## 0.B(3)).asUInt
    val lineMask = (255.U(words) << lineShift).asBits.bits(words - 1, 0)
    val probeAccepted = io.probe.request.valid & io.probe.request.ready
    val probeCompleted = io.probe.response.valid & io.probe.response.ready
    val probeInvalidating = if parameter.dCacheWriteback then
      probeCompleted & io.probe.response.bits.last & probeMatch.get & probeRequest.get.invalidate
    else probeAccepted & io.probe.request.bits.invalidate
    val invalidating = probeInvalidating | io.probe.dropSet.getOrElse(false.B)
    val probeAddress = probeRequest.map(_.address).getOrElse(io.probe.request.bits.address)
    val invalidateIndex = probeAddress.asBits.bits(indexBits + 5, 6).asUInt
    val probeLineIndex = if ways == 1 then invalidateIndex else (probeSelection.asBits ## invalidateIndex.asBits).asUInt
    val invalidateShift = (probeLineIndex.asBits ## 0.B(3)).asUInt
    val probeLineMask = (255.U(words) << invalidateShift).asBits.bits(words - 1, 0)
    val matchedMask = if ways == 2 && !parameter.dCacheWriteback then
      probeLineMask | (probeLineMask.asUInt << wayWords).asBits.bits(words - 1, 0) else probeLineMask
    // A coherent store can evict both clean ways before a tag lookup when the cache is idle.
    val invalidateMask = io.probe.dropSet.map { drop =>
      val dLen = io.probe.dropLen.get
      val dropIndex = io.probe.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt
      val setMask = (0 until 8).map { k =>
        val idx = (dropIndex + k.U(indexBits)).asBits.bits(indexBits - 1, 0)
        val m = (255.U(wayWords) << (idx ## 0.B(3)).asUInt).asBits.bits(wayWords - 1, 0)
        (k.U(3) <= dLen).?(m, 0.B(wayWords))
      }.reduce(_ | _)
      val allWays = if ways == 1 then setMask else setMask ## setMask
      drop.?(allWays, matchedMask)
    }.getOrElse(matchedMask)
    val collision = probeInvalidating & (invalidateIndex === index)
    val refill = Wire(new MemoryRequest(parameter))
    refill :<= request
    refill.address := (request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt
    refill.size := 3.U(3)
    refill.refillSize := 3.U(3)
    if parameter.enableDataBurstRefill then
      when(lineActive) {
        refill.address := (request.address.asBits.bits(63, 6) ## 0.B(6)).asUInt
        refill.size := 6.U(3)
        refill.refillSize := 6.U(3)
      }
    val cacheable = (request.pbmt.getOrElse(0.U(2)) === 0.U(2)) & (request.cacheOperation === 0.U(2)) & !request.fetch & !request.atomic & (request.size <= 3.U(3)) &
      DitDahA1Memory.permitted(parameter, request) &
        DitDahA1Memory.dataCacheable(parameter, (request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt, 8)
    val singleHartWriteback = (parameter.hartCount == 1) && parameter.dCacheWriteback && !parameter.clusterInterconnect
    val eligible = !request.write & cacheable
    val widening = eligible & (request.size < 3.U(3)) &
      ((request.refillSize === 3.U(3)) | (request.refillSize === 6.U(3))) & DitDahA1Memory.permitted(parameter, refill)
    val lineCandidate = if parameter.enableDataBurstRefill then eligible & (request.refillSize === 6.U(3)) &
      DitDahA1Memory.dataCacheable(parameter, (request.address.asBits.bits(63, 6) ## 0.B(6)).asUInt, 64) else false.B
    val responseFault = down.response.bits.fault | (down.response.bits.tag =/= request.tag) | poisoned.getOrElse(false.B)
    val lineFault = responseFault | (down.response.bits.last =/= lastWord)
    val responding = down.response.valid & down.response.ready & (if concurrent then currentMatch else true.B)
    val responseCollision = if parameter.dCacheWriteback then probeActive else collision
    val wordFilling = (state === 3.U(3)) & responding & !releaseActive & !responseFault & !lineActive & !fault & eligible &
      ((request.size === 3.U(3)) | expanded) & !invalidated & !responseCollision
    val lineFilling = (state === 3.U(3)) & responding & !releaseActive & lineActive & !lineFault & !fault & !invalidated & !responseCollision
    val publish = lineFilling & lastWord & down.response.bits.last
    val localStoreHit = Wire(Bool())
    localStoreHit := false.B
    val storeComplete = (state === 3.U(3)) & responding & !releaseActive & request.write
    val storeUpdating = storeComplete & storeHit & !responseFault & !fault & !invalidated & !responseCollision
    val storeFailed = if parameter.dCacheWriteback then false.B else storeComplete & responseFault
    io.writeEvent.foreach { event =>
      event.valid := (storeUpdating & acquireActive) | localStoreHit
      event.address := (request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt
      event.mask := (request.mask << request.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
    }
    val filling = wordFilling | lineFilling | storeUpdating | localStoreHit
    val reading = up.request.valid & up.request.ready
    val tag = request.address.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt
    val writeWord = beat.map(b => lineActive.?((index.asBits ## b.asBits).asUInt, arrayWord)).getOrElse(arrayWord)
    val shift = (request.address.asBits.bits(2, 0) ## 0.B(3)).asUInt
    val byteMask = (0 until 8).reverse.map(byte => request.mask.asBits.bit(byte).?(255.B(8), 0.B(8))).reduce(_ ## _)
    val storeMask = (byteMask.asUInt << shift).asBits.bits(63, 0)
    val storeData = ((data.asBits & ~storeMask) | ((request.data << shift).asBits.bits(63, 0) & storeMask)).asUInt
    val storeDataHit = Wire(UInt(64))
    val probeReading = probeState.map(_ === 2.U(3)).getOrElse(false.B)
    val probeArraySector = probeWord.map(w => (invalidateIndex.asBits ## w.asBits).asUInt).getOrElse(arrayWord)
    val probeSector = if ways == 1 then probeArraySector else (probeSelection.asBits ## probeArraySector.asBits).asUInt
    val nextReadAddr = if concurrent then replayFire.?(replayReq.get.address, up.request.bits.address) else up.request.bits.address
    val earlyReadWord = io.earlyLoad.map(_.reqAddr.asBits.bits(indexBits + 5, 3).asUInt).getOrElse(0.U(indexBits + 3))
    val earlyReadIdx = io.earlyLoad.map(_.reqAddr.asBits.bits(indexBits + 5, 6).asUInt).getOrElse(0.U(indexBits))
    val readWord = probeReading.?(probeArraySector, (reading | replayFire).?(nextReadAddr.asBits.bits(indexBits + 5, 3).asUInt, earlyReadWord))
    val bankBits = if probeWords > 1 then Integer.numberOfTrailingZeros(probeWords) else 0
    val readBank = if probeWords > 1 then
      val reg = RegInit(0.U(bankBits))
      when(reading | replayFire | earlyFire) { reg := readWord.asBits.bits(bankBits - 1, 0).asUInt }
      Some(reg)
    else None
    val dataWriteVal = localStoreHit.?(storeDataHit, storeUpdating.?(storeData, down.response.bits.data))
    val (wordReads, wideProbeWordReads) = if probeWords == 1 then
      val reads = (0 until ways).map { w =>
        StorageArray("data", wayWords, 64, readWord, writeWord,
          dataWriteVal,
          filling & (if ways == 1 then true.B else selectedWay === w.U(1)), reading | replayFire | probeReading | earlyFire, io.clock)
      }
      (reads, None)
    else
      val bankReadAddr = readWord.asBits.bits(indexBits + 2, bankBits).asUInt
      val bankWriteAddr = writeWord.asBits.bits(indexBits + 2, bankBits).asUInt
      val writeBank = writeWord.asBits.bits(bankBits - 1, 0).asUInt
      val bankedReads = (0 until ways).map { w =>
        (0 until probeWords).map { b =>
          StorageArray(s"data_b$b", wayWords / probeWords, 64, bankReadAddr, bankWriteAddr,
            dataWriteVal,
            filling & (writeBank === b.U(bankBits)) & (if ways == 1 then true.B else selectedWay === w.U(1)),
            reading | replayFire | probeReading | earlyFire, io.clock)
        }
      }
      val muxedReads = bankedReads.map { banks =>
        val out = Wire(UInt(64))
        out := banks.head
        for b <- 1 until probeWords do when(readBank.get === b.U(bankBits)) { out := banks(b) }
        out
      }
      val wideReads = bankedReads.map(banks => banks.reverse.map(_.asBits).reduce(_ ## _).asUInt)
      (muxedReads, Some(wideReads))
    val probeIndex = io.probe.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt
    val probeTagReading = if parameter.dCacheWriteback then probeAccepted else false.B
    val tagReadIdx = probeTagReading.?(probeIndex, (reading | replayFire).?(nextReadAddr.asBits.bits(indexBits + 5, 6).asUInt, earlyReadIdx))
    val tagReads = (0 until ways).map { w =>
      StorageArray("dataTags", wayWords / 8, tagBits,
        tagReadIdx, index,
        tag, (wordFilling | publish) & (if ways == 1 then true.B else selectedWay === w.U(1)),
        reading | replayFire | probeTagReading | earlyFire, io.clock)
    }
    if ways == 2 then
      val present = (0 until ways).map(w => (valid.asUInt >> (index.asBits ## 0.B(3)).asUInt).asBits.bits(w * wayWords + 7, w * wayWords) =/= 0.B(8))
      val matches = (0 until ways).map(w => present(w) & (tagReads(w) === tag))
      when(state === 1.U(3)) {
        selectedWay := matches(0).?(0.U(1), matches(1).?(1.U(1),
          (!present(0)).?(0.U(1), (!present(1)).?(1.U(1), (lru.get.asUInt >> index).asBits.bit(0).?(1.U(1), 0.U(1))))))
        way.get := selectedWay
      }
      if parameter.dCacheWriteback then
        val matching = (0 until ways).map(w => (tagReads(w) === probeAddress.asBits.bits(63, indexBits + 6).asUInt) &
          ((valid.asUInt >> (invalidateIndex.asBits ## 0.B(3)).asUInt).asBits.bits(w * wayWords + 7, w * wayWords) =/= 0.B(8)))
        when(probeState.get === 1.U(3)) { probeSelection := (!matching(0) & matching(1)).?(1.U(1), 0.U(1)); probeWay.get := probeSelection }
    val tagRead = if ways == 1 then tagReads.head else (selectedWay === 0.U(1)).?(tagReads.head, tagReads(1))
    val arraySelection = probeActive.?(probeSelection, selectedWay)
    val wordRead = if ways == 1 then wordReads.head else (arraySelection === 0.U(1)).?(wordReads.head, wordReads(1))
    val wideProbeDataRead = wideProbeWordReads.map(wrs =>
      if ways == 1 then wrs.head else (arraySelection === 0.U(1)).?(wrs.head, wrs(1)))
    val (dirtyRead, wideProbeDirtyRead) = if !parameter.dCacheWriteback then (None, None) else
      val clearing = probeCompleted & (io.probe.response.bits.mask =/= 0.U(parameter.probeDataBits / 8))
      val accessMask = (request.mask << request.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0).asUInt
      val nextLocalDirty = Wire(UInt(8))
      val dirtyWriteVal = localStoreHit.?(nextLocalDirty, (storeUpdating & acquireActive).?((storedDirty.get.asBits | accessMask.asBits).asUInt, 0.U(8)))
      if probeWords == 1 then
        val reads = (0 until ways).map { w =>
          StorageArray("dataDirty", wayWords, 8, readWord, clearing.?(probeArraySector, writeWord),
            dirtyWriteVal,
            (filling & (if ways == 1 then true.B else selectedWay === w.U(1))) |
              (clearing & (if ways == 1 then true.B else probeSelection === w.U(1))),
            reading | replayFire | probeReading, io.clock)
        }
        val readVal = if ways == 1 then reads.head else (arraySelection === 0.U(1)).?(reads.head, reads(1))
        nextLocalDirty := (readVal.asBits | accessMask.asBits).asUInt
        (Some(readVal), None)
      else
        val bankReadAddr = readWord.asBits.bits(indexBits + 2, bankBits).asUInt
        val bankWriteAddr = clearing.?(probeArraySector, writeWord).asBits.bits(indexBits + 2, bankBits).asUInt
        val writeBank = writeWord.asBits.bits(bankBits - 1, 0).asUInt
        val bankedDirty = (0 until ways).map { w =>
          (0 until probeWords).map { b =>
            StorageArray(s"dataDirty_b$b", wayWords / probeWords, 8, bankReadAddr, bankWriteAddr,
              clearing.?(0.U(8), dirtyWriteVal),
              (filling & (writeBank === b.U(bankBits)) & (if ways == 1 then true.B else selectedWay === w.U(1))) |
                (clearing & (if ways == 1 then true.B else probeSelection === w.U(1))),
              reading | replayFire | probeReading, io.clock)
          }
        }
        val muxedDirty = bankedDirty.map { banks =>
          val out = Wire(UInt(8))
          out := banks.head
          for b <- 1 until probeWords do when(readBank.get === b.U(bankBits)) { out := banks(b) }
          out
        }
        val readVal = if ways == 1 then muxedDirty.head else (arraySelection === 0.U(1)).?(muxedDirty.head, muxedDirty(1))
        nextLocalDirty := (readVal.asBits | accessMask.asBits).asUInt
        val sectorBits = indexBits + (if ways == 1 then 3 else 4)
        val wideMasks = bankedDirty.map { banks =>
          (0 until probeWords).reverse.map { b =>
            val sectorValid = (valid.asUInt >> (probeSector + b.U(sectorBits)).asBits.bits(sectorBits - 1, 0).asUInt).asBits.bit(0)
            sectorValid.?(banks(b).asBits, 0.B(8))
          }.reduce(_ ## _).asUInt
        }
        val wideVal = if ways == 1 then wideMasks.head else (arraySelection === 0.U(1)).?(wideMasks.head, wideMasks(1))
        (Some(readVal), Some(wideVal))
    val hitWordValid = readWordValid.getOrElse((valid.asUInt >> word).asBits.bit(0))
    val hit = hitWordValid & (tagRead === tag) & !responseCollision & !invalidated
    storeDataHit := ((wordRead.asBits & ~storeMask) | ((request.data << shift).asBits.bits(63, 0) & storeMask)).asUInt
    localStoreHit := singleHartWriteback.B & (state === 1.U(3)) & request.write & cacheable & hit
    val readMask = Wire(UInt(64))
    readMask := ((BigInt(1) << 64) - 1).U(64)
    for size <- 0 to 2 do
      when(request.size === size.U(3)) { readMask := ((BigInt(1) << (8 << size)) - 1).U(64) }
    val hitData = ((wordRead >> shift).asBits & readMask.asBits).asUInt
    val refillData = ((down.response.bits.data >> shift).asBits & readMask.asBits).asUInt
    val hitResponse = (state === 1.U(3)) & ((eligible & hit) | (singleHartWriteback.B & request.write & cacheable & hit))
    if ways == 2 then
      val bit = (1.U(wayWords / 8) << index).asBits.bits(wayWords / 8 - 1, 0)
      when(hitResponse | wordFilling | publish | storeUpdating) {
        lru.get := (lru.get & ~bit) | (selectedWay === 0.U(1)).?(bit, 0.B(wayWords / 8))
      }
    val needsRelease = dirtyLines.map(d => eligible & !hit & (d.asUInt >> lineIndex).asBits.bit(0) &
      (lineCandidate | (tagRead =/= tag))).getOrElse(false.B)
    val startLine = (state === 1.U(3)) & !hitResponse & lineCandidate & !needsRelease
    if parameter.dCacheWriteback then
      val ps = probeState.get
      val pw = probeWord.get
      val dirtyLine = (dirtyLines.get.asUInt >> probeLineIndex).asBits.bit(0)
      io.probe.request.ready := (ps === 0.U(3)) & !(down.response.valid & down.response.ready)
      io.probe.response.valid := ps === 4.U(3)
      io.probe.response.bits.data := probeData.get
      io.probe.response.bits.mask := probeMask.get
      io.probe.response.bits.word := pw
      io.probe.response.bits.last := !probeMatch.get | !dirtyLine | (pw === (8 - probeWords).U(3))
      when(probeAccepted) { probeRequest.get :<= io.probe.request.bits; ps := 1.U(3) }
      when(ps === 1.U(3)) {
        val probeTag = if ways == 1 then tagReads.head else (probeSelection === 0.U(1)).?(tagReads.head, tagReads(1))
        val matching = (probeTag === probeAddress.asBits.bits(63, indexBits + 6).asUInt) & ((valid & probeLineMask) =/= 0.B(words))
        probeMatch.get := matching
        pw := 0.U(3)
        probeData.get := 0.U(parameter.probeDataBits)
        probeMask.get := 0.U(parameter.probeDataBits / 8)
        ps := (matching & dirtyLine).?(2.U(3), 4.U(3))
      }
      when(ps === 2.U(3)) { ps := 3.U(3) }
      when(ps === 3.U(3)) {
        probeData.get := wideProbeDataRead.getOrElse(wordRead)
        probeMask.get := wideProbeDirtyRead.getOrElse((valid.asUInt >> probeSector).asBits.bit(0).?(dirtyRead.get, 0.U(8)))
        ps := 4.U(3)
      }
      when(probeCompleted) {
        when(io.probe.response.bits.last) { ps := 0.U(3) }
          .otherwise { pw := (pw + probeWords.U(3)).asBits.bits(2, 0).asUInt; ps := 2.U(3) }
      }
      val bit = (1.U(words / 8) << lineIndex).asBits.bits(words / 8 - 1, 0)
      val probeBit = (1.U(words / 8) << probeLineIndex).asBits.bits(words / 8 - 1, 0)
      when((storeUpdating & acquireActive) | localStoreHit) { dirtyLines.get := dirtyLines.get | bit }
      when(probeCompleted & io.probe.response.bits.last & probeMatch.get) { dirtyLines.get := dirtyLines.get & ~probeBit }
    else
      val probePending = RegInit(false.B)
      io.probe.request.ready := !probePending | io.probe.response.ready
      io.probe.response.valid := probePending
      io.probe.response.bits.data := 0.U(parameter.probeDataBits)
      io.probe.response.bits.mask := 0.U(parameter.probeDataBits / 8)
      io.probe.response.bits.word := 0.U(3)
      io.probe.response.bits.last := true.B
      when(probeCompleted) { probePending := false.B }
      when(probeAccepted) { probePending := true.B }
    io.reservationWatch.foreach { watch =>
      val localStoreCommit = (storeUpdating & acquireActive) | localStoreHit | (storeComplete & !fault & !responseFault)
      val localOverlap = localStoreCommit &
        ((request.address.asBits.bits(63, 3) ## 0.B(3)).asUInt === watch.address) &
        (((request.mask << request.address.asBits.bits(2, 0).asUInt).asBits.bits(7, 0) & watch.mask.asBits) =/= 0.B(8))
      val probeLineHit = probeAccepted & io.probe.request.bits.invalidate &
        (io.probe.request.bits.address.asBits.bits(63, 6) === watch.address.asBits.bits(63, 6))
      watch.invalidate := localOverlap | probeLineHit
    }
    up.request.ready := ((state === 0.U(3)) | (up.response.valid & up.response.ready)) & !localStoreHit &
      (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
    up.response.valid := (state === 4.U(3)) | hitResponse
    up.response.bits.data := hitResponse.?(request.write.?(0.U(64), hitData), data)
    up.response.bits.fault := !hitResponse & fault
    up.response.bits.tag := request.tag
    up.response.bits.last := true.B
    val transmit = if !concurrent then request else
      val selected = Wire(new MemoryRequest(parameter))
      selected :<= request
      when(offered.get & parkedValid.get & (offerTag.get === parked.get.request.tag)) { selected :<= parked.get.request }
      selected
    def transmitFlag(active: Referable[Bool], saved: Referable[DataCacheContext] => Referable[Bool])
      (using Arena, Context, Block, InstanceContext): Referable[Bool] =
      if !concurrent then active else
        (offered.get & parkedValid.get & (offerTag.get === parked.get.request.tag)).?(saved(parked.get), active)
    val transmitExpanded = transmitFlag(expanded, _.expanded)
    val transmitLine = transmitFlag(lineActive, _.line.getOrElse(false.B))
    val transmitRelease = transmitFlag(releaseActive, _.releasing.getOrElse(false.B))
    val transmitFault = transmitFlag(fault, _.fault)
    val transmitVictim = if !parameter.dCacheWriteback then 0.U(64) else if !concurrent then victim.get else
      (offered.get & parkedValid.get & (offerTag.get === parked.get.request.tag)).?(parked.get.victim.get, victim.get)
    down.request.valid := offered.getOrElse(state === 2.U(3))
    down.request.bits :<= transmit
    when(transmitExpanded | transmitLine) {
      down.request.bits.address := (transmit.address.asBits.bits(63, 3) ## 0.B(3)).asUInt
      down.request.bits.size := 3.U(3); down.request.bits.refillSize := 3.U(3)
    }
    when(transmitLine) {
      down.request.bits.address := (transmit.address.asBits.bits(63, 6) ## 0.B(6)).asUInt
      down.request.bits.size := 6.U(3); down.request.bits.refillSize := 6.U(3)
    }
    acquiring.foreach(a => when(a & !transmitRelease) { down.request.bits.cacheOperation := 1.U(2) })
    if parameter.dCacheWriteback then
      when(transmitRelease) {
        down.request.bits.debug.foreach(_ := false.B)
        down.request.bits.cacheOperation := 2.U(2)
        down.request.bits.address := transmitVictim
        down.request.bits.data := 0.U(64)
        down.request.bits.mask := 0.U(8)
        down.request.bits.size := 3.U(3)
        down.request.bits.write := false.B
        down.request.bits.fetch := false.B
        down.request.bits.atomic := false.B
        down.request.bits.atomicOperation := 0.U(5)
        down.request.bits.scEligible := false.B
        down.request.bits.refillSize := 0.U(3)
        down.request.bits.pbmt.foreach(_ := 0.U(2))
      }
    when(transmitFault) { down.request.bits.refillSize := 0.U(3) }
    down.response.ready := ((state === 3.U(3)) | (if parameter.enableDataBurstRefill then state === 5.U(3) else false.B)) & !probeActive
    when(state === 1.U(3)) {
      sameTag := tagRead === tag
      storeHit := request.write & cacheable & hit
      acquiring.foreach(_ := request.write & cacheable & hit)
      releasing.foreach(_ := needsRelease)
      storedDirty.foreach(_ := dirtyRead.get)
      victim.foreach(_ := (tagRead.asBits ## index.asBits ## 0.B(6)).asUInt)
      when(request.write) { data := wordRead }
      when((eligible | (singleHartWriteback.B & request.write & cacheable)) & hit) {
        data := request.write.?(0.U(64), hitData); fault := false.B; state := 4.U(3)
      }
        .otherwise { expanded := widening & !lineCandidate; line.foreach(_ := lineCandidate); state := 2.U(3) }
    }
    when(capture) { state := 3.U(3); when(releaseActive) { fault := false.B } }
    when(responding) {
      when(releaseActive) {
        if parameter.dCacheWriteback then
          fault := fault | responseFault | !down.response.bits.last
          when(down.response.bits.last) {
            state := 2.U(3)
            when(!fault & !responseFault & !(dirtyLines.get.asUInt >> lineIndex).asBits.bit(0)) {
              releasing.get := false.B; invalidated := false.B; sameTag := false.B; fault := false.B
            }
          }
      }.otherwise { when(lineActive) {
        if parameter.enableDataBurstRefill then
          fault := fault | lineFault | invalidated | collision
          when((state === 3.U(3)) & (beat.get === request.address.asBits.bits(5, 3).asUInt)) { data := refillData }
          when(down.response.bits.last) {
            line.get := false.B
            when((state === 5.U(3)) | lineFault | fault | invalidated | collision) { fault := true.B; state := 2.U(3) }
              .otherwise { state := 4.U(3) }
          }.otherwise {
            when(state === 3.U(3)) {
              when(lastWord) { state := 5.U(3) }
                .otherwise { beat.get := (beat.get + 1.U(3)).asBits.bits(2, 0).asUInt }
            }
          }
      }.otherwise {
        when(acquireActive & !responseFault & (invalidated | collision)) {
          acquiring.foreach(_ := false.B); storeHit := false.B; state := 2.U(3)
        }.otherwise { when(expanded & responseFault) { expanded := false.B; fault := true.B; state := 2.U(3) }
          .otherwise {
            data := expanded.?(refillData, down.response.bits.data)
            fault := responseFault
            state := 4.U(3)
          }
        } }
      }
    }
    val allocated = sameTag.?(valid, valid & ~lineMask) | mask
    val nextValid = (startLine | storeFailed).?(valid & ~lineMask, publish.?(valid | lineMask, wordFilling.?(allocated, valid)))
    when(startLine | storeFailed | publish | wordFilling | invalidating) { valid := invalidating.?(nextValid & ~invalidateMask, nextValid) }
    when(up.response.valid & up.response.ready) { state := 0.U(3) }
    when(invalidating) {
      when((state =/= 0.U(3)) & (invalidateIndex === index)) { invalidated := true.B }
    }
    val pipeMiss = if concurrent then reading & (state === 1.U(3)) & !hitResponse else false.B
    val loadReq = (reading & !pipeMiss) | replayFire
    val loadedReq = if concurrent then replayFire.?(replayReq.get, up.request.bits) else up.request.bits
    when(loadReq) {
      request :<= loadedReq
      readWordValid.foreach(_ := (valid.asUInt >> loadedReq.address.asBits.bits(indexBits + 5, 3).asUInt).asBits.bit(0))
      invalidated := invalidating &
        (invalidateIndex === loadedReq.address.asBits.bits(indexBits + 5, 6).asUInt)
      expanded := false.B
      line.foreach(_ := false.B)
      beat.foreach(_ := 0.U(3))
      fault := false.B
      acquiring.foreach(_ := false.B)
      releasing.foreach(_ := false.B)
      state := 1.U(3)
    }
    if concurrent then
      val extra = parked.get
      val extraIndex = extra.request.address.asBits.bits(indexBits + 5, 6).asUInt
      val extraCollision = invalidating & (invalidateIndex === extraIndex)
      val extraMatch = parkedValid.get & (down.response.bits.tag === extra.request.tag)
      val unknown = !currentMatch & !extraMatch
      def ordinary(value: Referable[MemoryRequest])(using Arena, Context, Block, InstanceContext): Referable[Bool] =
        val device = DitDahA1Memory.device(parameter, value.address, value.pbmt.getOrElse(0.U(2)))
        !value.write & !value.atomic & !value.fetch & (value.cacheOperation === 0.U(2)) & (value.size <= 3.U(3)) & !device
      val park = waiting & !parkedValid.get & !down.response.valid & ordinary(request) & ordinary(up.request.bits) &
        (up.request.bits.tag =/= request.tag) & (up.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt =/= index)
      val switch = waiting & down.response.valid & extraMatch & !currentMatch
      val restore = up.response.valid & up.response.ready & parkedValid.get
      def saveContext()(using Arena, Context, Block, InstanceContext): Unit =
        extra.request :<= request
        extra.request.data := 0.U(64); extra.request.mask := 0.U(8)
        extra.request.write := false.B; extra.request.atomic := false.B; extra.request.fetch := false.B
        extra.request.atomicOperation := 0.U(5); extra.request.cacheOperation := 0.U(2); extra.request.scEligible := false.B
        extra.fault := fault; extra.invalidated := invalidated | collision; extra.sameTag := sameTag; extra.expanded := expanded
        extra.way.foreach(_ := way.get)
        extra.data.foreach(_ := data); extra.line.foreach(_ := line.get); extra.beat.foreach(_ := beat.get)
        extra.draining.foreach(_ := state === 5.U(3))
        extra.releasing.foreach(_ := releasing.get); extra.victim.foreach(_ := victim.get)
      def restoreContext()(using Arena, Context, Block, InstanceContext): Unit =
        request :<= extra.request
        fault := extra.fault; invalidated := extra.invalidated | extraCollision; sameTag := extra.sameTag; expanded := extra.expanded
        extra.way.foreach(value => way.get := value)
        extra.data.foreach(value => data := value); extra.line.foreach(value => line.get := value); extra.beat.foreach(value => beat.get := value)
        state := extra.draining.map(_.?(5.U(3), 3.U(3))).getOrElse(3.U(3))
        storeHit := false.B; acquiring.foreach(_ := false.B)
        extra.releasing.foreach(value => releasing.get := value); extra.victim.foreach(value => victim.get := value)
      replayFire := replayValid.get & ((state === 0.U(3)) | ((state === 4.U(3)) & up.response.ready)) &
        !parkedValid.get & !poisoned.get & (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
      val pipeReadReady = (state === 1.U(3)) & eligible & !parkedValid.get & up.response.ready &
        !up.request.bits.atomic & (up.request.bits.cacheOperation === 0.U(2)) & (up.request.bits.tag =/= request.tag)
      up.request.ready := ((((state === 0.U(3)) | ((state === 4.U(3)) & up.response.ready)) & !parkedValid.get) | park | pipeReadReady) &
        !replayValid.get & !localStoreHit & !poisoned.get & (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
      when(pipeMiss) { replayValid.get := true.B; replayReq.get :<= up.request.bits }
      when(replayFire) { replayValid.get := false.B }
      down.response.ready := (waiting & !probeActive & currentMatch) | (unknown & (waiting | parkedValid.get))
      when(capture) { offered.get := true.B; offerTag.get := request.tag }
      when(down.request.valid & down.request.ready) { offered.get := false.B }
      when(reading & park) { saveContext(); parkedValid.get := true.B }
      when(switch) { saveContext(); restoreContext() }
      when(restore) { restoreContext(); parkedValid.get := false.B }
      when(parkedValid.get & extraCollision & !switch & !restore) { extra.invalidated := true.B }
      when(down.response.valid & down.response.ready & unknown) { poisoned.get := true.B }
      when(((state === 2.U(3)) | (responding & down.response.bits.last)) & poisoned.get) {
        fault := true.B; data := 0.U(64); state := 4.U(3); expanded := false.B; line.foreach(_ := false.B)
      }
      io.earlyLoad.foreach { e =>
        val earlyCanRead = ((state === 0.U(3)) | ((state === 1.U(3)) & eligible & !parkedValid.get & up.response.ready)) &
          !replayValid.get & !poisoned.get & !invalidating & (if parameter.dCacheWriteback then !probeActive & !io.probe.request.valid else true.B)
        e.reqReady := earlyCanRead & !up.request.valid
        earlyFire := e.reqValid & e.reqReady
        earlyPending.get := earlyFire & !((state === 1.U(3)) & !hitResponse)
        earlyWordValid.get := (valid.asUInt >> e.reqAddr.asBits.bits(indexBits + 5, 3).asUInt).asBits.bit(0)
        earlyLineIdx.get := e.reqAddr.asBits.bits(indexBits + 5, 6).asUInt
        e.respValid := earlyPending.get & !(invalidating & (invalidateIndex === earlyLineIdx.get)) &
          !io.probe.dropSet.getOrElse(false.B) & (if parameter.dCacheWriteback then !probeActive else true.B)
        e.respWordValid := earlyWordValid.get
        e.respTag := (0.B(48 - tagBits) ## tagReads.head.asBits).asUInt
        e.respData := wordReads.head
      }
    layer("DV"):
      val sampleValid = Wire(Bool())
      val sampleAddress = Wire(UInt(64))
      val sampleData = Wire(UInt(64))
      val sampleSize = Wire(UInt(3))
      val sampleTag = Wire(UInt(8))
      sampleValid := hitResponse & !request.write
      sampleAddress := request.address
      sampleData := hitData
      sampleSize := request.size
      sampleTag := request.tag
      probe.sampleValid <== sampleValid
      probe.sampleAddress <== sampleAddress
      probe.sampleData <== sampleData
      probe.sampleSize <== sampleSize
      probe.sampleTag <== sampleTag
    DitDahA1CoreFormal.dataCache(
      parameter, io, indexBits, words, state, valid, dirtyLines, probeState, parkedValid, replayValid, earlyPending
    )
