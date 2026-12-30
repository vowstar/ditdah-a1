// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.Block

class DitDahA1InstructionCacheIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val upstream = Flipped(new InstructionCachePort(parameter))
  val downstream = Aligned(new MemoryPort(parameter))
  val cancel = Flipped(Bool())
  val invalidate = Flipped(Bool())
  val localResponseReady = Option.when(parameter.fetchWords > 1)(Flipped(Bool()))
  val deferRefill = Option.when(parameter.fetchWords > 1 && (parameter.hartCount > 1 || parameter.clusterInterconnect))(Flipped(Bool()))
  val probe = Option.when(parameter.fetchWords > 1)(Flipped(Bool()))
  val localRequestReady = Option.when(parameter.fetchWords > 1)(Aligned(Bool()))
  val localResponseValid = Option.when(parameter.fastFetchLocal)(Aligned(Bool()))
  val discardedPending = Option.when(parameter.fetchWords > 1)(Aligned(Bool()))
  val checkAddress = Aligned(UInt(64))
  val checkSize = Aligned(UInt(3))
  val checkValid = Option.when(parameter.fetchWords > 1)(Aligned(Bool()))
  val localCheckValid = Option.when(parameter.fetchWords > 1)(Aligned(Bool()))
  val allowed = Flipped(Bool())
  val miss = Option.when(parameter.enableCounters && parameter.hpmCounters > 0)(Aligned(Bool()))

@generator
object DitDahA1InstructionCache extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1InstructionCacheIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1InstructionCache"
  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1InstructionCacheIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val ways = parameter.iCacheWays
    val indexBits = Integer.numberOfTrailingZeros(parameter.iCacheBytes / ways) - 6
    val lines = parameter.iCacheBytes / 64
    val wayLines = lines / ways
    val tagBits = parameter.physicalAddressBits - indexBits - 6
    val banks = parameter.fetchWords
    val bankBits = Integer.numberOfTrailingZeros(banks)
    val pairedRefill = parameter.enableBurstRefill && banks >= 2
    val state = RegInit(0.U(3))
    val address = Reg(UInt(64))
    val pbmt = Option.when(parameter.enableSvpbmt)(Reg(UInt(2)))
    val tag = Reg(UInt(8))
    val privileged = Option.when(parameter.enableUserMode)(Reg(Bool()))
    val debugOrigin = Option.when(parameter.enableDebugMemory)(Reg(Bool()))
    val data = Reg(UInt(32 * banks))
    val count = Option.when(banks > 1)(Reg(UInt(parameter.fetchCountBits)))
    val wide = Option.when(banks > 1)(Reg(Bool()))
    val fault = Reg(Bool())
    val valid = RegInit(0.B(lines))
    val way = Option.when(ways == 2)(RegInit(0.U(1)))
    val selectedWay = Wire(UInt(1))
    selectedWay := way.getOrElse(0.U(1))
    val lru = Option.when(ways == 2)(RegInit(0.B(wayLines)))
    val word = Reg(UInt(4))
    val bypass = Reg(Bool())
    val halfword = Option.when(parameter.enableC)(Reg(Bool()))
    def parcelWord(value: Referable[UInt])(using Block) = if parameter.enableC then
      (halfword.get & address.asBits.bit(1)).?((0.B(16) ## value.asBits.bits(31, 16)).asUInt, value)
      else value
    def parcelBlock(value: Referable[UInt])(using Block) =
      if !parameter.enableC then value
      else if banks == 1 then parcelWord(value)
      else
        val w = value.asBits.width
        address.asBits.bit(1).?((0.B(16) ## value.asBits.bits(w - 1, 16)).asUInt, value)
    val killed = RegInit(false.B)
    val hasPf = parameter.enableL1IPrefetch && parameter.enableBurstRefill
    val pfPending = Option.when(hasPf)(RegInit(false.B))
    val pfAddr = Option.when(hasPf)(Reg(UInt(64)))
    val pfPriv = Option.when(hasPf && parameter.enableUserMode)(Reg(Bool()))
    val pfActive = Option.when(hasPf)(RegInit(false.B))
    val pfActiveVal = pfActive.getOrElse(false.B)
    val upperWord = Option.when(parameter.enableBurstRefill && banks == 1)(Reg(UInt(32)))
    val up = io.upstream
    val down = io.downstream
    val pending = Option.when(banks > 1)(Reg(new MemoryRequest(parameter)))
    val pendingValid = pending.map(_ => RegInit(false.B))
    val idle = state === 0.U(3)
    val lookup = state === 1.U(3)
    val completeResponse = state === 5.U(3)
    val firstHeldCycle = Option.when(banks > 2)(RegInit(false.B))
    firstHeldCycle.foreach(_ := !completeResponse)
    val accepted = up.request.valid & up.request.ready
    val completed = up.response.valid & up.response.ready
    val readAhead = lookup | (completeResponse & (firstHeldCycle.getOrElse(false.B) | completed))
    val pendingPromote = pendingValid.map(pv => pv & (idle | (readAhead & completed))).getOrElse(false.B)
    val directAccept = pendingValid.map(pv => accepted & !pv & (idle | (readAhead & completed))).getOrElse(false.B)
    val offered = pending.map { p =>
      val sel = Wire(new MemoryRequest(parameter))
      sel :<= up.request.bits
      when(pendingValid.get) { sel :<= p }
      sel
    }.getOrElse(up.request.bits)
    val promote = pendingValid.map(_ => pendingPromote | directAccept).getOrElse(accepted)
    val localLookupHit = Wire(Bool())
    // Reserve the physical index before permission and PBMT resolve.
    // Only an accepted request can promote the synchronous read.
    val probe = io.probe.getOrElse(up.request.valid)
    val readArray = (pendingValid.getOrElse(false.B) | probe) &
      (idle | lookup | completeResponse)
    val cancel = io.cancel | io.invalidate
    val pfStart = if hasPf then
      pfPending.get & idle & !cancel & !probe &
        !pendingValid.getOrElse(false.B)
    else false.B
    io.discardedPending.foreach(_ := pendingValid.get & cancel)
    val pendingWide = pending.map(_ => Reg(Bool()))
    val fullRead = pendingValid.map(pv => pv.?(pendingWide.get, up.request.bits.size === (bankBits + 2).U(3))).getOrElse(false.B)
    pending.foreach { request =>
      when(promote | cancel) { pendingValid.get := false.B }
      when(accepted & !directAccept) {
        request :<= up.request.bits
        pendingWide.get := up.request.bits.size === (bankBits + 2).U(3)
        pendingValid.get := true.B
      }
    }
    val index = address.asBits.bits(indexBits + 5, 6).asUInt
    val lineIndex = if ways == 1 then index else (selectedWay.asBits ## index.asBits).asUInt
    val mask = (1.U(lines) << lineIndex).asBits.bits(lines - 1, 0)
    val demandWord = address.asBits.bits(5, 2).asUInt
    val burst = if parameter.enableBurstRefill then !bypass else false.B
    val refillWord = if parameter.enableBurstRefill then 0.U(4) else word
    val candidate = bypass.?(address, (address.asBits.bits(63, 6) ## refillWord.asBits ## 0.B(2)).asUInt)
    val abort = killed | cancel
    up.response.bits.tag := tag
    up.response.bits.last := true.B
    io.checkAddress := candidate
    io.checkValid.foreach(_ := (state === 2.U(3)) & !abort)
    io.localCheckValid.foreach(_ := (state === 2.U(3)) & !killed)
    val narrow = if parameter.enableC then (bypass & halfword.get).?(1.U(3), 2.U(3)) else 2.U(3)
    io.checkSize := burst.?(6.U(3), narrow)
    down.request.valid := state === 3.U(3)
    down.request.bits.address := candidate
    down.request.bits.data := 0.U(64)
    down.request.bits.size := io.checkSize
    down.request.bits.mask := 0.U(8)
    down.request.bits.tag := tag
    down.request.bits.write := false.B
    down.request.bits.fetch := true.B
    down.request.bits.privileged := privileged.getOrElse(true.B)
    down.request.bits.atomic := false.B
    down.request.bits.atomicOperation := 0.U(5)
    down.request.bits.cacheOperation := 0.U(2)
    down.request.bits.scEligible := false.B
    down.request.bits.wide.foreach(_ := false.B)
    down.request.bits.refillSize := 0.U(3)
    down.request.bits.pbmt.foreach(_ := pbmt.get)
    down.request.bits.debug.foreach(_ := debugOrigin.get)
    down.response.ready := state === 4.U(3)
    val responseFault = down.response.bits.fault | (down.response.bits.tag =/= tag)
    val received = down.response.valid & down.response.ready
    val lineFault = fault | responseFault | (down.response.bits.last =/= (word === 14.U(4)))
    val filling = if pairedRefill then received & !bypass & !abort & !lineFault
    else if parameter.enableBurstRefill then
      !bypass & !abort & (((state === 6.U(3)) & !fault) | (received & !lineFault))
    else received & !responseFault & !bypass & !abort
    val low = down.response.bits.data.asBits.bits(31, 0).asUInt
    val high = down.response.bits.data.asBits.bits(63, 32).asUInt
    val writeLow = upperWord.map(value => (state === 6.U(3)).?(value, low)).getOrElse(low)
    val complete = word === (if pairedRefill then 14 else 15).U(4)

    val wayWordReads = (0 until ways).map { w =>
      val wayWr = if ways == 1 then filling else filling & (selectedWay === w.U(1))
      val bankReads = (0 until banks).map { bank =>
        val selected = if banks == 1 then true.B else offered.address.asBits.bits(bankBits + 1, 2).asUInt === bank.U(bankBits)
        val writing = if banks == 1 || (pairedRefill && banks == 2) then wayWr
          else if pairedRefill then wayWr & (word.asBits.bits(bankBits - 1, 1).asUInt === (bank / 2).U(bankBits - 1))
          else wayWr & (word.asBits.bits(bankBits - 1, 0).asUInt === bank.U(bankBits))
        val writeData = if pairedRefill && bank % 2 == 1 then high else writeLow
        val writeWord = if banks == 1 then word else word.asBits.bits(3, bankBits).asUInt
        StorageArray("instructions", parameter.iCacheBytes / (4 * banks * ways), 32,
          offered.address.asBits.bits(indexBits + 5, bankBits + 2).asUInt,
          (index.asBits ## writeWord.asBits).asUInt, writeData, writing, readArray & (fullRead | selected), io.clock)
      }
      if banks == 1 then bankReads.head
      else
        val block = bankReads.reverse.map(_.asBits).reduce(_ ## _).asUInt
        val shift = (address.asBits.bits(bankBits + 1, 2) ## 0.B(5)).asUInt
        val suffix = (block >> shift).asBits.bits(32 * banks - 1, 0).asUInt
        wide.get.?(suffix, suffix.asBits.bits(31, 0).asUInt)
    }
    val tagReads = (0 until ways).map { w =>
      val wayTagWr = if ways == 1 then filling & complete else filling & complete & (selectedWay === w.U(1))
      val tagRdAddr = if hasPf then pfStart.?(pfAddr.get.asBits.bits(indexBits + 5, 6).asUInt, offered.address.asBits.bits(indexBits + 5, 6).asUInt)
        else offered.address.asBits.bits(indexBits + 5, 6).asUInt
      StorageArray("tags", wayLines, tagBits,
        tagRdAddr, index,
        address.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt, wayTagWr, readArray | pfStart, io.clock)
    }
    val addrTag = address.asBits.bits(parameter.physicalAddressBits - 1, indexBits + 6).asUInt
    val wayValids = (0 until ways).map(w => (valid.asUInt >> index).asBits.bit(w * wayLines))
    val wayMatches = (0 until ways).map(w => wayValids(w) & (tagReads(w) === addrTag))
    val cacheAllowed = (pbmt.getOrElse(0.U(2)) === 0.U(2)) & !DitDahA1Memory.debugWindow(parameter, address, 0.U(3))
    val hit = cacheAllowed & wayMatches.reduce(_ | _)
    if ways == 2 then
      val hitWay = wayMatches(0).?(0.U(1), 1.U(1))
      val victimWay = (!wayValids(0)).?(0.U(1), (!wayValids(1)).?(1.U(1), (lru.get.asUInt >> index).asBits.bit(0).?(1.U(1), 0.U(1))))
      when(lookup) {
        selectedWay := hit.?(hitWay, victimWay)
        way.get := selectedWay
      }
    val wordRead = if ways == 1 then wayWordReads.head else (selectedWay === 0.U(1)).?(wayWordReads.head, wayWordReads(1))
    val lookupCount = if banks == 1 then 1.U(1) else wide.get.?(
      (banks.U(parameter.fetchCountBits) - address.asBits.bits(bankBits + 1, 2).asUInt).asBits.bits(parameter.fetchCountBits - 1, 0).asUInt,
      1.U(parameter.fetchCountBits))
    val lookupHit = lookup & hit & !abort & !pfActiveVal
    io.miss.foreach(_ := lookup & !abort & !hit & !bypass & !pfActiveVal)
    localLookupHit := lookup & hit & !killed & !pfActiveVal
    up.response.valid := lookupHit | ((state === 5.U(3)) & !pfActiveVal)
    io.localResponseValid.foreach(_ := localLookupHit | ((state === 5.U(3)) & !pfActiveVal))
    up.response.bits.data := localLookupHit.?(parcelBlock(wordRead), data)
    up.response.bits.fault := !localLookupHit & fault
    up.response.bits.count.foreach(_ := lookupHit.?(lookupCount, count.get))
    up.request.ready := !cancel & pendingValid.map(value => !value | pendingPromote).getOrElse(idle | (!killed & completed))
    io.localRequestReady.foreach { ready =>
      val localPromote = pendingValid.get & (idle | (readAhead & io.localResponseValid.get & io.localResponseReady.get))
      ready := !pendingValid.get | localPromote
    }

    if ways == 2 then
      val lruBit = (1.U(wayLines) << index).asBits.bits(wayLines - 1, 0)
      when(lookupHit | (filling & complete)) {
        lru.get := (lru.get & ~lruBit) | (selectedWay === 0.U(1)).?(lruBit, 0.B(wayLines))
      }

    when(lookup) {
      // Clear unused refill lanes here, off the request admission path.
      data := 0.U(32 * banks)
      when(pfActiveVal) {
        when(abort | hit | up.request.valid | pendingValid.getOrElse(false.B)) {
          pfActive.foreach(_ := false.B)
          state := 0.U(3)
        }.otherwise {
          valid := valid & ~mask
          state := 2.U(3)
        }
      }.otherwise { when(abort) { state := 5.U(3) }.otherwise {
        when(hit) {
          data := parcelBlock(wordRead)
          count.foreach(_ := lookupCount)
          state := up.response.ready.?(0.U(3), 5.U(3))
        }.otherwise {
          when(!bypass) { valid := valid & ~mask }
          state := 2.U(3)
        }
      } }
    }
    when(state === 2.U(3)) {
      when(pfActiveVal) {
        when(abort | !io.allowed | up.request.valid | pendingValid.getOrElse(false.B)) {
          pfActive.foreach(_ := false.B)
          state := 0.U(3)
        }.otherwise {
          when(!io.deferRefill.getOrElse(false.B)) { state := 3.U(3) }
        }
      }.otherwise { when(abort) { state := 5.U(3) }.otherwise {
        when(io.allowed) { when(!io.deferRefill.getOrElse(false.B)) { state := 3.U(3) } }.otherwise {
          if parameter.enableBurstRefill then
            when(bypass) { fault := true.B; state := 5.U(3) }.otherwise { bypass := true.B }
          else
            when(bypass | ((word === demandWord) & !halfword.getOrElse(false.B))) { fault := true.B; state := 5.U(3) }.otherwise {
              bypass := true.B
            }
        }
      } }
    }
    when(down.request.valid & down.request.ready) { state := 4.U(3) }
    when(received & !burst) {
      when(abort) { state := 5.U(3) }.otherwise {
        when(responseFault) {
          when(bypass | ((word === demandWord) & !halfword.getOrElse(false.B))) { fault := true.B; state := 5.U(3) }.otherwise {
            bypass := true.B
            state := 2.U(3)
          }
        }.otherwise {
          when(bypass | (word === demandWord)) { data := bypass.?(down.response.bits.data.asBits.bits(31, 0).asUInt, parcelWord(down.response.bits.data.asBits.bits(31, 0).asUInt)) }
          when(bypass) { state := 5.U(3) }.otherwise {
            when(complete) { valid := valid | mask; state := 5.U(3) }.otherwise {
              word := (word + 1.U(4)).asBits.bits(3, 0).asUInt
              state := 2.U(3)
            }
          }
        }
      }
    }
    if parameter.enableBurstRefill then
      def finishBurst(failed: Referable[Bool])(using Block): Unit =
        when(pfActiveVal) {
          when(!abort & !failed) { valid := valid | mask }
          pfActive.foreach(_ := false.B)
          state := 0.U(3)
        }.otherwise {
          state := 5.U(3)
          when(!abort) {
            when(failed) { bypass := true.B; fault := false.B; state := 2.U(3) }
              .otherwise {
                valid := valid | mask
                if hasPf then
                  val nextLine = (((address.asBits.bits(63, 6).asUInt + 1.U(58)).asBits.bits(57, 0)) ## 0.B(6)).asUInt
                  val samePage = address.asBits.bits(11, 6) =/= 63.B(6)
                  val nextExec = DitDahA1Memory.executable(parameter, nextLine, 64)
                  when(samePage & nextExec & !bypass & (pbmt.getOrElse(0.U(2)) === 0.U(2)) & !debugOrigin.getOrElse(false.B)) {
                    pfPending.get := true.B
                    pfAddr.get := nextLine
                    pfPriv.foreach(_ := privileged.get)
                  }
              }
          }
        }
      if pairedRefill then
        val refillPair = wide.get & !address.asBits.bit(2)
        when(received & burst) {
          fault := lineFault
          when(!complete) { word := (word + 2.U(4)).asBits.bits(3, 0).asUInt }
          when(filling & (word.asBits.bits(3, 1) === demandWord.asBits.bits(3, 1))) {
            val single = parcelWord(address.asBits.bit(2).?(high, low))
            val pairData = if banks > 2 then (0.B(32 * banks - 64) ## parcelBlock(down.response.bits.data).asBits).asUInt
              else parcelBlock(down.response.bits.data)
            data := refillPair.?(pairData, single)
          }
          when(down.response.bits.last) {
            finishBurst(lineFault)
            when(filling & refillPair) { count.get := 2.U(parameter.fetchCountBits) }
          }
        }
      else
        val terminal = Reg(Bool())
        when(received & burst) {
          upperWord.get := high
          terminal := down.response.bits.last
          fault := lineFault
          when(!complete) { word := (word + 1.U(4)).asBits.bits(3, 0).asUInt }
          when(filling & (word === demandWord)) { data := parcelWord(low) }
          state := 6.U(3)
        }
        when(state === 6.U(3)) {
          when(filling & (word === demandWord)) { data := parcelWord(upperWord.get) }
          state := 4.U(3)
          when(!complete) { word := (word + 1.U(4)).asBits.bits(3, 0).asUInt }
          when(terminal) { finishBurst(fault) }
        }
    when(completed) { state := 0.U(3) }
    when(cancel & !idle) { killed := true.B }
    when(cancel) { pfPending.foreach(_ := false.B) }
    when(io.invalidate) { valid := 0.B(lines) }
    if hasPf then
      when(pfStart) {
        pfPending.get := false.B
        pfActive.get := true.B
        pbmt.foreach(_ := 0.U(2))
        privileged.foreach(_ := pfPriv.get)
        debugOrigin.foreach(_ := false.B)
        address := pfAddr.get
        tag := 0xfe.U(8)
        data := 0.U(32 * banks)
        count.foreach(_ := 1.U(parameter.fetchCountBits))
        wide.foreach(_ := false.B)
        fault := false.B
        word := 0.U(4)
        bypass := false.B
        halfword.foreach(_ := false.B)
        killed := false.B
        state := 1.U(3)
      }
    when(promote & !cancel) {
      pfActive.foreach(_ := false.B)
      pbmt.foreach(_ := offered.pbmt.get)
      privileged.foreach(_ := offered.privileged)
      debugOrigin.foreach(_ := offered.debug.get)
      address := offered.address
      tag := offered.tag
      count.foreach(_ := 1.U(parameter.fetchCountBits))
      wide.foreach(_ := fullRead)
      fault := false.B
      word := 0.U(4)
      bypass := (offered.pbmt.getOrElse(0.U(2)) =/= 0.U(2)) | DitDahA1Memory.debugWindow(parameter, offered.address, offered.size)
      halfword.foreach(_ := (offered.size === 1.U(3)) | (if banks > 1 then offered.address.asBits.bit(1) else false.B))
      killed := false.B
      state := 1.U(3)
    }
