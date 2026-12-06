// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

@generator
object DitDahA1VectorVrf extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1VectorVrfIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1VectorVrf"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateVectorUnit()
    val io = summon[Interface[DitDahA1VectorVrfIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)

    val lanes = parameter.vectorLanes
    val depth = parameter.vectorLaneDepth
    val addrBits = parameter.vectorLaneAddrBits
    val wordsPerReg = parameter.vectorWordsPerRegPerLane
    val vlenBytes = parameter.vectorVlenBytes

    val v0Bytes = Seq.fill(vlenBytes)(RegInit(0.U(8)))

    def bankAddress(addr: Referable[UInt]): Referable[UInt] =
      (addr.asBits.bits(1, 0) ^ addr.asBits.bits(addrBits - 1, addrBits - 2)).asUInt

    for l <- 0 until lanes do
      val lanePort = io.lanes(l)
      val reads = Seq(lanePort.read(0), lanePort.read(1), lanePort.read(2), lanePort.auxRead)
      val primary = lanePort.write.req
      val aux = lanePort.auxWrite.req
      val primaryBank = bankAddress(primary.bits.addr)
      val auxBank = bankAddress(aux.bits.addr)
      primary.ready := true.B
      aux.ready := !primary.valid | (primaryBank =/= auxBank)

      val fresh = Seq.fill(4)(RegInit(false.B))
      val held = Seq.fill(4)(RegInit(false.B))
      val heldData = Seq.fill(4)(Reg(UInt(64)))
      val readBank = reads.map(r => bankAddress(r.req.bits.addr))
      val available = reads.indices.map(p => !(fresh(p) | held(p)) | reads(p).resp.ready)
      val requests = reads.indices.map(p => reads(p).req.valid & available(p))

      val banks = (0 until parameter.vectorVrfBanksPerLane).map { bank =>
        val writing = primary.valid & (primaryBank === bank.U(2))
        val writeEnable = writing | (aux.valid & (auxBank === bank.U(2)))
        val writeAddr = writing.?(primary.bits.addr, aux.bits.addr)
        val writeMask = writing.?(primary.bits.byteMask, aux.bits.byteMask)
        val writeData = writing.?(primary.bits.data, aux.bits.data)
        val selected = reads.indices.map(p => requests(p) & (readBank(p) === bank.U(2)))
        val readEnable = selected.reduce(_ | _)
        val winners = selected.indices.map(p => if p == 0 then selected(p) else selected(p) & !selected.take(p).reduce(_ | _))
        val rows = reads.map(_.req.bits.addr.asBits.bits(addrBits - 1, 2))
        val row = winners.indices.map(p => winners(p).?(rows(p), 0.B(addrBits - 2))).reduce(_ | _).asUInt
        val writeRow = writeAddr.asBits.bits(addrBits - 1, 2).asUInt
        val forward = winners.indices.map(p => winners(p) & (rows(p) === writeRow.asBits)).reduce(_ | _)
        val forwardMask = Reg(UInt(8))
        val forwardData = Reg(UInt(64))
        forwardMask := (writeEnable & forward).?(writeMask, 0.U(8))
        when(writeEnable) { forwardData := writeData }
        val bytes = (0 until 8).map { b =>
          val byte = writeData.asBits.bits(8 * b + 7, 8 * b).asUInt
          val we = writeEnable & writeMask.asBits.bit(b)
          val stored = StorageArray(s"vrf_l${l}_bank${bank}_b${b}", depth / parameter.vectorVrfBanksPerLane, 8, row,
            writeRow, byte, we, readEnable, io.clock)
          forwardMask.asBits.bit(b).?(forwardData.asBits.bits(8 * b + 7, 8 * b), stored.asBits)
        }
        bytes.reverse.reduce(_ ## _)
      }

      for p <- reads.indices do
        val port = reads(p)
        val grant = (0 until p).reverse.foldLeft[Referable[Bool]](true.B) { (remaining, q) =>
          (requests(q) & (readBank(q) === readBank(p))).?(reads(q).req.bits.addr === port.req.bits.addr, remaining)
        }
        port.req.ready := available(p) & grant
        val fire = port.req.valid & port.req.ready
        val returningBank = Reg(UInt(2))
        when(fire) { returningBank := readBank(p) }
        val word = banks.indices.map { b =>
          (returningBank === b.U(2)).?(banks(b), 0.B(64))
        }.reduce(_ | _).asUInt
        fresh(p) := fire
        port.resp.valid := fresh(p) | held(p)
        port.resp.bits.data := fresh(p).?(word, heldData(p))
        when(fresh(p) & !port.resp.ready) { heldData(p) := word }
        held(p) := (fresh(p) | held(p)) & !port.resp.ready

      for w <- 0 until wordsPerReg do
        for port <- Seq(primary, aux) do
          val hit = port.valid & port.ready & (port.bits.addr === w.U(addrBits))
          for b <- 0 until 8 do
            when(hit & port.bits.byteMask.asBits.bit(b)) {
              v0Bytes((w * lanes + l) * 8 + b) := port.bits.data.asBits.bits(8 * b + 7, 8 * b).asUInt
            }
      lanePort.v0Mask := v0Bytes(l % vlenBytes)

    io.v0Full := v0Bytes.reverse.map(_.asBits).reduce(_ ## _).asUInt
