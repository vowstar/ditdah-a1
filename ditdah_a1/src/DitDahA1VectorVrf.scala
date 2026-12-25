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
      val b4 = (0.B(1) ## addr.asBits.bit(4).asBits).asUInt
      (addr.asBits.bits(1, 0).asUInt + addr.asBits.bits(3, 2).asUInt + b4).asBits.bits(1, 0).asUInt

    for l <- 0 until lanes do
      val lanePort = io.lanes(l)
      val primary = lanePort.write.req
      val aux = lanePort.auxWrite.req
      val primaryBank = bankAddress(primary.bits.addr)
      val auxBank = bankAddress(aux.bits.addr)
      primary.ready := true.B
      aux.ready := !primary.valid | (primaryBank =/= auxBank)

      def buildReadGroup(tag: String, reads: Seq[Referable[VectorVrfReadPort]], lastIsAux: Boolean): (Seq[Referable[Bool]], Seq[Referable[UInt]]) =
        val nPorts = reads.size
        val fresh = Seq.fill(nPorts)(RegInit(false.B))
        val held = Seq.fill(nPorts)(RegInit(false.B))
        val heldData = Seq.fill(nPorts)(Reg(UInt(64)))
        val readBank = reads.map(r => bankAddress(r.req.bits.addr))
        val empty = reads.indices.map(p => !(fresh(p) | held(p)))
        val available = reads.indices.map(p => empty(p) | reads(p).resp.ready)
        val requests = reads.indices.map(p => reads(p).req.valid & available(p))

        val banks = (0 until parameter.vectorVrfBanksPerLane).map { bank =>
          val writing = primary.valid & (primaryBank === bank.U(2))
          val writeEnable = writing | (aux.valid & (auxBank === bank.U(2)))
          val writeAddr = writing.?(primary.bits.addr, aux.bits.addr)
          val writeMask = writing.?(primary.bits.byteMask, aux.bits.byteMask)
          val writeData = writing.?(primary.bits.data, aux.bits.data)
          val selected = reads.indices.map(p => requests(p) & (readBank(p) === bank.U(2)))
          val readEnable = reads.indices.map(p => reads(p).req.valid & (readBank(p) === bank.U(2))).reduce(_ | _)
          val rows = reads.map(_.req.bits.addr.asBits.bits(addrBits - 1, 2))
          val row = if nPorts == 4 then
            val w01 = selected(0).?(rows(0), rows(1))
            val w23 = selected(2).?(rows(2), rows(3))
            (selected(0) | selected(1)).?(w01, w23).asUInt
          else if nPorts == 3 then
            val w01 = selected(0).?(rows(0), rows(1))
            (selected(0) | selected(1)).?(w01, rows(2)).asUInt
          else
            val winners = selected.indices.map(p => if p == 0 then selected(p) else selected(p) & !selected.take(p).reduce(_ | _))
            winners.indices.map(p => winners(p).?(rows(p), 0.B(addrBits - 2))).reduce(_ | _).asUInt
          val writeRow = writeAddr.asBits.bits(addrBits - 1, 2).asUInt
          val bytes = (0 until 8).map { b =>
            val byte = writeData.asBits.bits(8 * b + 7, 8 * b).asUInt
            val we = writeEnable & writeMask.asBits.bit(b)
            StorageArray(s"vrf_l${l}${tag}_bank${bank}_b${b}", depth / parameter.vectorVrfBanksPerLane, 8, row,
              writeRow, byte, we, readEnable, io.clock).asBits
          }
          bytes.reverse.reduce(_ ## _)
        }

        for p <- reads.indices do
          val port = reads(p)
          val isAuxPort = lastIsAux && (p == (nPorts - 1))
          val grant = (0 until p).reverse.foldLeft[Referable[Bool]](true.B) { (remaining, q) =>
            val conflict = requests(q) & (readBank(q) === readBank(p))
            if isAuxPort then !conflict & remaining
            else conflict.?(reads(q).req.bits.addr === port.req.bits.addr, remaining)
          }
          port.req.ready := available(p) & grant
          val fire = port.req.valid & port.req.ready
          val returningBank = Reg(UInt(2))
          val fwdMask = RegInit(0.U(8))
          val fwdData = Reg(UInt(64))
          val hitPri = primary.valid & (port.req.bits.addr === primary.bits.addr)
          val hitAux = aux.valid & aux.ready & (port.req.bits.addr === aux.bits.addr)
          when(fire) {
            returningBank := readBank(p)
            fwdMask := hitPri.?(primary.bits.byteMask, hitAux.?(aux.bits.byteMask, 0.U(8)))
            fwdData := hitPri.?(primary.bits.data, aux.bits.data)
          }
          val word = banks.indices.map { b =>
            (returningBank === b.U(2)).?(banks(b), 0.B(64))
          }.reduce(_ | _)
          val mergedWord = (0 until 8).map { b =>
            val bw = word.bits(8 * b + 7, 8 * b)
            val fw = fwdData.asBits.bits(8 * b + 7, 8 * b)
            val hd = heldData(p).asBits.bits(8 * b + 7, 8 * b)
            fresh(p).?(fwdMask.asBits.bit(b).?(fw, bw), hd)
          }.reverse.reduce(_ ## _).asUInt
          fresh(p) := fire
          port.resp.valid := fresh(p) | held(p)
          port.resp.bits.data := mergedWord
          when(fresh(p) & !port.resp.ready) { heldData(p) := mergedWord }
          held(p) := (fresh(p) | held(p)) & !port.resp.ready
        (empty, readBank)

      if parameter.vectorFmaPipes == 2 then
        val r2 = lanePort.read2.get
        val (emptyA, _) = buildReadGroup("", Seq(lanePort.read(0), lanePort.read(1), r2(0), r2(1)), lastIsAux = false)
        val (emptyB, _) = buildReadGroup("_b2", Seq(lanePort.read(2), r2(2), lanePort.auxRead), lastIsAux = true)
        lanePort.read1Avail := emptyA(1)
        lanePort.auxReadAvail := emptyB(2)
      else
        val (emptyA, _) = buildReadGroup("", Seq(lanePort.read(0), lanePort.read(1), lanePort.read(2), lanePort.auxRead), lastIsAux = true)
        lanePort.read1Avail := emptyA(1)
        lanePort.auxReadAvail := emptyA(3)

      for w <- 0 until wordsPerReg do
        for port <- Seq(primary, aux) do
          val hit = port.valid & port.ready & (port.bits.addr === w.U(addrBits))
          for b <- 0 until 8 do
            when(hit & port.bits.byteMask.asBits.bit(b)) {
              v0Bytes((w * lanes + l) * 8 + b) := port.bits.data.asBits.bits(8 * b + 7, 8 * b).asUInt
            }
      lanePort.v0Mask := v0Bytes(l % vlenBytes)

    io.v0Full := v0Bytes.reverse.map(_.asBits).reduce(_ ## _).asUInt

    DitDahA1VectorFormal.vectorVrf(parameter, io)
