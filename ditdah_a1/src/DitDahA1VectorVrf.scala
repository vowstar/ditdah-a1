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

    for l <- 0 until lanes do
      val lanePort = io.lanes(l)
      val rPorts = Seq(lanePort.read(0), lanePort.read(1), lanePort.read(2), lanePort.auxRead)

      // Write arbitration: primary lane write has priority over auxiliary write.
      val wPrimary = lanePort.write.req.valid
      val wAux = !wPrimary & lanePort.auxWrite.req.valid
      val wFire = wPrimary | wAux
      lanePort.write.req.ready := true.B
      lanePort.auxWrite.req.ready := !wPrimary
      val wAddr = wPrimary.?(lanePort.write.req.bits.addr, lanePort.auxWrite.req.bits.addr)
      val wData = wPrimary.?(lanePort.write.req.bits.data, lanePort.auxWrite.req.bits.data)
      val wMask = wPrimary.?(lanePort.write.req.bits.byteMask, lanePort.auxWrite.req.bits.byteMask)

      // Per-port 1-entry response buffers for decoupled synchronous 1-cycle reads.
      val respValid = Seq.fill(4)(RegInit(false.B))
      val respData = Seq.fill(4)(Reg(UInt(64)))
      val pendingValid = RegInit(false.B)
      val pendingPort = RegInit(0.U(2))

      val canRead = (0 until 4).map { p =>
        val port = rPorts(p)
        val sameAddrHazard = wFire & (port.req.bits.addr === wAddr)
        port.req.valid & !respValid(p) & !(pendingValid & (pendingPort === p.U(2))) & !sameAddrHazard
      }
      val grant = (0 until 4).map { p =>
        if p == 0 then canRead(0)
        else canRead(p) & !(0 until p).map(canRead).reduce(_ | _)
      }
      val rFire = grant.reduce(_ | _)
      val rAddr = Wire(UInt(addrBits))
      rAddr := rPorts(0).req.bits.addr
      val rSel = Wire(UInt(2))
      rSel := 0.U(2)
      for p <- 0 until 4 do
        rPorts(p).req.ready := grant(p)
        when(grant(p)) {
          rAddr := rPorts(p).req.bits.addr
          rSel := p.U(2)
        }

      // 8 parallel byte-wide synchronous StorageArrays per 64-bit lane.
      val readBytes = (0 until 8).map { b =>
        val byteIn = wData.asBits.bits(8 * b + 7, 8 * b).asUInt
        val byteWe = wFire & wMask.asBits.bit(b)
        StorageArray(s"vrf_l${l}_b${b}", depth, 8, rAddr, wAddr, byteIn, byteWe, rFire, io.clock)
      }
      val sramWord = readBytes.reverse.map(_.asBits).reduce(_ ## _).asUInt

      pendingValid := rFire
      when(rFire) { pendingPort := rSel }
      for p <- 0 until 4 do
        rPorts(p).resp.valid := respValid(p)
        rPorts(p).resp.bits.data := respData(p)
        when(rPorts(p).resp.valid & rPorts(p).resp.ready) { respValid(p) := false.B }
        when(pendingValid & (pendingPort === p.U(2))) {
          respValid(p) := true.B
          respData(p) := sramWord
        }

      // Coherently mirror writes to v0 (laneAddr < wordsPerReg) into v0 shadow register.
      for w <- 0 until wordsPerReg do
        val hitV0 = wFire & (wAddr === w.U(addrBits))
        for b <- 0 until 8 do
          val archByte = (w * lanes + l) * 8 + b
          when(hitV0 & wMask.asBits.bit(b)) {
            v0Bytes(archByte) := wData.asBits.bits(8 * b + 7, 8 * b).asUInt
          }

      lanePort.v0Mask := v0Bytes(l % vlenBytes)

    io.v0Full := v0Bytes.reverse.map(_.asBits).reduce(_ ## _).asUInt
