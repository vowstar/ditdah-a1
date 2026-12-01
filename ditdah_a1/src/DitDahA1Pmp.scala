// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

class DitDahA1PmpIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val state = Flipped(new PmpState(parameter))
  val address = Flipped(UInt(64))
  val size = Flipped(UInt(3))
  val pageSize = Option.when(parameter.enableTranslation && parameter.fetchWords > 1 && !parameter.enableHypervisorMode)(Flipped(UInt(3)))
  val write = Flipped(Bool())
  val fetch = Flipped(Bool())
  val atomic = Flipped(Bool())
  val executeRead = Option.when(parameter.enableHypervisorMode)(Flipped(Bool()))
  val management = Option.when(parameter.enableZicbom)(Flipped(Bool()))
  val privilege = Flipped(UInt(2))
  val allowed = Aligned(Bool())
  val permissions = Option.when(parameter.enableZicboz || parameter.enableZicbom)(Aligned(UInt(3)))

@generator
object DitDahA1Pmp extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1PmpIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1Pmp"
  def architecture(parameter: DitDahA1Parameter) =
    parameter.validateProtection()
    val io = summon[Interface[DitDahA1PmpIO]]
    val width = parameter.physicalAddressBits - 2
    val start = (0.B(1) ## io.address.asBits).asUInt
    val fetchSizes = (if parameter.fetchWords == 4 then Seq(4) else Seq.empty) ++
      (if parameter.enableBurstRefill then Seq(6) else Seq.empty)
    val extraSizes = (fetchSizes ++ (if parameter.enableDataBurstRefill then Seq(6) else Seq.empty)).distinct
    val end = Wire(UInt(65))
    end := start
    for size <- (0 to 3) ++ extraSizes do
      when(io.size === size.U(3)) { end := (start + (1 << size).U(65)).asBits.bits(64, 0).asUInt }
    val pageCheck = io.pageSize.map(_ =/= 0.U(3)).getOrElse(false.B)
    io.pageSize.foreach { ps =>
      when(ps === 1.U(3)) { end := (start + (BigInt(1) << 12).U(65)).asBits.bits(64, 0).asUInt }
      when(ps === 2.U(3)) { end := (start + (BigInt(1) << 16).U(65)).asBits.bits(64, 0).asUInt }
      when(ps === 3.U(3)) { end := (start + (BigInt(1) << 21).U(65)).asBits.bits(64, 0).asUInt }
      when(ps === 4.U(3)) { end := (start + (BigInt(1) << 30).U(65)).asBits.bits(64, 0).asUInt }
    }
    val addresses = (0 until parameter.pmpEntries).map { index =>
      (0.B(64 - width) ## io.state.address.asBits.bits((index + 1) * width - 1, index * width)).asUInt
    }
    val points = addresses.map(encoded => (encoded.asBits.bits(61, 0) ## 0.B(2)).asUInt)
    val allowed = Wire(Bool())
    io.permissions.foreach(_ := 7.U(3))
    val machine = if parameter.enableUserMode then io.privilege === 3.U(2) else true.B
    allowed := machine
    for index <- (0 until parameter.pmpEntries).reverse do
      val config = io.state.config.asBits.bits(index * 8 + 7, index * 8)
      val mode = config.bits(4, 3).asUInt
      val encoded = addresses(index)
      val point = points(index)
      val mask = ((encoded.asBits ^ (encoded + 1.U(64)).asBits.bits(63, 0)).bits(61, 0) ## 3.B(2)).asUInt
      val napotBase = (point.asBits & (mask.asBits ^ ((BigInt(1) << 64) - 1).B(64))).asUInt
      val base = Wire(UInt(65))
      val limit = Wire(UInt(65))
      base := 0.U(65)
      limit := 0.U(65)
      when(mode === 1.U(2)) {
        if index > 0 then base := points(index - 1)
        limit := point
      }
      when(mode === 2.U(2)) { base := point; limit := (point + 4.U(64)).asBits.bits(64, 0).asUInt }
      when(mode === 3.U(2)) {
        base := napotBase
        limit := (napotBase + mask + 1.U(65)).asBits.bits(64, 0).asUInt
      }
      val permission = io.executeRead.getOrElse(false.B).?(config.bit(0) & config.bit(2), io.management.getOrElse(false.B).?(config.bit(0) | config.bit(1),
        io.atomic.?(config.bit(0) & config.bit(1), io.fetch.?(config.bit(2), io.write.?(config.bit(1), config.bit(0))))))
      when((mode =/= 0.U(2)) & (limit > base) & (start < limit) & (end > base)) {
        allowed := (start >= base) & (end <= limit) & ((machine & !config.bit(7)) | permission)
        io.permissions.foreach(_ := config.bits(2, 0).asUInt)
      }
    val fetchSize = fetchSizes.map(size => io.size === size.U(3)).reduceOption(_ | _).getOrElse(false.B)
    val dataLine = if parameter.enableDataBurstRefill then !io.fetch & !io.write & !io.atomic & (io.size === 6.U(3)) else false.B
    io.allowed := allowed & (pageCheck | (io.size <= 3.U(3)) | (io.fetch & !io.write & !io.atomic & fetchSize) | dataLine) &
      (end <= (BigInt(1) << parameter.physicalAddressBits).U(65))
