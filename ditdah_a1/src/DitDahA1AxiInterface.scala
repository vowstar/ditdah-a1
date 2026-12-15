// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.stdlib.Decoupled as StdDecoupled
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

case class AxiParameter(
  addressBits: Int,
  dataBits: Int,
  idBits: Int,
  regionBits: Int = 4,
  userBits: Int = 0
):
  require(addressBits >= 12 && addressBits <= 64, "AXI addressBits must be between 12 and 64")
  require(Set(32, 64, 128, 256, 512, 1024).contains(dataBits), "AXI dataBits must be a standard AMBA AXI4 width")
  require(idBits >= 1, "AXI idBits must be positive")
  require(regionBits == 0 || regionBits == 4, "AXI regionBits must be 0 or 4")
  require(userBits >= 0, "AXI userBits must be non-negative")

class AxiAddress(parameter: AxiParameter) extends Bundle:
  val id = Aligned(UInt(parameter.idBits))
  val addr = Aligned(UInt(parameter.addressBits))
  val len = Aligned(UInt(8))
  val size = Aligned(UInt(3))
  val burst = Aligned(UInt(2))
  val lock = Aligned(Bool())
  val cache = Aligned(UInt(4))
  val prot = Aligned(UInt(3))
  val qos = Aligned(UInt(4))
  val region = Option.when(parameter.regionBits > 0)(Aligned(UInt(parameter.regionBits)))
  val user = Option.when(parameter.userBits > 0)(Aligned(UInt(parameter.userBits)))

class AxiWrite(parameter: AxiParameter) extends Bundle:
  val data = Aligned(UInt(parameter.dataBits))
  val strb = Aligned(UInt(parameter.dataBits / 8))
  val last = Aligned(Bool())
  val user = Option.when(parameter.userBits > 0)(Aligned(UInt(parameter.userBits)))

class AxiResponse(parameter: AxiParameter) extends Bundle:
  val id = Aligned(UInt(parameter.idBits))
  val resp = Aligned(UInt(2))
  val user = Option.when(parameter.userBits > 0)(Aligned(UInt(parameter.userBits)))

class AxiRead(parameter: AxiParameter) extends Bundle:
  val id = Aligned(UInt(parameter.idBits))
  val data = Aligned(UInt(parameter.dataBits))
  val resp = Aligned(UInt(2))
  val last = Aligned(Bool())
  val user = Option.when(parameter.userBits > 0)(Aligned(UInt(parameter.userBits)))

class AxiBundle(parameter: AxiParameter) extends Bundle:
  val aw = Aligned(StdDecoupled(new AxiAddress(parameter)))
  val w = Aligned(StdDecoupled(new AxiWrite(parameter)))
  val b = Flipped(StdDecoupled(new AxiResponse(parameter)))
  val ar = Aligned(StdDecoupled(new AxiAddress(parameter)))
  val r = Flipped(StdDecoupled(new AxiRead(parameter)))

/** Standard AMBA AXI5 AWATOP[5:0] encodings. */
object Axi5Atop:
  val NonAtomic: Int   = 0x00
  val StoreLeBase: Int = 0x10
  val StoreBeBase: Int = 0x18
  val LoadLeBase: Int  = 0x20
  val LoadBeBase: Int  = 0x28
  val Swap: Int        = 0x30
  val Compare: Int     = 0x31

case class Axi5Parameter(
  addressBits: Int,
  dataBits: Int,
  idBits: Int,
  regionBits: Int = 4,
  userBits: Int = 0,
  atomicTransactions: Boolean = false,
  wakeup: Boolean = false,
  poison: Boolean = false
):
  require(addressBits >= 12 && addressBits <= 64, "AXI5 addressBits must be between 12 and 64")
  require(Set(32, 64, 128, 256, 512, 1024).contains(dataBits), "AXI5 dataBits must be a standard AMBA AXI5 width")
  require(idBits >= 1, "AXI5 idBits must be positive")
  require(regionBits == 0 || regionBits == 4, "AXI5 regionBits must be 0 or 4")
  require(userBits >= 0, "AXI5 userBits must be non-negative")

  def poisonBits: Int = (dataBits + 63) / 64
  def isAxi4Compatible: Boolean = !atomicTransactions && !wakeup && !poison
  def toAxi4Parameter: AxiParameter = AxiParameter(addressBits, dataBits, idBits, regionBits, userBits)

class Axi5WriteAddress(parameter: Axi5Parameter) extends Bundle:
  val id = Aligned(UInt(parameter.idBits))
  val addr = Aligned(UInt(parameter.addressBits))
  val len = Aligned(UInt(8))
  val size = Aligned(UInt(3))
  val burst = Aligned(UInt(2))
  val lock = Aligned(Bool())
  val cache = Aligned(UInt(4))
  val prot = Aligned(UInt(3))
  val qos = Aligned(UInt(4))
  val region = Option.when(parameter.regionBits > 0)(Aligned(UInt(parameter.regionBits)))
  val user = Option.when(parameter.userBits > 0)(Aligned(UInt(parameter.userBits)))
  val atop = Option.when(parameter.atomicTransactions)(Aligned(UInt(6)))

class Axi5Write(parameter: Axi5Parameter) extends Bundle:
  val data = Aligned(UInt(parameter.dataBits))
  val strb = Aligned(UInt(parameter.dataBits / 8))
  val last = Aligned(Bool())
  val user = Option.when(parameter.userBits > 0)(Aligned(UInt(parameter.userBits)))
  val poison = Option.when(parameter.poison)(Aligned(UInt(parameter.poisonBits)))

class Axi5Read(parameter: Axi5Parameter) extends Bundle:
  val id = Aligned(UInt(parameter.idBits))
  val data = Aligned(UInt(parameter.dataBits))
  val resp = Aligned(UInt(2))
  val last = Aligned(Bool())
  val user = Option.when(parameter.userBits > 0)(Aligned(UInt(parameter.userBits)))
  val poison = Option.when(parameter.poison)(Aligned(UInt(parameter.poisonBits)))

class Axi5Bundle(parameter: Axi5Parameter) extends Bundle:
  val aw = Aligned(StdDecoupled(new Axi5WriteAddress(parameter)))
  val w = Aligned(StdDecoupled(new Axi5Write(parameter)))
  val b = Flipped(StdDecoupled(new AxiResponse(parameter.toAxi4Parameter)))
  val ar = Aligned(StdDecoupled(new AxiAddress(parameter.toAxi4Parameter)))
  val r = Flipped(StdDecoupled(new Axi5Read(parameter)))
  val awakeup = Option.when(parameter.wakeup)(Aligned(Bool()))
