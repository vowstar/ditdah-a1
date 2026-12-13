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
