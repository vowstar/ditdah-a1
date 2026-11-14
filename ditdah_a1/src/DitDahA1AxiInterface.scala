// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*

case class AxiParameter(addressBits: Int, dataBits: Int, idBits: Int)

class AxiAddress(parameter: AxiParameter) extends Bundle:
  val addr = Aligned(UInt(parameter.addressBits))
  val id = Aligned(UInt(parameter.idBits))
  val len = Aligned(UInt(8))
  val size = Aligned(UInt(3))
  val burst = Aligned(UInt(2))
  val lock = Aligned(Bool())
  val cache = Aligned(UInt(4))
  val prot = Aligned(UInt(3))
  val qos = Aligned(UInt(4))
class AxiWrite(parameter: AxiParameter) extends Bundle:
  val data = Aligned(UInt(parameter.dataBits))
  val strb = Aligned(UInt(parameter.dataBits / 8))
  val last = Aligned(Bool())
class AxiRead(parameter: AxiParameter) extends Bundle:
  val data = Aligned(UInt(parameter.dataBits))
  val resp = Aligned(UInt(2))
  val id = Aligned(UInt(parameter.idBits))
  val last = Aligned(Bool())
class AxiResponse(parameter: AxiParameter) extends Bundle:
  val resp = Aligned(UInt(2))
  val id = Aligned(UInt(parameter.idBits))
class AxiBundle(parameter: AxiParameter) extends Bundle:
  val aw = Aligned(new Decoupled(new AxiAddress(parameter)))
  val w = Aligned(new Decoupled(new AxiWrite(parameter)))
  val b = Flipped(new Decoupled(new AxiResponse(parameter)))
  val ar = Aligned(new Decoupled(new AxiAddress(parameter)))
  val r = Flipped(new Decoupled(new AxiRead(parameter)))
