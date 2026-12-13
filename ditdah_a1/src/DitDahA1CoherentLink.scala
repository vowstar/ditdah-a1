// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import java.lang.foreign.Arena
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

private[a1] def balancedReduce[T](values: Seq[T])(combine: (T, T) => T): T =
  if values.size == 1 then values.head
  else balancedReduce(values.grouped(2).map(_.reduce(combine)).toSeq)(combine)

/** Standard 4-channel deadlock-free on-chip coherence link parameters.
  *
  * Channel ordering hierarchy: REQ (class 0) < SNP (class 1) < {RSP, DAT} (class 2).
  * Sinks on RSP and DAT always drain without waiting on REQ or SNP; SNP handlers
  * emit only RSP/DAT, preventing protocol-level cyclic dependencies.
  */
case class CoherentLinkParameter(
  physicalAddressBits: Int = 56,
  dataBits: Int = 256,
  txnIdBits: Int = 6,
  nodeIdBits: Int = 4
):
  require(Set(64, 128, 256, 512).contains(dataBits), "CoherentLink dataBits must be 64, 128, 256 or 512")
  require(txnIdBits >= 1 && txnIdBits <= 8, "CoherentLink txnIdBits must be between 1 and 8")
  require(nodeIdBits >= 1 && nodeIdBits <= 6, "CoherentLink nodeIdBits must be between 1 and 6")
  val dataBytes: Int = dataBits / 8
  val lineBeats: Int = 64 / dataBytes
  val rowBeatBits: Int = Integer.numberOfTrailingZeros(lineBeats)
  val beatBits: Int = math.max(1, rowBeatBits)

  def dataRow(set: Referable[UInt], beat: Referable[UInt])
    (using Arena, Context, Block, InstanceContext): Referable[UInt] =
    if lineBeats == 1 then set
    else (set.asBits ## beat.asBits.bits(rowBeatBits - 1, 0)).asUInt

object CoherentReqOp:
  val ReadShared    = 0
  val ReadUnique    = 1
  val CleanUnique   = 2
  val WriteBackFull = 3
  val WriteNoSnp    = 4
  val ReadNoSnp     = 5
  val Atomic        = 6
  val CmoCleanInv   = 7
  val WriteUnique   = 8

object CoherentSnpOp:
  val SnpShared       = 0
  val SnpUnique       = 1
  val SnpCleanInvalid = 2
  val SnpOnce         = 3

object CoherentRspOp:
  val Comp            = 0
  val CompAck         = 1
  val DbidResp        = 2
  val SnpRespI        = 3
  val SnpRespS        = 4
  val SnpRespDirtyFwd = 5
  val WriteResp       = 6

object CoherentDatOp:
  val CompData          = 0
  val SnpRespData       = 1
  val CopyBackWrData    = 2
  val NonCopyBackWrData = 3
  val CompDataFwd       = 4

class CoherentReq(val link: CoherentLinkParameter) extends Bundle:
  val opcode = Aligned(UInt(4))
  val addr = Aligned(UInt(64))
  val txnId = Aligned(UInt(link.txnIdBits))
  val srcId = Aligned(UInt(link.nodeIdBits))
  val dstId = Aligned(UInt(link.nodeIdBits))
  val size = Aligned(UInt(3))
  val mask = Aligned(UInt(8))
  val data = Aligned(UInt(64))
  val atomicOp = Aligned(UInt(5))
  val pbmt = Aligned(UInt(2))
  val fetch = Aligned(Bool())
  val privileged = Aligned(Bool())
  val scEligible = Aligned(Bool())
  val write = Aligned(Bool())
  val cacheOp = Aligned(UInt(2))

class CoherentSnp(val link: CoherentLinkParameter) extends Bundle:
  val opcode = Aligned(UInt(3))
  val addr = Aligned(UInt(64))
  val txnId = Aligned(UInt(link.txnIdBits))
  val srcId = Aligned(UInt(link.nodeIdBits))
  val dstId = Aligned(UInt(link.nodeIdBits))
  val fwdId = Aligned(UInt(link.nodeIdBits))
  val retToSrc = Aligned(Bool())
  val invalidate = Aligned(Bool())

class CoherentRsp(val link: CoherentLinkParameter) extends Bundle:
  val opcode = Aligned(UInt(3))
  val txnId = Aligned(UInt(link.txnIdBits))
  val srcId = Aligned(UInt(link.nodeIdBits))
  val dstId = Aligned(UInt(link.nodeIdBits))
  val fault = Aligned(Bool())
  val exclusiveOk = Aligned(Bool())
  val dirty = Aligned(Bool())

class CoherentDat(val link: CoherentLinkParameter) extends Bundle:
  val opcode = Aligned(UInt(3))
  val txnId = Aligned(UInt(link.txnIdBits))
  val srcId = Aligned(UInt(link.nodeIdBits))
  val dstId = Aligned(UInt(link.nodeIdBits))
  val beat = Aligned(UInt(link.beatBits))
  val last = Aligned(Bool())
  val data = Aligned(UInt(link.dataBits))
  val mask = Aligned(UInt(link.dataBytes))
  val dirty = Aligned(Bool())
  val fault = Aligned(Bool())
  val exclusiveOk = Aligned(Bool())

/** Full-duplex 4-channel coherence link (Requester/Cluster perspective).
  *
  * - req:    Cluster -> Home/Interconnect (class 0)
  * - snp:    Home/Interconnect -> Cluster (class 1)
  * - rspOut: Cluster -> Home/Interconnect (class 2)
  * - rspIn:  Home/Interconnect -> Cluster (class 2)
  * - datOut: Cluster -> Home/Interconnect (class 2)
  * - datIn:  Home/Interconnect -> Cluster (class 2)
  */
class CoherentLinkPort(val link: CoherentLinkParameter) extends Bundle:
  val req = Aligned(new Decoupled(new CoherentReq(link)))
  val snp = Flipped(new Decoupled(new CoherentSnp(link)))
  val rspOut = Aligned(new Decoupled(new CoherentRsp(link)))
  val rspIn = Flipped(new Decoupled(new CoherentRsp(link)))
  val datOut = Aligned(new Decoupled(new CoherentDat(link)))
  val datIn = Flipped(new Decoupled(new CoherentDat(link)))

class DitDahA1CoherentLinkSliceIO(parameter: DitDahA1Parameter) extends HWBundle(parameter):
  val clock = Flipped(Clock())
  val reset = Flipped(Reset())
  val upstream = Flipped(new CoherentLinkPort(parameter.coherentLinkParameter))
  val downstream = Aligned(new CoherentLinkPort(parameter.coherentLinkParameter))
  val idle = Option.when(parameter.enablePowerControl)(Aligned(Bool()))

@generator
object DitDahA1CoherentLinkSlice extends Generator[DitDahA1Parameter, DitDahA1UnitLayers, DitDahA1CoherentLinkSliceIO, DitDahA1UnitProbe]:
  override def moduleName(parameter: DitDahA1Parameter): String = "DitDahA1CoherentLinkSlice"

  /** 2-entry full-bandwidth registered skid slice breaking both valid and ready combinational paths. */
  def skid[T <: Bundle](gen: => T, up: Referable[Decoupled[T]], down: Referable[Decoupled[T]])
    (using Arena, Context, Block, InstanceContext, ClockScope, ResetScope): (Referable[Bool], Referable[Bool], Referable[T]) =
    val mainValid = RegInit(false.B)
    val mainBits = Reg(gen)
    val skidValid = RegInit(false.B)
    val skidBits = Reg(gen)
    val downFire = mainValid & down.ready
    val upFire = up.valid & !skidValid
    up.ready := !skidValid
    down.valid := mainValid
    down.bits :<= mainBits
    when(downFire) {
      when(skidValid) {
        mainValid := true.B
        mainBits :<= skidBits
        skidValid := upFire
        when(upFire) { skidBits :<= up.bits }
      }.otherwise {
        mainValid := upFire
        when(upFire) { mainBits :<= up.bits }
      }
    }.otherwise {
      when(upFire) {
        when(mainValid) {
          skidValid := true.B
          skidBits :<= up.bits
        }.otherwise {
          mainValid := true.B
          mainBits :<= up.bits
        }
      }
    }
    (mainValid, skidValid, skidBits)

  def architecture(parameter: DitDahA1Parameter) =
    val io = summon[Interface[DitDahA1CoherentLinkSliceIO]]
    given ClockScope = ClockScope.posedge(io.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset)
    val link = parameter.coherentLinkParameter
    val reqState = skid(new CoherentReq(link), io.upstream.req, io.downstream.req)
    val snpState = skid(new CoherentSnp(link), io.downstream.snp, io.upstream.snp)
    val rspOutState = skid(new CoherentRsp(link), io.upstream.rspOut, io.downstream.rspOut)
    val rspInState = skid(new CoherentRsp(link), io.downstream.rspIn, io.upstream.rspIn)
    val datOutState = skid(new CoherentDat(link), io.upstream.datOut, io.downstream.datOut)
    val datInState = skid(new CoherentDat(link), io.downstream.datIn, io.upstream.datIn)
    io.idle.foreach { idle =>
      val channels = Seq(reqState, snpState, rspOutState, rspInState, datOutState, datInState)
      idle := channels.map(s => !s._1 & !s._2).reduce(_ & _)
    }
    DitDahA1InterconnectFormal.coherentLinkSlice(parameter, io, reqState, snpState, datInState)
