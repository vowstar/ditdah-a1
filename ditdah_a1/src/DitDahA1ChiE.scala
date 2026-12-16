// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import com.vowstar.ditdah.protocol.*
import java.nio.file.{Files, Path}
import mainargs.TokensReader
import me.jiuyang.syntheke.{generator as synGenerator, *}
import me.jiuyang.syntheke.circt.Elaborator
import me.jiuyang.syntheke.zaozi.zaozi
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.Block
import scala.util.Try
import upickle.default.{ReadWriter, writeJs}

/** Standard AMBA 5 CHI Issue E parameter contract. */
case class ChiEParameter(
  nodeIdBits: Int = 7,
  txnIdBits: Int = 12,
  addrBits: Int = 48,
  dataBits: Int = 256,
  lCreditDepth: Int = 4,
  pipelineStages: Int = 1,
  enableDct: Boolean = true,
  enableDmt: Boolean = true,
  reqRsvdcBits: Int = 0,
  enableSysco: Boolean = false,
  enableFormalLayers: Boolean = false
) extends Parameter derives ReadWriter:
  validate()

  def validate(): Unit =
    require(nodeIdBits >= 7 && nodeIdBits <= 11, s"CHI-E nodeIdBits must be in [7, 11], got $nodeIdBits")
    require(txnIdBits == 12, s"CHI-E txnIdBits must be 12, got $txnIdBits")
    require(addrBits >= 44 && addrBits <= 52, s"CHI-E addrBits must be in [44, 52], got $addrBits")
    require(Set(128, 256, 512).contains(dataBits), s"CHI-E dataBits must be 128, 256, or 512, got $dataBits")
    require(lCreditDepth >= 1 && lCreditDepth <= 15, s"CHI-E lCreditDepth must be in [1, 15], got $lCreditDepth")
    require(pipelineStages >= 0 && pipelineStages <= 4, s"CHI-E pipelineStages must be in [0, 4], got $pipelineStages")
    require(Set(0, 4, 8, 12, 16, 24, 32).contains(reqRsvdcBits), s"CHI-E reqRsvdcBits must be 0, 4, 8, 12, 16, 24, or 32, got $reqRsvdcBits")

  def snpAddrBits: Int = addrBits - 3
  def beBits: Int = dataBits / 8
  def tagBits: Int = dataBits / 32
  def tuBits: Int = dataBits / 128

  def reqFlitBits: Int = ChiLinkProtocol.reqFlitBits(nodeIdBits, txnIdBits, addrBits, reqRsvdcBits)
  def snpFlitBits: Int = ChiLinkProtocol.snpFlitBits(nodeIdBits, txnIdBits, addrBits)
  def rspFlitBits: Int = ChiLinkProtocol.rspFlitBits(nodeIdBits, txnIdBits)
  def datFlitBits: Int = ChiLinkProtocol.datFlitBits(nodeIdBits, txnIdBits, dataBits)

  def datBeLsb: Int = 27 + 3 * nodeIdBits + 2 * txnIdBits + tagBits + tuBits
  def datDataLsb: Int = datBeLsb + beBits
  def minFullThroughputCredits: Int = if pipelineStages == 0 then 1 else 2 * pipelineStages + 2

object ChiEParameter:
  given TokensReader.Simple[ChiEParameter] with
    def shortName: String = "chi-e-parameter"
    def read(values: Seq[String]): Either[String, ChiEParameter] =
      Try(upickle.default.read[ChiEParameter](values.head)).toEither.left.map(_.getMessage)

/** AMBA 5 CHI Issue E 7-bit REQ channel opcodes. */
object ChiEReqOp:
  val ReqLCrdReturn: Int     = 0x00
  val ReadShared: Int        = 0x01
  val ReadClean: Int         = 0x02
  val ReadOnce: Int          = 0x03
  val ReadNoSnp: Int         = 0x04
  val PCrdReturn: Int        = 0x05
  val ReadUnique: Int        = 0x07
  val CleanShared: Int       = 0x08
  val CleanInvalid: Int      = 0x09
  val MakeInvalid: Int       = 0x0a
  val CleanUnique: Int       = 0x0b
  val MakeUnique: Int        = 0x0c
  val Evict: Int             = 0x0d
  val EOBarrier: Int         = 0x0e
  val ECBarrier: Int         = 0x0f
  val ReadNoSnpSep: Int      = 0x11
  val WriteEvictFull: Int    = 0x15
  val WriteCleanPtl: Int     = 0x16
  val WriteCleanFull: Int    = 0x17
  val WriteUniquePtl: Int    = 0x18
  val WriteUniqueFull: Int   = 0x19
  val WriteBackPtl: Int      = 0x1a
  val WriteBackFull: Int     = 0x1b
  val WriteNoSnpPtl: Int     = 0x1c
  val WriteNoSnpFull: Int    = 0x1d
  val ReadNotSharedDirty: Int = 0x26
  val AtomicStoreAdd: Int    = 0x28
  val AtomicStoreClr: Int    = 0x29
  val AtomicStoreEor: Int    = 0x2a
  val AtomicStoreSet: Int    = 0x2b
  val AtomicStoreSMax: Int   = 0x2c
  val AtomicStoreSMin: Int   = 0x2d
  val AtomicStoreUMax: Int   = 0x2e
  val AtomicStoreUMin: Int   = 0x2f
  val AtomicLoadAdd: Int     = 0x30
  val AtomicLoadClr: Int     = 0x31
  val AtomicLoadEor: Int     = 0x32
  val AtomicLoadSet: Int     = 0x33
  val AtomicLoadSMax: Int    = 0x34
  val AtomicLoadSMin: Int    = 0x35
  val AtomicLoadUMax: Int    = 0x36
  val AtomicLoadUMin: Int    = 0x37
  val AtomicSwap: Int        = 0x38
  val AtomicCompare: Int     = 0x39
  val PrefetchTgt: Int       = 0x3a
  val MakeReadUnique: Int    = 0x41
  val WriteEvictOrEvict: Int = 0x42
  val WriteUniqueZero: Int   = 0x43
  val WriteNoSnpZero: Int    = 0x44
  val ReadPreferUnique: Int  = 0x4c

/** AMBA 5 CHI Issue E 5-bit SNP channel opcodes (including DCT forward snoops). */
object ChiESnpOp:
  val SnpLCrdReturn: Int        = 0x00
  val SnpShared: Int            = 0x01
  val SnpClean: Int             = 0x02
  val SnpOnce: Int              = 0x03
  val SnpNotSharedDirty: Int    = 0x04
  val SnpUniqueStash: Int       = 0x05
  val SnpMakeInvalidStash: Int  = 0x06
  val SnpUnique: Int            = 0x07
  val SnpCleanShared: Int       = 0x08
  val SnpCleanInvalid: Int      = 0x09
  val SnpMakeInvalid: Int       = 0x0a
  val SnpStashUnique: Int       = 0x0b
  val SnpStashShared: Int       = 0x0c
  val SnpDVMOp: Int             = 0x0d
  val SnpQuery: Int             = 0x10
  val SnpSharedFwd: Int         = 0x11
  val SnpCleanFwd: Int          = 0x12
  val SnpOnceFwd: Int           = 0x13
  val SnpNotSharedDirtyFwd: Int = 0x14
  val SnpPreferUnique: Int      = 0x15
  val SnpPreferUniqueFwd: Int   = 0x16
  val SnpUniqueFwd: Int         = 0x17

/** AMBA 5 CHI Issue E 5-bit RSP channel opcodes. */
object ChiERspOp:
  val RespLCrdReturn: Int = 0x00
  val SnpResp: Int        = 0x01
  val CompAck: Int        = 0x02
  val RetryAck: Int       = 0x03
  val Comp: Int           = 0x04
  val CompDBIDResp: Int   = 0x05
  val DBIDResp: Int       = 0x06
  val PCrdGrant: Int      = 0x07
  val ReadReceipt: Int    = 0x08
  val SnpRespFwded: Int   = 0x09
  val TagMatch: Int       = 0x0a
  val RespSepData: Int    = 0x0b
  val Persist: Int        = 0x0c
  val CompPersist: Int    = 0x0d
  val DBIDRespOrd: Int    = 0x0e
  val StashDone: Int      = 0x10
  val CompStashDone: Int  = 0x11
  val CompCMO: Int        = 0x14

/** AMBA 5 CHI Issue E 4-bit DAT channel opcodes. */
object ChiEDatOp:
  val DataLCrdReturn: Int    = 0x0
  val SnpRespData: Int       = 0x1
  val CopyBackWrData: Int    = 0x2
  val NonCopyBackWrData: Int = 0x3
  val CompData: Int          = 0x4
  val SnpRespDataPtl: Int    = 0x5
  val SnpRespDataFwded: Int  = 0x6
  val WriteDataCancel: Int   = 0x7
  val DataSepResp: Int       = 0xb
  val NCBWrDataCompAck: Int  = 0xc

/** AMBA 5 CHI Issue E 3-bit Resp encodings and 2-bit RespErr encodings. */
object ChiEResp:
  val CompI: Int     = 0x0
  val CompSC: Int    = 0x1
  val CompUC: Int    = 0x2
  val CompUD_PD: Int = 0x6
  val CompSD_PD: Int = 0x7

  val SnpI: Int      = 0x0
  val SnpSC: Int     = 0x1
  val SnpUC_UD: Int  = 0x2
  val SnpSD: Int     = 0x3
  val SnpI_PD: Int   = 0x4
  val SnpSC_PD: Int  = 0x5
  val SnpUC_PD: Int  = 0x6

  val ErrOK: Int     = 0x0
  val ErrEXOK: Int   = 0x1
  val ErrDERR: Int   = 0x2
  val ErrNDERR: Int  = 0x3

/** AMBA 5 CHI Issue E 2-bit Order encodings. */
object ChiEOrder:
  val NoOrder: Int         = 0x0
  val RequestAccepted: Int = 0x1
  val RequestOrder: Int    = 0x2
  val EndpointOrder: Int   = 0x3

/** AMBA 5 CHI Issue E 4-bit MemAttr encodings ([3]=Allocate, [2]=Cacheable, [1]=Device, [0]=EWA). */
object ChiEMemAttr:
  val DeviceNonBufferable: Int = 0x2
  val DeviceBufferable: Int    = 0x3
  val NormalNonCacheable: Int  = 0x1
  val NormalWbNoAlloc: Int     = 0x5
  val NormalWbAlloc: Int       = 0xd

/** Standard CHI Link Layer FSM states. */
object ChiELinkState:
  val Stop: Int       = 0
  val Activate: Int   = 1
  val Run: Int        = 2
  val Deactivate: Int = 3

// -----------------------------------------------------------------------------
// Standard AMBA 5 CHI Issue E Flit & Channel Bundles
// -----------------------------------------------------------------------------

class ChiEReqFlit(p: ChiEParameter) extends Bundle:
  val qos           = Aligned(UInt(4))
  val tgtId         = Aligned(UInt(p.nodeIdBits))
  val srcId         = Aligned(UInt(p.nodeIdBits))
  val txnId         = Aligned(UInt(p.txnIdBits))
  val returnNid     = Aligned(UInt(p.nodeIdBits))
  val stashNidValid = Aligned(Bool())
  val returnTxnId   = Aligned(UInt(p.txnIdBits))
  val opcode        = Aligned(UInt(7))
  val size          = Aligned(UInt(3))
  val addr          = Aligned(UInt(p.addrBits))
  val ns            = Aligned(Bool())
  val likelyShared  = Aligned(Bool())
  val allowRetry    = Aligned(Bool())
  val order         = Aligned(UInt(2))
  val pCrdType      = Aligned(UInt(4))
  val memAttr       = Aligned(UInt(4))
  val snpAttr       = Aligned(Bool())
  val lpid          = Aligned(UInt(5))
  val groupIdExt    = Aligned(UInt(3))
  val excl          = Aligned(Bool())
  val expCompAck    = Aligned(Bool())
  val tagOp         = Aligned(UInt(2))
  val traceTag      = Aligned(Bool())
  val rsvdc         = Option.when(p.reqRsvdcBits > 0)(Aligned(UInt(p.reqRsvdcBits)))

class ChiESnpFlit(p: ChiEParameter) extends Bundle:
  val qos         = Aligned(UInt(4))
  val srcId       = Aligned(UInt(p.nodeIdBits))
  val txnId       = Aligned(UInt(p.txnIdBits))
  val fwdNid      = Aligned(UInt(p.nodeIdBits))
  val fwdTxnId    = Aligned(UInt(p.txnIdBits))
  val opcode      = Aligned(UInt(5))
  val addr        = Aligned(UInt(p.snpAddrBits))
  val ns          = Aligned(Bool())
  val doNotGoToSD = Aligned(Bool())
  val retToSrc    = Aligned(Bool())
  val traceTag    = Aligned(Bool())

class ChiERspFlit(p: ChiEParameter) extends Bundle:
  val qos      = Aligned(UInt(4))
  val tgtId    = Aligned(UInt(p.nodeIdBits))
  val srcId    = Aligned(UInt(p.nodeIdBits))
  val txnId    = Aligned(UInt(p.txnIdBits))
  val opcode   = Aligned(UInt(5))
  val respErr  = Aligned(UInt(2))
  val resp     = Aligned(UInt(3))
  val fwdState = Aligned(UInt(3))
  val cBusy    = Aligned(UInt(3))
  val dbid     = Aligned(UInt(p.txnIdBits))
  val pCrdType = Aligned(UInt(4))
  val tagOp    = Aligned(UInt(2))
  val traceTag = Aligned(Bool())

class ChiEDatFlit(p: ChiEParameter) extends Bundle:
  val qos        = Aligned(UInt(4))
  val tgtId      = Aligned(UInt(p.nodeIdBits))
  val srcId      = Aligned(UInt(p.nodeIdBits))
  val txnId      = Aligned(UInt(p.txnIdBits))
  val homeNid    = Aligned(UInt(p.nodeIdBits))
  val opcode     = Aligned(UInt(4))
  val respErr    = Aligned(UInt(2))
  val resp       = Aligned(UInt(3))
  val dataSource = Aligned(UInt(4))
  val cBusy      = Aligned(UInt(3))
  val dbid       = Aligned(UInt(p.txnIdBits))
  val ccid       = Aligned(UInt(2))
  val dataId     = Aligned(UInt(2))
  val tagOp      = Aligned(UInt(2))
  val tag        = Aligned(UInt(p.tagBits))
  val tu         = Aligned(UInt(p.tuBits))
  val traceTag   = Aligned(Bool())
  val be         = Aligned(UInt(p.beBits))
  val data       = Aligned(UInt(p.dataBits))

class ChiEChannel(flitBits: Int) extends Bundle:
  require(flitBits > 0, s"ChiEChannel flitBits must be positive, got $flitBits")
  val flitPend = Aligned(Bool())
  val flitV    = Aligned(Bool())
  val flit     = Aligned(UInt(flitBits))
  val lcrdv    = Flipped(Bool())

class ChiELinkPort(p: ChiEParameter, hasSnp: Boolean = true) extends Bundle:
  val txSActive       = Aligned(Bool())
  val rxSActive       = Flipped(Bool())
  val txLinkActiveReq = Aligned(Bool())
  val txLinkActiveAck = Flipped(Bool())
  val rxLinkActiveReq = Flipped(Bool())
  val rxLinkActiveAck = Aligned(Bool())
  val txReq           = Aligned(new ChiEChannel(p.reqFlitBits))
  val txRsp           = Aligned(new ChiEChannel(p.rspFlitBits))
  val txDat           = Aligned(new ChiEChannel(p.datFlitBits))
  val rxRsp           = Flipped(new ChiEChannel(p.rspFlitBits))
  val rxDat           = Flipped(new ChiEChannel(p.datFlitBits))
  val rxSnp           = Option.when(hasSnp)(Flipped(new ChiEChannel(p.snpFlitBits)))
  val txSyscoReq      = Option.when(p.enableSysco && hasSnp)(Aligned(Bool()))
  val txSyscoAck      = Option.when(p.enableSysco && hasSnp)(Flipped(Bool()))
  val rxSyscoReq      = Option.when(p.enableSysco && hasSnp)(Flipped(Bool()))
  val rxSyscoAck      = Option.when(p.enableSysco && hasSnp)(Aligned(Bool()))

/** Bit-exact AMBA 5 CHI Issue E flit packer and unpacker (LSB = bit 0 = QoS[0]). */
object ChiEFlitCodec:
  final case class FieldSlice(name: String, lsb: Int, msb: Int):
    def width: Int = msb - lsb + 1

  private def buildLayout(fields: Vector[(String, Int)]): Vector[FieldSlice] =
    var offset = 0
    fields.map { case (name, width) =>
      val slice = FieldSlice(name, offset, offset + width - 1)
      offset += width
      slice
    }

  def reqLayout(p: ChiEParameter): Vector[FieldSlice] = buildLayout(
    Vector(
      "qos"           -> 4,
      "tgtId"         -> p.nodeIdBits,
      "srcId"         -> p.nodeIdBits,
      "txnId"         -> p.txnIdBits,
      "returnNid"     -> p.nodeIdBits,
      "stashNidValid" -> 1,
      "returnTxnId"   -> p.txnIdBits,
      "opcode"        -> 7,
      "size"          -> 3,
      "addr"          -> p.addrBits,
      "ns"            -> 1,
      "likelyShared"  -> 1,
      "allowRetry"    -> 1,
      "order"         -> 2,
      "pCrdType"      -> 4,
      "memAttr"       -> 4,
      "snpAttr"       -> 1,
      "lpid"          -> 5,
      "groupIdExt"    -> 3,
      "excl"          -> 1,
      "expCompAck"    -> 1,
      "tagOp"         -> 2,
      "traceTag"      -> 1
    ) ++ Option.when(p.reqRsvdcBits > 0)("rsvdc" -> p.reqRsvdcBits).toVector
  )

  def snpLayout(p: ChiEParameter): Vector[FieldSlice] = buildLayout(
    Vector(
      "qos"         -> 4,
      "srcId"       -> p.nodeIdBits,
      "txnId"       -> p.txnIdBits,
      "fwdNid"      -> p.nodeIdBits,
      "fwdTxnId"    -> p.txnIdBits,
      "opcode"      -> 5,
      "addr"        -> p.snpAddrBits,
      "ns"          -> 1,
      "doNotGoToSD" -> 1,
      "retToSrc"    -> 1,
      "traceTag"    -> 1
    )
  )

  def rspLayout(p: ChiEParameter): Vector[FieldSlice] = buildLayout(
    Vector(
      "qos"      -> 4,
      "tgtId"    -> p.nodeIdBits,
      "srcId"    -> p.nodeIdBits,
      "txnId"    -> p.txnIdBits,
      "opcode"   -> 5,
      "respErr"  -> 2,
      "resp"     -> 3,
      "fwdState" -> 3,
      "cBusy"    -> 3,
      "dbid"     -> p.txnIdBits,
      "pCrdType" -> 4,
      "tagOp"    -> 2,
      "traceTag" -> 1
    )
  )

  def datLayout(p: ChiEParameter): Vector[FieldSlice] = buildLayout(
    Vector(
      "qos"        -> 4,
      "tgtId"      -> p.nodeIdBits,
      "srcId"      -> p.nodeIdBits,
      "txnId"      -> p.txnIdBits,
      "homeNid"    -> p.nodeIdBits,
      "opcode"     -> 4,
      "respErr"    -> 2,
      "resp"       -> 3,
      "dataSource" -> 4,
      "cBusy"      -> 3,
      "dbid"       -> p.txnIdBits,
      "ccid"       -> 2,
      "dataId"     -> 2,
      "tagOp"      -> 2,
      "tag"        -> p.tagBits,
      "tu"         -> p.tuBits,
      "traceTag"   -> 1,
      "be"         -> p.beBits,
      "data"       -> p.dataBits
    )
  )

  def packReq(p: ChiEParameter, f: Referable[ChiEReqFlit])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    val base =
      f.traceTag.asBits ##
      f.tagOp.asBits ##
      f.expCompAck.asBits ##
      f.excl.asBits ##
      f.groupIdExt.asBits ##
      f.lpid.asBits ##
      f.snpAttr.asBits ##
      f.memAttr.asBits ##
      f.pCrdType.asBits ##
      f.order.asBits ##
      f.allowRetry.asBits ##
      f.likelyShared.asBits ##
      f.ns.asBits ##
      f.addr.asBits ##
      f.size.asBits ##
      f.opcode.asBits ##
      f.returnTxnId.asBits ##
      f.stashNidValid.asBits ##
      f.returnNid.asBits ##
      f.txnId.asBits ##
      f.srcId.asBits ##
      f.tgtId.asBits ##
      f.qos.asBits
    f.rsvdc.map(r => (r.asBits ## base).asUInt).getOrElse(base.asUInt)

  def unpackReq(p: ChiEParameter, raw: Referable[UInt])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Wire[ChiEReqFlit] =
    val b = raw.asBits
    val out = Wire(new ChiEReqFlit(p))
    var off = 0
    def takeU(w: Int): Referable[UInt] =
      val v = b.bits(off + w - 1, off).asUInt
      off += w
      v
    def takeB(): Referable[Bool] =
      val v = b.bit(off)
      off += 1
      v
    out.qos           := takeU(4)
    out.tgtId         := takeU(p.nodeIdBits)
    out.srcId         := takeU(p.nodeIdBits)
    out.txnId         := takeU(p.txnIdBits)
    out.returnNid     := takeU(p.nodeIdBits)
    out.stashNidValid := takeB()
    out.returnTxnId   := takeU(p.txnIdBits)
    out.opcode        := takeU(7)
    out.size          := takeU(3)
    out.addr          := takeU(p.addrBits)
    out.ns            := takeB()
    out.likelyShared  := takeB()
    out.allowRetry    := takeB()
    out.order         := takeU(2)
    out.pCrdType      := takeU(4)
    out.memAttr       := takeU(4)
    out.snpAttr       := takeB()
    out.lpid          := takeU(5)
    out.groupIdExt    := takeU(3)
    out.excl          := takeB()
    out.expCompAck    := takeB()
    out.tagOp         := takeU(2)
    out.traceTag      := takeB()
    out.rsvdc.foreach(_ := takeU(p.reqRsvdcBits))
    require(off == p.reqFlitBits, s"REQ unpack width mismatch: $off != ${p.reqFlitBits}")
    out

  def packSnp(p: ChiEParameter, f: Referable[ChiESnpFlit])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    (
      f.traceTag.asBits ##
      f.retToSrc.asBits ##
      f.doNotGoToSD.asBits ##
      f.ns.asBits ##
      f.addr.asBits ##
      f.opcode.asBits ##
      f.fwdTxnId.asBits ##
      f.fwdNid.asBits ##
      f.txnId.asBits ##
      f.srcId.asBits ##
      f.qos.asBits
    ).asUInt

  def unpackSnp(p: ChiEParameter, raw: Referable[UInt])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Wire[ChiESnpFlit] =
    val b = raw.asBits
    val out = Wire(new ChiESnpFlit(p))
    var off = 0
    def takeU(w: Int): Referable[UInt] =
      val v = b.bits(off + w - 1, off).asUInt
      off += w
      v
    def takeB(): Referable[Bool] =
      val v = b.bit(off)
      off += 1
      v
    out.qos         := takeU(4)
    out.srcId       := takeU(p.nodeIdBits)
    out.txnId       := takeU(p.txnIdBits)
    out.fwdNid      := takeU(p.nodeIdBits)
    out.fwdTxnId    := takeU(p.txnIdBits)
    out.opcode      := takeU(5)
    out.addr        := takeU(p.snpAddrBits)
    out.ns          := takeB()
    out.doNotGoToSD := takeB()
    out.retToSrc    := takeB()
    out.traceTag    := takeB()
    require(off == p.snpFlitBits, s"SNP unpack width mismatch: $off != ${p.snpFlitBits}")
    out

  def packRsp(p: ChiEParameter, f: Referable[ChiERspFlit])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    (
      f.traceTag.asBits ##
      f.tagOp.asBits ##
      f.pCrdType.asBits ##
      f.dbid.asBits ##
      f.cBusy.asBits ##
      f.fwdState.asBits ##
      f.resp.asBits ##
      f.respErr.asBits ##
      f.opcode.asBits ##
      f.txnId.asBits ##
      f.srcId.asBits ##
      f.tgtId.asBits ##
      f.qos.asBits
    ).asUInt

  def unpackRsp(p: ChiEParameter, raw: Referable[UInt])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Wire[ChiERspFlit] =
    val b = raw.asBits
    val out = Wire(new ChiERspFlit(p))
    var off = 0
    def takeU(w: Int): Referable[UInt] =
      val v = b.bits(off + w - 1, off).asUInt
      off += w
      v
    def takeB(): Referable[Bool] =
      val v = b.bit(off)
      off += 1
      v
    out.qos      := takeU(4)
    out.tgtId    := takeU(p.nodeIdBits)
    out.srcId    := takeU(p.nodeIdBits)
    out.txnId    := takeU(p.txnIdBits)
    out.opcode   := takeU(5)
    out.respErr  := takeU(2)
    out.resp     := takeU(3)
    out.fwdState := takeU(3)
    out.cBusy    := takeU(3)
    out.dbid     := takeU(p.txnIdBits)
    out.pCrdType := takeU(4)
    out.tagOp    := takeU(2)
    out.traceTag := takeB()
    require(off == p.rspFlitBits, s"RSP unpack width mismatch: $off != ${p.rspFlitBits}")
    out

  def packDat(p: ChiEParameter, f: Referable[ChiEDatFlit])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Referable[UInt] =
    (
      f.data.asBits ##
      f.be.asBits ##
      f.traceTag.asBits ##
      f.tu.asBits ##
      f.tag.asBits ##
      f.tagOp.asBits ##
      f.dataId.asBits ##
      f.ccid.asBits ##
      f.dbid.asBits ##
      f.cBusy.asBits ##
      f.dataSource.asBits ##
      f.resp.asBits ##
      f.respErr.asBits ##
      f.opcode.asBits ##
      f.homeNid.asBits ##
      f.txnId.asBits ##
      f.srcId.asBits ##
      f.tgtId.asBits ##
      f.qos.asBits
    ).asUInt

  def unpackDat(p: ChiEParameter, raw: Referable[UInt])(using
    java.lang.foreign.Arena, org.llvm.mlir.scalalib.capi.ir.Context, Block, InstanceContext,
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Wire[ChiEDatFlit] =
    val b = raw.asBits
    val out = Wire(new ChiEDatFlit(p))
    var off = 0
    def takeU(w: Int): Referable[UInt] =
      val v = b.bits(off + w - 1, off).asUInt
      off += w
      v
    def takeB(): Referable[Bool] =
      val v = b.bit(off)
      off += 1
      v
    out.qos        := takeU(4)
    out.tgtId      := takeU(p.nodeIdBits)
    out.srcId      := takeU(p.nodeIdBits)
    out.txnId      := takeU(p.txnIdBits)
    out.homeNid    := takeU(p.nodeIdBits)
    out.opcode     := takeU(4)
    out.respErr    := takeU(2)
    out.resp       := takeU(3)
    out.dataSource := takeU(4)
    out.cBusy      := takeU(3)
    out.dbid       := takeU(p.txnIdBits)
    out.ccid       := takeU(2)
    out.dataId     := takeU(2)
    out.tagOp      := takeU(2)
    out.tag        := takeU(p.tagBits)
    out.tu         := takeU(p.tuBits)
    out.traceTag   := takeB()
    require(off == p.datBeLsb, s"DAT BE LSB mismatch: $off != ${p.datBeLsb}")
    out.be         := takeU(p.beBits)
    require(off == p.datDataLsb, s"DAT DATA LSB mismatch: $off != ${p.datDataLsb}")
    out.data       := takeU(p.dataBits)
    require(off == p.datFlitBits, s"DAT unpack width mismatch: $off != ${p.datFlitBits}")
    out

// -----------------------------------------------------------------------------
// Standard CHI Link Layer Activation / Deactivation FSM
// -----------------------------------------------------------------------------

class DitDahA1ChiLinkFsmLayers(parameter: ChiEParameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiLinkFsmProbe(parameter: ChiEParameter)
    extends DVBundle[ChiEParameter, DitDahA1ChiLinkFsmLayers](parameter)

class DitDahA1ChiLinkFsmIO(parameter: ChiEParameter) extends HWBundle(parameter):
  val clock                = Flipped(new ClockBundle)
  val reset                = Flipped(new ResetBundle)
  val txEnable             = Flipped(Bool())
  val txHasPending         = Flipped(Bool())
  val txAllCreditsReturned = Flipped(Bool())
  val txLinkActiveAck      = Flipped(Bool())
  val txLinkActiveReq      = Aligned(Bool())
  val txSActive            = Aligned(Bool())
  val txState              = Aligned(UInt(2))
  val txCanSendFlit        = Aligned(Bool())
  val txReturnCredits      = Aligned(Bool())
  val rxLinkActiveReq      = Flipped(Bool())
  val rxSActive            = Flipped(Bool())
  val rxReady              = Flipped(Bool())
  val rxCreditFree         = Flipped(Bool())
  val rxFlitV              = Flipped(Bool())
  val rxCanDeactivate      = Flipped(Bool())
  val rxLinkActiveAck      = Aligned(Bool())
  val rxState              = Aligned(UInt(2))
  val rxSendLcrdv          = Aligned(Bool())
  val rxCreditsOut         = Aligned(UInt(5))
  val rxActive             = Aligned(Bool())

@generator
object DitDahA1ChiLinkFsm
    extends Generator[ChiEParameter, DitDahA1ChiLinkFsmLayers, DitDahA1ChiLinkFsmIO, DitDahA1ChiLinkFsmProbe]:
  override def moduleName(parameter: ChiEParameter): String = "DitDahA1ChiLinkFsm"

  def architecture(parameter: ChiEParameter) =
    val io = summon[Interface[DitDahA1ChiLinkFsmIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val sStop = ChiELinkState.Stop.U(2)
    val sAct  = ChiELinkState.Activate.U(2)
    val sRun  = ChiELinkState.Run.U(2)
    val sDeac = ChiELinkState.Deactivate.U(2)
    val maxCred = parameter.lCreditDepth.U(5)

    def add5(a: Referable[UInt], b: Referable[UInt])(using Block): Referable[UInt] =
      (a + b).asBits.bits(4, 0).asUInt
    def sub5(a: Referable[UInt], b: Referable[UInt])(using Block): Referable[UInt] =
      (a - b).asBits.bits(4, 0).asUInt

    // TX Link Activation FSM
    val txStateReg = RegInit(sStop)
    val txReqReg   = RegInit(false.B)
    val txSActReg  = RegInit(false.B)

    when(txStateReg === sStop) {
      when(io.txEnable & !io.txLinkActiveAck) {
        txStateReg := sAct
        txReqReg   := true.B
      }
    }.otherwise {
      when(txStateReg === sAct) {
        when(io.txLinkActiveAck) {
          txStateReg := sRun
        }
      }.otherwise {
        when(txStateReg === sRun) {
          when(!io.txEnable & !io.txHasPending) {
            txStateReg := sDeac
            txReqReg   := false.B
          }
        }.otherwise {
          when(!io.txLinkActiveAck & io.txAllCreditsReturned) {
            txStateReg := sStop
          }
        }
      }
    }
    txSActReg := io.txEnable | io.txHasPending | (txStateReg =/= sStop)

    io.txState         := txStateReg
    io.txLinkActiveReq := txReqReg
    io.txSActive       := txSActReg
    io.txCanSendFlit   := (txStateReg === sRun) & io.txLinkActiveAck
    io.txReturnCredits := (txStateReg === sDeac) & io.txLinkActiveAck

    // RX Link Activation FSM + L-Credit release/drain tracker
    val rxStateReg   = RegInit(sStop)
    val rxAckReg     = RegInit(false.B)
    val rxCredOutReg = RegInit(0.U(5))
    val rxLcrdvReg   = RegInit(false.B)

    val rxCanConsume = io.rxFlitV & (rxCredOutReg =/= 0.U(5))
    val rxCredAfterConsume = rxCanConsume.?(sub5(rxCredOutReg, 1.U(5)), rxCredOutReg)
    val rxGrantCredit =
      (rxStateReg === sRun) & io.rxLinkActiveReq & io.rxCreditFree & (rxCredAfterConsume < maxCred)

    when(rxStateReg === sStop) {
      rxLcrdvReg := false.B
      when(io.rxLinkActiveReq & io.rxReady) {
        rxStateReg := sAct
        rxAckReg   := true.B
      }
    }.otherwise {
      when(rxStateReg === sAct) {
        rxLcrdvReg := false.B
        rxStateReg := sRun
      }.otherwise {
        when(rxStateReg === sRun) {
          rxLcrdvReg   := rxGrantCredit
          rxCredOutReg := rxGrantCredit.?(add5(rxCredAfterConsume, 1.U(5)), rxCredAfterConsume)
          when(!io.rxLinkActiveReq) {
            rxStateReg := sDeac
          }
        }.otherwise {
          rxLcrdvReg   := false.B
          rxCredOutReg := rxCredAfterConsume
          when((rxCredAfterConsume === 0.U(5)) & !rxLcrdvReg & io.rxCanDeactivate & !io.rxLinkActiveReq) {
            rxStateReg := sStop
            rxAckReg   := false.B
          }
        }
      }
    }

    io.rxState         := rxStateReg
    io.rxLinkActiveAck := rxAckReg
    io.rxSendLcrdv     := rxLcrdvReg
    io.rxCreditsOut    := rxCredOutReg
    io.rxActive        := (rxStateReg =/= sStop) | io.rxSActive

    // -------------------------------------------------------------------------
    // DV Formal Layers (Formal/{Assume, Safety, Cover})
    // -------------------------------------------------------------------------
    DitDahA1Formal.assumeEnabled(parameter.enableFormalLayers):
      val aPrevTxAck = RegInit(false.B)
      val aPrevTxReq = RegInit(false.B)
      val aPrevRxReq = RegInit(false.B)
      val aPrevRxAck = RegInit(false.B)
      aPrevTxAck := io.txLinkActiveAck
      aPrevTxReq := io.txLinkActiveReq
      aPrevRxReq := io.rxLinkActiveReq
      aPrevRxAck := io.rxLinkActiveAck

      // Standard 4-phase CHI peer handshake assumptions
      val txAckRise = !aPrevTxAck & io.txLinkActiveAck
      val txAckFall = aPrevTxAck & !io.txLinkActiveAck
      DitDahA1Formal.assumeActive(!txAckRise | aPrevTxReq, "chi_fsm_assume_tx_ack_rise_after_req")
      DitDahA1Formal.assumeActive(!txAckFall | !aPrevTxReq, "chi_fsm_assume_tx_ack_fall_after_req_low")

      val rxReqRise = !aPrevRxReq & io.rxLinkActiveReq
      val rxReqFall = aPrevRxReq & !io.rxLinkActiveReq
      DitDahA1Formal.assumeActive(!rxReqRise | !aPrevRxAck, "chi_fsm_assume_rx_req_rise_in_stop")
      DitDahA1Formal.assumeActive(!rxReqFall | aPrevRxAck, "chi_fsm_assume_rx_req_fall_after_ack")

      // Compliant peer TX only sends flits while credits are held and never in STOP/ACTIVATE
      DitDahA1Formal.assumeActive(!io.rxFlitV | ((rxCredOutReg =/= 0.U(5)) & ((rxStateReg === sRun) | (rxStateReg === sDeac))), "chi_fsm_assume_rx_flit_has_credit")
      DitDahA1Formal.assumeActive(!(io.rxState === sStop) | !io.rxFlitV, "chi_fsm_assume_no_rx_flit_in_stop")
      DitDahA1Formal.assumeActive(!io.rxSActive | io.rxSActive, "chi_fsm_assume_rx_sactive_used")

    DitDahA1Formal.safetyEnabled(parameter.enableFormalLayers):
      val fPrevTxState = RegInit(sStop)
      val fPrevRxState = RegInit(sStop)
      val fHasPrev = RegInit(false.B)
      fPrevTxState := txStateReg
      fPrevRxState := rxStateReg
      fHasPrev := true.B

      val txLegalStep =
        (txStateReg === fPrevTxState) |
        ((fPrevTxState === sStop) & (txStateReg === sAct)) |
        ((fPrevTxState === sAct) & (txStateReg === sRun)) |
        ((fPrevTxState === sRun) & (txStateReg === sDeac)) |
        ((fPrevTxState === sDeac) & (txStateReg === sStop))

      val rxLegalStep =
        (rxStateReg === fPrevRxState) |
        ((fPrevRxState === sStop) & (rxStateReg === sAct)) |
        ((fPrevRxState === sAct) & (rxStateReg === sRun)) |
        ((fPrevRxState === sRun) & (rxStateReg === sDeac)) |
        ((fPrevRxState === sDeac) & (rxStateReg === sStop))

      DitDahA1Formal.assertActive(!fHasPrev | txLegalStep, "chi_fsm_tx_legal_transitions")
      DitDahA1Formal.assertActive(!fHasPrev | rxLegalStep, "chi_fsm_rx_legal_transitions")
      DitDahA1Formal.assertActive(io.txLinkActiveReq === ((txStateReg === sAct) | (txStateReg === sRun)), "chi_fsm_tx_req_matches_state")
      DitDahA1Formal.assertActive(io.rxLinkActiveAck === (rxStateReg =/= sStop), "chi_fsm_rx_ack_matches_state")
      DitDahA1Formal.assertActive(!io.rxSendLcrdv | (rxStateReg === sRun), "chi_fsm_rx_no_lcrdv_outside_run")
      DitDahA1Formal.assertActive(rxCredOutReg <= maxCred, "chi_fsm_rx_credits_bounded")
      DitDahA1Formal.assertActive(!(rxStateReg === sStop) | (rxCredOutReg === 0.U(5)), "chi_fsm_rx_credits_zero_in_stop")
      DitDahA1Formal.assertActive(!((txStateReg === sStop) | (txStateReg === sAct)) | !io.txCanSendFlit, "chi_fsm_tx_no_flit_in_stop")

    DitDahA1Formal.coverEnabled(parameter.enableFormalLayers):
      val cTxSawRun  = RegInit(false.B)
      val cTxSawDeac = RegInit(false.B)
      when(txStateReg === sRun) { cTxSawRun := true.B }
      when(cTxSawRun & (txStateReg === sDeac)) { cTxSawDeac := true.B }
      DitDahA1Formal.coverActive(cTxSawDeac & (txStateReg === sStop), "chi_fsm_cover_tx_full_lifecycle")

      val cRxSawFull = RegInit(false.B)
      val cRxSawDeac = RegInit(false.B)
      when((rxStateReg === sRun) & (rxCredOutReg === maxCred)) { cRxSawFull := true.B }
      when(cRxSawFull & (rxStateReg === sDeac)) { cRxSawDeac := true.B }
      DitDahA1Formal.coverActive(cRxSawDeac & (rxStateReg === sStop) & (rxCredOutReg === 0.U(5)), "chi_fsm_cover_rx_full_lifecycle")

// -----------------------------------------------------------------------------
// Unidirectional L-Credit Backpressure-Free Deep Pipeline Slice
// -----------------------------------------------------------------------------

case class DitDahA1ChiLinkSliceParameter(
  flitBits: Int = 135,
  lCreditDepth: Int = 4,
  pipelineStages: Int = 1,
  enableFormalLayers: Boolean = false,
  moduleNameOverride: String = ""
) extends Parameter derives ReadWriter:
  require(flitBits > 0, s"CHI link slice flitBits must be positive, got $flitBits")
  require(lCreditDepth >= 1 && lCreditDepth <= 15, s"CHI link slice lCreditDepth must be in [1, 15], got $lCreditDepth")
  require(pipelineStages >= 0 && pipelineStages <= 4, s"CHI link slice pipelineStages must be in [0, 4], got $pipelineStages")

class DitDahA1ChiLinkSliceLayers(parameter: DitDahA1ChiLinkSliceParameter) extends LayerInterface(parameter):
  def layers = if parameter.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiLinkSliceProbe(parameter: DitDahA1ChiLinkSliceParameter)
    extends DVBundle[DitDahA1ChiLinkSliceParameter, DitDahA1ChiLinkSliceLayers](parameter)

class DitDahA1ChiLinkSliceIO(parameter: DitDahA1ChiLinkSliceParameter) extends HWBundle(parameter):
  val clock     = Flipped(new ClockBundle)
  val reset     = Flipped(new ResetBundle)
  val linkState = Flipped(UInt(2))
  val in        = Flipped(new ChiEChannel(parameter.flitBits))
  val out       = Aligned(new ChiEChannel(parameter.flitBits))

@generator
object DitDahA1ChiLinkSlice
    extends Generator[
      DitDahA1ChiLinkSliceParameter,
      DitDahA1ChiLinkSliceLayers,
      DitDahA1ChiLinkSliceIO,
      DitDahA1ChiLinkSliceProbe
    ]:
  override def moduleName(parameter: DitDahA1ChiLinkSliceParameter): String =
    if parameter.moduleNameOverride.nonEmpty then parameter.moduleNameOverride else "DitDahA1ChiLinkSlice"

  def architecture(parameter: DitDahA1ChiLinkSliceParameter) =
    val io = summon[Interface[DitDahA1ChiLinkSliceIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val stages  = parameter.pipelineStages
    val flitW   = parameter.flitBits
    val maxCred = parameter.lCreditDepth.U(5)
    val sStop   = ChiELinkState.Stop.U(2)
    val sAct    = ChiELinkState.Activate.U(2)
    val sRun    = ChiELinkState.Run.U(2)
    val sDeac   = ChiELinkState.Deactivate.U(2)

    def add5(a: Referable[UInt], b: Referable[UInt])(using Block): Referable[UInt] =
      (a + b).asBits.bits(4, 0).asUInt
    def sub5(a: Referable[UInt], b: Referable[UInt])(using Block): Referable[UInt] =
      (a - b).asBits.bits(4, 0).asUInt
    def boolToU5(b: Referable[Bool])(using Block): Referable[UInt] =
      b.?(1.U(5), 0.U(5))

    val pendPipe  = Seq.fill(stages)(RegInit(false.B))
    val vPipe     = Seq.fill(stages)(RegInit(false.B))
    val flitPipe  = Seq.fill(stages)(RegInit(0.U(flitW)))
    val lcrdvPipe = Seq.fill(stages)(RegInit(false.B))

    val inStop = io.linkState === sStop
    val inRun  = io.linkState === sRun

    if stages == 0 then
      // Zero-cycle fast path for short local links
      io.out.flitPend := !inStop & io.in.flitPend
      io.out.flitV    := !inStop & io.in.flitV
      io.out.flit     := io.in.flit
      io.in.lcrdv     := !inStop & io.out.lcrdv
    else
      // Registered forward & backward pipes: zero combinational path between upstream and downstream.
      // Forward flits and backward lcrdv stay in exact phase with delayed LinkActiveReq/Ack (no dropped credits in DEACTIVATE).
      pendPipe(0)  := !inStop & io.in.flitPend
      vPipe(0)     := !inStop & io.in.flitV
      when(!inStop & io.in.flitV) { flitPipe(0) := io.in.flit }
      lcrdvPipe(0) := !inStop & io.out.lcrdv

      for k <- 1 until stages do
        pendPipe(k)  := pendPipe(k - 1)
        vPipe(k)     := vPipe(k - 1)
        when(vPipe(k - 1)) { flitPipe(k) := flitPipe(k - 1) }
        lcrdvPipe(k) := lcrdvPipe(k - 1)

      io.out.flitPend := pendPipe(stages - 1)
      io.out.flitV    := vPipe(stages - 1)
      io.out.flit     := flitPipe(stages - 1)
      io.in.lcrdv     := lcrdvPipe(stages - 1)

    // -------------------------------------------------------------------------
    // DV Formal Layers (Formal/{Assume, Safety, Cover})
    // -------------------------------------------------------------------------
    val inFlightFlits =
      if stages == 0 then 0.U(5)
      else vPipe.foldLeft[Referable[UInt]](0.U(5))((acc, b) => add5(acc, boolToU5(b)))
    val inFlightLcrdv =
      if stages == 0 then 0.U(5)
      else lcrdvPipe.foldLeft[Referable[UInt]](0.U(5))((acc, b) => add5(acc, boolToU5(b)))
    val anyPendInPipe =
      if stages == 0 then false.B
      else pendPipe.foldLeft[Referable[Bool]](false.B)(_ | _)

    if parameter.enableFormalLayers then
      layer("Formal"):
        given ClockScope = ClockScope.posedge(io.clock.clock)
        given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

        // Shared formal credit/state ghost trackers (reside solely in Formal layer, zero RTL impact)
        val gTxCred     = RegInit(0.U(5))
        val gRxOutCred  = RegInit(0.U(5))
        val gPrevInPend = RegInit(false.B)
        val gPrevState  = RegInit(sStop)
        val gHasPrev    = RegInit(false.B)

        gTxCred     := sub5(add5(gTxCred, boolToU5(io.in.lcrdv)), boolToU5(io.in.flitV))
        gRxOutCred  := sub5(add5(gRxOutCred, boolToU5(io.out.lcrdv)), boolToU5(io.out.flitV))
        gPrevInPend := io.in.flitPend
        gPrevState  := io.linkState
        gHasPrev    := true.B

        layer("Assume"):
          // Legal CHI link state progression
          val legalState =
            (io.linkState === gPrevState) |
            ((gPrevState === sStop) & (io.linkState === sAct)) |
            ((gPrevState === sAct) & (io.linkState === sRun)) |
            ((gPrevState === sRun) & (io.linkState === sDeac)) |
            ((gPrevState === sDeac) & (io.linkState === sStop))
          DitDahA1Formal.assumeActive(!gHasPrev | legalState, "chi_slice_assume_legal_link_state")
          // DEACTIVATE -> STOP only after all lent credits and pending pipeline pulses have drained
          val enterStop = gHasPrev & (gPrevState === sDeac) & (io.linkState === sStop)
          DitDahA1Formal.assumeActive(!enterStop | ((gRxOutCred === 0.U(5)) & !anyPendInPipe & !gPrevInPend), "chi_slice_assume_drained_before_stop")

          // Upstream TX credit and FLITPEND compliance
          DitDahA1Formal.assumeActive(!io.in.flitV | (gTxCred =/= 0.U(5)), "chi_slice_assume_tx_has_credit")
          DitDahA1Formal.assumeActive(!io.in.flitV | gPrevInPend, "chi_slice_assume_in_pend_before_v")
          DitDahA1Formal.assumeActive(!io.in.flitV | ((io.linkState === sRun) | (io.linkState === sDeac)), "chi_slice_assume_in_flit_active")
          DitDahA1Formal.assumeActive(!io.in.flitPend | ((io.linkState === sRun) | (io.linkState === sDeac)), "chi_slice_assume_in_pend_active")

          // Downstream RX credit release compliance
          val rxCanGrant = gRxOutCred < maxCred
          DitDahA1Formal.assumeActive(!io.out.lcrdv | ((io.linkState === sRun) & rxCanGrant), "chi_slice_assume_rx_lcrdv_legal")

        layer("Safety"):
          val fPrevOutPend  = RegInit(false.B)
          val fPrevPipePend = Seq.fill(stages)(RegInit(false.B))
          val fRefV         = Seq.fill(stages)(RegInit(false.B))
          val fRefFlit      = Seq.fill(stages)(RegInit(0.U(flitW)))

          fPrevOutPend := io.out.flitPend
          if stages >= 1 then
            fPrevPipePend(0) := pendPipe(0)
            fRefV(0)         := !inStop & io.in.flitV
            when(!inStop & io.in.flitV) { fRefFlit(0) := io.in.flit }
            for k <- 1 until stages do
              fPrevPipePend(k) := pendPipe(k)
              fRefV(k)         := fRefV(k - 1)
              when(fRefV(k - 1)) { fRefFlit(k) := fRefFlit(k - 1) }

          // Inductive credit conservation: rxOutCred == txCred + inFlightFlits + inFlightLcrdv
          val totalTracked = add5(add5(gTxCred, inFlightFlits), inFlightLcrdv)
          DitDahA1Formal.assertActive(gRxOutCred === totalTracked, "lcredit_conservation")
          DitDahA1Formal.assertActive((gRxOutCred <= maxCred) & (gTxCred <= maxCred), "lcredit_no_overflow")
          DitDahA1Formal.assertActive(!io.out.flitV | (gRxOutCred =/= 0.U(5)), "lcredit_no_underflow")

          // Inductive FLITPEND-before-FLITV invariant across every stage
          for k <- 0 until stages do
            DitDahA1Formal.assertActive(!vPipe(k) | fPrevPipePend(k), s"flit_pend_stage_$k")
          DitDahA1Formal.assertActive(!io.out.flitV | fPrevOutPend, "flit_pend_before_or_with_v")

          // No flit or credit activity in STOP
          DitDahA1Formal.assertActive(
            !inStop | ((gRxOutCred === 0.U(5)) & (gTxCred === 0.U(5)) & (inFlightFlits === 0.U(5)) & (inFlightLcrdv === 0.U(5)) & !anyPendInPipe & !gPrevInPend),
            "stop_state_quiescent"
          )
          DitDahA1Formal.assertActive(!inStop | (!io.out.flitV & !io.out.flitPend & !io.in.lcrdv), "no_flit_outside_run")

          // Exact flit ordering and payload integrity through the pipeline
          for k <- 0 until stages do
            DitDahA1Formal.assertActive(vPipe(k) === fRefV(k), s"flit_order_valid_stage_$k")
            DitDahA1Formal.assertActive(!vPipe(k) | (flitPipe(k) === fRefFlit(k)), s"flit_order_data_stage_$k")
          if stages >= 1 then
            DitDahA1Formal.assertActive(
              (io.out.flitV === fRefV(stages - 1)) & (!io.out.flitV | (io.out.flit === fRefFlit(stages - 1))),
              "flit_order_preserved"
            )
          else
            DitDahA1Formal.assertActive(!io.out.flitV | (io.out.flit === io.in.flit), "flit_order_preserved")

        layer("Cover"):
          val cConsecV     = RegInit(0.U(5))
          val cRxExhausted = RegInit(false.B)
          val cRxDrained   = RegInit(false.B)
          val cTxSent      = RegInit(false.B)
          val cTxZero      = RegInit(false.B)
          val cSawRunFlit  = RegInit(false.B)
          val cSawDeac     = RegInit(false.B)

          when(io.out.flitV) {
            cConsecV := (cConsecV === 31.U(5)).?(31.U(5), add5(cConsecV, 1.U(5)))
          }.otherwise {
            cConsecV := 0.U(5)
          }

          when(gRxOutCred === maxCred) { cRxExhausted := true.B }
          when(cRxExhausted & (gRxOutCred < maxCred)) { cRxDrained := true.B }
          when(io.in.flitV) { cTxSent := true.B }
          when(cTxSent & (gTxCred === 0.U(5))) { cTxZero := true.B }
          when(inRun & io.out.flitV) { cSawRunFlit := true.B }
          when(cSawRunFlit & (io.linkState === sDeac)) { cSawDeac := true.B }

          // Sustained back-to-back zero-bubble burst exceeding lCreditDepth when credit depth covers RTT
          val burstTarget = if parameter.lCreditDepth >= 2 * stages + 2 then (parameter.lCreditDepth + 2).U(5) else parameter.lCreditDepth.U(5)
          DitDahA1Formal.coverActive(cConsecV >= burstTarget, "chi_slice_cover_sustained_burst")
          // RX credit exhaustion followed by credit drain and fresh re-grant
          DitDahA1Formal.coverActive(cRxDrained & io.out.lcrdv, "chi_slice_cover_credit_exhaust_recover")
          // TX credit exhaustion (0 credits left) followed by credit return and subsequent flit
          DitDahA1Formal.coverActive(cTxZero & io.in.flitV, "chi_slice_cover_tx_exhaust_recover")
          // Complete STOP -> ACTIVATE -> RUN (with flit) -> DEACTIVATE -> STOP lifecycle
          DitDahA1Formal.coverActive(cSawDeac & inStop, "chi_slice_cover_full_lifecycle")

// -----------------------------------------------------------------------------
// Full-Duplex CHI-E Link Pipeline Slice (Syntheke-Compatible Generator)
// -----------------------------------------------------------------------------

case class DitDahA1ChiLinkBundleSliceParameter(
  chi: ChiEParameter = ChiEParameter(),
  hasSnp: Boolean = true
) extends Parameter derives ReadWriter:
  chi.validate()

class DitDahA1ChiLinkBundleSliceLayers(parameter: DitDahA1ChiLinkBundleSliceParameter) extends LayerInterface(parameter):
  def layers = if parameter.chi.enableFormalLayers then Seq(DitDahA1LayerSchema.formalLayer) else Seq.empty

class DitDahA1ChiLinkBundleSliceProbe(parameter: DitDahA1ChiLinkBundleSliceParameter)
    extends DVBundle[DitDahA1ChiLinkBundleSliceParameter, DitDahA1ChiLinkBundleSliceLayers](parameter)

class DitDahA1ChiLinkBundleSliceIO(parameter: DitDahA1ChiLinkBundleSliceParameter) extends HWBundle(parameter):
  val clock = Flipped(new ClockBundle)
  val reset = Flipped(new ResetBundle)
  val in    = Flipped(new ChiELinkPort(parameter.chi, parameter.hasSnp))
  val out   = Aligned(new ChiELinkPort(parameter.chi, parameter.hasSnp))

@generator
object DitDahA1ChiLinkBundleSlice
    extends Generator[
      DitDahA1ChiLinkBundleSliceParameter,
      DitDahA1ChiLinkBundleSliceLayers,
      DitDahA1ChiLinkBundleSliceIO,
      DitDahA1ChiLinkBundleSliceProbe
    ]:
  override def moduleName(parameter: DitDahA1ChiLinkBundleSliceParameter): String = "DitDahA1ChiLinkBundleSlice"

  def architecture(parameter: DitDahA1ChiLinkBundleSliceParameter) =
    val io = summon[Interface[DitDahA1ChiLinkBundleSliceIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)

    val stages = parameter.chi.pipelineStages
    val p = parameter.chi

    def delayBool(src: Referable[Bool])(using Block): Referable[Bool] =
      if stages == 0 then src
      else
        val regs = Seq.fill(stages)(RegInit(false.B))
        regs(0) := src
        for k <- 1 until stages do regs(k) := regs(k - 1)
        regs(stages - 1)

    def linkStateFromReqAck(req: Referable[Bool], ack: Referable[Bool])(using Block): Referable[UInt] =
      val sStop = ChiELinkState.Stop.U(2)
      val sAct  = ChiELinkState.Activate.U(2)
      val sRun  = ChiELinkState.Run.U(2)
      val sDeac = ChiELinkState.Deactivate.U(2)
      req.?(ack.?(sRun, sAct), ack.?(sDeac, sStop))

    io.out.txSActive       := delayBool(io.in.txSActive)
    io.out.txLinkActiveReq := delayBool(io.in.txLinkActiveReq)
    io.out.rxLinkActiveAck := delayBool(io.in.rxLinkActiveAck)

    io.in.rxSActive       := delayBool(io.out.rxSActive)
    io.in.txLinkActiveAck := delayBool(io.out.txLinkActiveAck)
    io.in.rxLinkActiveReq := delayBool(io.out.rxLinkActiveReq)
    io.out.txSyscoReq.foreach(_ := delayBool(io.in.txSyscoReq.get))
    io.in.txSyscoAck.foreach(_ := delayBool(io.out.txSyscoAck.get))
    io.in.rxSyscoReq.foreach(_ := delayBool(io.out.rxSyscoReq.get))
    io.out.rxSyscoAck.foreach(_ := delayBool(io.in.rxSyscoAck.get))

    val txLinkState = linkStateFromReqAck(io.in.txLinkActiveReq, io.in.txLinkActiveAck)
    val rxLinkState = linkStateFromReqAck(io.out.rxLinkActiveReq, io.out.rxLinkActiveAck)

    def wireChannel(
      flitBits: Int,
      state: Referable[UInt],
      src: Ref[ChiEChannel],
      dst: Ref[ChiEChannel]
    )(using Block): Unit =
      val sl = DitDahA1ChiLinkSlice.instantiate(
        DitDahA1ChiLinkSliceParameter(
          flitBits = flitBits,
          lCreditDepth = p.lCreditDepth,
          pipelineStages = stages,
          enableFormalLayers = false,
          moduleNameOverride = s"DitDahA1ChiLinkSlice_w${flitBits}_s${stages}"
        )
      )
      sl.io.clock.clock := io.clock.clock
      sl.io.reset.reset := io.reset.reset
      sl.io.linkState   := state
      sl.io.in.flitPend := src.flitPend
      sl.io.in.flitV    := src.flitV
      sl.io.in.flit     := src.flit
      src.lcrdv         := sl.io.in.lcrdv
      dst.flitPend      := sl.io.out.flitPend
      dst.flitV         := sl.io.out.flitV
      dst.flit          := sl.io.out.flit
      sl.io.out.lcrdv   := dst.lcrdv

    wireChannel(p.reqFlitBits, txLinkState, io.in.txReq, io.out.txReq)
    wireChannel(p.rspFlitBits, txLinkState, io.in.txRsp, io.out.txRsp)
    wireChannel(p.datFlitBits, txLinkState, io.in.txDat, io.out.txDat)
    wireChannel(p.rspFlitBits, rxLinkState, io.out.rxRsp, io.in.rxRsp)
    wireChannel(p.datFlitBits, rxLinkState, io.out.rxDat, io.in.rxDat)
    for inSnp <- io.in.rxSnp; outSnp <- io.out.rxSnp do
      wireChannel(p.snpFlitBits, rxLinkState, outSnp, inSnp)

// -----------------------------------------------------------------------------
// Minimal Syntheke Endpoints for 2-Node CHI-E Link Validation (Rnf -> Slice -> Hnf)
// -----------------------------------------------------------------------------

case class DitDahA1ChiNodeStubParameter(
  chi: ChiEParameter = ChiEParameter(),
  nodeId: Int = 0,
  isHnf: Boolean = false
) extends Parameter derives ReadWriter:
  chi.validate()

class DitDahA1ChiNodeStubLayers(parameter: DitDahA1ChiNodeStubParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1ChiNodeStubProbe(parameter: DitDahA1ChiNodeStubParameter)
    extends DVBundle[DitDahA1ChiNodeStubParameter, DitDahA1ChiNodeStubLayers](parameter)

class DitDahA1ChiRnfStubIO(parameter: DitDahA1ChiNodeStubParameter) extends HWBundle(parameter):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val chi    = Aligned(new ChiELinkPort(parameter.chi, hasSnp = true))
  val status = Aligned(new PulseBundle)

@generator
object DitDahA1ChiRnfStub
    extends Generator[DitDahA1ChiNodeStubParameter, DitDahA1ChiNodeStubLayers, DitDahA1ChiRnfStubIO, DitDahA1ChiNodeStubProbe]:
  override def moduleName(parameter: DitDahA1ChiNodeStubParameter): String = "DitDahA1ChiRnfStub"

  def architecture(parameter: DitDahA1ChiNodeStubParameter) =
    val io = summon[Interface[DitDahA1ChiRnfStubIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)
    val p = parameter.chi

    val fsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
    fsm.io.clock.clock          := io.clock.clock
    fsm.io.reset.reset          := io.reset.reset
    fsm.io.txEnable             := true.B
    fsm.io.txHasPending         := false.B
    fsm.io.txAllCreditsReturned := true.B
    fsm.io.txLinkActiveAck      := io.chi.txLinkActiveAck
    fsm.io.rxLinkActiveReq      := io.chi.rxLinkActiveReq
    fsm.io.rxSActive            := io.chi.rxSActive
    fsm.io.rxReady              := true.B
    fsm.io.rxCreditFree         := true.B
    fsm.io.rxFlitV              := io.chi.rxRsp.flitV | io.chi.rxDat.flitV | io.chi.rxSnp.map(_.flitV).getOrElse(false.B)
    fsm.io.rxCanDeactivate      := true.B

    io.chi.txLinkActiveReq := fsm.io.txLinkActiveReq
    io.chi.txSActive       := fsm.io.txSActive
    io.chi.rxLinkActiveAck := fsm.io.rxLinkActiveAck
    io.chi.txSyscoReq.foreach(_ := true.B)
    io.chi.rxSyscoAck.foreach(_ := io.chi.rxSyscoReq.get)

    val txPendReg = RegInit(false.B)
    val txVReg    = RegInit(false.B)
    val txSeqReg  = RegInit(0.U(4))
    val txReady   = fsm.io.txCanSendFlit & (io.chi.txReq.lcrdv | io.chi.txRsp.lcrdv | io.chi.txDat.lcrdv)
    txPendReg := txReady
    txVReg    := fsm.io.txCanSendFlit & txPendReg
    when(txVReg) { txSeqReg := (txSeqReg + 1.U(4)).asBits.bits(3, 0).asUInt }

    io.chi.txReq.flitPend := txPendReg
    io.chi.txReq.flitV    := txVReg
    io.chi.txReq.flit     := (0.B(p.reqFlitBits - 4) ## txSeqReg.asBits).asUInt
    io.chi.txRsp.flitPend := txPendReg
    io.chi.txRsp.flitV    := txVReg
    io.chi.txRsp.flit     := (0.B(p.rspFlitBits - 4) ## txSeqReg.asBits).asUInt
    io.chi.txDat.flitPend := txPendReg
    io.chi.txDat.flitV    := txVReg
    io.chi.txDat.flit     := (0.B(p.datFlitBits - 4) ## txSeqReg.asBits).asUInt
    io.chi.rxRsp.lcrdv    := fsm.io.rxSendLcrdv
    io.chi.rxDat.lcrdv    := fsm.io.rxSendLcrdv
    io.chi.rxSnp.foreach(_.lcrdv := fsm.io.rxSendLcrdv)
    val rxObs = RegInit(false.B)
    val snpObs = io.chi.rxSnp.map(s => s.flitPend ^ s.flitV ^ s.flit.asBits.xorR).getOrElse(false.B)
    rxObs := rxObs ^ io.chi.txReq.lcrdv ^ io.chi.txRsp.lcrdv ^ io.chi.txDat.lcrdv ^
      io.chi.rxRsp.flitPend ^ io.chi.rxRsp.flit.asBits.xorR ^
      io.chi.rxDat.flitPend ^ io.chi.rxDat.flit.asBits.xorR ^ snpObs ^
      fsm.io.txReturnCredits ^ fsm.io.rxCreditsOut.asBits.xorR ^ fsm.io.txState.asBits.xorR ^ fsm.io.rxActive
    io.status.tick := (fsm.io.txCanSendFlit & (fsm.io.rxState === ChiELinkState.Run.U(2))) ^ rxObs

class DitDahA1ChiHnfStubIO(parameter: DitDahA1ChiNodeStubParameter) extends HWBundle(parameter):
  val clock  = Flipped(new ClockBundle)
  val reset  = Flipped(new ResetBundle)
  val chi    = Flipped(new ChiELinkPort(parameter.chi, hasSnp = true))
  val status = Aligned(new PulseBundle)

@generator
object DitDahA1ChiHnfStub
    extends Generator[DitDahA1ChiNodeStubParameter, DitDahA1ChiNodeStubLayers, DitDahA1ChiHnfStubIO, DitDahA1ChiNodeStubProbe]:
  override def moduleName(parameter: DitDahA1ChiNodeStubParameter): String = "DitDahA1ChiHnfStub"

  def architecture(parameter: DitDahA1ChiNodeStubParameter) =
    val io = summon[Interface[DitDahA1ChiHnfStubIO]]
    given ClockScope = ClockScope.posedge(io.clock.clock)
    given ResetScope = ResetScope.syncActiveHigh(io.reset.reset)
    val p = parameter.chi

    val fsm = DitDahA1ChiLinkFsm.instantiate(p.copy(enableFormalLayers = false))
    fsm.io.clock.clock          := io.clock.clock
    fsm.io.reset.reset          := io.reset.reset
    fsm.io.txEnable             := true.B
    fsm.io.txHasPending         := false.B
    fsm.io.txAllCreditsReturned := true.B
    fsm.io.txLinkActiveAck      := io.chi.rxLinkActiveAck
    fsm.io.rxLinkActiveReq      := io.chi.txLinkActiveReq
    fsm.io.rxSActive            := io.chi.txSActive
    fsm.io.rxReady              := true.B
    fsm.io.rxCreditFree         := true.B
    fsm.io.rxFlitV              := io.chi.txReq.flitV | io.chi.txRsp.flitV | io.chi.txDat.flitV
    fsm.io.rxCanDeactivate      := true.B

    io.chi.rxLinkActiveReq := fsm.io.txLinkActiveReq
    io.chi.rxSActive       := fsm.io.txSActive
    io.chi.txLinkActiveAck := fsm.io.rxLinkActiveAck
    io.chi.txSyscoAck.foreach(_ := io.chi.txSyscoReq.get)
    io.chi.rxSyscoReq.foreach(_ := false.B)

    io.chi.txReq.lcrdv    := fsm.io.rxSendLcrdv
    io.chi.txRsp.lcrdv    := fsm.io.rxSendLcrdv
    io.chi.txDat.lcrdv    := fsm.io.rxSendLcrdv
    val rxPendReg = RegInit(false.B)
    val rxVReg    = RegInit(false.B)
    val rxSeqReg  = RegInit(0.U(4))
    val snpLcrdv  = io.chi.rxSnp.map(_.lcrdv).getOrElse(false.B)
    val rxReady   = fsm.io.txCanSendFlit & (io.chi.rxRsp.lcrdv | io.chi.rxDat.lcrdv | snpLcrdv)
    rxPendReg := rxReady
    rxVReg    := fsm.io.txCanSendFlit & rxPendReg
    when(rxVReg) { rxSeqReg := (rxSeqReg + 1.U(4)).asBits.bits(3, 0).asUInt }

    io.chi.rxRsp.flitPend := rxPendReg
    io.chi.rxRsp.flitV    := rxVReg
    io.chi.rxRsp.flit     := (0.B(p.rspFlitBits - 4) ## rxSeqReg.asBits).asUInt
    io.chi.rxDat.flitPend := rxPendReg
    io.chi.rxDat.flitV    := rxVReg
    io.chi.rxDat.flit     := (0.B(p.datFlitBits - 4) ## rxSeqReg.asBits).asUInt
    io.chi.rxSnp.foreach { snp =>
      snp.flitPend := rxPendReg
      snp.flitV    := rxVReg
      snp.flit     := (0.B(p.snpFlitBits - 4) ## rxSeqReg.asBits).asUInt
    }
    val txObs = RegInit(false.B)
    txObs := txObs ^ io.chi.rxRsp.lcrdv ^ io.chi.rxDat.lcrdv ^ snpLcrdv ^
      io.chi.txReq.flitPend ^ io.chi.txReq.flit.asBits.xorR ^
      io.chi.txRsp.flitPend ^ io.chi.txRsp.flit.asBits.xorR ^
      io.chi.txDat.flitPend ^ io.chi.txDat.flit.asBits.xorR ^
      fsm.io.txReturnCredits ^ fsm.io.rxCreditsOut.asBits.xorR ^ fsm.io.txState.asBits.xorR ^ fsm.io.rxActive
    io.status.tick := (fsm.io.txCanSendFlit & (fsm.io.rxState === ChiELinkState.Run.U(2))) ^ txObs

// -----------------------------------------------------------------------------
// Bit-Exact Flit Codec Self-Check Generator
// -----------------------------------------------------------------------------

class DitDahA1ChiFlitCodecCheckLayers(parameter: ChiEParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1ChiFlitCodecCheckProbe(parameter: ChiEParameter)
    extends DVBundle[ChiEParameter, DitDahA1ChiFlitCodecCheckLayers](parameter)

class DitDahA1ChiFlitCodecCheckIO(parameter: ChiEParameter) extends HWBundle(parameter):
  val reqIn  = Flipped(UInt(parameter.reqFlitBits))
  val reqOut = Aligned(UInt(parameter.reqFlitBits))
  val snpIn  = Flipped(UInt(parameter.snpFlitBits))
  val snpOut = Aligned(UInt(parameter.snpFlitBits))
  val rspIn  = Flipped(UInt(parameter.rspFlitBits))
  val rspOut = Aligned(UInt(parameter.rspFlitBits))
  val datIn  = Flipped(UInt(parameter.datFlitBits))
  val datOut = Aligned(UInt(parameter.datFlitBits))

@generator
object DitDahA1ChiFlitCodecCheck
    extends Generator[
      ChiEParameter,
      DitDahA1ChiFlitCodecCheckLayers,
      DitDahA1ChiFlitCodecCheckIO,
      DitDahA1ChiFlitCodecCheckProbe
    ]:
  override def moduleName(parameter: ChiEParameter): String = "DitDahA1ChiFlitCodecCheck"

  def architecture(parameter: ChiEParameter) =
    val io = summon[Interface[DitDahA1ChiFlitCodecCheckIO]]
    io.reqOut := ChiEFlitCodec.packReq(parameter, ChiEFlitCodec.unpackReq(parameter, io.reqIn))
    io.snpOut := ChiEFlitCodec.packSnp(parameter, ChiEFlitCodec.unpackSnp(parameter, io.snpIn))
    io.rspOut := ChiEFlitCodec.packRsp(parameter, ChiEFlitCodec.unpackRsp(parameter, io.rspIn))
    io.datOut := ChiEFlitCodec.packDat(parameter, ChiEFlitCodec.unpackDat(parameter, io.datIn))

// -----------------------------------------------------------------------------
// Minimal 3-Way Clock / Reset Distributors for CHI-E Link Harness
// -----------------------------------------------------------------------------

case class DitDahA1ChiClkDistParameter(frequencyHz: Long = 40000000L) extends Parameter derives ReadWriter:
  require(frequencyHz > 0L)

class DitDahA1ChiClkDistLayers(parameter: DitDahA1ChiClkDistParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1ChiClkDistProbe(parameter: DitDahA1ChiClkDistParameter)
    extends DVBundle[DitDahA1ChiClkDistParameter, DitDahA1ChiClkDistLayers](parameter)

class DitDahA1ChiClkDistIO(parameter: DitDahA1ChiClkDistParameter) extends HWBundle(parameter):
  val in    = Flipped(new ClockBundle)
  val rnf   = Aligned(new ClockBundle)
  val slice = Aligned(new ClockBundle)
  val hnf   = Aligned(new ClockBundle)

@generator
object DitDahA1ChiClkDist
    extends Generator[DitDahA1ChiClkDistParameter, DitDahA1ChiClkDistLayers, DitDahA1ChiClkDistIO, DitDahA1ChiClkDistProbe]:
  override def moduleName(parameter: DitDahA1ChiClkDistParameter): String = "DitDahA1ChiClkDist"
  def architecture(parameter: DitDahA1ChiClkDistParameter) =
    val io = summon[Interface[DitDahA1ChiClkDistIO]]
    io.rnf   :<= io.in
    io.slice :<= io.in
    io.hnf   :<= io.in

case class DitDahA1ChiRstDistParameter(activeHigh: Boolean = true, synchronous: Boolean = true)
    extends Parameter derives ReadWriter

class DitDahA1ChiRstDistLayers(parameter: DitDahA1ChiRstDistParameter) extends LayerInterface(parameter):
  def layers = Seq.empty

class DitDahA1ChiRstDistProbe(parameter: DitDahA1ChiRstDistParameter)
    extends DVBundle[DitDahA1ChiRstDistParameter, DitDahA1ChiRstDistLayers](parameter)

class DitDahA1ChiRstDistIO(parameter: DitDahA1ChiRstDistParameter) extends HWBundle(parameter):
  val in    = Flipped(new ResetBundle)
  val rnf   = Aligned(new ResetBundle)
  val slice = Aligned(new ResetBundle)
  val hnf   = Aligned(new ResetBundle)

@generator
object DitDahA1ChiRstDist
    extends Generator[DitDahA1ChiRstDistParameter, DitDahA1ChiRstDistLayers, DitDahA1ChiRstDistIO, DitDahA1ChiRstDistProbe]:
  override def moduleName(parameter: DitDahA1ChiRstDistParameter): String = "DitDahA1ChiRstDist"
  def architecture(parameter: DitDahA1ChiRstDistParameter) =
    val io = summon[Interface[DitDahA1ChiRstDistIO]]
    io.rnf   :<= io.in
    io.slice :<= io.in
    io.hnf   :<= io.in

// -----------------------------------------------------------------------------
// Syntheke 2-Node CHI-E Link Validation Harness (Rnf -> ChiLinkSlice(2) -> Hnf)
// -----------------------------------------------------------------------------

final case class DitDahA1ChiLinkHarnessConfig(
  moduleName: String = "DitDahA1ChiLinkHarness",
  clockHz: Long = 40000000L,
  hnfSeparateClockHz: Option[Long] = None,
  nodeIdBits: Int = 7,
  txnIdBits: Int = 12,
  rnfAddrBits: Int = 48,
  hnfAddrBits: Int = 48,
  rnfDataBits: Int = 256,
  hnfDataBits: Int = 256,
  rnfLCreditDepth: Int = 6,
  hnfLCreditDepth: Int = 6,
  pipelineStages: Int = 2,
  rnfNodeId: Int = 1,
  hnfNodeId: Int = 2,
  samRanges: Vector[AddressRange] = Vector(
    AddressRange("dram0", BigInt("000080000000", 16), BigInt("000040000000", 16)),
    AddressRange("dram1", BigInt("000100000000", 16), BigInt("000040000000", 16))
  ),
  enableFormalLayers: Boolean = false
)

final case class DitDahA1ChiLinkHarnessPorts(
  clock: InwardBoundary[ClockProtocol.type],
  reset: InwardBoundary[ResetProtocol.type],
  rnfReady: OutwardBoundary[PulseProtocol.type],
  hnfReady: OutwardBoundary[PulseProtocol.type]
)

object DitDahA1ChiLinkHarness:
  private val rnfDef: GeneratorDefinition[DitDahA1ChiNodeStubParameter] = zaozi(DitDahA1ChiRnfStub)
  private val sliceDef: GeneratorDefinition[DitDahA1ChiLinkBundleSliceParameter] = zaozi(DitDahA1ChiLinkBundleSlice)
  private val hnfDef: GeneratorDefinition[DitDahA1ChiNodeStubParameter] = zaozi(DitDahA1ChiHnfStub)

  def build(cfg: DitDahA1ChiLinkHarnessConfig): Wrapper[DitDahA1ChiLinkHarnessPorts] =
    wrapper(cfg.moduleName) {
      val sysClk = ClockDomain.Properties(frequencyHz = cfg.clockHz).declare
      val sysRst = ResetDomain.Properties(activeHigh = true, synchronous = true, clock = sysClk).declare
      val hnfClkOpt = cfg.hnfSeparateClockHz.map(hz => ClockDomain.Properties(frequencyHz = hz).declare)
      val hnfRstOpt = hnfClkOpt.map(c => ResetDomain.Properties(activeHigh = true, synchronous = true, clock = c).declare)
      val hnfClk: DomainRef[ClockDomain.type] = hnfClkOpt.getOrElse(sysClk)
      val hnfRst: DomainRef[ResetDomain.type] = hnfRstOpt.getOrElse(sysRst)

      val rstShape = ResetProtocol.Shape(activeHigh = true, synchronous = true)
      val rnfShape = ChiLinkProtocol.Shape(
        role = ChiLinkRole.RnfIcn,
        nodeIdBits = cfg.nodeIdBits,
        txnIdBits = cfg.txnIdBits,
        addrBits = cfg.rnfAddrBits,
        dataBits = cfg.rnfDataBits,
        lCreditDepth = cfg.rnfLCreditDepth
      )
      val hnfShape = ChiLinkProtocol.Shape(
        role = ChiLinkRole.RnfIcn,
        nodeIdBits = cfg.nodeIdBits,
        txnIdBits = cfg.txnIdBits,
        addrBits = cfg.hnfAddrBits,
        dataBits = cfg.hnfDataBits,
        lCreditDepth = cfg.hnfLCreditDepth
      )
      val clkDistDef: GeneratorDefinition[DitDahA1ChiClkDistParameter] = zaozi(DitDahA1ChiClkDist)
      val rstDistDef: GeneratorDefinition[DitDahA1ChiRstDistParameter] = zaozi(DitDahA1ChiRstDist)

      val clkDist = synGenerator(clkDistDef) {
        val in = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val rnf = outward(ClockProtocol).derive(in)(Right(_))
        val slice = outward(ClockProtocol).derive(in)(Right(_))
        val hnf = outward(ClockProtocol).derive(in)(_ => Right(Endpoint((), hnfClk)))
        parameters { edge =>
          edge(in).frequencyHz.toRight("missing clock frequency").map(hz => DitDahA1ChiClkDistParameter(hz))
        }
        (in = in, rnf = rnf, slice = slice, hnf = hnf)
      }

      val rstDist = synGenerator(rstDistDef) {
        val in = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val rnf = outward(ResetProtocol).derive(in)(Right(_))
        val slice = outward(ResetProtocol).derive(in)(Right(_))
        val hnf = outward(ResetProtocol).derive(in)(_ => Right(Endpoint(rstShape, hnfRst)))
        parameters { edge =>
          val r = edge(in)
          Right(DitDahA1ChiRstDistParameter(r.activeHigh, r.synchronous))
        }
        (in = in, rnf = rnf, slice = slice, hnf = hnf)
      }

      val rnf = synGenerator(rnfDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val chi = outward(ChiLinkProtocol).fixed(
          Endpoint(
            rnfShape,
            ChiLinkProtocol.Facts(
              clock = sysClk,
              reset = sysRst,
              nodeId = cfg.rnfNodeId,
              devType = ChiDevType.Rnf,
              lCreditDepth = cfg.rnfLCreditDepth,
              dctEnabled = true,
              dmtEnabled = true,
              knownNodes = Vector("rnf0" -> cfg.rnfNodeId)
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))
        parameters { edge =>
          val c = edge(chi)
          Right(
            DitDahA1ChiNodeStubParameter(
              chi = ChiEParameter(
                nodeIdBits = c.nodeIdBits,
                txnIdBits = c.txnIdBits,
                addrBits = c.addrBits,
                dataBits = c.dataBits,
                lCreditDepth = c.lCreditDepth,
                pipelineStages = cfg.pipelineStages,
                enableFormalLayers = cfg.enableFormalLayers
              ),
              nodeId = cfg.rnfNodeId,
              isHnf = false
            )
          )
        }
        (clock = clock, reset = reset, chi = chi, status = status)
      }

      val slice = synGenerator(sliceDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), sysClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, sysRst))
        val in = inward(ChiLinkProtocol)
        val out = outward(ChiLinkProtocol)
        val outPort = out.derive(in)(ChiLinkProtocol.forwardDown)
        val inPort = in.derive(outPort)(ChiLinkProtocol.forwardUp)
        parameters { edge =>
          val c = edge(inPort)
          Right(
            DitDahA1ChiLinkBundleSliceParameter(
              chi = ChiEParameter(
                nodeIdBits = c.nodeIdBits,
                txnIdBits = c.txnIdBits,
                addrBits = c.addrBits,
                dataBits = c.dataBits,
                lCreditDepth = c.lCreditDepth,
                pipelineStages = cfg.pipelineStages,
                enableFormalLayers = cfg.enableFormalLayers
              ),
              hasSnp = c.hasSnpChannel
            )
          )
        }
        (clock = clock, reset = reset, in = inPort, out = outPort)
      }

      val hnf = synGenerator(hnfDef) {
        val clock = inward(ClockProtocol).fixed(Endpoint((), hnfClk))
        val reset = inward(ResetProtocol).fixed(Endpoint(rstShape, hnfRst))
        val chi = inward(ChiLinkProtocol).fixed(
          Endpoint(
            hnfShape,
            ChiLinkProtocol.Facts(
              clock = hnfClk,
              reset = hnfRst,
              nodeId = cfg.hnfNodeId,
              devType = ChiDevType.Hnf,
              samRanges = cfg.samRanges,
              lCreditDepth = cfg.hnfLCreditDepth,
              dctEnabled = true,
              dmtEnabled = true,
              knownNodes = Vector("hnf0" -> cfg.hnfNodeId)
            )
          )
        )
        val status = outward(PulseProtocol).fixed(Endpoint((), PulseProtocol.Facts(hnfClk, hnfRst, 1000000L)))
        parameters { edge =>
          val c = edge(chi)
          Right(
            DitDahA1ChiNodeStubParameter(
              chi = ChiEParameter(
                nodeIdBits = c.nodeIdBits,
                txnIdBits = c.txnIdBits,
                addrBits = c.addrBits,
                dataBits = c.dataBits,
                lCreditDepth = c.lCreditDepth,
                pipelineStages = cfg.pipelineStages,
                enableFormalLayers = cfg.enableFormalLayers
              ),
              nodeId = cfg.hnfNodeId,
              isHnf = true
            )
          )
        }
        (clock = clock, reset = reset, chi = chi, status = status)
      }

      rnf.clock <-- clkDist.rnf
      slice.clock <-- clkDist.slice
      hnf.clock <-- clkDist.hnf

      rnf.reset <-- rstDist.rnf
      slice.reset <-- rstDist.slice
      hnf.reset <-- rstDist.hnf

      slice.in <-- rnf.chi
      hnf.chi <-- slice.out

      val clkB = clkDist.in.boundary(Endpoint((), sysClk))(using name = "clock")
      val rstB = rstDist.in.boundary(Endpoint(rstShape, sysRst))(using name = "reset")
      val rnfReadyB = rnf.status.boundary(Endpoint((), PulseProtocol.Facts(sysClk, sysRst, 1000000L)))(using name = "rnfReady")
      val hnfReadyB = hnf.status.boundary(Endpoint((), PulseProtocol.Facts(hnfClk, hnfRst, 1000000L)))(using name = "hnfReady")
      DitDahA1ChiLinkHarnessPorts(clkB, rstB, rnfReadyB, hnfReadyB)
    }

object DitDahA1ChiLinkMain:
  private def layoutToJson(slices: Vector[ChiEFlitCodec.FieldSlice]): ujson.Arr =
    ujson.Arr.from(
      slices.map(s => ujson.Obj("name" -> s.name, "lsb" -> s.lsb, "msb" -> s.msb, "width" -> s.width))
    )

  def main(args: Array[String]): Unit =
    var mode = "negotiate"
    var negativeTest = Option.empty[String]
    var outputDir = Path.of("result", "chi-link")
    var stages = 2
    var lCredit = 6
    var nodeIdBits = 7
    var addrBits = 48
    var dataBits = 256
    var formalLayers = false

    var i = 0
    while i < args.length do
      args(i) match
        case "--mode" if i + 1 < args.length => mode = args(i + 1); i += 2
        case "--negative-test" if i + 1 < args.length => negativeTest = Some(args(i + 1)); i += 2
        case "--output" if i + 1 < args.length => outputDir = Path.of(args(i + 1)); i += 2
        case "--stages" if i + 1 < args.length => stages = args(i + 1).toInt; i += 2
        case "--lcredit" if i + 1 < args.length => lCredit = args(i + 1).toInt; i += 2
        case "--node-id-bits" if i + 1 < args.length => nodeIdBits = args(i + 1).toInt; i += 2
        case "--addr-bits" if i + 1 < args.length => addrBits = args(i + 1).toInt; i += 2
        case "--data-bits" if i + 1 < args.length => dataBits = args(i + 1).toInt; i += 2
        case "--formal-layers" => formalLayers = true; i += 1
        case other => throw IllegalArgumentException(s"Unknown argument: $other")

    if mode == "flit-widths" then
      val p = ChiEParameter(
        nodeIdBits = nodeIdBits,
        addrBits = addrBits,
        dataBits = dataBits,
        lCreditDepth = lCredit,
        pipelineStages = stages
      )
      val out = ujson.Obj(
        "specVersion" -> ChiLinkProtocol.specVersionE,
        "nodeIdBits" -> p.nodeIdBits,
        "txnIdBits" -> p.txnIdBits,
        "addrBits" -> p.addrBits,
        "snpAddrBits" -> p.snpAddrBits,
        "dataBits" -> p.dataBits,
        "beBits" -> p.beBits,
        "tagBits" -> p.tagBits,
        "tuBits" -> p.tuBits,
        "datBeLsb" -> p.datBeLsb,
        "datDataLsb" -> p.datDataLsb,
        "reqFlitBits" -> p.reqFlitBits,
        "snpFlitBits" -> p.snpFlitBits,
        "rspFlitBits" -> p.rspFlitBits,
        "datFlitBits" -> p.datFlitBits,
        "reqFields" -> layoutToJson(ChiEFlitCodec.reqLayout(p)),
        "snpFields" -> layoutToJson(ChiEFlitCodec.snpLayout(p)),
        "rspFields" -> layoutToJson(ChiEFlitCodec.rspLayout(p)),
        "datFields" -> layoutToJson(ChiEFlitCodec.datLayout(p))
      )
      println(ujson.write(out, indent = 2))
      return

    val baseCfg = DitDahA1ChiLinkHarnessConfig(
      nodeIdBits = nodeIdBits,
      rnfAddrBits = addrBits,
      hnfAddrBits = addrBits,
      rnfDataBits = dataBits,
      hnfDataBits = dataBits,
      rnfLCreditDepth = lCredit,
      hnfLCreditDepth = lCredit,
      pipelineStages = stages,
      enableFormalLayers = formalLayers
    )

    val cfg = negativeTest match
      case None => baseCfg
      case Some("data-bits-mismatch") =>
        baseCfg.copy(hnfDataBits = if baseCfg.rnfDataBits == 256 then 128 else 256)
      case Some("addr-bits-mismatch") =>
        baseCfg.copy(hnfAddrBits = if baseCfg.rnfAddrBits == 48 then 44 else 48)
      case Some("duplicate-node-id") =>
        baseCfg.copy(hnfNodeId = baseCfg.rnfNodeId)
      case Some("sam-overlap") =>
        baseCfg.copy(
          samRanges = Vector(
            AddressRange("dram0", BigInt("000080000000", 16), BigInt("000040000000", 16)),
            AddressRange("dram1", BigInt("0000a0000000", 16), BigInt("000040000000", 16))
          )
        )
      case Some("lcredit-mismatch") =>
        baseCfg.copy(hnfLCreditDepth = if baseCfg.rnfLCreditDepth == 6 then 4 else 6)
      case Some("lcredit-zero") =>
        baseCfg.copy(rnfLCreditDepth = 0, hnfLCreditDepth = 0)
      case Some("clock-domain-mismatch") =>
        baseCfg.copy(hnfSeparateClockHz = Some(25000000L))
      case Some(other) =>
        throw IllegalArgumentException(s"Unknown negative test: $other")

    val resolved = DitDahA1ChiLinkHarness.build(cfg).negotiate
    require(
      resolved.pendingConnections.isEmpty,
      s"Unresolved pending connections: ${resolved.pendingConnections.map(_.checks.mkString("; ")).mkString(", ")}"
    )

    val outPath = outputDir.toAbsolutePath.normalize()
    Files.createDirectories(outPath)
    val specJson = ujson.Obj(
      "topModule" -> cfg.moduleName,
      "pipelineStages" -> cfg.pipelineStages,
      "lCreditDepth" -> cfg.rnfLCreditDepth,
      "topology" -> writeJs(resolved.spec),
      "domains" -> Export.domains(resolved),
      "edges" -> ujson.Arr.from(resolved.edges.map(writeJs(_))),
      "generators" -> ujson.Arr.from(resolved.generatorModules.map(writeJs(_)))
    )
    Files.writeString(outPath.resolve("syntheke_spec.json"), ujson.write(specJson, indent = 2) + "\n")

    if mode == "elaborate" then
      val mlirDir = os.Path(outPath.resolve("mlirbc"))
      os.makeDir.all(mlirDir)
      val units = os.dynamicPwd.withValue(mlirDir)(Elaborator.elaborate(Seq(resolved)))
      println(s"Elaborated ${units.size} CHI-E Syntheke unit(s) into $outPath")
    else if mode == "negotiate" then
      println(s"Negotiated ${cfg.moduleName} into ${outPath.resolve("syntheke_spec.json")}")
    else
      throw IllegalArgumentException(s"Unknown mode: $mode")
