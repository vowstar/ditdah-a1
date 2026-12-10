// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Whitebox Formal-layer properties for interconnect and coherence modules. */
object DitDahA1InterconnectFormal:
  private def packCoherentReq(link: CoherentLinkParameter, r: Referable[CoherentReq])(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bits], Int) =
    val bits: Referable[Bits] =
      r.opcode.asBits ## r.addr.asBits ## r.txnId.asBits ## r.srcId.asBits ## r.dstId.asBits ##
        r.size.asBits ## r.mask.asBits ## r.data.asBits ## r.atomicOp.asBits ## r.pbmt.asBits ##
        r.fetch.asBits ## r.privileged.asBits ## r.scEligible.asBits ## r.write.asBits ## r.cacheOp.asBits
    (bits, 4 + 64 + link.txnIdBits + 2 * link.nodeIdBits + 3 + 8 + 64 + 5 + 2 + 4 + 2)

  private def packCoherentRsp(link: CoherentLinkParameter, r: Referable[CoherentRsp])(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bits], Int) =
    val bits: Referable[Bits] =
      r.opcode.asBits ## r.txnId.asBits ## r.srcId.asBits ## r.dstId.asBits ##
        r.fault.asBits ## r.exclusiveOk.asBits ## r.dirty.asBits
    (bits, 3 + link.txnIdBits + 2 * link.nodeIdBits + 3)

  private def packCoherentDat(link: CoherentLinkParameter, d: Referable[CoherentDat])(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bits], Int) =
    val bits: Referable[Bits] =
      d.opcode.asBits ## d.txnId.asBits ## d.srcId.asBits ## d.dstId.asBits ##
        d.beat.asBits ## d.last.asBits ## d.data.asBits ## d.mask.asBits ##
        d.dirty.asBits ## d.fault.asBits ## d.exclusiveOk.asBits
    (bits, 3 + link.txnIdBits + 2 * link.nodeIdBits + link.beatBits + 1 + link.dataBits + link.dataBytes + 3)

  def coherentLinkSlice(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1CoherentLinkSliceIO],
    reqState: (Referable[Bool], Referable[Bool], Referable[CoherentReq]),
    snpState: (Referable[Bool], Referable[Bool], Referable[CoherentSnp]),
    datInState: (Referable[Bool], Referable[Bool], Referable[CoherentDat])
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val link = parameter.coherentLinkParameter
    val reqW = 4 + 64 + link.txnIdBits
    val snpW = 3 + 64
    val datW = 1 + link.dataBits

    def reqKey(r: Referable[CoherentReq])(using Block): Referable[Bits] =
      r.opcode.asBits ## r.addr.asBits ## r.txnId.asBits
    def snpKey(s: Referable[CoherentSnp])(using Block): Referable[Bits] =
      s.opcode.asBits ## s.addr.asBits
    def datKey(d: Referable[CoherentDat])(using Block): Referable[Bits] =
      d.last.asBits ## d.data.asBits

    def checkSkidFifo(
      upValid: Referable[Bool],
      upReady: Referable[Bool],
      upKey: Referable[Bits],
      downValid: Referable[Bool],
      downReady: Referable[Bool],
      downKey: Referable[Bits],
      mainValid: Referable[Bool],
      skidValid: Referable[Bool],
      skidKey: Referable[Bits],
      width: Int,
      name: String
    )(using Block): Referable[UInt] =
      DitDahA1Formal.assertDecoupledStable(downValid, downReady, downKey, width, s"slice_${name}_out_stable")
      val cnt = RegInit(0.U(2))
      val q0 = Reg(Bits(width))
      val q1 = Reg(Bits(width))
      val push = upValid & upReady
      val pop = downValid & downReady

      DitDahA1Formal.assertActive(cnt <= 2.U(2), s"slice_${name}_cnt_bound")
      DitDahA1Formal.assertActive(mainValid === (cnt =/= 0.U(2)), s"slice_${name}_main_valid")
      DitDahA1Formal.assertActive(skidValid === (cnt === 2.U(2)), s"slice_${name}_skid_valid")
      DitDahA1Formal.assertActive(downValid === (cnt =/= 0.U(2)), s"slice_${name}_down_valid")
      DitDahA1Formal.assertActive(upReady === (cnt < 2.U(2)), s"slice_${name}_up_ready")
      DitDahA1Formal.assertActive(!downValid | (downKey === q0), s"slice_${name}_head_match")
      DitDahA1Formal.assertActive((cnt =/= 2.U(2)) | (skidKey === q1), s"slice_${name}_skid_match")

      when(push & !pop) {
        when(cnt === 0.U(2)) { q0 := upKey }.otherwise { q1 := upKey }
        cnt := (cnt + 1.U(2)).asBits.bits(1, 0).asUInt
      }
      when(!push & pop) {
        q0 := q1
        cnt := (cnt - 1.U(2)).asBits.bits(1, 0).asUInt
      }
      when(push & pop) {
        when(cnt === 1.U(2)) {
          q0 := upKey
        }.otherwise {
          q0 := q1
          q1 := upKey
        }
      }
      cnt

    DitDahA1Formal.assume(parameter):
      DitDahA1Formal.assumeDecoupledStable(
        io.upstream.req.valid, io.upstream.req.ready, reqKey(io.upstream.req.bits), reqW, "slice_assume_req_stable"
      )
      DitDahA1Formal.assumeDecoupledStable(
        io.downstream.snp.valid, io.downstream.snp.ready, snpKey(io.downstream.snp.bits), snpW, "slice_assume_snp_stable"
      )
      DitDahA1Formal.assumeDecoupledStable(
        io.downstream.datIn.valid, io.downstream.datIn.ready, datKey(io.downstream.datIn.bits), datW, "slice_assume_dat_stable"
      )

    DitDahA1Formal.safety(parameter):
      checkSkidFifo(
        io.upstream.req.valid, io.upstream.req.ready, reqKey(io.upstream.req.bits),
        io.downstream.req.valid, io.downstream.req.ready, reqKey(io.downstream.req.bits),
        reqState._1, reqState._2, reqKey(reqState._3), reqW, "req"
      )
      checkSkidFifo(
        io.downstream.snp.valid, io.downstream.snp.ready, snpKey(io.downstream.snp.bits),
        io.upstream.snp.valid, io.upstream.snp.ready, snpKey(io.upstream.snp.bits),
        snpState._1, snpState._2, snpKey(snpState._3), snpW, "snp"
      )
      checkSkidFifo(
        io.downstream.datIn.valid, io.downstream.datIn.ready, datKey(io.downstream.datIn.bits),
        io.upstream.datIn.valid, io.upstream.datIn.ready, datKey(io.upstream.datIn.bits),
        datInState._1, datInState._2, datKey(datInState._3), datW, "dat"
      )

    DitDahA1Formal.cover(parameter):
      val snpPop = io.upstream.snp.valid & io.upstream.snp.ready
      val datPop = io.upstream.datIn.valid & io.upstream.datIn.ready
      DitDahA1Formal.coverActive(
        reqState._1 & reqState._2 & !io.downstream.req.ready & snpPop & datPop,
        "slice_cover_req_full_snp_dat_flow"
      )

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        io.downstream.req.valid,
        io.downstream.req.valid & io.downstream.req.ready,
        "slice_live_req_drain"
      )

