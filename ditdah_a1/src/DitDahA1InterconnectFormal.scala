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
  private def packMemoryRequest(parameter: DitDahA1Parameter, m: Referable[MemoryRequest])(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bits], Int) =
    var bits: Referable[Bits] =
      m.cacheOperation.asBits ## m.address.asBits ## m.data.asBits ##
        m.size.asBits ## m.mask.asBits ## m.tag.asBits ##
        m.write.asBits ## m.fetch.asBits ## m.privileged.asBits ##
        m.atomic.asBits ## m.atomicOperation.asBits ## m.scEligible.asBits ##
        m.refillSize.asBits
    var width = 162
    m.pbmt.foreach { p =>
      bits = p.asBits ## bits
      width += 2
    }
    m.debug.foreach { d =>
      bits = d.asBits ## bits
      width += 1
    }
    m.wide.foreach { w =>
      bits = w.asBits ## bits
      width += 1
    }
    (bits, width)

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

  def axiBridge(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1CoherentLinkAxiBridgeIO],
    rdState: Seq[Referable[UInt]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val link = parameter.coherentLinkParameter
    val idBits = parameter.axiIdBits
    val addrBits = parameter.physicalAddressBits
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8

    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(io.link.datOut.ready, "bridge_dat_out_always_ready")
      DitDahA1Formal.assertActive(io.link.rspOut.ready, "bridge_rsp_out_always_ready")
      DitDahA1Formal.assertActive(io.axi.r.ready, "bridge_axi_r_always_ready")

      val arBits = io.axi.ar.bits.id.asBits ## io.axi.ar.bits.addr.asBits ##
        io.axi.ar.bits.len.asBits ## io.axi.ar.bits.size.asBits ##
        io.axi.ar.bits.burst.asBits ## io.axi.ar.bits.cache.asBits ## io.axi.ar.bits.prot.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.axi.ar.valid, io.axi.ar.ready, arBits, idBits + addrBits + 20, "bridge_axi_ar_stable"
      )

      val awBits = io.axi.aw.bits.id.asBits ## io.axi.aw.bits.addr.asBits ##
        io.axi.aw.bits.len.asBits ## io.axi.aw.bits.size.asBits ##
        io.axi.aw.bits.burst.asBits ## io.axi.aw.bits.cache.asBits ## io.axi.aw.bits.prot.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.axi.aw.valid, io.axi.aw.ready, awBits, idBits + addrBits + 20, "bridge_axi_aw_stable"
      )

      val wBits = io.axi.w.bits.data.asBits ## io.axi.w.bits.strb.asBits ## io.axi.w.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.axi.w.valid, io.axi.w.ready, wBits, axiBits + axiBytes + 1, "bridge_axi_w_stable"
      )

      val (rspInBits, rspInW) = packCoherentRsp(link, io.link.rspIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.rspIn.valid, io.link.rspIn.ready, rspInBits, rspInW, "bridge_rsp_in_stable"
      )

      val (datInBits, datInW) = packCoherentDat(link, io.link.datIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.datIn.valid, io.link.datIn.ready, datInBits, datInW, "bridge_dat_in_stable"
      )

    DitDahA1Formal.cover(parameter):
      val prevArStalled = RegInit(false.B)
      prevArStalled := io.axi.ar.valid & !io.axi.ar.ready
      DitDahA1Formal.coverActive(
        prevArStalled & io.axi.ar.valid & io.axi.ar.ready & (io.axi.ar.bits.id =/= 0.U(idBits)),
        "bridge_cover_stalled_nonzero_ar_id"
      )
      DitDahA1Formal.coverActive(
        io.axi.ar.valid & io.axi.aw.valid,
        "bridge_cover_concurrent_ar_aw"
      )

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        rdState.head === 1.U(2),
        io.axi.ar.valid & (io.axi.ar.bits.id === 0.U(idBits)),
        "bridge_live_rd0_reaches_ar"
      )

  def clusterCrossbar(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1ClusterCrossbarIO],
    bypAccept: Referable[Bool],
    bypState: Referable[UInt],
    bypReq: Referable[ClusterBankReq],
    bypFault: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val localHarts = math.min(4, parameter.hartCount)
    val link = parameter.coherentLinkParameter

    DitDahA1Formal.assume(parameter):
      DitDahA1Formal.assumeConst(io.clusterId.asBits, 2, "xbar_assume_cluster_id_const")
      for h <- 0 until localHarts do
        val (iBits, iW) = packMemoryRequest(parameter, io.instruction(h).request.bits)
        DitDahA1Formal.assumeDecoupledStable(
          io.instruction(h).request.valid, io.instruction(h).request.ready, iBits, iW,
          s"xbar_assume_inst_${h}_stable"
        )
        val (dBits, dW) = packMemoryRequest(parameter, io.data(h).request.bits)
        DitDahA1Formal.assumeDecoupledStable(
          io.data(h).request.valid, io.data(h).request.ready, dBits, dW,
          s"xbar_assume_data_${h}_stable"
        )
        io.wideMem.foreach { wp =>
          val wr = wp(h).request.bits
          var wBits: Referable[Bits] =
            wr.address.asBits ## wr.data.asBits ## wr.mask.asBits ##
              wr.tag.asBits ## wr.write.asBits ## wr.privileged.asBits
          var wWidth = 64 + parameter.vectorMemBits + parameter.vectorMemBytes + 10
          wr.pbmt.foreach { p => wBits = p.asBits ## wBits; wWidth += 2 }
          wr.debug.foreach { d => wBits = d.asBits ## wBits; wWidth += 1 }
          DitDahA1Formal.assumeDecoupledStable(
            wp(h).request.valid, wp(h).request.ready, wBits, wWidth,
            s"xbar_assume_wide_${h}_stable"
          )
        }
        for b <- 0 until 4 do
          val pb = io.bankProbe(b)(h).request
          val pBits = pb.bits.address.asBits ## pb.bits.invalidate.asBits
          DitDahA1Formal.assumeDecoupledStable(
            pb.valid, pb.ready, pBits, 65, s"xbar_assume_bank_probe_${b}_${h}_stable"
          )
      for b <- 0 until 4 do
        val (rqBits, rqW) = packCoherentReq(link, io.bankLink(b).req.bits)
        DitDahA1Formal.assumeDecoupledStable(
          io.bankLink(b).req.valid, io.bankLink(b).req.ready, rqBits, rqW,
          s"xbar_assume_bank_link_req_${b}_stable"
        )
        val (rsBits, rsW) = packCoherentRsp(link, io.bankLink(b).rspOut.bits)
        DitDahA1Formal.assumeDecoupledStable(
          io.bankLink(b).rspOut.valid, io.bankLink(b).rspOut.ready, rsBits, rsW,
          s"xbar_assume_bank_link_rsp_${b}_stable"
        )
        val (dtBits, dtW) = packCoherentDat(link, io.bankLink(b).datOut.bits)
        DitDahA1Formal.assumeDecoupledStable(
          io.bankLink(b).datOut.valid, io.bankLink(b).datOut.ready, dtBits, dtW,
          s"xbar_assume_bank_link_dat_${b}_stable"
        )

    DitDahA1Formal.safety(parameter):
      for b <- 0 until 4 do
        val br = io.bankReq(b)
        val (memBits, memW) = packMemoryRequest(parameter, br.bits.mem)
        val payload = br.bits.hartId.asBits ## br.bits.clientKind.asBits ## memBits
        DitDahA1Formal.assertDecoupledStable(
          br.valid, br.ready, payload, 4 + memW, s"xbar_bank_req_${b}_stable"
        )

      for h <- 0 until localHarts do
        val pr = io.probe(h).request
        val pBits = pr.bits.address.asBits ## pr.bits.invalidate.asBits
        DitDahA1Formal.assertDecoupledStable(
          pr.valid, pr.ready, pBits, 65, s"xbar_probe_req_${h}_stable"
        )

      val (lReqBits, lReqW) = packCoherentReq(link, io.link.req.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.req.valid, io.link.req.ready, lReqBits, lReqW, "xbar_link_req_stable"
      )
      val (lRspBits, lRspW) = packCoherentRsp(link, io.link.rspOut.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.rspOut.valid, io.link.rspOut.ready, lRspBits, lRspW, "xbar_link_rsp_out_stable"
      )
      val (lDatBits, lDatW) = packCoherentDat(link, io.link.datOut.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.datOut.valid, io.link.datOut.ready, lDatBits, lDatW, "xbar_link_dat_out_stable"
      )

      val prevBypAccept = RegInit(false.B)
      prevBypAccept := bypAccept
      val bm = bypReq.mem
      val pbmt = bm.pbmt.getOrElse(0.U(2))
      val inClint = DitDahA1Memory.localInterruptWindow(parameter, bm.address)
      val inDebug = DitDahA1Memory.debugWindow(parameter, bm.address, 0.U(3))
      val faulted = bypFault & (bypState === 4.U(3))

      DitDahA1Formal.assertActive(
        !(prevBypAccept & inClint & (pbmt === 3.U(2))) | faulted,
        "xbar_byp_clint_reject_pbmt3"
      )
      val badClintCmo = (bm.cacheOperation === 3.U(2)) &
        (bm.write | bm.fetch | (bm.mask =/= 0.U(8)) | (bm.address.asBits.bits(5, 0) =/= 0.B(6)))
      DitDahA1Formal.assertActive(
        !(prevBypAccept & inClint & badClintCmo) | faulted,
        "xbar_byp_clint_reject_bad_cmo"
      )
      val badDebug = (pbmt === 3.U(2)) | (bm.cacheOperation =/= 0.U(2)) |
        ((bm.size === 3.U(3)) & !DitDahA1Memory.debugWindow(parameter, bm.address, 3.U(3)))
      DitDahA1Formal.assertActive(
        !(prevBypAccept & inDebug & badDebug) | faulted,
        "xbar_byp_debug_reject_illegal"
      )

    DitDahA1Formal.cover(parameter):
      val prevBypAccept = RegInit(false.B)
      prevBypAccept := bypAccept
      val bm = bypReq.mem
      val pbmt = bm.pbmt.getOrElse(0.U(2))
      val inClint = DitDahA1Memory.localInterruptWindow(parameter, bm.address)
      val inDebug = DitDahA1Memory.debugWindow(parameter, bm.address, 0.U(3))
      DitDahA1Formal.coverActive(
        prevBypAccept & inClint & (pbmt === 3.U(2)) & bypFault,
        "xbar_cover_clint_pbmt3_fault"
      )
      DitDahA1Formal.coverActive(
        prevBypAccept & inDebug & (pbmt === 3.U(2)) & bypFault,
        "xbar_cover_debug_pbmt3_fault"
      )
      DitDahA1Formal.coverActive(
        prevBypAccept & inClint & (pbmt === 0.U(2)) & !bypFault & (bypState === 1.U(3)),
        "xbar_cover_clint_valid_accept"
      )
      DitDahA1Formal.coverActive(
        prevBypAccept & inDebug & (pbmt === 0.U(2)) & !bypFault & (bypState === 1.U(3)),
        "xbar_cover_debug_valid_accept"
      )

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        bypState === 1.U(3),
        bypState === 4.U(3),
        "xbar_live_bypass_reaches_resp"
      )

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

  def clusterL2Bank(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1ClusterL2BankIO],
    setBits: Int,
    tagRdEn: Referable[Bool],
    tagWrEn: Referable[Bool],
    metaWrEn: Referable[Bool],
    dataRdEn: Referable[Bool],
    dataRdAllWays: Referable[Bool],
    dataRdWay: Referable[UInt],
    dataWrEn: Referable[Bool],
    dataWrWay: Referable[UInt],
    lkValid: Referable[Bool],
    lkNeedMshr: Referable[Bool],
    lkHitAny: Referable[Bool],
    lkVictimWay: Referable[UInt],
    lkUseWay: Referable[UInt],
    lkReq: Referable[ClusterBankReq],
    mState: Seq[Referable[UInt]],
    mReq: Seq[Referable[ClusterBankReq]],
    mWay: Seq[Referable[UInt]],
    mOwnsWay: Seq[Referable[Bool]],
    mWaitWbRsp: Seq[Referable[Bool]],
    mFault: Seq[Referable[Bool]],
    snpState: Referable[UInt],
    snpHit: Referable[Bool],
    snpWay: Referable[UInt],
    snpReg: Referable[CoherentSnp],
    snpProbeNeed: Referable[Bits],
    rspOutLock: Referable[Bool],
    rspOutLockSnp: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val localHarts = math.min(4, parameter.hartCount)
    val paHi = parameter.physicalAddressBits - 1
    val setHi = setBits + 7

    DitDahA1Formal.assume(parameter):
      DitDahA1Formal.assumeConst(io.bankId.asBits, 2, "l2_assume_bank_id_const")
      DitDahA1Formal.assumeActive(
        io.upReq.bits.mem.address.asBits.bits(7, 6).asUInt === io.bankId,
        "l2_assume_up_req_bank_match"
      )
      DitDahA1Formal.assumeActive(
        io.link.snp.bits.addr.asBits.bits(7, 6).asUInt === io.bankId,
        "l2_assume_snp_bank_match"
      )

    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(io.link.datIn.ready, "l2_dat_in_always_ready")
      DitDahA1Formal.assertActive(io.link.rspIn.ready, "l2_rsp_in_always_ready")
      DitDahA1Formal.assertActive(io.activeMshrs <= 4.U(3), "l2_active_mshrs_bound")

      for w <- 0 until 4 do
        val rEn = dataRdEn & (dataRdAllWays | (dataRdWay === w.U(2)))
        val wEn = dataWrEn & (dataWrWay === w.U(2))
        DitDahA1Formal.assertActive(!(rEn & wEn), s"l2_no_data_ruw_w$w")
      DitDahA1Formal.assertActive(!(tagRdEn & tagWrEn), "l2_no_tag_ruw")
      DitDahA1Formal.assertActive(!(tagRdEn & metaWrEn), "l2_no_meta_ruw")

      val snpSameSet = snpReg.addr.asBits.bits(setHi, 8) === lkReq.mem.address.asBits.bits(setHi, 8)
      val victimCheck = lkValid & lkNeedMshr & !lkHitAny & (snpState =/= 0.U(3)) & snpHit & snpSameSet
      DitDahA1Formal.assertActive(!victimCheck | (lkVictimWay =/= snpWay), "l2_victim_excludes_snp_way")
      DitDahA1Formal.assertActive(!victimCheck | (lkUseWay =/= snpWay), "l2_use_way_excludes_snp_way")

      for i <- 0 until 4; j <- (i + 1) until 4 do
        val both = (mState(i) =/= 0.U(3)) & (mState(j) =/= 0.U(3))
        val diffLine = mReq(i).mem.address.asBits.bits(paHi, 6) =/= mReq(j).mem.address.asBits.bits(paHi, 6)
        val sameSet = mReq(i).mem.address.asBits.bits(setHi, 8) === mReq(j).mem.address.asBits.bits(setHi, 8)
        DitDahA1Formal.assertActive(!both | diffLine, s"l2_mshr_${i}_${j}_diff_line")
        DitDahA1Formal.assertActive(!(both & mOwnsWay(i) & mOwnsWay(j) & sameSet) | (mWay(i) =/= mWay(j)), s"l2_mshr_${i}_${j}_diff_way")

      DitDahA1Formal.assertActive(
        (snpState =/= 3.U(3)) | (snpHit & (snpProbeNeed =/= 0.B(localHarts))),
        "l2_snp_probe_requires_hit"
      )
      val snpMissReply = (snpState === 5.U(3)) & !snpHit
      val anyProbeReq = (0 until localHarts).map[Referable[Bool]](h => io.probe(h).request.valid).reduce(_ | _)
      DitDahA1Formal.assertActive(
        !(snpMissReply & (io.activeMshrs === 0.U(3))) | !anyProbeReq,
        "l2_snp_miss_no_l1_probe"
      )
      DitDahA1Formal.assertActive(!snpMissReply | io.link.rspOut.valid, "l2_snp_miss_emits_rsp")
      val expectedOp = (!rspOutLock | rspOutLockSnp).?(CoherentRspOp.SnpRespI.U(3), CoherentRspOp.CompAck.U(3))
      DitDahA1Formal.assertActive(
        !snpMissReply | (io.link.rspOut.bits.opcode === expectedOp),
        "l2_snp_miss_rsp_opcode"
      )

      for m <- 0 until 4 do
        val wbFaultLatch = RegInit(false.B)
        val faultHold = RegInit(false.B)
        val rspHitsM = io.link.rspIn.valid & (io.link.rspIn.bits.txnId.asBits.bits(1, 0).asUInt === m.U(2))
        wbFaultLatch := (mState(m) === 3.U(3)) & mWaitWbRsp(m) & rspHitsM &
          (mReq(m).mem.cacheOperation === 3.U(2)) & io.link.rspIn.bits.fault
        faultHold := (mState(m) === 3.U(3)) & !mWaitWbRsp(m) & rspHitsM & mFault(m)
        DitDahA1Formal.assertActive(!wbFaultLatch | mFault(m), s"l2_cmo_wb_fault_latched_$m")
        DitDahA1Formal.assertActive(!faultHold | mFault(m), s"l2_cmo_wb_fault_preserved_$m")

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.activeMshrs === 4.U(3), "l2_cover_mlp4")
      DitDahA1Formal.coverActive((snpState === 5.U(3)) & !snpHit & io.link.rspOut.valid, "l2_cover_snp_miss_fast_reply")
      DitDahA1Formal.coverActive(dataRdEn & !dataRdAllWays, "l2_cover_single_way_read")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(snpState === 1.U(3), snpState === 5.U(3), "l2_live_snoop_reaches_reply")

  def clusterRouter(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1ClusterRouterIO]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    def coordX(id: Referable[UInt])(using Block): Referable[Bool] = id.asBits.bit(0) ^ id.asBits.bit(1)
    def coordY(id: Referable[UInt])(using Block): Referable[Bool] = id.asBits.bit(1)

    DitDahA1Formal.assume(parameter):
      val selfX = coordX(io.nodeId)
      DitDahA1Formal.assumeConst(io.nodeId.asBits, 2, "router_assume_node_id_const")
      val xIns = Seq(
        ("req", io.xIn.req.valid, io.xIn.req.bits.dstId),
        ("snp", io.xIn.snp.valid, io.xIn.snp.bits.dstId),
        ("rsp", io.xIn.rsp.valid, io.xIn.rsp.bits.dstId),
        ("dat", io.xIn.dat.valid, io.xIn.dat.bits.dstId)
      )
      for (name, v, dst) <- xIns do
        DitDahA1Formal.assumeActive(!v | (coordX(dst) === selfX), s"router_assume_xin_${name}_x_match")
      val yIns = Seq(
        ("req", io.yIn.req.valid, io.yIn.req.bits.dstId),
        ("snp", io.yIn.snp.valid, io.yIn.snp.bits.dstId),
        ("rsp", io.yIn.rsp.valid, io.yIn.rsp.bits.dstId),
        ("dat", io.yIn.dat.valid, io.yIn.dat.bits.dstId)
      )
      for (name, v, dst) <- yIns do
        DitDahA1Formal.assumeActive(!v | (dst.asBits.bits(1, 0).asUInt === io.nodeId), s"router_assume_yin_${name}_node_match")

    DitDahA1Formal.safety(parameter):
      val selfX = coordX(io.nodeId)
      val selfY = coordY(io.nodeId)
      val xOuts = Seq(
        ("req", io.xOut.req.valid, io.xOut.req.bits.dstId),
        ("snp", io.xOut.snp.valid, io.xOut.snp.bits.dstId),
        ("rsp", io.xOut.rsp.valid, io.xOut.rsp.bits.dstId),
        ("dat", io.xOut.dat.valid, io.xOut.dat.bits.dstId)
      )
      for (name, v, dst) <- xOuts do
        DitDahA1Formal.assertActive(!v | (coordX(dst) =/= selfX), s"router_xout_${name}_xy_order")
      val yOuts = Seq(
        ("req", io.yOut.req.valid, io.yOut.req.bits.dstId),
        ("snp", io.yOut.snp.valid, io.yOut.snp.bits.dstId),
        ("rsp", io.yOut.rsp.valid, io.yOut.rsp.bits.dstId),
        ("dat", io.yOut.dat.valid, io.yOut.dat.bits.dstId)
      )
      for (name, v, dst) <- yOuts do
        DitDahA1Formal.assertActive(
          !v | ((coordX(dst) === selfX) & (coordY(dst) =/= selfY)),
          s"router_yout_${name}_xy_order"
        )
      DitDahA1Formal.assertActive(
        !io.hn.req.valid | (io.hn.req.bits.dstId.asBits.bits(1, 0).asUInt === io.nodeId),
        "router_hn_req_local"
      )
      DitDahA1Formal.assertActive(
        !io.rn.snp.valid | (io.rn.snp.bits.dstId.asBits.bits(1, 0).asUInt === io.nodeId),
        "router_rn_snp_local"
      )
      DitDahA1Formal.assertActive(
        !io.hn.rspOut.valid | ((io.hn.rspOut.bits.dstId.asBits.bits(1, 0).asUInt === io.nodeId) & io.hn.rspOut.bits.dstId.asBits.bit(2)),
        "router_hn_rsp_local"
      )
      DitDahA1Formal.assertActive(
        !io.rn.rspIn.valid | ((io.rn.rspIn.bits.dstId.asBits.bits(1, 0).asUInt === io.nodeId) & !io.rn.rspIn.bits.dstId.asBits.bit(2)),
        "router_rn_rsp_local"
      )
      DitDahA1Formal.assertActive(
        !io.hn.datOut.valid | ((io.hn.datOut.bits.dstId.asBits.bits(1, 0).asUInt === io.nodeId) & io.hn.datOut.bits.dstId.asBits.bit(2)),
        "router_hn_dat_local"
      )
      DitDahA1Formal.assertActive(
        !io.rn.datIn.valid | ((io.rn.datIn.bits.dstId.asBits.bits(1, 0).asUInt === io.nodeId) & !io.rn.datIn.bits.dstId.asBits.bit(2)),
        "router_rn_dat_local"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.xOut.req.valid & io.yOut.snp.valid, "router_cover_xy_concurrent")
      DitDahA1Formal.coverActive(io.rn.datIn.valid & !io.rn.datIn.bits.dstId.asBits.bit(2), "router_cover_local_c2c_dat")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        io.xOut.req.valid,
        io.xOut.req.valid & io.xOut.req.ready,
        "router_live_xout_req"
      )

  def homeNode(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1HomeNodeIO],
    mState: Seq[Referable[UInt]],
    mReq: Seq[Referable[CoherentReq]],
    mUncached: Seq[Referable[Bool]],
    mHasOwner: Seq[Referable[Bool]],
    mOwner: Seq[Referable[UInt]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val lp = parameter.coherentLinkParameter
    val paHi = parameter.physicalAddressBits - 1

    DitDahA1Formal.assume(parameter):
      DitDahA1Formal.assumeConst(io.hnId.asBits, 2, "hn_assume_id_const")

    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(io.rn.datOut.ready, "hn_rn_dat_out_always_ready")
      DitDahA1Formal.assertActive(io.rn.rspOut.ready, "hn_rn_rsp_out_always_ready")
      DitDahA1Formal.assertActive(io.mem.datIn.ready, "hn_mem_dat_in_always_ready")
      DitDahA1Formal.assertActive(io.mem.rspIn.ready, "hn_mem_rsp_in_always_ready")
      DitDahA1Formal.assertActive(io.activeMshrs <= 4.U(3), "hn_active_mshrs_bound")

      for i <- 0 until 4; j <- (i + 1) until 4 do
        val both = (mState(i) =/= 0.U(4)) & (mState(j) =/= 0.U(4))
        DitDahA1Formal.assertActive(!both | (mReq(i).txnId =/= mReq(j).txnId), s"hn_mshr_${i}_${j}_diff_txn")
        val bothCacheable = both & !mUncached(i) & !mUncached(j)
        val diffLine = mReq(i).addr.asBits.bits(paHi, 6) =/= mReq(j).addr.asBits.bits(paHi, 6)
        DitDahA1Formal.assertActive(!bothCacheable | diffLine, s"hn_mshr_${i}_${j}_diff_line")

      for m <- 0 until 4 do
        val cleanUniqueComp = (mState(m) === 6.U(4)) & (mReq(m).opcode === CoherentReqOp.CleanUnique.U(4))
        val peerOwns = mHasOwner(m) & (mOwner(m) =/= mReq(m).srcId.asBits.bits(1, 0).asUInt)
        DitDahA1Formal.assertActive(!cleanUniqueComp | !peerOwns, s"hn_clean_unique_no_peer_owner_$m")

      val snpKey = io.rn.snp.bits.addr.asBits ## io.rn.snp.bits.dstId.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.rn.snp.valid, io.rn.snp.ready, snpKey, 64 + lp.nodeIdBits, "hn_rn_snp_stable"
      )
      val rspKey = io.rn.rspIn.bits.opcode.asBits ## io.rn.rspIn.bits.txnId.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.rn.rspIn.valid, io.rn.rspIn.ready, rspKey, 3 + lp.txnIdBits, "hn_rn_rsp_in_stable"
      )
      val memReqKey = io.mem.req.bits.opcode.asBits ## io.mem.req.bits.addr.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.mem.req.valid, io.mem.req.ready, memReqKey, 4 + 64, "hn_mem_req_stable"
      )
      val rnDatKey = io.rn.datIn.bits.beat.asBits ## io.rn.datIn.bits.txnId.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.rn.datIn.valid, io.rn.datIn.ready, rnDatKey, lp.beatBits + lp.txnIdBits, "hn_rn_dat_in_stable"
      )
      val memDatKey = io.mem.datOut.bits.beat.asBits ## io.mem.datOut.bits.srcId.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.mem.datOut.valid, io.mem.datOut.ready, memDatKey, lp.beatBits + lp.nodeIdBits, "hn_mem_dat_out_stable"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.activeMshrs === 4.U(3), "hn_cover_mlp4")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        mState.head =/= 0.U(4),
        mState.head === 0.U(4),
        "hn_live_mshr0_retires"
      )
