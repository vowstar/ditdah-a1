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
    rdState: Seq[Referable[UInt]],
    rdReq: Seq[Referable[CoherentReq]],
    wrState: Referable[UInt],
    wrReq: Referable[CoherentReq],
    wrIsClint: Referable[Bool],
    mmioState: Option[Referable[UInt]],
    mmioReq: Option[Referable[CoherentReq]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val link = parameter.coherentLinkParameter
    val idBits = parameter.axiIdBits
    val addrBits = parameter.physicalAddressBits
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8

    if parameter.enableSplitMmioAxi then
      DitDahA1Formal.assume(parameter):
        val r = io.link.req.bits
        val pad = 64 - addrBits
        val rPhys = if pad > 0 then (0.B(pad) ## r.addr.asBits.bits(addrBits - 1, 0)).asUInt else r.addr
        val rLine = (rPhys.asBits.bits(63, 6) ## 0.B(6)).asUInt
        val isLineOp = (r.opcode === CoherentReqOp.ReadShared.U(4)) |
          (r.opcode === CoherentReqOp.ReadUnique.U(4)) |
          (r.opcode === CoherentReqOp.WriteBackFull.U(4))
        DitDahA1Formal.assumeActive(
          !io.link.req.valid | !isLineOp | (!DitDahA1Memory.physicalDevice(parameter, rPhys) & !DitDahA1Memory.physicalDevice(parameter, rLine)),
          "bridge_assume_line_ops_non_device"
        )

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

      io.mmioAxi.foreach { mm =>
        val axiLineBeats = 64 / axiBytes
        val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
        val mmArBits = mm.ar.bits.id.asBits ## mm.ar.bits.addr.asBits ##
          mm.ar.bits.len.asBits ## mm.ar.bits.size.asBits ##
          mm.ar.bits.burst.asBits ## mm.ar.bits.cache.asBits ## mm.ar.bits.prot.asBits
        DitDahA1Formal.assertDecoupledStable(
          mm.ar.valid, mm.ar.ready, mmArBits, idBits + addrBits + 20, "bridge_mmio_ar_stable"
        )
        val mmAwBits = mm.aw.bits.id.asBits ## mm.aw.bits.addr.asBits ##
          mm.aw.bits.len.asBits ## mm.aw.bits.size.asBits ##
          mm.aw.bits.burst.asBits ## mm.aw.bits.cache.asBits ## mm.aw.bits.prot.asBits
        DitDahA1Formal.assertDecoupledStable(
          mm.aw.valid, mm.aw.ready, mmAwBits, idBits + addrBits + 20, "bridge_mmio_aw_stable"
        )
        val mmWBits = mm.w.bits.data.asBits ## mm.w.bits.strb.asBits ## mm.w.bits.last.asBits
        DitDahA1Formal.assertDecoupledStable(
          mm.w.valid, mm.w.ready, mmWBits, axiBits + axiBytes + 1, "bridge_mmio_w_stable"
        )
        // Strict physical device-region exclusivity:
        //   io.axi carries ONLY non-device memory (RAM/ROM, never physical device regions);
        //   mmioAxi carries ONLY physical device-region single-beat uncached traffic.
        val pad = 64 - addrBits
        def addr64(a: Referable[UInt])(using Block): Referable[UInt] =
          if pad > 0 then (0.B(pad) ## a.asBits).asUInt else a
        DitDahA1Formal.assertActive(
          !io.axi.ar.valid | !DitDahA1Memory.physicalDevice(parameter, addr64(io.axi.ar.bits.addr)),
          "bridge_split_axi_ar_no_device"
        )
        DitDahA1Formal.assertActive(
          !io.axi.aw.valid | !DitDahA1Memory.physicalDevice(parameter, addr64(io.axi.aw.bits.addr)),
          "bridge_split_axi_aw_no_device"
        )
        DitDahA1Formal.assertActive(
          !mm.ar.valid | (DitDahA1Memory.physicalDevice(parameter, addr64(mm.ar.bits.addr)) &
            (mm.ar.bits.len === 0.U(8)) & (mm.ar.bits.cache === 0.U(4))),
          "bridge_split_mmio_ar_device_only"
        )
        DitDahA1Formal.assertActive(
          !mm.aw.valid | (DitDahA1Memory.physicalDevice(parameter, addr64(mm.aw.bits.addr)) &
            (mm.aw.bits.len === 0.U(8)) & (mm.aw.bits.cache === 0.U(4))),
          "bridge_split_mmio_aw_device_only"
        )
        // Inductive invariants for active mem/mmio slots
        for s <- rdState.indices do
          val rdAddr = addr64(rdReq(s).addr.asBits.bits(addrBits - 1, 0).asUInt)
          val rdLine = (rdAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
          val rdIsLine = rdReq(s).opcode =/= CoherentReqOp.ReadNoSnp.U(4)
          DitDahA1Formal.assertActive(
            !(rdState(s) === 1.U(2)) | !DitDahA1Memory.physicalDevice(parameter, rdIsLine.?(rdLine, rdAddr)),
            s"bridge_split_rd${s}_non_device"
          )
        val wrAddr = addr64(wrReq.addr.asBits.bits(addrBits - 1, 0).asUInt)
        val wrLine = (wrAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
        val wrIsLine = wrReq.opcode === CoherentReqOp.WriteBackFull.U(4)
        DitDahA1Formal.assertActive(
          !(wrState === 1.U(3)) |
            wrIsClint |
            DitDahA1Memory.debugWindow(parameter, wrAddr, 0.U(3)) |
            !DitDahA1Memory.physicalDevice(parameter, wrIsLine.?(wrLine, wrAddr)),
          "bridge_split_wr1_non_device"
        )
        DitDahA1Formal.assertActive(
          !(wrState === 2.U(3)) | !DitDahA1Memory.physicalDevice(parameter, wrIsLine.?(wrLine, wrAddr)),
          "bridge_split_wr2_non_device"
        )
        mmioState.foreach { ms =>
          val mAddr = addr64(mmioReq.get.addr.asBits.bits(addrBits - 1, 0).asUInt)
          DitDahA1Formal.assertActive(
            !((ms === 1.U(3)) | (ms === 2.U(3)) | (ms === 4.U(3))) |
              DitDahA1Memory.physicalDevice(parameter, mAddr),
            "bridge_split_mmio_slot_device"
          )
        }
      }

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
      io.mmioAxi.foreach { mm =>
        DitDahA1Formal.coverActive(
          mm.ar.valid & !mm.ar.ready & io.axi.ar.valid & io.axi.ar.ready,
          "bridge_cover_mmio_stalled_mem_progress"
        )
      }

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
        val diffSrcOrTxn = (mReq(i).srcId =/= mReq(j).srcId) | (mReq(i).txnId =/= mReq(j).txnId)
        DitDahA1Formal.assertActive(!both | diffSrcOrTxn, s"hn_mshr_${i}_${j}_diff_src_txn")
        val bothSnp = ((mState(i) === 2.U(4)) | (mState(i) === 3.U(4))) &
          ((mState(j) === 2.U(4)) | (mState(j) === 3.U(4)))
        DitDahA1Formal.assertActive(!bothSnp | (mReq(i).txnId =/= mReq(j).txnId), s"hn_mshr_${i}_${j}_diff_snp_txn")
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

  def writeCombiner(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1WriteCombinerIO],
    state: Referable[UInt],
    bufValid: Referable[Bool],
    flushBeat: Referable[UInt],
    flushAwDone: Referable[Bool],
    flushWDone: Referable[Bool],
    passAwDone: Referable[Bool],
    passWDone: Referable[Bool],
    passWaitB: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val idBits = parameter.axiIdBits
    val addrBits = parameter.physicalAddressBits
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val axiLineBeats = 64 / axiBytes

    DitDahA1Formal.assume(parameter):
      val up = io.upstream
      val down = io.downstream
      val upArBits = up.ar.bits.id.asBits ## up.ar.bits.addr.asBits ##
        up.ar.bits.len.asBits ## up.ar.bits.size.asBits
      DitDahA1Formal.assumeDecoupledStable(
        up.ar.valid, up.ar.ready, upArBits, idBits + addrBits + 11, "wc_assume_up_ar_stable"
      )
      val upWBits = up.w.bits.data.asBits ## up.w.bits.strb.asBits ## up.w.bits.last.asBits
      DitDahA1Formal.assumeDecoupledStable(
        up.w.valid, up.w.ready, upWBits, axiBits + axiBytes + 1, "wc_assume_up_w_stable"
      )
      val downBBits = down.b.bits.id.asBits ## down.b.bits.resp.asBits
      DitDahA1Formal.assumeDecoupledStable(
        down.b.valid, down.b.ready, downBBits, idBits + 2, "wc_assume_down_b_stable"
      )

    DitDahA1Formal.safety(parameter):
      val down = io.downstream
      val up = io.upstream
      val awBits = down.aw.bits.id.asBits ## down.aw.bits.addr.asBits ##
        down.aw.bits.len.asBits ## down.aw.bits.size.asBits ##
        down.aw.bits.burst.asBits ## down.aw.bits.lock.asBits ## down.aw.bits.cache.asBits
      DitDahA1Formal.assertDecoupledStable(
        down.aw.valid, down.aw.ready, awBits, idBits + addrBits + 18, "wc_down_aw_stable"
      )
      val wBits = down.w.bits.data.asBits ## down.w.bits.strb.asBits ## down.w.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        down.w.valid, down.w.ready, wBits, axiBits + axiBytes + 1, "wc_down_w_stable"
      )
      val arBits = down.ar.bits.id.asBits ## down.ar.bits.addr.asBits ##
        down.ar.bits.len.asBits ## down.ar.bits.size.asBits
      DitDahA1Formal.assertDecoupledStable(
        down.ar.valid, down.ar.ready, arBits, idBits + addrBits + 11, "wc_down_ar_stable"
      )
      val bBits = up.b.bits.id.asBits ## up.b.bits.resp.asBits
      DitDahA1Formal.assertDecoupledStable(
        up.b.valid, up.b.ready, bBits, idBits + 2, "wc_up_b_stable"
      )
      // Strict RAW coherence: downstream AR never fires while write-combining buffer is dirty
      DitDahA1Formal.assertActive(!(down.ar.valid & bufValid), "wc_no_ar_while_buf_dirty")
      // Flush emits exact 64B cache-line INCR burst with matching WLAST
      val isFlushing = state === 2.U(3)
      DitDahA1Formal.assertActive(
        !(isFlushing & down.aw.valid) | ((down.aw.bits.len === (axiLineBeats - 1).U(8)) &
          (down.aw.bits.size === axiSizeLog.U(3)) &
          (down.aw.bits.addr.asBits.bits(5, 0) === 0.B(6)) &
          (down.aw.bits.burst === 1.U(2)) & !down.aw.bits.lock),
        "wc_flush_exact_64b_burst"
      )
      DitDahA1Formal.assertActive(
        !(isFlushing & down.w.valid) | (down.w.bits.last === (flushBeat === (axiLineBeats - 1).U(4))),
        "wc_flush_wlast_exact"
      )
      DitDahA1Formal.assertActive(flushBeat < axiLineBeats.U(4), "wc_flush_beat_in_range")
      DitDahA1Formal.assertActive(state <= 6.U(3), "wc_state_in_range")
      DitDahA1Formal.assertActive(!(isFlushing & flushAwDone & flushWDone), "wc_flush_not_both_done")
      DitDahA1Formal.assertActive(!((state === 4.U(3)) & passWaitB & (!passAwDone | !passWDone)), "wc_pass_waitb_valid")
      DitDahA1Formal.assertActive(!((state === 2.U(3)) & !bufValid), "wc_flush_implies_buf_valid")
      DitDahA1Formal.assertActive(!(((state === 1.U(3)) | (state === 3.U(3)) | (state === 6.U(3))) & !bufValid), "wc_comb_states_imply_buf_valid")
      DitDahA1Formal.assertActive(!((state === 4.U(3)) & bufValid), "wc_pass_wr_implies_buf_clean")

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(
        (state === 2.U(3)) & io.downstream.aw.valid & io.downstream.aw.ready,
        "wc_cover_flush_64b_burst"
      )
      DitDahA1Formal.coverActive(
        (state === 1.U(3)) & io.upstream.b.valid & io.upstream.b.ready,
        "wc_cover_coalesced_ack"
      )

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        state === 2.U(3),
        state === 0.U(3),
        "wc_live_flush_returns_idle"
      )

  def dmaBridge(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1DmaCoherenceBridgeIO],
    state: Referable[UInt],
    curLineAddr: Referable[UInt]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val lp = parameter.coherentLinkParameter
    val idBits = parameter.axiIdBits
    val axiBits = parameter.axiDataBits

    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(curLineAddr.asBits.bits(5, 0) === 0.B(6), "dma_cur_line_aligned")
      DitDahA1Formal.assertActive(io.link.datIn.ready, "dma_dat_in_always_ready")
      DitDahA1Formal.assertActive(io.link.rspIn.ready, "dma_rsp_in_always_ready")
      DitDahA1Formal.assertActive(io.link.snp.ready, "dma_snp_always_ready")
      val (reqBits, reqW) = packCoherentReq(lp, io.link.req.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.req.valid, io.link.req.ready, reqBits, reqW, "dma_link_req_stable"
      )
      val (datBits, datW) = packCoherentDat(lp, io.link.datOut.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.datOut.valid, io.link.datOut.ready, datBits, datW, "dma_link_dat_out_stable"
      )
      val rBits = io.dmaAxi.r.bits.id.asBits ## io.dmaAxi.r.bits.resp.asBits ##
        io.dmaAxi.r.bits.last.asBits ## io.dmaAxi.r.bits.data.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.dmaAxi.r.valid, io.dmaAxi.r.ready, rBits, idBits + 3 + axiBits, "dma_axi_r_stable"
      )
      val bBits = io.dmaAxi.b.bits.id.asBits ## io.dmaAxi.b.bits.resp.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.dmaAxi.b.valid, io.dmaAxi.b.ready, bBits, idBits + 2, "dma_axi_b_stable"
      )
      // Coherent DMA always identifies as non-caching nodeId=8 and emits 64B-aligned ReadShared or WriteUnique
      DitDahA1Formal.assertActive(
        !io.link.req.valid | (io.link.req.bits.srcId === 8.U(lp.nodeIdBits)),
        "dma_req_src_id_is_8"
      )
      DitDahA1Formal.assertActive(
        !io.link.req.valid | ((io.link.req.bits.addr.asBits.bits(5, 0) === 0.B(6)) &
          ((io.link.req.bits.opcode === CoherentReqOp.ReadShared.U(4)) |
            (io.link.req.bits.opcode === CoherentReqOp.WriteUnique.U(4)))),
        "dma_req_aligned_and_legal_op"
      )
      DitDahA1Formal.assertActive(state <= 8.U(4), "dma_state_in_range")

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(
        io.link.req.valid & (io.link.req.bits.opcode === CoherentReqOp.ReadShared.U(4)),
        "dma_cover_coherent_read"
      )
      DitDahA1Formal.coverActive(
        io.link.req.valid & (io.link.req.bits.opcode === CoherentReqOp.WriteUnique.U(4)),
        "dma_cover_coherent_write"
      )
      DitDahA1Formal.coverActive(
        io.dmaAxi.b.valid & (io.dmaAxi.b.bits.resp === 2.U(2)),
        "dma_cover_pma_slverr"
      )

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        state =/= 0.U(4),
        state === 0.U(4),
        "dma_live_returns_idle"
      )

  def sharedCache(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1SharedCacheIO],
    valid: Referable[Bits]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val capacityBits = Integer.numberOfTrailingZeros(parameter.l2CacheBytes)
    val beatBits = Integer.numberOfTrailingZeros(parameter.axiDataBits / 8)
    val rows = parameter.l2CacheBytes / (parameter.axiDataBits / 8)
    val sectors = 64 / (parameter.axiDataBits / 8)
    val idBits = parameter.axiIdBits
    val addrBits = parameter.physicalAddressBits
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8

    DitDahA1Formal.assume(parameter):
      val up = io.upstream
      val upArBits = up.ar.bits.id.asBits ## up.ar.bits.addr.asBits ##
        up.ar.bits.len.asBits ## up.ar.bits.size.asBits
      DitDahA1Formal.assumeDecoupledStable(
        up.ar.valid, up.ar.ready, upArBits, idBits + addrBits + 11, "sc_assume_up_ar_stable"
      )
      val upAwBits = up.aw.bits.id.asBits ## up.aw.bits.addr.asBits ##
        up.aw.bits.len.asBits ## up.aw.bits.size.asBits
      DitDahA1Formal.assumeDecoupledStable(
        up.aw.valid, up.aw.ready, upAwBits, idBits + addrBits + 11, "sc_assume_up_aw_stable"
      )
      val upWBits = up.w.bits.data.asBits ## up.w.bits.strb.asBits ## up.w.bits.last.asBits
      DitDahA1Formal.assumeDecoupledStable(
        up.w.valid, up.w.ready, upWBits, axiBits + axiBytes + 1, "sc_assume_up_w_stable"
      )

    DitDahA1Formal.safety(parameter):
      // Verify 64B aligned INCR burst write never clears an unrelated L2 set!
      val prevValid = RegInit(0.B(rows))
      val prevBurstWr = RegInit(false.B)
      val prevWrSet = RegInit(0.U(capacityBits - 6))
      val upAwFire = io.upstream.aw.valid & io.upstream.aw.ready
      val is64bBurstWr = upAwFire & (io.upstream.aw.bits.burst === 1.U(2)) &
        (io.upstream.aw.bits.size === beatBits.U(3)) &
        (io.upstream.aw.bits.len === (sectors - 1).U(8)) &
        (io.upstream.aw.bits.addr.asBits.bits(5, 0) === 0.B(6))
      prevValid := valid
      prevBurstWr := is64bBurstWr
      prevWrSet := io.upstream.aw.bits.addr.asBits.bits(capacityBits - 1, 6).asUInt
      val wrShift = if beatBits == 6 then prevWrSet else (prevWrSet.asBits ## 0.B(6 - beatBits)).asUInt
      val wrLineMask = (((1 << sectors) - 1).U(rows) << wrShift).asBits.bits(rows - 1, 0)
      val clearedOutside = (prevValid & ~valid) & ~wrLineMask
      DitDahA1Formal.assertActive(
        !prevBurstWr | (clearedOutside === 0.B(rows)),
        "sc_64b_burst_write_no_full_l2_flush"
      )
      val arBits = io.downstream.ar.bits.id.asBits ## io.downstream.ar.bits.addr.asBits ##
        io.downstream.ar.bits.len.asBits ## io.downstream.ar.bits.size.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.downstream.ar.valid, io.downstream.ar.ready, arBits, idBits + addrBits + 11, "sc_down_ar_stable"
      )
      val awBits = io.downstream.aw.bits.id.asBits ## io.downstream.aw.bits.addr.asBits ##
        io.downstream.aw.bits.len.asBits ## io.downstream.aw.bits.size.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.downstream.aw.valid, io.downstream.aw.ready, awBits, idBits + addrBits + 11, "sc_down_aw_stable"
      )
      val wBits = io.downstream.w.bits.data.asBits ## io.downstream.w.bits.strb.asBits ## io.downstream.w.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.downstream.w.valid, io.downstream.w.ready, wBits, axiBits + axiBytes + 1, "sc_down_w_stable"
      )

    DitDahA1Formal.cover(parameter):
      val upAwFire = io.upstream.aw.valid & io.upstream.aw.ready
      DitDahA1Formal.coverActive(
        upAwFire & (io.upstream.aw.bits.len === (sectors - 1).U(8)) & (valid =/= 0.B(rows)),
        "sc_cover_64b_burst_write_with_valid_l2"
      )

  def singleClusterDmaCoord(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1SingleClusterDmaCoordIO],
    state: Referable[UInt],
    dmaReq: Referable[CoherentReq],
    dmaPort: Referable[UInt],
    portReqLock: Seq[Referable[Bool]],
    portReqLockDma: Seq[Referable[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val lp = parameter.coherentLinkParameter
    val nPorts = parameter.axiMemPorts
    val portBits = math.max(1, Integer.numberOfTrailingZeros(nPorts))
    val paHi = parameter.physicalAddressBits - 1

    DitDahA1Formal.assume(parameter):
      for p <- 0 until nPorts do
        val cl = io.clusterLinks(p)
        val (clReqBits, clReqW) = packCoherentReq(lp, cl.req.bits)
        DitDahA1Formal.assumeDecoupledStable(
          cl.req.valid, cl.req.ready, clReqBits, clReqW, s"scdma_assume_p${p}_cl_req_stable"
        )
        val (clDatBits, clDatW) = packCoherentDat(lp, cl.datOut.bits)
        DitDahA1Formal.assumeDecoupledStable(
          cl.datOut.valid, cl.datOut.ready, clDatBits, clDatW, s"scdma_assume_p${p}_cl_dat_stable"
        )

    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(state <= 10.U(4), "scdma_state_in_range")
      val (dmaDatBits, dmaDatW) = packCoherentDat(lp, io.dmaLink.datIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.dmaLink.datIn.valid, io.dmaLink.datIn.ready, dmaDatBits, dmaDatW, "scdma_dma_dat_in_stable"
      )
      val (dmaRspBits, dmaRspW) = packCoherentRsp(lp, io.dmaLink.rspIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.dmaLink.rspIn.valid, io.dmaLink.rspIn.ready, dmaRspBits, dmaRspW, "scdma_dma_rsp_in_stable"
      )
      for p <- 0 until nPorts do
        val cl = io.clusterLinks(p)
        val mm = io.memLinks(p)
        DitDahA1Formal.assertActive(cl.rspOut.ready, s"scdma_p${p}_cl_rsp_out_ready")
        val (mReqBits, mReqW) = packCoherentReq(lp, mm.req.bits)
        DitDahA1Formal.assertDecoupledStable(
          mm.req.valid, mm.req.ready, mReqBits, mReqW, s"scdma_p${p}_mem_req_stable"
        )
        val (mDatBits, mDatW) = packCoherentDat(lp, mm.datOut.bits)
        DitDahA1Formal.assertDecoupledStable(
          mm.datOut.valid, mm.datOut.ready, mDatBits, mDatW, s"scdma_p${p}_mem_dat_out_stable"
        )
        val snpKey = cl.snp.bits.addr.asBits ## cl.snp.bits.invalidate.asBits
        DitDahA1Formal.assertDecoupledStable(
          cl.snp.valid, cl.snp.ready, snpKey, 65, s"scdma_p${p}_cl_snp_stable"
        )
        // Same-line lock: non-WB cluster REQ to active DMA line is never accepted during DMA transaction
        val isTgt = if nPorts == 1 then true.B else dmaPort === p.U(portBits)
        val sameLine = cl.req.bits.addr.asBits.bits(paHi, 6) === dmaReq.addr.asBits.bits(paHi, 6)
        val nonWb = cl.req.bits.opcode =/= CoherentReqOp.WriteBackFull.U(4)
        DitDahA1Formal.assertActive(
          !((state =/= 0.U(4)) & isTgt & sameLine & nonWb & cl.req.valid & cl.req.ready),
          s"scdma_p${p}_no_same_line_race"
        )
        DitDahA1Formal.assertActive(
          !((state =/= 0.U(4)) & isTgt & portReqLock(p) & !portReqLockDma(p) & sameLine & nonWb & cl.req.valid),
          s"scdma_p${p}_no_locked_same_line"
        )
        DitDahA1Formal.assertActive(
          !(portReqLock(p) & !portReqLockDma(p)) | cl.req.valid,
          s"scdma_p${p}_cl_lock_implies_valid"
        )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(state === 2.U(4), "scdma_cover_snoop_cluster")
      DitDahA1Formal.coverActive(state === 6.U(4), "scdma_cover_writeback_dram")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        state =/= 0.U(4),
        state === 0.U(4),
        "scdma_live_returns_idle"
      )
