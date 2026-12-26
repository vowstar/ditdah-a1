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
  private[a1] def packAxiAddress(parameter: AxiParameter, a: Referable[AxiAddress])(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bits], Int) =
    val base = a.id.asBits ## a.addr.asBits ## a.len.asBits ## a.size.asBits ##
      a.burst.asBits ## a.lock.asBits ## a.cache.asBits ## a.prot.asBits ## a.qos.asBits
    a.region match
      case Some(reg) => (base ## reg.asBits, parameter.idBits + parameter.addressBits + 25 + parameter.regionBits)
      case None      => (base, parameter.idBits + parameter.addressBits + 25)

  private def packCoherentReq(link: CoherentLinkParameter, r: Referable[CoherentReq])(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bits], Int) =
    val bits: Referable[Bits] =
      r.opcode.asBits ## r.addr.asBits ## r.txnId.asBits ## r.srcId.asBits ## r.dstId.asBits ##
        r.size.asBits ## r.mask.asBits ## r.data.asBits ## r.atomicOp.asBits ## r.pbmt.asBits ##
        r.fetch.asBits ## r.privileged.asBits ## r.scEligible.asBits ## r.write.asBits ## r.cacheOp.asBits
    (bits, 4 + 64 + link.txnIdBits + 2 * link.nodeIdBits + 3 + 8 + 64 + 5 + 2 + 4 + 2)

  private def packCoherentSnp(link: CoherentLinkParameter, s: Referable[CoherentSnp])(using
    Arena, Context, Block, InstanceContext, sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): (Referable[Bits], Int) =
    val bits: Referable[Bits] =
      s.opcode.asBits ## s.addr.asBits ## s.txnId.asBits ## s.srcId.asBits ##
        s.dstId.asBits ## s.fwdId.asBits ## s.retToSrc.asBits ## s.invalidate.asBits
    (bits, 3 + 64 + link.txnIdBits + 3 * link.nodeIdBits + 2)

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
    wrState: Seq[Referable[UInt]],
    wrReq: Seq[Referable[CoherentReq]],
    wrAwDone: Seq[Referable[Bool]],
    wrWDone: Seq[Referable[Bool]],
    wrFault: Seq[Referable[Bool]],
    awLock: Referable[Bool],
    awLockSlot: Referable[UInt],
    axiWCnt: Referable[UInt],
    axiWFifo: Seq[Referable[UInt]],
    axiWHead: Referable[UInt],
    axiWTail: Referable[UInt],
    locState: Referable[UInt],
    locReq: Referable[CoherentReq],
    locIsClint: Referable[Bool],
    mmioState: Option[Referable[UInt]],
    mmioReq: Option[Referable[CoherentReq]],
    datOutExpectReady: Option[Referable[Bool]] = None,
    wstrbAndEarly: Option[(
      Referable[CoherentReq],
      Referable[Bool],
      Seq[Referable[Bool]],
      Seq[Referable[Bool]],
      Seq[Referable[Bool]],
      Seq[Referable[UInt]],
      Seq[Referable[UInt]]
    )] = None
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val link = parameter.coherentLinkParameter
    val idBits = parameter.axiIdBits
    val addrBits = parameter.physicalAddressBits
    val paHi = addrBits - 1
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val writeSlots = wrState.size
    val wrSlotBits = math.max(1, Integer.numberOfTrailingZeros(writeSlots))

    if parameter.enableSplitMmioAxi then
      DitDahA1Formal.assume(parameter):
        val r = io.link.req.bits
        val pad = 64 - addrBits
        val rPhys = if pad > 0 then (0.B(pad) ## r.addr.asBits.bits(paHi, 0)).asUInt else r.addr
        val rLine = (rPhys.asBits.bits(63, 6) ## 0.B(6)).asUInt
        val isLineOp = (r.opcode === CoherentReqOp.ReadShared.U(4)) |
          (r.opcode === CoherentReqOp.ReadUnique.U(4)) |
          (r.opcode === CoherentReqOp.WriteBackFull.U(4))
        DitDahA1Formal.assumeActive(
          !io.link.req.valid | !isLineOp | (!DitDahA1Memory.physicalDevice(parameter, rPhys) & !DitDahA1Memory.physicalDevice(parameter, rLine)),
          "bridge_assume_line_ops_non_device"
        )

    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(
        io.link.datOut.ready === datOutExpectReady.getOrElse(true.B),
        "bridge_dat_out_ready_matches_capacity"
      )
      DitDahA1Formal.assertActive(io.link.rspOut.ready, "bridge_rsp_out_always_ready")
      DitDahA1Formal.assertActive(io.axi.r.ready, "bridge_axi_r_always_ready")
      DitDahA1Formal.assertActive(io.axi.b.ready, "bridge_axi_b_always_ready")

      val (arBits, arWidth) = packAxiAddress(parameter.axiParameter, io.axi.ar.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.axi.ar.valid, io.axi.ar.ready, arBits, arWidth, "bridge_axi_ar_stable"
      )

      val (awBits, awWidth) = packAxiAddress(parameter.axiParameter, io.axi.aw.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.axi.aw.valid, io.axi.aw.ready, awBits, awWidth, "bridge_axi_aw_stable"
      )

      val wBits = io.axi.w.bits.data.asBits ## io.axi.w.bits.strb.asBits ## io.axi.w.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.axi.w.valid, io.axi.w.ready, wBits, axiBits + axiBytes + 1, "bridge_axi_w_stable"
      )

      wstrbAndEarly.foreach { case (wCurReq, wIsLine, earlyWrValid, earlyWrDone, earlyWrIsCopyBack, earlyWrSrc, earlyWrTxn) =>
        val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
        def legalAxiStrb(sz: Referable[UInt], addr: Referable[UInt])(using Block): Referable[Bits] =
          val lane = addr.asBits.bits(axiSizeLog - 1, 0).asUInt
          val a0 = addr.asBits.bit(0)
          val a10 = addr.asBits.bits(1, 0).asUInt
          val a20 = addr.asBits.bits(2, 0).asUInt
          val szMask = (sz === 0.U(3)).?(1.U(8),
            (sz === 1.U(3)).?(a0.?(1.U(8), 3.U(8)),
              (sz === 2.U(3)).?((15.U(8) >> a10).asBits.bits(7, 0).asUInt,
                (255.U(8) >> a20).asBits.bits(7, 0).asUInt)))
          (szMask << lane).asBits.bits(axiBytes - 1, 0)
        val wAllowedStrb = legalAxiStrb(wCurReq.size, wCurReq.addr)
        DitDahA1Formal.assertActive(
          !(io.axi.w.valid & !wIsLine) | ((io.axi.w.bits.strb.asBits & (wAllowedStrb ^ ((BigInt(1) << axiBytes) - 1).B(axiBytes))) === 0.B(axiBytes)),
          "bridge_axi_wstrb_align"
        )
        io.mmioAxi.foreach { mm =>
          val mmAllowed = legalAxiStrb(mmioReq.get.size, mmioReq.get.addr)
          DitDahA1Formal.assertActive(
            !mm.w.valid | ((mm.w.bits.strb.asBits & (mmAllowed ^ ((BigInt(1) << axiBytes) - 1).B(axiBytes))) === 0.B(axiBytes)),
            "bridge_mmio_wstrb_align"
          )
        }
        // Early write buffer opcode-matching: a WriteNoSnp slot cannot be woken solely by an opcode-mismatched CopyBackWrData entry.
        val prevWr1 = Seq.fill(writeSlots)(RegInit(false.B))
        val prevWrIsWb = Seq.fill(writeSlots)(RegInit(false.B))
        val prevWrDirectHit = Seq.fill(writeSlots)(RegInit(false.B))
        val prevWrEarlyMatch = Seq.fill(writeSlots)(RegInit(false.B))
        val dOp = io.link.datOut.bits.opcode === CoherentDatOp.CopyBackWrData.U(3)
        for w <- 0 until writeSlots do
          val wIsWb = wrReq(w).opcode === CoherentReqOp.WriteBackFull.U(4)
          prevWr1(w) := wrState(w) === 1.U(3)
          prevWrIsWb(w) := wIsWb
          prevWrDirectHit(w) := io.link.datOut.valid & io.link.datOut.ready & io.link.datOut.bits.last &
            (dOp === wIsWb) & (wrReq(w).srcId === io.link.datOut.bits.srcId) & (wrReq(w).txnId === io.link.datOut.bits.txnId)
          prevWrEarlyMatch(w) := earlyWrValid.indices.map(e =>
            earlyWrValid(e) & earlyWrDone(e) & (earlyWrIsCopyBack(e) === wIsWb) &
              (earlyWrSrc(e) === wrReq(w).srcId) & (earlyWrTxn(e) === wrReq(w).txnId)
          ).reduce(_ | _)
          DitDahA1Formal.assertActive(
            !(prevWr1(w) & (wrState(w) === 2.U(3))) | (prevWrDirectHit(w) | prevWrEarlyMatch(w)),
            s"bridge_early_wr_opcode_match_$w"
          )
      }

      val (rspInBits, rspInW) = packCoherentRsp(link, io.link.rspIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.rspIn.valid, io.link.rspIn.ready, rspInBits, rspInW, "bridge_rsp_in_stable"
      )

      val (datInBits, datInW) = packCoherentDat(link, io.link.datIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.link.datIn.valid, io.link.datIn.ready, datInBits, datInW, "bridge_dat_in_stable"
      )

      // Multi-write-slot invariants: state range, same-line serialization, AW/B ID matching
      for w <- 0 until writeSlots do
        DitDahA1Formal.assertActive(wrState(w) <= 4.U(3), s"bridge_wr${w}_state_range")
        DitDahA1Formal.assertActive(
          !((wrState(w) === 1.U(3)) & (wrAwDone(w) | wrWDone(w))),
          s"bridge_wr${w}_state1_not_done"
        )
        DitDahA1Formal.assertActive(
          !((wrState(w) === 2.U(3)) & wrAwDone(w) & wrWDone(w)),
          s"bridge_wr${w}_state2_not_both_done"
        )
      for i <- 0 until writeSlots; j <- (i + 1) until writeSlots do
        val bothWr = (wrState(i) =/= 0.U(3)) & (wrState(j) =/= 0.U(3))
        val diffLine = wrReq(i).addr.asBits.bits(paHi, 6) =/= wrReq(j).addr.asBits.bits(paHi, 6)
        DitDahA1Formal.assertActive(!bothWr | diffLine, s"bridge_wr_${i}_${j}_diff_line")
      for s <- rdState.indices; w <- 0 until writeSlots do
        val bothRw = (rdState(s) =/= 0.U(2)) & (wrState(w) =/= 0.U(3))
        val diffLine = rdReq(s).addr.asBits.bits(paHi, 6) =/= wrReq(w).addr.asBits.bits(paHi, 6)
        DitDahA1Formal.assertActive(!bothRw | diffLine, s"bridge_rd${s}_wr${w}_diff_line")

      DitDahA1Formal.assertActive(
        !io.axi.aw.valid | (io.axi.aw.bits.id <= (writeSlots - 1).U(idBits)),
        "bridge_aw_id_in_range"
      )
      for w <- 0 until writeSlots do
        DitDahA1Formal.assertActive(
          !(io.axi.aw.valid & (io.axi.aw.bits.id === w.U(idBits))) | ((wrState(w) === 2.U(3)) & !wrAwDone(w)),
          s"bridge_aw_id_matches_slot_$w"
        )
      if writeSlots > 1 then
        val axiWExpectedCnt = (0 until writeSlots).map(w =>
          ((wrState(w) === 2.U(3)) & wrAwDone(w) & !wrWDone(w)).?(1.U(wrSlotBits + 1), 0.U(wrSlotBits + 1))
        ).reduce((a, b) => (a + b).asBits.bits(wrSlotBits, 0).asUInt)
        DitDahA1Formal.assertActive(axiWCnt === axiWExpectedCnt, "bridge_wfifo_cnt_exact")
        DitDahA1Formal.assertActive(axiWCnt <= writeSlots.U(wrSlotBits + 1), "bridge_wfifo_cnt_bound")
        val lockValid = (0 until writeSlots).map(w => (awLockSlot === w.U(wrSlotBits)) & (wrState(w) === 2.U(3)) & !wrAwDone(w)).reduce(_ | _)
        DitDahA1Formal.assertActive(!awLock | lockValid, "bridge_aw_lock_implies_valid")
        val expTail = ((0.B(1) ## axiWHead.asBits).asUInt + axiWCnt).asBits.bits(wrSlotBits - 1, 0).asUInt
        DitDahA1Formal.assertActive(axiWTail === expTail, "bridge_wfifo_tail_exact")
        val fifoSlots = (0 until writeSlots).map { off =>
          val ptr = (axiWHead + off.U(wrSlotBits)).asBits.bits(wrSlotBits - 1, 0).asUInt
          val sl = Wire(UInt(wrSlotBits)); sl := axiWFifo(0)
          for i <- 1 until writeSlots do when(ptr === i.U(wrSlotBits)) { sl := axiWFifo(i) }
          sl
        }
        for off <- 0 until writeSlots do
          val inFifo = off.U(wrSlotBits + 1) < axiWCnt
          val slotValid = (0 until writeSlots).map(w =>
            (fifoSlots(off) === w.U(wrSlotBits)) & (wrState(w) === 2.U(3)) & wrAwDone(w) & !wrWDone(w)).reduce(_ | _)
          DitDahA1Formal.assertActive(!inFifo | slotValid, s"bridge_wfifo_entry_${off}_valid")
        for a <- 0 until writeSlots; b <- (a + 1) until writeSlots do
          val bothIn = b.U(wrSlotBits + 1) < axiWCnt
          DitDahA1Formal.assertActive(!bothIn | (fifoSlots(a) =/= fifoSlots(b)), s"bridge_wfifo_distinct_${a}_${b}")

      // B-channel BID exact slot matching (verified 1 cycle after B handshake!)
      val pastActive = RegInit(false.B)
      val prevBFired = RegInit(false.B)
      val prevBId = RegInit(0.U(idBits))
      val prevBResp = RegInit(0.U(2))
      val prevWrStates = Seq.fill(writeSlots)(RegInit(0.U(3)))
      pastActive := true.B
      prevBFired := io.axi.b.valid & io.axi.b.ready
      prevBId := io.axi.b.bits.id
      prevBResp := io.axi.b.bits.resp
      for w <- 0 until writeSlots do
        prevWrStates(w) := wrState(w)
        val enteredSendRsp = pastActive & (prevWrStates(w) === 3.U(3)) & (wrState(w) === 4.U(3))
        val bidHit = prevBFired & (prevBId === w.U(idBits))
        DitDahA1Formal.assertActive(!enteredSendRsp | bidHit, s"bridge_b_id_matches_slot_$w")
        DitDahA1Formal.assertActive(
          !(pastActive & (prevWrStates(w) === 3.U(3)) & bidHit) |
            ((wrState(w) === 4.U(3)) & (wrFault(w) === (prevBResp =/= 0.U(2)))),
          s"bridge_b_resp_applied_slot_$w"
        )

      io.mmioAxi.foreach { mm =>
        val (mmArBits, mmArWidth) = packAxiAddress(parameter.axiParameter, mm.ar.bits)
        DitDahA1Formal.assertDecoupledStable(
          mm.ar.valid, mm.ar.ready, mmArBits, mmArWidth, "bridge_mmio_ar_stable"
        )
        val (mmAwBits, mmAwWidth) = packAxiAddress(parameter.axiParameter, mm.aw.bits)
        DitDahA1Formal.assertDecoupledStable(
          mm.aw.valid, mm.aw.ready, mmAwBits, mmAwWidth, "bridge_mmio_aw_stable"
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
        val mmExpectedCache = DitDahA1Memory.device(parameter, addr64(mmioReq.get.addr.asBits.bits(paHi, 0).asUInt), mmioReq.get.pbmt).?(0.U(4), 2.U(4))
        DitDahA1Formal.assertActive(
          !mm.ar.valid | (DitDahA1Memory.physicalDevice(parameter, addr64(mm.ar.bits.addr)) &
            (mm.ar.bits.len === 0.U(8)) & (mm.ar.bits.cache === mmExpectedCache)),
          "bridge_split_mmio_ar_device_only"
        )
        DitDahA1Formal.assertActive(
          !mm.aw.valid | (DitDahA1Memory.physicalDevice(parameter, addr64(mm.aw.bits.addr)) &
            (mm.aw.bits.len === 0.U(8)) & (mm.aw.bits.cache === mmExpectedCache)),
          "bridge_split_mmio_aw_device_only"
        )
        // Inductive invariants for active mem/mmio slots
        for s <- rdState.indices do
          val rdAddr = addr64(rdReq(s).addr.asBits.bits(paHi, 0).asUInt)
          val rdLine = (rdAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
          val rdIsLine = rdReq(s).opcode =/= CoherentReqOp.ReadNoSnp.U(4)
          DitDahA1Formal.assertActive(
            !(rdState(s) === 1.U(2)) | !DitDahA1Memory.physicalDevice(parameter, rdIsLine.?(rdLine, rdAddr)),
            s"bridge_split_rd${s}_non_device"
          )
        for w <- 0 until writeSlots do
          val wrAddr = addr64(wrReq(w).addr.asBits.bits(paHi, 0).asUInt)
          val wrLine = (wrAddr.asBits.bits(63, 6) ## 0.B(6)).asUInt
          val wrIsLine = wrReq(w).opcode === CoherentReqOp.WriteBackFull.U(4)
          DitDahA1Formal.assertActive(
            !((wrState(w) === 1.U(3)) | (wrState(w) === 2.U(3))) |
              !DitDahA1Memory.physicalDevice(parameter, wrIsLine.?(wrLine, wrAddr)),
            s"bridge_split_wr${w}_non_device"
          )
        mmioState.foreach { ms =>
          val mAddr = addr64(mmioReq.get.addr.asBits.bits(paHi, 0).asUInt)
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
      if writeSlots > 1 then
        val waitBCount = wrState.map(s => (s === 3.U(3)).?(1.U(3), 0.U(3))).reduce((a, b) => (a + b).asBits.bits(2, 0).asUInt)
        DitDahA1Formal.coverActive(waitBCount >= 2.U(3), "bridge_cover_multi_wr_waitb")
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
        val (iBits, iW) = DitDahA1Formal.packMemoryRequest(parameter, io.instruction(h).request.bits)
        DitDahA1Formal.assumeDecoupledStable(
          io.instruction(h).request.valid, io.instruction(h).request.ready, iBits, iW,
          s"xbar_assume_inst_${h}_stable"
        )
        val (dBits, dW) = DitDahA1Formal.packMemoryRequest(parameter, io.data(h).request.bits)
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
        val (memBits, memW) = DitDahA1Formal.packMemoryRequest(parameter, br.bits.mem)
        val base = br.bits.hartId.asBits ## br.bits.clientKind.asBits ## memBits
        val (payload, width) = if parameter.hasNativeVectorMemory then
          val wide = br.bits.wideData.get.asBits ## br.bits.wideMask.get.asBits
          val wideWidth = parameter.vectorMemBits + parameter.vectorMemBytes
          val active = br.bits.clientKind === 2.U(2)
          (base ## active.?(wide, 0.B(wideWidth)), 4 + memW + wideWidth)
        else (base, 4 + memW)
        DitDahA1Formal.assertDecoupledStable(
          br.valid, br.ready, payload, width, s"xbar_bank_req_${b}_stable"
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

      bm.pbmt.foreach { attr =>
        DitDahA1Formal.assertActive(
          !(prevBypAccept & inClint & (attr === 3.U(2))) | faulted, "xbar_byp_clint_reject_pbmt3"
        )
        DitDahA1Formal.assertActive(
          !(prevBypAccept & inDebug & (attr === 3.U(2))) | faulted, "xbar_byp_debug_reject_pbmt3"
        )
      }
      val badClintCmo = (bm.cacheOperation === 3.U(2)) &
        (bm.write | bm.fetch | (bm.mask =/= 0.U(8)) | (bm.address.asBits.bits(5, 0) =/= 0.B(6)))
      DitDahA1Formal.assertActive(
        !(prevBypAccept & inClint & badClintCmo) | faulted,
        "xbar_byp_clint_reject_bad_cmo"
      )
      val badDebug = (bm.cacheOperation =/= 0.U(2)) |
        ((bm.size === 3.U(3)) & !DitDahA1Memory.debugWindow(parameter, bm.address, 3.U(3)))
      DitDahA1Formal.assertActive(
        !(prevBypAccept & inDebug & badDebug) | faulted,
        "xbar_byp_debug_reject_illegal"
      )
      val isDev = DitDahA1Memory.device(parameter, bm.address, pbmt)
      val legalExecFetch = bm.fetch & !bm.write & !bm.atomic & (bm.cacheOperation === 0.U(2)) &
        (pbmt === 0.U(2)) & !isDev & !inDebug & !inClint &
        DitDahA1Memory.permitted(parameter, bm) & DitDahA1Memory.readOnlyExecLine(parameter, bm.address)
      DitDahA1Formal.assertActive(
        !(prevBypAccept & legalExecFetch),
        "xbar_exec_fetch_never_bypass"
      )

    DitDahA1Formal.cover(parameter):
      val prevBypAccept = RegInit(false.B)
      prevBypAccept := bypAccept
      val bm = bypReq.mem
      val pbmt = bm.pbmt.getOrElse(0.U(2))
      val inClint = DitDahA1Memory.localInterruptWindow(parameter, bm.address)
      val inDebug = DitDahA1Memory.debugWindow(parameter, bm.address, 0.U(3))
      bm.pbmt.foreach { attr =>
        val fault = prevBypAccept & (attr === 3.U(2)) & bypFault
        DitDahA1Formal.coverActive(fault & inClint, "xbar_cover_clint_pbmt3_fault")
        DitDahA1Formal.coverActive(fault & inDebug, "xbar_cover_debug_pbmt3_fault")
      }
      DitDahA1Formal.coverActive(
        prevBypAccept & inClint & (pbmt === 0.U(2)) & !bypFault & (bypState === 1.U(3)),
        "xbar_cover_clint_valid_accept"
      )
      DitDahA1Formal.coverActive(
        prevBypAccept & inDebug & (pbmt === 0.U(2)) & !bypFault & (bypState === 1.U(3)),
        "xbar_cover_debug_valid_accept"
      )
      if parameter.enableBurstRefill && parameter.memoryRegions.exists(r => r.executable && !r.dataCacheable && !r.device && r.size >= 64) then
        val bootRomBurst = (0 until 4).map { b =>
          val m = io.bankReq(b).bits.mem
          io.bankReq(b).valid & m.fetch & (m.size === 6.U(3)) &
            !DitDahA1Memory.dataCacheable(parameter, m.address, 1) &
            DitDahA1Memory.executable(parameter, m.address, 64)
        }.reduce(_ | _)
        DitDahA1Formal.coverActive(bootRomBurst, "xbar_cover_bootrom_burst_to_bank")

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

    def checkSkidFifo(
      upValid: Referable[Bool],
      upReady: Referable[Bool],
      upKey: Referable[Bits],
      downValid: Referable[Bool],
      downReady: Referable[Bool],
      downKey: Referable[Bits],
      skidState: Option[(Referable[Bool], Referable[Bool], Referable[Bits])],
      width: Int,
      name: String
    )(using Block): Referable[UInt] =
      DitDahA1Formal.assertDecoupledStable(downValid, downReady, downKey, width, s"slice_${name}_out_stable")
      val cnt = RegInit(0.U(2))
      val push = upValid & upReady
      val pop = downValid & downReady

      DitDahA1Formal.assertActive(cnt <= 2.U(2), s"slice_${name}_cnt_bound")
      DitDahA1Formal.assertActive(downValid === (cnt =/= 0.U(2)), s"slice_${name}_down_valid")
      DitDahA1Formal.assertActive(upReady === (cnt < 2.U(2)), s"slice_${name}_up_ready")

      val q0 = Reg(Bits(width))
      val q1 = Reg(Bits(width))
      DitDahA1Formal.assertActive(!downValid | (downKey === q0), s"slice_${name}_head_match")
      skidState.foreach { case (mainValid, skidValid, skidKey) =>
        DitDahA1Formal.assertActive(mainValid === (cnt =/= 0.U(2)), s"slice_${name}_main_valid")
        DitDahA1Formal.assertActive(skidValid === (cnt === 2.U(2)), s"slice_${name}_skid_valid")
        DitDahA1Formal.assertActive((cnt =/= 2.U(2)) | (skidKey === q1), s"slice_${name}_skid_match")
      }

      when(push & !pop) {
        when(cnt === 0.U(2)) { q0 := upKey }.otherwise { q1 := upKey }
        cnt := (cnt + 1.U(2)).asBits.bits(1, 0).asUInt
      }
      when(!push & pop) {
        q0 := q1
        cnt := (cnt - 1.U(2)).asBits.bits(1, 0).asUInt
      }
      when(push & pop) { q0 := upKey }
      cnt

    DitDahA1Formal.assume(parameter):
      val (uReqB, uReqW) = packCoherentReq(link, io.upstream.req.bits)
      DitDahA1Formal.assumeDecoupledStable(
        io.upstream.req.valid, io.upstream.req.ready, uReqB, uReqW, "slice_assume_req_stable"
      )
      val (dSnpB, dSnpW) = packCoherentSnp(link, io.downstream.snp.bits)
      DitDahA1Formal.assumeDecoupledStable(
        io.downstream.snp.valid, io.downstream.snp.ready, dSnpB, dSnpW, "slice_assume_snp_stable"
      )
      val (uRspB, uRspW) = packCoherentRsp(link, io.upstream.rspOut.bits)
      DitDahA1Formal.assumeDecoupledStable(
        io.upstream.rspOut.valid, io.upstream.rspOut.ready, uRspB, uRspW, "slice_assume_rsp_out_stable"
      )
      val (dRspB, dRspW) = packCoherentRsp(link, io.downstream.rspIn.bits)
      DitDahA1Formal.assumeDecoupledStable(
        io.downstream.rspIn.valid, io.downstream.rspIn.ready, dRspB, dRspW, "slice_assume_rsp_in_stable"
      )
      val (uDatB, uDatW) = packCoherentDat(link, io.upstream.datOut.bits)
      DitDahA1Formal.assumeDecoupledStable(
        io.upstream.datOut.valid, io.upstream.datOut.ready, uDatB, uDatW, "slice_assume_dat_out_stable"
      )
      val (dDatB, dDatW) = packCoherentDat(link, io.downstream.datIn.bits)
      DitDahA1Formal.assumeDecoupledStable(
        io.downstream.datIn.valid, io.downstream.datIn.ready, dDatB, dDatW, "slice_assume_dat_stable"
      )

    DitDahA1Formal.safety(parameter):
      val (uReqB, reqW) = packCoherentReq(link, io.upstream.req.bits)
      val (dReqB, _) = packCoherentReq(link, io.downstream.req.bits)
      val (sReqB, _) = packCoherentReq(link, reqState._3)
      checkSkidFifo(
        io.upstream.req.valid, io.upstream.req.ready, uReqB,
        io.downstream.req.valid, io.downstream.req.ready, dReqB,
        Some((reqState._1, reqState._2, sReqB)), reqW, "req"
      )
      val (dSnpB, snpW) = packCoherentSnp(link, io.downstream.snp.bits)
      val (uSnpB, _) = packCoherentSnp(link, io.upstream.snp.bits)
      val (sSnpB, _) = packCoherentSnp(link, snpState._3)
      checkSkidFifo(
        io.downstream.snp.valid, io.downstream.snp.ready, dSnpB,
        io.upstream.snp.valid, io.upstream.snp.ready, uSnpB,
        Some((snpState._1, snpState._2, sSnpB)), snpW, "snp"
      )
      val (uRspB, rspW) = packCoherentRsp(link, io.upstream.rspOut.bits)
      val (dRspOutB, _) = packCoherentRsp(link, io.downstream.rspOut.bits)
      checkSkidFifo(
        io.upstream.rspOut.valid, io.upstream.rspOut.ready, uRspB,
        io.downstream.rspOut.valid, io.downstream.rspOut.ready, dRspOutB,
        None, rspW, "rsp_out"
      )
      val (dRspInB, _) = packCoherentRsp(link, io.downstream.rspIn.bits)
      val (uRspInB, _) = packCoherentRsp(link, io.upstream.rspIn.bits)
      checkSkidFifo(
        io.downstream.rspIn.valid, io.downstream.rspIn.ready, dRspInB,
        io.upstream.rspIn.valid, io.upstream.rspIn.ready, uRspInB,
        None, rspW, "rsp_in"
      )
      val (uDatOutB, datW) = packCoherentDat(link, io.upstream.datOut.bits)
      val (dDatOutB, _) = packCoherentDat(link, io.downstream.datOut.bits)
      checkSkidFifo(
        io.upstream.datOut.valid, io.upstream.datOut.ready, uDatOutB,
        io.downstream.datOut.valid, io.downstream.datOut.ready, dDatOutB,
        None, datW, "dat_out"
      )
      val (dDatB, _) = packCoherentDat(link, io.downstream.datIn.bits)
      val (uDatB, _) = packCoherentDat(link, io.upstream.datIn.bits)
      val (sDatB, _) = packCoherentDat(link, datInState._3)
      checkSkidFifo(
        io.downstream.datIn.valid, io.downstream.datIn.ready, dDatB,
        io.upstream.datIn.valid, io.upstream.datIn.ready, uDatB,
        Some((datInState._1, datInState._2, sDatB)), datW, "dat"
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
    lkIsPfVal: Referable[Bool],
    lkVictimValid: Referable[Bool],
    lkDirty: Referable[Bool],
    lkL1Dirty: Referable[Bool],
    lkSharers: Referable[Bits],
    mState: Seq[Referable[UInt]],
    mReq: Seq[Referable[ClusterBankReq]],
    mWay: Seq[Referable[UInt]],
    mOwnsWay: Seq[Referable[Bool]],
    mWaitWbRsp: Seq[Referable[Bool]],
    mFault: Seq[Referable[Bool]],
    mDirty: Seq[Referable[Bool]],
    mReleaseOwnsL1: Seq[Referable[Bool]],
    mHit: Seq[Referable[Bool]],
    mSnpInv: Seq[Referable[Bool]],
    mSendCompAck: Seq[Referable[Bool]],
    mVictimAddr: Seq[Referable[UInt]],
    doCommit: Referable[Bool],
    cIsRelease: Referable[Bool],
    cReleaseOwnsL1: Referable[Bool],
    cHit: Referable[Bool],
    snpUncancelledWb: Referable[Bool],
    snpState: Referable[UInt],
    snpHit: Referable[Bool],
    snpWay: Referable[UInt],
    snpReg: Referable[CoherentSnp],
    snpProbeNeed: Referable[Bits],
    rspOutLock: Referable[Bool],
    rspOutLockSnp: Referable[Bool],
    pfPushValid: Referable[Bool],
    pfPushAddr: Referable[UInt],
    pfPushSrcPage: Referable[UInt],
    acceptPf: Referable[Bool],
    pfIssueAddr: Referable[UInt],
    pfIssueSrcPage: Referable[UInt],
    selReqIsPf: Referable[Bool],
    selReqPfSrcPage: Referable[UInt],
    mIsPf: Option[Seq[Referable[Bool]]],
    mRespDone: Seq[Referable[Bool]],
    useMshrResp: Referable[Bool],
    respMshrIdx: Referable[UInt]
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
        !io.upReq.valid | (io.upReq.bits.mem.address.asBits.bits(7, 6).asUInt === io.bankId),
        "l2_assume_up_req_bank_match"
      )
      DitDahA1Formal.assumeActive(
        !io.link.snp.valid | (io.link.snp.bits.addr.asBits.bits(7, 6).asUInt === io.bankId),
        "l2_assume_snp_bank_match"
      )
      // Protocol invariants: faulted CompData never transfers MOESI dirty ownership,
      // and ReadShared prefetch MSHRs complete via datIn (never receiving rspIn).
      val datInPrevFault = Seq.fill(4)(RegInit(false.B))
      val datInIdx = io.link.datIn.bits.txnId.asBits.bits(1, 0).asUInt
      val rspInIdx = io.link.rspIn.bits.txnId.asBits.bits(1, 0).asUInt
      val selPrevFault = (0 until 4).map(m => (datInIdx === m.U(2)) & datInPrevFault(m)).reduce(_ | _)
      DitDahA1Formal.assumeActive(
        !io.link.datIn.valid | !io.link.datIn.bits.dirty | (!io.link.datIn.bits.fault & !selPrevFault),
        "l2_assume_dat_in_dirty_not_fault"
      )
      DitDahA1Formal.assumeActive(
        !(io.link.datIn.valid & io.link.rspIn.valid & (datInIdx === rspInIdx)),
        "l2_assume_no_simultaneous_dat_rsp"
      )
      mIsPf.foreach { pfFlags =>
        val rspHitsPf = (0 until 4).map(m => (rspInIdx === m.U(2)) & (mState(m) === 3.U(3)) & pfFlags(m)).reduce(_ | _)
        DitDahA1Formal.assumeActive(!io.link.rspIn.valid | !rspHitsPf, "l2_assume_no_rsp_in_for_pf_read")
      }
      when(io.link.datIn.valid) {
        for m <- 0 until 4 do
          when(datInIdx === m.U(2)) {
            datInPrevFault(m) := io.link.datIn.bits.last.?(false.B, datInPrevFault(m) | io.link.datIn.bits.fault)
          }
      }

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
        val staleRelM = (mState(m) =/= 0.U(3)) & (mReq(m).mem.cacheOperation === 2.U(2)) & !mReleaseOwnsL1(m)
        DitDahA1Formal.assertActive(!staleRelM | !mOwnsWay(m), s"l2_stale_release_no_way_own_$m")
        val staleClUnRetry = RegInit(false.B)
        staleClUnRetry := (mState(m) === 3.U(3)) & !mWaitWbRsp(m) & rspHitsM &
          mHit(m) & mSnpInv(m) & !io.link.rspIn.bits.fault & (mReq(m).mem.cacheOperation =/= 3.U(2))
        DitDahA1Formal.assertActive(
          !staleClUnRetry | ((mState(m) === 2.U(3)) & !mHit(m) & mSendCompAck(m)),
          s"l2_stale_clun_retries_read_unique_$m"
        )
        DitDahA1Formal.assertActive(
          !(io.link.req.valid & (io.link.req.bits.txnId.asBits.bits(1, 0).asUInt === m.U(2)) & mSendCompAck(m)),
          s"l2_no_req_while_comp_ack_pending_$m"
        )

      DitDahA1Formal.assertActive(
        !(doCommit & cIsRelease & !cReleaseOwnsL1) | (!metaWrEn & !dataWrEn & !tagWrEn),
        "l2_stale_release_no_sram_write"
      )
      val sendingSnpRsp = (snpState === 5.U(3)) & (!rspOutLock | rspOutLockSnp)
      if parameter.clusterCount == 1 && parameter.enableCoherentDmaPort then
        DitDahA1Formal.assertActive(
          !(sendingSnpRsp & snpHit & snpUncancelledWb) | io.link.rspOut.bits.exclusiveOk,
          "l2_sc_uncancelled_wb_sets_excl"
        )
      else
        DitDahA1Formal.assertActive(
          !sendingSnpRsp | (io.link.rspOut.bits.exclusiveOk === (snpHit & snpReg.retToSrc)),
          "l2_mc_excl_requires_ret_to_src"
        )

      if parameter.enableL2Prefetch then
        DitDahA1Formal.assertActive(
          !pfPushValid | (pfPushAddr.asBits.bits(63, 12).asUInt === pfPushSrcPage),
          "l2_pf_push_never_crosses_4k_page"
        )
        DitDahA1Formal.assertActive(
          !pfPushValid | (DitDahA1Memory.dataCacheable(parameter, pfPushAddr, 64) &
            !DitDahA1Memory.physicalDevice(parameter, pfPushAddr)),
          "l2_pf_push_only_data_cacheable_pma"
        )
        DitDahA1Formal.assertActive(
          !acceptPf | (pfIssueAddr.asBits.bits(63, 12).asUInt === pfIssueSrcPage),
          "l2_pf_issue_never_crosses_4k_page"
        )
        DitDahA1Formal.assertActive(
          !acceptPf | (DitDahA1Memory.dataCacheable(parameter, pfIssueAddr, 64) &
            !DitDahA1Memory.physicalDevice(parameter, pfIssueAddr)),
          "l2_pf_issue_only_data_cacheable_pma"
        )
        DitDahA1Formal.assertActive(
          !acceptPf | ((pfIssueAddr.asBits.bits(7, 6).asUInt === io.bankId) & (pfIssueAddr.asBits.bits(5, 0) === 0.B(6))),
          "l2_pf_issue_bank_aligned"
        )
        DitDahA1Formal.assertActive(
          !acceptPf | (!io.upReq.valid & (snpState === 0.U(3)) & !io.link.snp.valid & (io.activeMshrs < 2.U(3))),
          "l2_pf_idle_gated"
        )
        DitDahA1Formal.assertActive(
          !(io.link.req.valid & selReqIsPf) | (io.link.req.bits.addr.asBits.bits(63, 12).asUInt === selReqPfSrcPage),
          "l2_pf_req_never_crosses_4k_page"
        )
        DitDahA1Formal.assertActive(
          !(io.link.req.valid & selReqIsPf) | (DitDahA1Memory.dataCacheable(parameter, io.link.req.bits.addr, 64) &
            !DitDahA1Memory.physicalDevice(parameter, io.link.req.bits.addr)),
          "l2_pf_req_only_data_cacheable_pma"
        )
        mIsPf.foreach { pfFlags =>
          val respIsPf = (0 until 4).map(m => (respMshrIdx === m.U(2)) & pfFlags(m)).reduce(_ | _)
          DitDahA1Formal.assertActive(!(useMshrResp & respIsPf), "l2_pf_never_emits_up_resp")
          DitDahA1Formal.assertActive(
            !(lkNeedMshr & lkIsPfVal & lkVictimValid) |
              (!lkDirty & !lkL1Dirty & (lkSharers.bits(localHarts - 1, 0) === 0.B(localHarts))),
            "l2_pf_never_evicts_dirty_or_shared"
          )
          for m <- 0 until 4 do
            DitDahA1Formal.assertActive(
              !((mState(m) =/= 0.U(3)) & pfFlags(m)) | mRespDone(m),
              s"l2_pf_mshr_resp_done_$m"
            )
            // MOESI dirty-ownership preservation: returning CompDataFwd(dirty=1) on a prefetch must never be dropped
            DitDahA1Formal.assertActive(
              !((mState(m) === 4.U(3)) & pfFlags(m) & mDirty(m)) | !mFault(m),
              s"l2_pf_dirty_never_fault_dropped_$m"
            )
        }

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(io.activeMshrs === 4.U(3), "l2_cover_mlp4")
      DitDahA1Formal.coverActive((snpState === 5.U(3)) & !snpHit & io.link.rspOut.valid, "l2_cover_snp_miss_fast_reply")
      DitDahA1Formal.coverActive(dataRdEn & !dataRdAllWays, "l2_cover_single_way_read")
      DitDahA1Formal.coverActive(doCommit & cIsRelease & !cReleaseOwnsL1 & cHit, "l2_cover_stale_release_hit")
      if parameter.enableL2Prefetch then
        DitDahA1Formal.coverActive(pfPushValid, "l2_cover_pf_push")
        DitDahA1Formal.coverActive(acceptPf, "l2_cover_pf_issue")
        DitDahA1Formal.coverActive(io.link.req.valid & selReqIsPf, "l2_cover_pf_down_req")
        mIsPf.foreach { pfFlags =>
          val anyPfDirty = (0 until 4).map(m => (mState(m) === 4.U(3)) & pfFlags(m) & mDirty(m) & !mFault(m)).reduce(_ | _)
          DitDahA1Formal.coverActive(anyPfDirty, "l2_cover_pf_dirty_install")
        }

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
    mOwner: Seq[Referable[UInt]],
    mEvictActive: Seq[Referable[Bool]],
    mEvictAddr: Seq[Referable[UInt]],
    mSnpFwd: Seq[Referable[Bool]],
    mSnpNeed: Seq[Referable[Bits]],
    mSnpFwdTarget: Seq[Referable[UInt]],
    l3RdEn: Referable[Bool],
    l3WrEn: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val lp = parameter.coherentLinkParameter
    val paHi = parameter.physicalAddressBits - 1

    val singleCluster = parameter.clusterCount == 1
    val hnCount = if singleCluster then parameter.axiMemPorts else if parameter.clusterCount <= 2 then 2 else 4
    val reqIsUncached = (io.rn.req.bits.opcode === CoherentReqOp.ReadNoSnp.U(4)) |
      (io.rn.req.bits.opcode === CoherentReqOp.WriteNoSnp.U(4)) |
      (io.rn.req.bits.opcode === CoherentReqOp.Atomic.U(4))
    val reqRoutesToHn = if hnCount == 1 then
      true.B
    else if singleCluster then
      if hnCount == 2 then io.rn.req.bits.addr.asBits.bit(6) === io.hnId.asBits.bit(0)
      else io.rn.req.bits.addr.asBits.bits(7, 6) === io.hnId.asBits
    else if hnCount == 2 then
      io.rn.req.bits.addr.asBits.bit(8) === io.hnId.asBits.bit(0)
    else
      io.rn.req.bits.addr.asBits.bits(9, 8) === io.hnId.asBits

    DitDahA1Formal.assume(parameter):
      DitDahA1Formal.assumeConst(io.hnId.asBits, 2, "hn_assume_id_const")
      DitDahA1Formal.assumeActive(
        !(io.rn.req.valid & !reqIsUncached) | reqRoutesToHn,
        "hn_assume_req_routes_to_hn_id"
      )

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
        val evictINoAliasJ = mEvictAddr(i).asBits.bits(paHi, 6) =/= mReq(j).addr.asBits.bits(paHi, 6)
        val evictJNoAliasI = mEvictAddr(j).asBits.bits(paHi, 6) =/= mReq(i).addr.asBits.bits(paHi, 6)
        DitDahA1Formal.assertActive(!(bothCacheable & mEvictActive(i)) | evictINoAliasJ, s"hn_mshr_${i}_${j}_evict_i_no_alias")
        DitDahA1Formal.assertActive(!(bothCacheable & mEvictActive(j)) | evictJNoAliasI, s"hn_mshr_${i}_${j}_evict_j_no_alias")

      for m <- 0 until 4 do
        val cleanUniqueComp = (mState(m) === 6.U(4)) & (mReq(m).opcode === CoherentReqOp.CleanUnique.U(4))
        val peerOwns = mHasOwner(m) & (mOwner(m) =/= mReq(m).srcId.asBits.bits(1, 0).asUInt)
        DitDahA1Formal.assertActive(!cleanUniqueComp | !peerOwns, s"hn_clean_unique_no_peer_owner_$m")
        val rdUnFwd = (mState(m) === 2.U(4)) & mSnpFwd(m) & (mReq(m).opcode === CoherentReqOp.ReadUnique.U(4))
        val fwdOwnerMask = (1.U(4) << mSnpFwdTarget(m)).asBits.bits(3, 0)
        DitDahA1Formal.assertActive(!rdUnFwd | (mSnpNeed(m) === fwdOwnerMask), s"hn_rdun_fwd_sole_sharer_$m")

      DitDahA1Formal.assertActive(!(l3RdEn & l3WrEn), "hn_l3_no_simul_rd_wr")

      val (snpKey, snpW) = packCoherentSnp(lp, io.rn.snp.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.rn.snp.valid, io.rn.snp.ready, snpKey, snpW, "hn_rn_snp_stable"
      )
      val (rspKey, rspW) = packCoherentRsp(lp, io.rn.rspIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.rn.rspIn.valid, io.rn.rspIn.ready, rspKey, rspW, "hn_rn_rsp_in_stable"
      )
      val (memReqKey, memReqW) = packCoherentReq(lp, io.mem.req.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.mem.req.valid, io.mem.req.ready, memReqKey, memReqW, "hn_mem_req_stable"
      )
      val (rnDatKey, rnDatW) = packCoherentDat(lp, io.rn.datIn.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.rn.datIn.valid, io.rn.datIn.ready, rnDatKey, rnDatW, "hn_rn_dat_in_stable"
      )
      val (memDatKey, memDatW) = packCoherentDat(lp, io.mem.datOut.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.mem.datOut.valid, io.mem.datOut.ready, memDatKey, memDatW, "hn_mem_dat_out_stable"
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
    bufCache: Referable[UInt],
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
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBytes)
    val axiLineBeats = 64 / axiBytes

    DitDahA1Formal.assume(parameter):
      val up = io.upstream
      val down = io.downstream
      val (upArBits, upArWidth) = packAxiAddress(parameter.axiParameter, up.ar.bits)
      DitDahA1Formal.assumeDecoupledStable(
        up.ar.valid, up.ar.ready, upArBits, upArWidth, "wc_assume_up_ar_stable"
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
      val (awBits, awWidth) = packAxiAddress(parameter.axiParameter, down.aw.bits)
      DitDahA1Formal.assertDecoupledStable(
        down.aw.valid, down.aw.ready, awBits, awWidth, "wc_down_aw_stable"
      )
      val wBits = down.w.bits.data.asBits ## down.w.bits.strb.asBits ## down.w.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        down.w.valid, down.w.ready, wBits, axiBits + axiBytes + 1, "wc_down_w_stable"
      )
      val (arBits, arWidth) = packAxiAddress(parameter.axiParameter, down.ar.bits)
      DitDahA1Formal.assertDecoupledStable(
        down.ar.valid, down.ar.ready, arBits, arWidth, "wc_down_ar_stable"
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
      DitDahA1Formal.assertActive(!bufValid | (bufCache.asBits.bit(0) & bufCache.asBits.bit(1)), "wc_buf_bufferable_modifiable")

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
    sState: Seq[Referable[UInt]],
    sIsWr: Seq[Referable[Bool]],
    sWrDone: Seq[Referable[Bool]],
    sAddr: Seq[Referable[UInt]],
    sStartAddr: Seq[Referable[UInt]],
    sLineAddr: Seq[Referable[UInt]],
    sId: Seq[Referable[UInt]],
    sLen: Seq[Referable[UInt]],
    sSize: Seq[Referable[UInt]],
    sBurst: Seq[Referable[UInt]],
    sStep: Seq[Referable[UInt]],
    sAlignMask: Seq[Referable[UInt]],
    sWrapMask: Seq[Referable[UInt]],
    sBeat: Seq[Referable[UInt]],
    sBurstOk: Seq[Referable[Bool]],
    sOlderAll: Seq[Referable[Bits]],
    sOlderSameId: Seq[Referable[Bits]],
    reqLock: Referable[Bool],
    reqLockSlot: Referable[UInt],
    datOutLock: Referable[Bool],
    datOutLockSlot: Referable[UInt],
    rLock: Referable[Bool],
    rLockSlot: Referable[UInt],
    rSlot: Referable[UInt],
    bLock: Referable[Bool],
    bLockSlot: Referable[UInt],
    bSlot: Referable[UInt],
    wCnt: Referable[UInt],
    wFifo: Seq[Referable[UInt]],
    wHead: Referable[UInt],
    wTail: Referable[UInt]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    val lp = parameter.coherentLinkParameter
    val idBits = parameter.axiIdBits
    val axiBits = parameter.axiDataBits
    val axiSizeLog = Integer.numberOfTrailingZeros(axiBits / 8)
    val maxOut = sState.size
    val slotBits = math.max(1, Integer.numberOfTrailingZeros(maxOut))
    val paHi = parameter.physicalAddressBits - 1

    DitDahA1Formal.safety(parameter):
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
      // Every CoherentLink request must satisfy exact 64B dataCacheable PMA (and writable for WriteUnique)
      def dmaPmaWritable(addr64: Referable[UInt])(using Block): Referable[Bool] =
        parameter.memoryRegions
          .filter(r => !r.device && r.dataCacheable && r.readable && r.writable && r.size >= 64)
          .foldLeft[Referable[Bool]](false.B) { (acc, r) =>
            acc | ((addr64 >= r.base.U(64)) & (addr64 <= (r.base + r.size - 64).U(64)))
          }
      DitDahA1Formal.assertActive(
        !io.link.req.valid | DitDahA1Memory.dataCacheable(parameter, io.link.req.bits.addr, 64),
        "dma_req_pma_data_cacheable"
      )
      DitDahA1Formal.assertActive(
        !(io.link.req.valid & (io.link.req.bits.opcode === CoherentReqOp.WriteUnique.U(4))) |
          dmaPmaWritable(io.link.req.bits.addr),
        "dma_req_write_pma_writable"
      )

      val axi = io.dmaAxi
      val arFire = axi.ar.valid & axi.ar.ready
      val awFire = axi.aw.valid & axi.aw.ready
      val rFire = axi.r.valid & axi.r.ready
      val bFire = axi.b.valid & axi.b.ready
      val active = sState.map(_ =/= 0.U(4))
      val slots = sState.indices
      val rEligible = slots.map(s => (sState(s) === 3.U(4)) & (sOlderSameId(s) === 0.B(maxOut)))
      val bEligible = slots.map(s => (sState(s) === 8.U(4)) & (sOlderSameId(s) === 0.B(maxOut)))
      if maxOut > 1 then
        val stalled = RegInit(false.B)
        val held = Reg(UInt(slotBits))
        stalled := axi.b.valid & !axi.b.ready
        held := bSlot
        DitDahA1Formal.assertActive(!bLock | (bSlot === bLockSlot), "dma_b_lock_selects_slot")
        DitDahA1Formal.assertActive((bLock === stalled) & (!stalled | (bLockSlot === held)), "dma_b_stall_keeps_grant")
        DitDahA1Formal.assertActive(!rLock | (rSlot === rLockSlot), "dma_r_stall_keeps_grant")
      val retire = slots.map(s => (rFire & axi.r.bits.last & (rSlot === s.U(slotBits))) |
        (bFire & (bSlot === s.U(slotBits))))
      val survivors = slots.reverse.map(s => (active(s) & !retire(s)).asBits).reduce(_ ## _)
      val wSlot = slots.reverse.foldLeft[Referable[UInt]](0.U(slotBits)) { (idx, s) =>
        (wHead === s.U(slotBits)).?(wFifo(s), idx)
      }
      def header(a: Referable[AxiAddress]): Referable[Bits] =
        a.addr.asBits ## a.id.asBits ## a.len.asBits ## a.size.asBits ## a.burst.asBits
      val acceptedHeader = awFire.?(header(axi.aw.bits), header(axi.ar.bits))
      DitDahA1Formal.assertActive(!(arFire & awFire), "dma_single_slot_allocation")
      for s <- slots do
        DitDahA1Formal.assertActive(sLineAddr(s).asBits.bits(5, 0) === 0.B(6), s"dma_s${s}_line_aligned")
        DitDahA1Formal.assertActive(sState(s) <= 8.U(4), s"dma_s${s}_state_in_range")
        DitDahA1Formal.assertActive(
          !active(s) | sIsWr(s).?((sState(s) >= 4.U(4)) & (sState(s) <= 8.U(4)), (sState(s) >= 1.U(4)) & (sState(s) <= 3.U(4))),
          s"dma_s${s}_state_matches_dir"
        )
        DitDahA1Formal.assertActive(!active(s) | (sBeat(s) <= sLen(s)), s"dma_s${s}_beat_le_len")
        DitDahA1Formal.assertActive((sState(s) =/= 4.U(4)) | !sWrDone(s), s"dma_s${s}_collect_not_wrdone")
        DitDahA1Formal.assertActive((sState(s) === 0.U(4)) | (sBeat(s) <= sLen(s)), s"dma_s${s}_beat_le_len")
        DitDahA1Formal.assertActive((sState(s) =/= 5.U(4)) | dmaPmaWritable(sLineAddr(s)), s"dma_s${s}_wr_req_pma_ok")
        if maxOut > 1 then
          DitDahA1Formal.assertActive(
            !(reqLock & (reqLockSlot === s.U(slotBits)) & (sState(s) === 1.U(4))) |
              DitDahA1Memory.dataCacheable(parameter, sLineAddr(s), 64),
            s"dma_s${s}_rd_lock_pma_ok"
          )
        DitDahA1Formal.assertActive(!sOlderAll(s).bit(s), s"dma_s${s}_older_all_no_self")
        DitDahA1Formal.assertActive(!sOlderSameId(s).bit(s), s"dma_s${s}_older_id_no_self")

        val allocate = (arFire | awFire) & !active(s) & active.take(s).foldLeft[Referable[Bool]](true.B)(_ & _)
        val expectedActive = RegInit(false.B)
        val expectedWrite = RegInit(false.B)
        val older = RegInit(0.B(maxOut))
        expectedActive := allocate | (active(s) & !retire(s))
        when(allocate) { expectedWrite := awFire }
        older := allocate.?(survivors, older & survivors)
        val sameId = slots.reverse.map(k =>
          (older.bit(k) & (sIsWr(k) === sIsWr(s)) & (sId(k) === sId(s))).asBits).reduce(_ ## _)
        DitDahA1Formal.assertActive(active(s) === expectedActive, s"dma_s${s}_allocation_retirement")
        DitDahA1Formal.assertActive(!active(s) | ((sOlderAll(s) === older) & (sOlderSameId(s) === sameId)),
          s"dma_s${s}_acceptance_order")
        val current = sStartAddr(s).asBits.bits(paHi, 0) ## sId(s).asBits ## sLen(s).asBits ## sSize(s).asBits ## sBurst(s).asBits
        val savedHeader = Reg(Bits(acceptedHeader.width))
        when(allocate) { savedHeader := acceptedHeader }
        val highZero = if paHi == 63 then true.B else sStartAddr(s).asBits.bits(63, paHi + 1) === 0.B(63 - paHi)
        DitDahA1Formal.assertActive(!active(s) | (highZero & (sIsWr(s) === expectedWrite) &
          (current === savedHeader)), s"dma_s${s}_id_stable_while_active")

        val takeW = axi.w.valid & axi.w.ready & (wSlot === s.U(slotBits)) & !axi.w.bits.last & (sBeat(s) =/= sLen(s))
        val takeR = rFire & (rSlot === s.U(slotBits)) & !axi.r.bits.last
        val nextBeat = RegInit(0.U(8))
        nextBeat := allocate.?(0.U(8), (takeR | takeW).?((sBeat(s) + 1.U(8)).asBits.bits(7, 0).asUInt, sBeat(s)))
        DitDahA1Formal.assertActive(!active(s) | (sBeat(s) === nextBeat), s"dma_s${s}_beat_progress")

        val activeOk = active(s) & sBurstOk(s)
        val isFixed = sBurst(s) === 0.U(2)
        val isIncr = sBurst(s) === 1.U(2)
        val isWrap = sBurst(s) === 2.U(2)
        val wrapLenOk = (sLen(s) === 1.U(8)) | (sLen(s) === 3.U(8)) | (sLen(s) === 7.U(8)) | (sLen(s) === 15.U(8))
        val start = sStartAddr(s).asBits.bits(11, 0)
        val step = (1.U(8) << sSize(s)).asBits.bits(7, 0).asUInt
        val byteMask = (step - 1.U(8)).asBits.bits(5, 0)
        val aligned = start & ~(0.B(6) ## byteMask)
        val span = (((0.B(1) ## sLen(s).asBits).asUInt + 1.U(9)) << sSize(s)).asBits.bits(15, 0).asUInt
        val fits = ((0.B(4) ## aligned).asUInt + span) <= 4096.U(17)
        val legal = (sSize(s) <= axiSizeLog.U(3)) & ((isFixed & (sLen(s) < 16.U(8))) |
          (isIncr & fits) | (isWrap & wrapLenOk & (start === aligned)))
        DitDahA1Formal.assertActive(!active(s) | (sBurstOk(s) === legal), s"dma_s${s}_legal_burst_shape")
        val wrapMask = (span - 1.U(16)).asBits.bits(11, 0)
        val maskLen = wrapLenOk.?(sLen(s), 15.U(8))
        val expectedMask = ((maskLen << sSize(s)).asBits.bits(9, 0) | (0.B(4) ## byteMask))
        DitDahA1Formal.assertActive(!activeOk | ((sStep(s).asBits === step.asBits.bits(6, 0)) &
          (sAlignMask(s).asBits === ~byteMask) & (sWrapMask(s).asBits === expectedMask)),
          s"dma_s${s}_burst_masks_consistent")
        def addressAt(beat: Referable[UInt]): Referable[Bits] =
          val delta = (beat << sSize(s)).asBits.bits(11, 0).asUInt
          val sum = (aligned.asUInt + delta).asBits.bits(11, 0)
          val wrapped = (start & ~wrapMask) | (sum & wrapMask)
          sStartAddr(s).asBits.bits(63, 12) ## (isFixed | (beat === 0.U(8))).?(start, isWrap.?(wrapped, sum))
        val expected = addressAt(sBeat(s))
        // A split write sends the preceding line while the next beat waits for its response.
        val sendingPrevious = (sState(s) >= 5.U(4)) & (sState(s) <= 7.U(4)) & !sWrDone(s)
        val previous = addressAt((sBeat(s) - 1.U(8)).asBits.bits(7, 0).asUInt)
        val line = sendingPrevious.?(previous.bits(63, 6), expected.bits(63, 6))
        DitDahA1Formal.assertActive(!activeOk | ((sAddr(s).asBits === expected) &
          (sLineAddr(s).asBits.bits(63, 6) === line)), s"dma_s${s}_exact_beat_and_line")
        // Multi-beat INCR (beat > 0) and all WRAP beats (including beat 0) are size-aligned
        val activeAlignedBeat = activeOk & ((isIncr & (sBeat(s) =/= 0.U(8))) | isWrap)
        for sz <- 1 to axiSizeLog do
          DitDahA1Formal.assertActive(
            !(activeAlignedBeat & (sSize(s) === sz.U(3))) | (sAddr(s).asBits.bits(sz - 1, 0) === 0.B(sz)),
            s"dma_s${s}_beat_aligned_s$sz"
          )

      val rIdMatch = slots.map(s => (rSlot === s.U(slotBits)) & rEligible(s) & (axi.r.bits.id === sId(s))).reduce(_ | _)
      val bIdMatch = slots.map(s => (bSlot === s.U(slotBits)) & bEligible(s) & (axi.b.bits.id === sId(s))).reduce(_ | _)
      DitDahA1Formal.assertActive((axi.r.valid === rEligible.reduce(_ | _)) & (!axi.r.valid | rIdMatch), "dma_r_id_matches_eligible_slot")
      DitDahA1Formal.assertActive((axi.b.valid === bEligible.reduce(_ | _)) & (!axi.b.valid | bIdMatch), "dma_b_id_matches_eligible_slot")
      val curRBeat = Wire(UInt(8)); curRBeat := sBeat(0)
      val curRLen = Wire(UInt(8)); curRLen := sLen(0)
      for s <- 1 until maxOut do
        when(rSlot === s.U(slotBits)) { curRBeat := sBeat(s); curRLen := sLen(s) }
      DitDahA1Formal.assertActive(
        !io.dmaAxi.r.valid | (io.dmaAxi.r.bits.last === (curRBeat === curRLen)),
        "dma_r_last_matches_beat_eq_len"
      )

      // Multi-outstanding same-line serialization & lock invariants
      for i <- 0 until maxOut; j <- (i + 1) until maxOut do
        val iInFlight = (sState(i) === 2.U(4)) | (sState(i) === 6.U(4)) | (sState(i) === 7.U(4))
        val jInFlight = (sState(j) === 2.U(4)) | (sState(j) === 6.U(4)) | (sState(j) === 7.U(4))
        val diffLine = sLineAddr(i).asBits.bits(paHi, 6) =/= sLineAddr(j).asBits.bits(paHi, 6)
        DitDahA1Formal.assertActive(!(iInFlight & jInFlight) | diffLine, s"dma_same_line_serialized_${i}_${j}")

      if maxOut > 1 then
        for s <- 0 until maxOut do
          val isRdSt = (sState(s) === 1.U(4)) | (sState(s) === 2.U(4)) | (sState(s) === 3.U(4))
          val isWrSt = (sState(s) >= 4.U(4)) & (sState(s) <= 8.U(4))
          DitDahA1Formal.assertActive(!isRdSt | !sIsWr(s), s"dma_s${s}_rd_state_not_wr")
          DitDahA1Formal.assertActive(!isWrSt | sIsWr(s), s"dma_s${s}_wr_state_is_wr")
          DitDahA1Formal.assertActive((sState(s) =/= 4.U(4)) | !sWrDone(s), s"dma_s${s}_collect_not_done")
          DitDahA1Formal.assertActive((sState(s) =/= 8.U(4)) | sWrDone(s), s"dma_s${s}_sendb_is_done")
        val wFifoExp = (0 until maxOut).map(s =>
          ((sState(s) =/= 0.U(4)) & sIsWr(s) & !sWrDone(s)).?(1.U(slotBits + 1), 0.U(slotBits + 1))
        ).reduce((a, b) => (a + b).asBits.bits(slotBits, 0).asUInt)
        DitDahA1Formal.assertActive(wCnt === wFifoExp, "dma_wfifo_cnt_exact")
        DitDahA1Formal.assertActive(wCnt <= maxOut.U(slotBits + 1), "dma_wfifo_cnt_bound")
        val expWTail = ((0.B(1) ## wHead.asBits).asUInt + wCnt).asBits.bits(slotBits - 1, 0).asUInt
        DitDahA1Formal.assertActive(wTail === expWTail, "dma_wfifo_tail_exact")
        val wFifoSlots = (0 until maxOut).map { off =>
          val ptr = (wHead + off.U(slotBits)).asBits.bits(slotBits - 1, 0).asUInt
          val sl = Wire(UInt(slotBits)); sl := wFifo(0)
          for i <- 1 until maxOut do when(ptr === i.U(slotBits)) { sl := wFifo(i) }
          sl
        }
        for off <- 0 until maxOut do
          val inFifo = off.U(slotBits + 1) < wCnt
          val entryValid = (0 until maxOut).map(s =>
            (wFifoSlots(off) === s.U(slotBits)) & (sState(s) =/= 0.U(4)) & sIsWr(s) & !sWrDone(s)).reduce(_ | _)
          DitDahA1Formal.assertActive(!inFifo | entryValid, s"dma_wfifo_entry_${off}_valid")
        for a <- 0 until maxOut; b <- (a + 1) until maxOut do
          val bothIn = b.U(slotBits + 1) < wCnt
          DitDahA1Formal.assertActive(!bothIn | (wFifoSlots(a) =/= wFifoSlots(b)), s"dma_wfifo_distinct_${a}_${b}")
        val reqLockOk = (0 until maxOut).map(s => (reqLockSlot === s.U(slotBits)) & ((sState(s) === 1.U(4)) | (sState(s) === 5.U(4)))).reduce(_ | _)
        val datLockOk = (0 until maxOut).map(s => (datOutLockSlot === s.U(slotBits)) & (sState(s) === 6.U(4))).reduce(_ | _)
        val rLockOk = (0 until maxOut).map(s => (rLockSlot === s.U(slotBits)) & (sState(s) === 3.U(4)) & (sOlderSameId(s) === 0.B(maxOut))).reduce(_ | _)
        val bLockOk = (0 until maxOut).map(s => (bLockSlot === s.U(slotBits)) & (sState(s) === 8.U(4)) & (sOlderSameId(s) === 0.B(maxOut))).reduce(_ | _)
        DitDahA1Formal.assertActive(!reqLock | reqLockOk, "dma_req_lock_valid")
        DitDahA1Formal.assertActive(!datOutLock | datLockOk, "dma_dat_lock_valid")
        DitDahA1Formal.assertActive(!rLock | rLockOk, "dma_r_lock_valid")
        DitDahA1Formal.assertActive(!bLock | bLockOk, "dma_b_lock_valid")
        // Locked REQ slot never conflicts with an already in-flight slot on the same 64B line
        for s <- 0 until maxOut; k <- 0 until maxOut if k != s do
          val kInFlight = (sState(k) === 2.U(4)) | (sState(k) === 6.U(4)) | (sState(k) === 7.U(4))
          val diffLine = sLineAddr(s).asBits.bits(paHi, 6) =/= sLineAddr(k).asBits.bits(paHi, 6)
          DitDahA1Formal.assertActive(
            !(reqLock & (reqLockSlot === s.U(slotBits)) & kInFlight) | diffLine,
            s"dma_req_lock_no_line_conflict_${s}_${k}"
          )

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
      val anyWrap = (0 until maxOut).map(s => (sState(s) =/= 0.U(4)) & sBurstOk(s) & (sBurst(s) === 2.U(2)) & (sBeat(s) =/= 0.U(8))).reduce(_ | _)
      val anyFixed = (0 until maxOut).map(s => (sState(s) =/= 0.U(4)) & sBurstOk(s) & (sBurst(s) === 0.U(2)) & (sBeat(s) =/= 0.U(8))).reduce(_ | _)
      DitDahA1Formal.coverActive(anyWrap, "dma_cover_wrap_burst")
      DitDahA1Formal.coverActive(anyFixed, "dma_cover_fixed_burst")
      if maxOut > 1 then
        val activeCnt = sState.map(s => (s =/= 0.U(4)).?(1.U(3), 0.U(3))).reduce((a, b) => (a + b).asBits.bits(2, 0).asUInt)
        DitDahA1Formal.coverActive(activeCnt >= 2.U(3), "dma_cover_multi_outstanding")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        sState.head =/= 0.U(4),
        sState.head === 0.U(4),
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
    val rowBits = capacityBits - beatBits
    val sectors = 64 / (parameter.axiDataBits / 8)
    val axiBits = parameter.axiDataBits
    val axiBytes = axiBits / 8

    DitDahA1Formal.assume(parameter):
      val up = io.upstream
      val (upArBits, upArWidth) = packAxiAddress(parameter.axiParameter, up.ar.bits)
      DitDahA1Formal.assumeDecoupledStable(
        up.ar.valid, up.ar.ready, upArBits, upArWidth, "sc_assume_up_ar_stable"
      )
      val (upAwBits, upAwWidth) = packAxiAddress(parameter.axiParameter, up.aw.bits)
      DitDahA1Formal.assumeDecoupledStable(
        up.aw.valid, up.aw.ready, upAwBits, upAwWidth, "sc_assume_up_aw_stable"
      )
      val upWBits = up.w.bits.data.asBits ## up.w.bits.strb.asBits ## up.w.bits.last.asBits
      DitDahA1Formal.assumeDecoupledStable(
        up.w.valid, up.w.ready, upWBits, axiBits + axiBytes + 1, "sc_assume_up_w_stable"
      )

    DitDahA1Formal.safety(parameter):
      // Downstream read data is unconstrained and unused during reset in the cache proof.
      val row = Reg(UInt(rowBits))
      when(io.reset.asBool) { row := io.downstream.r.bits.data.asBits.bits(rowBits - 1, 0).asUInt }
      val rowValid = (valid.asUInt >> row).asBits.bit(0)
      val rowSet = row.asBits.bits(rowBits - 1, 6 - beatBits)
      val mustRetain = RegInit(false.B)
      val upAwFire = io.upstream.aw.valid & io.upstream.aw.ready
      val is64bBurstWr = upAwFire & (io.upstream.aw.bits.burst === 1.U(2)) &
        (io.upstream.aw.bits.size === beatBits.U(3)) &
        (io.upstream.aw.bits.len === (sectors - 1).U(8)) &
        (io.upstream.aw.bits.addr.asBits.bits(5, 0) === 0.B(6))
      val wrSet = io.upstream.aw.bits.addr.asBits.bits(capacityBits - 1, 6)
      mustRetain := is64bBurstWr & rowValid & (rowSet =/= wrSet)
      DitDahA1Formal.assertActive(!mustRetain | rowValid, "sc_64b_burst_write_no_full_l2_flush")
      val (arBits, arWidth) = packAxiAddress(parameter.axiParameter, io.downstream.ar.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.downstream.ar.valid, io.downstream.ar.ready, arBits, arWidth, "sc_down_ar_stable"
      )
      val (awBits, awWidth) = packAxiAddress(parameter.axiParameter, io.downstream.aw.bits)
      DitDahA1Formal.assertDecoupledStable(
        io.downstream.aw.valid, io.downstream.aw.ready, awBits, awWidth, "sc_down_aw_stable"
      )
      val wBits = io.downstream.w.bits.data.asBits ## io.downstream.w.bits.strb.asBits ## io.downstream.w.bits.last.asBits
      DitDahA1Formal.assertDecoupledStable(
        io.downstream.w.valid, io.downstream.w.ready, wBits, axiBits + axiBytes + 1, "sc_down_w_stable"
      )

    DitDahA1Formal.cover(parameter):
      val upAwFire = io.upstream.aw.valid & io.upstream.aw.ready
      DitDahA1Formal.coverActive(
        upAwFire & (io.upstream.aw.bits.len === (sectors - 1).U(8)) & (valid =/= 0.B(valid.width)),
        "sc_cover_64b_burst_write_with_valid_l2"
      )

  def singleClusterDmaCoord(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1SingleClusterDmaCoordIO],
    state: Referable[UInt],
    dmaReq: Referable[CoherentReq],
    dmaPort: Referable[UInt],
    portReqLock: Seq[Referable[Bool]],
    portReqLockDma: Seq[Referable[Bool]],
    snpLock: Referable[Bool],
    waitStaleWb: Referable[Bool]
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
        DitDahA1Formal.assumeActive(
          !cl.req.valid | !cl.req.bits.srcId.asBits.bit(3),
          s"scdma_assume_p${p}_cl_src_not_dma"
        )
        val (clDatBits, clDatW) = packCoherentDat(lp, cl.datOut.bits)
        DitDahA1Formal.assumeDecoupledStable(
          cl.datOut.valid, cl.datOut.ready, clDatBits, clDatW, s"scdma_assume_p${p}_cl_dat_stable"
        )

    DitDahA1Formal.safety(parameter):
      DitDahA1Formal.assertActive(state <= 10.U(4), "scdma_state_in_range")
      DitDahA1Formal.assertActive(!snpLock | (state === 2.U(4)), "scdma_snp_lock_implies_state2")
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
        val (snpKey, snpW) = packCoherentSnp(lp, cl.snp.bits)
        DitDahA1Formal.assertDecoupledStable(
          cl.snp.valid, cl.snp.ready, snpKey, snpW, s"scdma_p${p}_cl_snp_stable"
        )
        // Same-line lock, bounded drain in states 2/6, and snpDrive vs clReqLock/cl.req fire mutual exclusion
        val isTgt = if nPorts == 1 then true.B else dmaPort === p.U(portBits)
        val clLocked = portReqLock(p) & !portReqLockDma(p)
        val sameLine = cl.req.bits.addr.asBits.bits(paHi, 6) === dmaReq.addr.asBits.bits(paHi, 6)
        val nonWb = cl.req.bits.opcode =/= CoherentReqOp.WriteBackFull.U(4)
        DitDahA1Formal.assertActive(
          !((state =/= 0.U(4)) & !waitStaleWb & isTgt & sameLine & nonWb & cl.req.valid & cl.req.ready),
          s"scdma_p${p}_no_same_line_race"
        )
        DitDahA1Formal.assertActive(
          !((state =/= 0.U(4)) & !waitStaleWb & isTgt & clLocked & sameLine & nonWb & cl.req.valid),
          s"scdma_p${p}_no_locked_same_line"
        )
        DitDahA1Formal.assertActive(
          !clLocked | cl.req.valid,
          s"scdma_p${p}_cl_lock_implies_valid"
        )
        DitDahA1Formal.assertActive(
          !(snpLock & isTgt & clLocked),
          s"scdma_p${p}_no_snp_lock_and_cl_lock"
        )
        DitDahA1Formal.assertActive(
          !(cl.snp.valid & clLocked),
          s"scdma_p${p}_no_snp_during_cl_lock"
        )
        DitDahA1Formal.assertActive(
          !(cl.snp.valid & cl.req.valid & cl.req.ready),
          s"scdma_p${p}_no_snp_and_cl_req_fire"
        )
        DitDahA1Formal.assertActive(
          !(((state === 2.U(4)) | (state === 4.U(4)) | (state === 6.U(4))) & !waitStaleWb & isTgt & !clLocked & nonWb & cl.req.valid & cl.req.ready),
          s"scdma_p${p}_drain_blocks_non_wb"
        )
        val dmaLocked = portReqLock(p) & portReqLockDma(p)
        DitDahA1Formal.assertActive(
          !(dmaLocked & (!isTgt | !((state === 4.U(4)) | (state === 6.U(4))))),
          s"scdma_p${p}_dma_lock_implies_req_state"
        )
        DitDahA1Formal.assertActive(
          !(dmaLocked & waitStaleWb),
          s"scdma_p${p}_no_dma_lock_during_wait_stale_wb"
        )
        DitDahA1Formal.assertActive(
          !(waitStaleWb & isTgt & mm.req.valid & (mm.req.bits.srcId === 8.U(lp.nodeIdBits))),
          s"scdma_p${p}_wait_stale_wb_blocks_dma_wb"
        )
      DitDahA1Formal.assertActive(
        !waitStaleWb | (state === 2.U(4)) | (state === 3.U(4)),
        "scdma_wait_stale_wb_only_in_s2_s3"
      )
      DitDahA1Formal.assertActive(
        !((state === 0.U(4)) & waitStaleWb),
        "scdma_wait_stale_wb_cleared_on_idle"
      )

    DitDahA1Formal.cover(parameter):
      DitDahA1Formal.coverActive(state === 2.U(4), "scdma_cover_snoop_cluster")
      DitDahA1Formal.coverActive(state === 6.U(4), "scdma_cover_writeback_dram")
      val staleAccepted = (0 until nPorts).map { p =>
        val cl = io.clusterLinks(p)
        val target = if nPorts == 1 then true.B else dmaPort === p.U(portBits)
        target & cl.req.valid & cl.req.ready & (cl.req.bits.opcode === CoherentReqOp.WriteBackFull.U(4)) &
          (cl.req.bits.addr.asBits.bits(paHi, 6) === dmaReq.addr.asBits.bits(paHi, 6))
      }.reduce(_ | _)
      DitDahA1Formal.coverActive(waitStaleWb & staleAccepted, "scdma_cover_wait_stale_wb_accepted")
      val state3AllowsWb = (0 until nPorts).map { p =>
        val cl = io.clusterLinks(p)
        val isTgt = if nPorts == 1 then true.B else dmaPort === p.U(portBits)
        (state === 3.U(4)) & isTgt & cl.req.valid & cl.req.ready & (cl.req.bits.opcode === CoherentReqOp.WriteBackFull.U(4))
      }.reduce(_ | _)
      DitDahA1Formal.coverActive(state3AllowsWb, "scdma_cover_state3_allows_wb")

    DitDahA1Formal.liveness(parameter):
      DitDahA1Formal.assertEventually(
        state =/= 0.U(4),
        state === 0.U(4),
        "scdma_live_returns_idle"
      )
