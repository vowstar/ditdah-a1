// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
package com.vowstar.ditdah.a1

import java.lang.foreign.Arena
import me.jiuyang.zaozi.*
import me.jiuyang.zaozi.default.{*, given}
import me.jiuyang.zaozi.reftpe.*
import me.jiuyang.zaozi.valuetpe.*
import org.llvm.mlir.scalalib.capi.ir.{Block, Context}

/** Whitebox Formal-layer properties for scalar core, cache, coherence, and CSR units. */
object DitDahA1CoreFormal:
  def dataCache(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1DataCacheIO],
    indexBits: Int,
    words: Int,
    state: Referable[UInt],
    valid: Referable[Bits],
    dirtyLines: Option[Referable[Bits]],
    probeState: Option[Referable[UInt]],
    parkedValid: Option[Referable[Bool]],
    replayValid: Option[Referable[Bool]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    io.probe.clean.foreach { clean =>
      val ways = parameter.dCacheWays
      val wayWords = words / ways
      DitDahA1Formal.safety(parameter):
        val cleanOk = (dirtyLines.map(_ === 0.B(words / 8)).getOrElse(true.B)) &
          (state === 0.U(3)) &
          (probeState.map(_ === 0.U(3)).getOrElse(true.B)) &
          !io.upstream.request.valid &
          !parkedValid.getOrElse(false.B) &
          !replayValid.getOrElse(false.B)
        DitDahA1Formal.assertActive(!clean | cleanOk, "dcache_probe_clean_idle_and_clean")

        io.probe.dropSet.foreach { dropSet =>
          val prevDrop = RegInit(false.B)
          val prevSetIdx = Reg(UInt(indexBits))
          prevDrop := dropSet & clean
          prevSetIdx := io.probe.request.bits.address.asBits.bits(indexBits + 5, 6).asUInt
          val shift = (prevSetIdx.asBits ## 0.B(3)).asUInt
          for w <- 0 until ways do
            val wayBits = valid.bits((w + 1) * wayWords - 1, w * wayWords)
            val lineValid = (wayBits.asUInt >> shift).asBits.bits(7, 0)
            DitDahA1Formal.assertActive(!prevDrop | (lineValid === 0.B(8)), s"dcache_drop_set_clears_way_$w")
        }

      DitDahA1Formal.liveness(parameter):
        DitDahA1Formal.assertEventually(state =/= 0.U(3), state === 0.U(3), "dcache_live_returns_idle")
    }

  def coherence(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1CoherenceIO],
    state: Referable[UInt],
    coherent: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    io.probe(0).dropSet.foreach { dropSet =>
      DitDahA1Formal.safety(parameter):
        val clean = io.probe(0).clean.get
        val req = io.upstream.request.bits
        val wide = req.wide.get
        val directCond = clean & wide & !req.atomic & (req.cacheOperation === 0.U(2))
        DitDahA1Formal.assertActive(
          !dropSet | ((state === 0.U(3)) & io.upstream.request.valid & coherent & directCond & req.write &
            (io.probe(0).request.bits.address === req.address)),
          "coh_drop_set_preconditions"
        )
        DitDahA1Formal.assertActive(
          !((state === 0.U(3)) & io.upstream.request.valid & coherent & io.downstream.request.valid) |
            (directCond & (!req.write | dropSet)),
          "coh_direct_wide_bypass_preconditions"
        )
        val prevState0 = RegInit(false.B)
        val prevDirect = RegInit(false.B)
        prevState0 := state === 0.U(3)
        prevDirect := directCond
        DitDahA1Formal.assertActive(
          !(prevState0 & (state === 4.U(3))) | prevDirect,
          "coh_state0_to_state4_requires_direct_wide"
        )

      DitDahA1Formal.cover(parameter):
        val prevState0 = RegInit(false.B)
        prevState0 := state === 0.U(3)
        DitDahA1Formal.coverActive(dropSet & io.downstream.request.ready, "coh_cover_drop_set_fire")
        DitDahA1Formal.coverActive(prevState0 & (state === 4.U(3)), "coh_cover_direct_wide_state4")

      DitDahA1Formal.liveness(parameter):
        DitDahA1Formal.assertEventually(state =/= 0.U(3), state === 0.U(3), "coh_live_returns_idle")
    }

  def fetch(
    parameter: DitDahA1Parameter,
    io: Interface[DitDahA1FetchIO],
    allowDemand: Referable[Bool],
    demandPbmt: Referable[UInt],
    cacheEmpty: Referable[Bool]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    if parameter.enableSvpbmt then
      DitDahA1Formal.safety(parameter):
        DitDahA1Formal.assertActive(
          !((demandPbmt === 2.U(2)) & (!cacheEmpty | !io.allowNonIdempotent.getOrElse(true.B))) | !allowDemand,
          "fetch_pbmt_io_requires_empty_and_allow_non_idempotent"
        )

  def csr(
    parameter: DitDahA1Parameter,
    hgatp: Option[Referable[UInt]]
  )(using
    Arena, Context, Block, InstanceContext, ClockScope, ResetScope, Seq[LayerTree],
    sourcecode.File, sourcecode.Line, sourcecode.Name.Machine
  ): Unit =
    hgatp.foreach { h =>
      val sv48 = parameter.virtualAddressBits == 48
      DitDahA1Formal.safety(parameter):
        val mode = h.asBits.bits(63, 60)
        val legalMode = (mode === 0.B(4)) | (mode === 8.B(4)) | (if sv48 then (mode === 9.B(4)) else false.B)
        DitDahA1Formal.assertActive(legalMode, "csr_hgatp_legal_mode")
        DitDahA1Formal.assertActive((mode =/= 0.B(4)) | (h === 0.U(64)), "csr_hgatp_bare_zero")
        DitDahA1Formal.assertActive(h.asBits.bits(59, 44) === 0.B(16), "csr_hgatp_vmid_zero")
        DitDahA1Formal.assertActive(h.asBits.bits(1, 0) === 0.B(2), "csr_hgatp_16k_aligned")
    }
