#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Detached-CPU single-cycle RVWMO litmus suite and high-density coherence torture.

Drives three detached real RTL coherence fabrics compiled with Formal/Safety SVA
assertions (`verilator --assert`) and zero CPU pipeline overhead:
  1. Detached CHI-E Crossbar (4 RN-F + 1 RN-I + ChiIcn[Crossbar] + ChiHnf + ChiSnfAxiBridge)
  2. Detached CHI-E Ring     (4 RN-F + 1 RN-I + ChiIcn[Ring]     + ChiHnf + ChiSnfAxiBridge)
  3. Detached Cluster L1D/L2 (2x DitDahA1ClusterL2Bank + DitDahA1HomeNode + CoherentLinkAxiBridge)

Executes the full RVWMO litmus catalog (MP, SB, LB, IRIW, WRC, RWC, 2+2W, ISA2,
CoRR, CoRW, CoWR, CoWW, AMOADD, AMOSWAP, LR/SC) with randomized initial cache
states, same-cycle multi-node launch, randomized OOO memory latency, concurrent
RN-I DMA noise, and periodic SYSCOREQ disconnect/reconnect, followed by 50,000+
single-cycle randomized cacheline torture transactions per fabric.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "test" / "coherence_bus"))

from detached_fabric import (  # noqa: E402
    compile_verilator_with_sva,
    elaborate_detached_chi_fabric,
    elaborate_detached_cluster_homenode,
)


# Official RVWMO Litmus Specification Table (RISC-V Unprivileged ISA, RVWMO)
RVWMO_CATALOG: list[dict] = [
    {"name": "MP+fence",   "category": "ordering",  "threads": 2, "axiom": "PPO (FENCE w,w; FENCE r,r)", "forbidden": "r0=1, r1=0",           "must_be_zero": True},
    {"name": "MP",         "category": "ordering",  "threads": 2, "axiom": "Unfenced (SB allowed)",       "forbidden": "r0=1, r1=0 (allowed)", "must_be_zero": False},
    {"name": "SB+fence",   "category": "ordering",  "threads": 2, "axiom": "PPO (FENCE w,r)",             "forbidden": "r0=0, r1=0",           "must_be_zero": True},
    {"name": "SB",         "category": "ordering",  "threads": 2, "axiom": "Unfenced (SB allowed)",       "forbidden": "r0=0, r1=0 (allowed)", "must_be_zero": False},
    {"name": "LB+fence",   "category": "ordering",  "threads": 2, "axiom": "PPO (FENCE r,w)",             "forbidden": "r0=1, r1=1",           "must_be_zero": True},
    {"name": "LB",         "category": "ordering",  "threads": 2, "axiom": "Load-Value / No-Thin-Air",    "forbidden": "r0=1, r1=1",           "must_be_zero": True},
    {"name": "IRIW+fence", "category": "mca",       "threads": 4, "axiom": "Multi-Copy Atomicity",        "forbidden": "1,0,1,0",              "must_be_zero": True},
    {"name": "WRC+fence",  "category": "mca",       "threads": 3, "axiom": "Multi-Copy Atomicity",        "forbidden": "r0=1, r1=1, r2=0",     "must_be_zero": True},
    {"name": "RWC+fence",  "category": "mca",       "threads": 3, "axiom": "Multi-Copy Atomicity",        "forbidden": "r0=1, r1=0, r2=0",     "must_be_zero": True},
    {"name": "2+2W+fence", "category": "ordering",  "threads": 2, "axiom": "PPO + Coherence",             "forbidden": "X=1, Y=1",             "must_be_zero": True},
    {"name": "ISA2+fence", "category": "mca",       "threads": 3, "axiom": "Multi-Copy Atomicity",        "forbidden": "r0=1, r1=1, r2=0",     "must_be_zero": True},
    {"name": "CoRR",       "category": "coherence", "threads": 2, "axiom": "Coherence (Read-Read)",       "forbidden": "r0=1, r1=0",           "must_be_zero": True},
    {"name": "CoRW",       "category": "coherence", "threads": 2, "axiom": "Coherence (Read-Write)",      "forbidden": "r0=2 or stale final",  "must_be_zero": True},
    {"name": "CoWR",       "category": "coherence", "threads": 2, "axiom": "Coherence (Write-Read)",      "forbidden": "r0=0",                 "must_be_zero": True},
    {"name": "CoWW",       "category": "coherence", "threads": 2, "axiom": "Coherence (Write-Write)",     "forbidden": "final X=1",            "must_be_zero": True},
    {"name": "AMOADD",     "category": "atomic",    "threads": 4, "axiom": "Atomicity Axiom (AMO)",       "forbidden": "lost/dup increment",   "must_be_zero": True},
    {"name": "AMOSWAP",    "category": "atomic",    "threads": 4, "axiom": "Atomicity Axiom (AMO)",       "forbidden": "lost/dup token",       "must_be_zero": True},
    {"name": "LR_SC",      "category": "atomic",    "threads": 4, "axiom": "Atomicity Axiom (LR/SC)",     "forbidden": "dual-SC/lost update",  "must_be_zero": True},
]


# ---------------------------------------------------------------------------
# C++ Driver 1: Detached 4-RN-F + 1-RN-I CHI-E Crossbar & Ring Litmus + Torture
# ---------------------------------------------------------------------------

def _chi_litmus_cpp(top_name: str) -> str:
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
// Detached 4-RN-F + 1-RN-I single-cycle RVWMO litmus & torture driver for {top_name}.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <set>
#include <string>
#include <vector>
#include "V{top_name}.h"
#include "verilated.h"

// Addresses chosen inside HN-F SAM [0x0..0x4000_0000); X and Y alias set 0 (dirEntries=8 -> stride 0x200)
// to stress back-invalidation alongside distinct-set addresses Z and D (DMA noise).
static constexpr uint64_t ADDR_X = 0x00000000ULL;
static constexpr uint64_t ADDR_Y = 0x00000040ULL;
static constexpr uint64_t ADDR_Z = 0x00000080ULL;
static constexpr uint64_t ADDR_A = 0x00000200ULL; // aliases ADDR_X in 8-entry directory!
static constexpr uint64_t ADDR_D = 0x00000100ULL; // dedicated RN-I DMA target line

static constexpr int N_RNF = 4;

enum class CState {{ I, SC, UC, UD, SD }};

struct CacheLine {{
    CState st = CState::I;
    uint64_t val = 0;
}};

struct PendingSnp {{
    bool active = false;
    uint8_t op = 0;
    uint64_t addr = 0;
    bool inv = false;
    bool retToSrc = false;
    int delay = 0;
    bool hit = false;
    bool dirty = false;
    uint64_t data = 0;
    int datBeat = 0;
    bool datSent = false;
    bool rspSent = false;
}};

struct StoreBufEntry {{
    uint64_t addr;
    uint64_t val;
    int delay;
}};

struct RnfNode {{
    std::map<uint64_t, CacheLine> cache;
    std::deque<StoreBufEntry> sbuf;
    bool syscoReq = true;
    bool resValid = false;
    uint64_t resAddr = 0;
    uint8_t nextTxn = 1;
    // Active CHI demand request
    bool reqBusy = false;
    bool reqSent = false;
    uint8_t reqOp = 0;
    uint8_t reqTxn = 0;
    uint64_t reqAddr = 0;
    uint64_t reqWbVal = 0;
    bool reqWbNeedDat = false;
    bool reqWbCancelled = false;
    bool reqSnpInv = false;
    int reqWbBeat = 0;
    bool reqGotRsp = false;
    int reqRdBeats = 0;
    uint64_t reqRdVal = 0;
    bool reqRdDirty = false;
    bool reqRdExcl = false;
    bool reqDone = false;
    PendingSnp snp;
}};

struct AxiRdJob {{
    uint64_t addr;
    uint8_t id;
    uint8_t len;
    uint8_t beat;
    int delay;
}};

static uint64_t g_rng = 0x20261216C0FFEEULL;
static uint32_t rng32() {{
    g_rng ^= g_rng << 13; g_rng ^= g_rng >> 7; g_rng ^= g_rng << 17;
    return static_cast<uint32_t>(g_rng & 0xffffffffULL);
}}

static void fill_256(VlWide<8>& dst, uint64_t v) {{
    for (int i = 0; i < 8; ++i) dst[i] = (i & 1) ? static_cast<uint32_t>(v >> 32) : static_cast<uint32_t>(v & 0xffffffffULL);
}}
static uint64_t read_256(const VlWide<8>& src) {{
    return static_cast<uint64_t>(src[0]) | (static_cast<uint64_t>(src[1]) << 32);
}}

struct ChiBus {{
    V{top_name}* dut = nullptr;
    std::array<RnfNode, N_RNF> rnfs;
    std::map<uint64_t, uint64_t> dram;
    std::vector<AxiRdJob> axi_rds;
    bool aw_hold = false;
    uint64_t aw_addr = 0;
    uint8_t aw_id = 0, aw_len = 0, aw_beat = 0;
    bool b_pend = false;
    uint8_t b_id = 0;
    int b_delay = 0;

    // Background RN-I DMA state
    bool dma_busy = false, dma_wr = false, dma_ar_sent = false, dma_aw_sent = false;
    uint64_t dma_addr = ADDR_D, dma_val = 0, dma_rd_val = 0;
    int dma_w_beat = 0, dma_r_beats = 0;
    bool dma_noise_en = false;
    uint64_t dma_expected_d = 0;
    uint64_t dma_txns = 0;

    uint64_t cycles = 0;
    uint64_t snoops = 0;
    uint64_t sysco_toggles = 0;

    void reset_all() {{
        dut->reset = 1;
        for (int i = 0; i < N_RNF; ++i) rnfs[i] = RnfNode{{}};
        dram.clear();
        for (uint64_t a : {{ADDR_X, ADDR_Y, ADDR_Z, ADDR_A, ADDR_D}}) dram[a] = 0;
        axi_rds.clear();
        aw_hold = false; b_pend = false;
        dma_busy = false; dma_expected_d = 0;
        set_rnf_defaults();
        dut->rnf0_linkEnable = 1; dut->rnf1_linkEnable = 1; dut->rnf2_linkEnable = 1; dut->rnf3_linkEnable = 1;
        dut->rni0_txEnable = 1;
        dut->rni0_dmaAxi_aw_valid = 0; dut->rni0_dmaAxi_w_valid = 0; dut->rni0_dmaAxi_b_ready = 1;
        dut->rni0_dmaAxi_ar_valid = 0; dut->rni0_dmaAxi_r_ready = 1;
        dut->snf0_axi_aw_ready = 1; dut->snf0_axi_w_ready = 1; dut->snf0_axi_b_valid = 0;
        dut->snf0_axi_ar_ready = 1; dut->snf0_axi_r_valid = 0;
        for (int i = 0; i < 10; ++i) {{ dut->clock = 0; dut->eval(); dut->clock = 1; dut->eval(); }}
        dut->reset = 0;
        int lim = 300;
        while ((dut->rnf0_syscoAckOut == 0 || dut->rnf1_syscoAckOut == 0 ||
                dut->rnf2_syscoAckOut == 0 || dut->rnf3_syscoAckOut == 0) && lim-- > 0) {{
            step();
        }}
        if (lim <= 0) {{ std::fprintf(stderr, "FATAL: Timeout waiting for 4-RN-F syscoAckOut=1\\n"); std::exit(1); }}
    }}

    void set_rnf_defaults() {{
        #define RNF_DEF(I) \\
            dut->rnf##I##_syscoReqIn = 1; \\
            dut->rnf##I##_cluster_req_valid = 0; \\
            dut->rnf##I##_cluster_rspOut_valid = 0; \\
            dut->rnf##I##_cluster_datOut_valid = 0; \\
            dut->rnf##I##_cluster_snp_ready = 1; \\
            dut->rnf##I##_cluster_rspIn_ready = 1; \\
            dut->rnf##I##_cluster_datIn_ready = 1;
        RNF_DEF(0) RNF_DEF(1) RNF_DEF(2) RNF_DEF(3)
        #undef RNF_DEF
    }}

    bool rnf_sysco_ack(int i) const {{
        if (i == 0) return dut->rnf0_syscoAckOut != 0;
        if (i == 1) return dut->rnf1_syscoAckOut != 0;
        if (i == 2) return dut->rnf2_syscoAckOut != 0;
        return dut->rnf3_syscoAckOut != 0;
    }}

    void step() {{
        cycles++;
        // Enforce CHI-E SYSCOREQ disconnect contract on all 4 RN-Fs: never snoop a disconnected RN-F!
        #define CHECK_SYSCO_SNP(I) \\
            if (!dut->rnf##I##_mon_txSyscoReq && !dut->rnf##I##_mon_txSyscoAck && dut->rnf##I##_mon_rxSnp_flitV) {{ \\
                std::fprintf(stderr, "FAIL cyc=%llu: SNOOP sent to SYSCOREQ-disconnected rnf%d!\\n", (unsigned long long)cycles, I); \\
                std::exit(1); \\
            }}
        CHECK_SYSCO_SNP(0) CHECK_SYSCO_SNP(1) CHECK_SYSCO_SNP(2) CHECK_SYSCO_SNP(3)
        #undef CHECK_SYSCO_SNP
        // Optional concurrent RN-I DMA noise on ADDR_D (never touches X/Y/Z/A!)
        if (dma_noise_en && !dma_busy && (rng32() & 7u) == 0) {{
            dma_busy = true;
            dma_wr = (rng32() & 1u) != 0;
            dma_addr = ADDR_D;
            dma_ar_sent = false; dma_aw_sent = false;
            dma_w_beat = 0; dma_r_beats = 0;
            if (dma_wr) dma_val = (dma_expected_d + 1) | 0xD0000000ULL;
        }}

        // Drive all 4 RN-Fs
        auto drive_rnf = [&](int i, auto* syscoConn,
                             auto* reqV, auto* reqOp, auto* reqTxn, auto* reqAddr, auto* reqSrc, auto* reqDst, auto* reqMask, auto* reqSize, auto* reqWr,
                             auto* snpRdy, auto* rspInRdy, auto* datInRdy,
                             auto* rspOutV, auto* rspOutOp, auto* rspOutTxn, auto* rspOutSrc, auto* rspOutDst, auto* rspOutDirty, auto* rspOutExcl,
                             auto* datOutV, auto* datOutOp, auto* datOutTxn, auto* datOutSrc, auto* datOutDst, auto* datOutBeat, auto* datOutLast, auto* datOutDirty, auto* datOutMask, VlWide<8>& datOutData) {{
            auto& r = rnfs[i];
            *syscoConn = r.syscoReq ? 1 : 0;
            *reqV = (r.reqBusy && !r.reqSent && r.syscoReq) ? 1 : 0;
            *reqOp = r.reqOp; *reqTxn = r.reqTxn; *reqAddr = r.reqAddr;
            *reqSrc = i; *reqDst = 16; *reqMask = 0xff; *reqSize = 6; *reqWr = (r.reqOp == 3) ? 1 : 0;
            *snpRdy = (!r.snp.active) ? 1 : 0;
            *rspInRdy = 1; *datInRdy = 1;

            // Snoop response priority (CoherentLink opcodes: datOut 4=CompDataFwd 1=SnpRespData 2=CopyBackWrData; rspOut 3=SnpRespI 4=SnpRespS 5=SnpRespDirtyFwd)
            bool snp_send_dat = r.snp.active && r.snp.delay == 0 && r.snp.hit && !r.snp.datSent && (r.snp.dirty || r.snp.retToSrc);
            bool snp_send_rsp = r.snp.active && r.snp.delay == 0 && !r.snp.rspSent && (!r.snp.hit || !(r.snp.dirty || r.snp.retToSrc) || r.snp.datSent);
            *rspOutV = snp_send_rsp ? 1 : 0;
            if (snp_send_rsp) {{
                *rspOutOp = (!r.snp.hit) ? 3 : (r.snp.dirty ? 5 : (r.snp.inv ? 3 : 4));
                *rspOutTxn = 0; *rspOutSrc = i; *rspOutDst = 4;
                *rspOutDirty = (r.snp.hit && r.snp.dirty) ? 1 : 0;
                *rspOutExcl = 0;
            }}
            bool wb_send_dat = !snp_send_dat && r.reqBusy && r.reqSent && r.reqOp == 3 && r.reqWbNeedDat && r.reqWbBeat < 2;
            if (snp_send_dat) {{
                *datOutV = 1; *datOutOp = r.snp.retToSrc ? 4 : 1; *datOutTxn = 0; *datOutSrc = i; *datOutDst = 4;
                *datOutBeat = r.snp.datBeat; *datOutLast = (r.snp.datBeat == 1) ? 1 : 0;
                *datOutDirty = r.snp.dirty ? 1 : 0; *datOutMask = 0xffffffffu;
                fill_256(datOutData, r.snp.data);
            }} else if (wb_send_dat) {{
                *datOutV = 1; *datOutOp = 2; *datOutTxn = r.reqTxn; *datOutSrc = i; *datOutDst = 4;
                *datOutBeat = r.reqWbBeat; *datOutLast = (r.reqWbBeat == 1) ? 1 : 0;
                *datOutDirty = r.reqWbCancelled ? 0 : 1; *datOutMask = 0xffffffffu;
                fill_256(datOutData, r.reqWbCancelled ? 0 : r.reqWbVal);
            }} else {{
                *datOutV = 0;
            }}
        }};

        #define DRIVE_RNF_N(I) drive_rnf(I, &dut->rnf##I##_syscoReqIn, \\
            &dut->rnf##I##_cluster_req_valid, &dut->rnf##I##_cluster_req_bits_opcode, &dut->rnf##I##_cluster_req_bits_txnId, &dut->rnf##I##_cluster_req_bits_addr, \\
            &dut->rnf##I##_cluster_req_bits_srcId, &dut->rnf##I##_cluster_req_bits_dstId, &dut->rnf##I##_cluster_req_bits_mask, &dut->rnf##I##_cluster_req_bits_size, &dut->rnf##I##_cluster_req_bits_write, \\
            &dut->rnf##I##_cluster_snp_ready, &dut->rnf##I##_cluster_rspIn_ready, &dut->rnf##I##_cluster_datIn_ready, \\
            &dut->rnf##I##_cluster_rspOut_valid, &dut->rnf##I##_cluster_rspOut_bits_opcode, &dut->rnf##I##_cluster_rspOut_bits_txnId, &dut->rnf##I##_cluster_rspOut_bits_srcId, &dut->rnf##I##_cluster_rspOut_bits_dstId, &dut->rnf##I##_cluster_rspOut_bits_dirty, &dut->rnf##I##_cluster_rspOut_bits_exclusiveOk, \\
            &dut->rnf##I##_cluster_datOut_valid, &dut->rnf##I##_cluster_datOut_bits_opcode, &dut->rnf##I##_cluster_datOut_bits_txnId, &dut->rnf##I##_cluster_datOut_bits_srcId, &dut->rnf##I##_cluster_datOut_bits_dstId, &dut->rnf##I##_cluster_datOut_bits_beat, &dut->rnf##I##_cluster_datOut_bits_last, &dut->rnf##I##_cluster_datOut_bits_dirty, &dut->rnf##I##_cluster_datOut_bits_mask, dut->rnf##I##_cluster_datOut_bits_data);
        DRIVE_RNF_N(0) DRIVE_RNF_N(1) DRIVE_RNF_N(2) DRIVE_RNF_N(3)
        #undef DRIVE_RNF_N

        // Drive RN-I DMA AXI5 master
        dut->rni0_dmaAxi_ar_valid = (dma_busy && !dma_wr && !dma_ar_sent) ? 1 : 0;
        dut->rni0_dmaAxi_ar_bits_id = 0; dut->rni0_dmaAxi_ar_bits_addr = dma_addr;
        dut->rni0_dmaAxi_ar_bits_len = 1; dut->rni0_dmaAxi_ar_bits_size = 5;
        dut->rni0_dmaAxi_ar_bits_burst = 1; dut->rni0_dmaAxi_ar_bits_cache = 0x3;
        dut->rni0_dmaAxi_r_ready = 1;
        dut->rni0_dmaAxi_aw_valid = (dma_busy && dma_wr && !dma_aw_sent) ? 1 : 0;
        dut->rni0_dmaAxi_aw_bits_id = 0; dut->rni0_dmaAxi_aw_bits_addr = dma_addr;
        dut->rni0_dmaAxi_aw_bits_len = 1; dut->rni0_dmaAxi_aw_bits_size = 5;
        dut->rni0_dmaAxi_aw_bits_burst = 1; dut->rni0_dmaAxi_aw_bits_cache = 0x3;
        dut->rni0_dmaAxi_w_valid = (dma_busy && dma_wr && dma_w_beat < 2) ? 1 : 0;
        fill_256(dut->rni0_dmaAxi_w_bits_data, dma_val);
        dut->rni0_dmaAxi_w_bits_strb = 0xffffffffu;
        dut->rni0_dmaAxi_w_bits_last = (dma_w_beat == 1) ? 1 : 0;
        dut->rni0_dmaAxi_b_ready = 1;

        // Drive SN-F AXI5 slave with randomized backpressure & OOO read latency
        dut->snf0_axi_aw_ready = (!aw_hold && !b_pend && ((rng32() & 3u) != 0)) ? 1 : 0;
        dut->snf0_axi_w_ready  = (aw_hold && ((rng32() & 3u) != 0)) ? 1 : 0;
        dut->snf0_axi_b_valid  = (b_pend && b_delay == 0) ? 1 : 0;
        dut->snf0_axi_b_bits_id = b_id; dut->snf0_axi_b_bits_resp = 0;
        dut->snf0_axi_ar_ready = (axi_rds.size() < 8 && ((rng32() & 3u) != 0)) ? 1 : 0;
        int rd_idx = -1;
        // Pick a ready read job (randomly picking from ready jobs gives OOO SN-F read latency!)
        for (int k = 0; k < (int)axi_rds.size(); ++k) {{
            if (axi_rds[k].delay == 0) {{
                if (rd_idx < 0 || (axi_rds[k].beat > 0)) {{ rd_idx = k; if (axi_rds[k].beat > 0) break; }}
            }}
        }}
        dut->snf0_axi_r_valid = (rd_idx >= 0) ? 1 : 0;
        if (rd_idx >= 0) {{
            auto& j = axi_rds[rd_idx];
            dut->snf0_axi_r_bits_id = j.id;
            dut->snf0_axi_r_bits_resp = 0;
            dut->snf0_axi_r_bits_last = (j.beat == j.len) ? 1 : 0;
            fill_256(dut->snf0_axi_r_bits_data, dram[j.addr & ~63ULL]);
        }}

        dut->clock = 0; dut->eval();

        // Sample handshakes before posedge
        bool req_fire[N_RNF], snp_fire[N_RNF], rsp_in_fire[N_RNF], dat_in_fire[N_RNF], rsp_out_fire[N_RNF], dat_out_fire[N_RNF];
        uint8_t snp_op[N_RNF], rsp_in_op[N_RNF], dat_in_beat[N_RNF], dat_out_op[N_RNF];
        uint64_t snp_addr[N_RNF], dat_in_val[N_RNF];
        bool snp_inv[N_RNF], snp_rts[N_RNF], rsp_in_excl[N_RNF], dat_in_last[N_RNF], dat_in_dirty[N_RNF], dat_in_excl[N_RNF], dat_out_last[N_RNF];
        #define SAMPLE_RNF(I) \\
            req_fire[I]     = dut->rnf##I##_cluster_req_valid && dut->rnf##I##_cluster_req_ready; \\
            snp_fire[I]     = dut->rnf##I##_cluster_snp_valid && dut->rnf##I##_cluster_snp_ready; \\
            snp_op[I]       = dut->rnf##I##_cluster_snp_bits_opcode; \\
            snp_addr[I]     = dut->rnf##I##_cluster_snp_bits_addr; \\
            snp_inv[I]      = dut->rnf##I##_cluster_snp_bits_invalidate != 0; \\
            snp_rts[I]      = dut->rnf##I##_cluster_snp_bits_retToSrc != 0; \\
            rsp_in_fire[I]  = dut->rnf##I##_cluster_rspIn_valid && dut->rnf##I##_cluster_rspIn_ready; \\
            rsp_in_op[I]    = dut->rnf##I##_cluster_rspIn_bits_opcode; \\
            rsp_in_excl[I]  = dut->rnf##I##_cluster_rspIn_bits_exclusiveOk != 0; \\
            dat_in_fire[I]  = dut->rnf##I##_cluster_datIn_valid && dut->rnf##I##_cluster_datIn_ready; \\
            dat_in_beat[I]  = dut->rnf##I##_cluster_datIn_bits_beat; \\
            dat_in_last[I]  = dut->rnf##I##_cluster_datIn_bits_last != 0; \\
            dat_in_dirty[I] = dut->rnf##I##_cluster_datIn_bits_dirty != 0; \\
            dat_in_excl[I]  = dut->rnf##I##_cluster_datIn_bits_exclusiveOk != 0; \\
            dat_in_val[I]   = read_256(dut->rnf##I##_cluster_datIn_bits_data); \\
            rsp_out_fire[I] = dut->rnf##I##_cluster_rspOut_valid && dut->rnf##I##_cluster_rspOut_ready; \\
            dat_out_fire[I] = dut->rnf##I##_cluster_datOut_valid && dut->rnf##I##_cluster_datOut_ready; \\
            dat_out_op[I]   = dut->rnf##I##_cluster_datOut_bits_opcode; \\
            dat_out_last[I] = dut->rnf##I##_cluster_datOut_bits_last != 0;
        SAMPLE_RNF(0) SAMPLE_RNF(1) SAMPLE_RNF(2) SAMPLE_RNF(3)
        #undef SAMPLE_RNF

        bool dma_ar_fire = dut->rni0_dmaAxi_ar_valid && dut->rni0_dmaAxi_ar_ready;
        bool dma_r_fire  = dut->rni0_dmaAxi_r_valid  && dut->rni0_dmaAxi_r_ready;
        bool dma_r_last  = dut->rni0_dmaAxi_r_bits_last != 0;
        uint64_t dma_r_val = read_256(dut->rni0_dmaAxi_r_bits_data);
        bool dma_aw_fire = dut->rni0_dmaAxi_aw_valid && dut->rni0_dmaAxi_aw_ready;
        bool dma_w_fire  = dut->rni0_dmaAxi_w_valid  && dut->rni0_dmaAxi_w_ready;
        bool dma_b_fire  = dut->rni0_dmaAxi_b_valid  && dut->rni0_dmaAxi_b_ready;

        bool snf_aw_fire = dut->snf0_axi_aw_valid && dut->snf0_axi_aw_ready;
        uint64_t snf_aw_addr = dut->snf0_axi_aw_bits_addr;
        uint8_t snf_aw_id = dut->snf0_axi_aw_bits_id, snf_aw_len = dut->snf0_axi_aw_bits_len;
        bool snf_w_fire  = dut->snf0_axi_w_valid  && dut->snf0_axi_w_ready;
        uint64_t snf_w_val = read_256(dut->snf0_axi_w_bits_data);
        uint32_t snf_w_strb = dut->snf0_axi_w_bits_strb;
        bool snf_w_last  = dut->snf0_axi_w_bits_last != 0;
        bool snf_b_fire  = dut->snf0_axi_b_valid  && dut->snf0_axi_b_ready;
        bool snf_ar_fire = dut->snf0_axi_ar_valid && dut->snf0_axi_ar_ready;
        uint64_t snf_ar_addr = dut->snf0_axi_ar_bits_addr;
        uint8_t snf_ar_id = dut->snf0_axi_ar_bits_id, snf_ar_len = dut->snf0_axi_ar_bits_len;
        bool snf_r_fire  = dut->snf0_axi_r_valid  && dut->snf0_axi_r_ready;

        dut->clock = 1; dut->eval();

        // Update SN-F AXI5 slave
        if (b_pend && b_delay > 0) b_delay--;
        if (snf_b_fire) b_pend = false;
        if (snf_aw_fire) {{ aw_hold = true; aw_addr = snf_aw_addr & ~63ULL; aw_id = snf_aw_id; aw_len = snf_aw_len; aw_beat = 0; }}
        if (snf_w_fire) {{
            if (snf_w_strb != 0xffffffffu) {{
                std::fprintf(stderr, "FAIL: SN-F AXI W strobe expected 0xffffffff on 64B line write, got 0x%08x!\\n", snf_w_strb);
                std::exit(1);
            }}
            if (aw_beat == 0) dram[aw_addr] = snf_w_val;
            aw_beat++;
            if (snf_w_last) {{ aw_hold = false; b_pend = true; b_id = aw_id; b_delay = rng32() % 3; }}
        }}
        for (auto& j : axi_rds) if (j.delay > 0) j.delay--;
        if (snf_ar_fire) axi_rds.push_back(AxiRdJob{{snf_ar_addr & ~63ULL, snf_ar_id, snf_ar_len, 0, (int)(rng32() % 5)}});
        if (snf_r_fire && rd_idx >= 0) {{
            if (axi_rds[rd_idx].beat == axi_rds[rd_idx].len) axi_rds.erase(axi_rds.begin() + rd_idx);
            else axi_rds[rd_idx].beat++;
        }}

        // Update RN-I DMA
        if (dma_ar_fire) dma_ar_sent = true;
        if (dma_r_fire) {{
            if (dma_r_beats == 0) dma_rd_val = dma_r_val;
            dma_r_beats++;
            if (dma_r_last) {{
                if (dma_noise_en && dma_addr == ADDR_D && dma_rd_val != dma_expected_d) {{
                    std::fprintf(stderr, "FAIL: RN-I DMA ReadNoSnp(D) got 0x%llx expected 0x%llx!\\n",
                                 (unsigned long long)dma_rd_val, (unsigned long long)dma_expected_d);
                    std::exit(1);
                }}
                dma_busy = false; dma_txns++;
            }}
        }}
        if (dma_aw_fire) dma_aw_sent = true;
        if (dma_w_fire) dma_w_beat++;
        if (dma_b_fire) {{
            if (dma_addr == ADDR_D) dma_expected_d = dma_val;
            dma_busy = false; dma_txns++;
        }}

        // Update all 4 RN-Fs
        for (int i = 0; i < N_RNF; ++i) {{
            auto& r = rnfs[i];
            if (r.snp.active && r.snp.delay > 0) r.snp.delay--;
            if (dat_out_fire[i]) {{
                if (dat_out_op[i] == 1 || dat_out_op[i] == 4) {{
                    if (dat_out_last[i]) r.snp.datSent = true;
                    else r.snp.datBeat++;
                }} else if (dat_out_op[i] == 2) {{
                    if (dat_out_last[i]) r.reqWbNeedDat = false;
                    else r.reqWbBeat++;
                }}
            }}
            if (rsp_out_fire[i] && r.snp.active) {{
                r.snp.rspSent = true;
                r.snp.active = false;
            }}
            if (snp_fire[i]) {{
                snoops++;
                uint64_t line = snp_addr[i] & ~63ULL;
                auto& cl = r.cache[line];
                bool hit_wb = (r.reqBusy && r.reqOp == 3 && !r.reqWbCancelled && (r.reqAddr & ~63ULL) == line);
                r.snp = PendingSnp{{}};
                r.snp.active = true; r.snp.op = snp_op[i]; r.snp.addr = line;
                r.snp.inv = snp_inv[i]; r.snp.retToSrc = snp_rts[i];
                r.snp.delay = rng32() % 3;
                r.snp.hit = hit_wb || (cl.st != CState::I);
                r.snp.dirty = hit_wb || (cl.st == CState::UD || cl.st == CState::SD);
                r.snp.data = hit_wb ? r.reqWbVal : cl.val;
                if (hit_wb) {{
                    r.reqWbCancelled = true;
                    if (!r.reqSent) {{
                        // WriteBackFull was not yet accepted by ChiRnf; abort locally so a stale WB is never issued after snoop handoff.
                        r.reqBusy = false;
                        r.reqDone = true;
                        r.reqWbNeedDat = false;
                    }}
                }}
                if (snp_inv[i]) {{
                    if (r.reqBusy && r.reqOp == 2 && (r.reqAddr & ~63ULL) == line) r.reqSnpInv = true;
                    if (r.resValid && r.resAddr == line) r.resValid = false;
                    cl.st = CState::I; cl.val = 0;
                }} else if (cl.st != CState::I) {{
                    cl.st = CState::SC;
                }}
            }}
            if (req_fire[i]) r.reqSent = true;
            if (rsp_in_fire[i]) {{
                if (r.reqBusy && (r.reqOp == 2 || r.reqOp == 3 || r.reqOp == 7)) {{
                    r.reqGotRsp = true;
                    if (r.reqOp == 3) {{ if (!r.reqWbNeedDat) {{ r.reqBusy = false; r.reqDone = true; }} }}
                    else {{ r.reqBusy = false; r.reqDone = true; }}
                }}
            }}
            if (r.reqBusy && r.reqOp == 3 && r.reqGotRsp && !r.reqWbNeedDat) {{
                r.reqBusy = false; r.reqDone = true;
            }}
            if (dat_in_fire[i]) {{
                if (dat_in_beat[i] == 0) {{
                    r.reqRdVal = dat_in_val[i];
                    r.reqRdDirty = dat_in_dirty[i];
                    r.reqRdExcl = dat_in_excl[i];
                }}
                r.reqRdBeats++;
                if (dat_in_last[i]) {{
                    r.reqBusy = false; r.reqDone = true;
                }}
            }}
        }}
    }}

    void start_rnf_req(int i, uint8_t op, uint64_t a, uint64_t wbVal = 0) {{
        auto& r = rnfs[i];
        r.reqBusy = true; r.reqSent = false; r.reqDone = false;
        r.reqOp = op; r.reqAddr = a; r.reqTxn = (r.nextTxn++) & 0x3f;
        r.reqWbVal = wbVal; r.reqWbNeedDat = (op == 3); r.reqWbCancelled = false; r.reqSnpInv = false; r.reqWbBeat = 0;
        r.reqGotRsp = false; r.reqRdBeats = 0; r.reqRdVal = 0;
        r.reqRdDirty = false; r.reqRdExcl = false;
    }}

    void wait_rnf(int i, const char* ctx) {{
        int lim = 5000;
        while (rnfs[i].reqBusy && lim-- > 0) step();
        if (lim <= 0) {{
            std::fprintf(stderr, "FAIL: Timeout waiting for rnf%d %s (addr=0x%llx syscoAck=%d)\\n",
                         i, ctx, (unsigned long long)rnfs[i].reqAddr, rnf_sysco_ack(i) ? 1 : 0);
            std::exit(1);
        }}
    }}

    // Flush all dirty lines across all 4 RN-Fs and invalidate all caches to clean baseline
    void flush_and_reset_lines(uint64_t vx, uint64_t vy, uint64_t vz) {{
        bool prev_noise = dma_noise_en;
        dma_noise_en = false;
        int dlim = 4000;
        while (dma_busy && dlim-- > 0) step();
        for (int i = 0; i < N_RNF; ++i) {{
            if (!rnfs[i].syscoReq) {{
                rnfs[i].syscoReq = true;
                int slim = 3000;
                while (!rnf_sysco_ack(i) && slim-- > 0) step();
            }}
            for (uint64_t a : {{ADDR_X, ADDR_Y, ADDR_Z, ADDR_A}}) {{
                auto& cl = rnfs[i].cache[a];
                if (cl.st == CState::UD || cl.st == CState::SD) {{
                    uint64_t wbv = cl.val;
                    cl.st = CState::I; cl.val = 0;
                    start_rnf_req(i, 3, a, wbv);
                    wait_rnf(i, "FlushWB");
                }} else if (cl.st == CState::SC || cl.st == CState::UC) {{
                    cl.st = CState::I; cl.val = 0;
                    start_rnf_req(i, 7, a, 0);
                    wait_rnf(i, "FlushEvict");
                }}
            }}
            rnfs[i].sbuf.clear();
            rnfs[i].resValid = false;
        }}
        int q = 2000;
        while ((aw_hold || b_pend || !axi_rds.empty() || !dut->rnf0_idle || !dut->rnf1_idle ||
                !dut->rnf2_idle || !dut->rnf3_idle || !dut->rni0_idle || !dut->icn_idle ||
                !dut->hnf0_idle || !dut->snf0_idle) && q-- > 0) step();
        for (int k = 0; k < 10; ++k) step();
        dram[ADDR_X] = vx; dram[ADDR_Y] = vy; dram[ADDR_Z] = vz; dram[ADDR_A] = 0;
        dma_noise_en = prev_noise;
    }}

    // Coherent read on RN-F i (blocking helper for setup/verification)
    uint64_t sync_read(int i, uint64_t a) {{
        auto& cl = rnfs[i].cache[a];
        if (cl.st != CState::I) return cl.val;
        start_rnf_req(i, 0, a);
        wait_rnf(i, "SyncRead");
        cl.st = rnfs[i].reqRdExcl ? (rnfs[i].reqRdDirty ? CState::UD : CState::UC)
                                  : (rnfs[i].reqRdDirty ? CState::SD : CState::SC);
        cl.val = rnfs[i].reqRdVal;
        return cl.val;
    }}

    // Coherent write on RN-F i (blocking helper for setup)
    void sync_write(int i, uint64_t a, uint64_t v) {{
        auto& cl = rnfs[i].cache[a];
        if (cl.st == CState::UC || cl.st == CState::UD) {{
            cl.st = CState::UD; cl.val = v; return;
        }}
        if (cl.st == CState::SC || cl.st == CState::SD) {{
            start_rnf_req(i, 2, a);
            wait_rnf(i, "SyncMakeUnique");
        }} else {{
            start_rnf_req(i, 1, a);
            wait_rnf(i, "SyncReadUnique");
        }}
        cl.st = CState::UD; cl.val = v;
    }}

    // Randomize initial cache placement of line a before a litmus trial (hits I/SC/UC/UD!)
    void prep_line(uint64_t a, uint64_t initVal) {{
        uint32_t m = rng32() % 5;
        if (m == 0) {{ /* keep clean in DRAM only -> DMT miss */ }}
        else if (m == 1) {{ int n = rng32() % N_RNF; sync_read(n, a); }}
        else if (m == 2) {{ int n = rng32() % N_RNF; sync_write(n, a, initVal); }}
        else if (m == 3) {{ int n0 = rng32() % N_RNF, n1 = (n0 + 1) % N_RNF; sync_read(n0, a); sync_read(n1, a); }}
        else {{ int n = rng32() % N_RNF; sync_write(n, a, initVal); sync_read((n + 1) % N_RNF, a); }}
    }}
}};

// Micro-thread program for single-cycle concurrent multi-node litmus execution
enum class OpKind {{ LD, ST, FENCE }};
struct MicroOp {{
    OpKind kind;
    uint64_t addr;
    uint64_t wval;
    int dstReg;
}};

struct ThreadRunner {{
    int node = 0;
    std::vector<MicroOp> ops;
    size_t pc = 0;
    int startDelay = 0;
    bool unfencedSB = false;
    bool waitingBus = false;
    uint8_t pendingBusOp = 0; // 0=LD, 1=ST_RU, 2=ST_MU
    uint64_t pendingAddr = 0;
    uint64_t pendingWval = 0;
    int pendingDstReg = -1;
    std::array<uint64_t, 4> regs = {{0, 0, 0, 0}};

    bool done(const ChiBus& bus) const {{
        return pc >= ops.size() && !waitingBus && bus.rnfs[node].sbuf.empty();
    }}
}};

static void run_litmus_threads(ChiBus& bus, std::vector<ThreadRunner>& ths) {{
    int lim = 30000;
    while (lim-- > 0) {{
        bool all_done = true;
        for (auto& th : ths) {{
            auto& r = bus.rnfs[th.node];
            // Complete active bus transaction first
            if (th.waitingBus && !r.reqBusy) {{
                th.waitingBus = false;
                auto& cl = r.cache[th.pendingAddr];
                if (th.pendingBusOp == 0) {{
                    cl.st = r.reqRdExcl ? (r.reqRdDirty ? CState::UD : CState::UC)
                                        : (r.reqRdDirty ? CState::SD : CState::SC);
                    cl.val = r.reqRdVal;
                    if (th.pendingDstReg >= 0) th.regs[th.pendingDstReg] = cl.val;
                }} else {{
                    cl.st = CState::UD;
                    cl.val = th.pendingWval;
                }}
            }}

            // Drain unfenced store buffer if idle on bus
            if (!th.waitingBus && !r.reqBusy && !r.sbuf.empty()) {{
                if (r.sbuf.front().delay > 0) {{
                    r.sbuf.front().delay--;
                }} else {{
                    auto sb = r.sbuf.front();
                    auto& cl = r.cache[sb.addr];
                    if (cl.st == CState::UC || cl.st == CState::UD) {{
                        cl.st = CState::UD; cl.val = sb.val;
                        r.sbuf.pop_front();
                    }} else {{
                        r.sbuf.pop_front();
                        uint8_t op = (cl.st == CState::SC || cl.st == CState::SD) ? 2 : 1;
                        bus.start_rnf_req(th.node, op, sb.addr);
                        th.waitingBus = true; th.pendingBusOp = op;
                        th.pendingAddr = sb.addr; th.pendingWval = sb.val; th.pendingDstReg = -1;
                    }}
                }}
            }}

            // Issue next micro-op on exact same cycle across all threads!
            if (!th.waitingBus && !r.reqBusy && th.pc < th.ops.size()) {{
                if (th.startDelay > 0) {{
                    th.startDelay--;
                }} else {{
                    const auto& op = th.ops[th.pc];
                    if (op.kind == OpKind::FENCE) {{
                        if (r.sbuf.empty()) th.pc++;
                    }} else if (op.kind == OpKind::ST) {{
                        if (th.unfencedSB) {{
                            r.sbuf.push_back(StoreBufEntry{{op.addr, op.wval, (int)(2 + (rng32() % 5))}});
                            th.pc++;
                        }} else {{
                            auto& cl = r.cache[op.addr];
                            if (cl.st == CState::UC || cl.st == CState::UD) {{
                                cl.st = CState::UD; cl.val = op.wval;
                                th.pc++;
                            }} else {{
                                uint8_t bop = (cl.st == CState::SC || cl.st == CState::SD) ? 2 : 1;
                                bus.start_rnf_req(th.node, bop, op.addr);
                                th.waitingBus = true; th.pendingBusOp = bop;
                                th.pendingAddr = op.addr; th.pendingWval = op.wval; th.pendingDstReg = -1;
                                th.pc++;
                            }}
                        }}
                    }} else {{ // LD
                        // Store-buffer forwarding for same address
                        bool fwd = false;
                        for (auto it = r.sbuf.rbegin(); it != r.sbuf.rend(); ++it) {{
                            if (it->addr == op.addr) {{
                                if (op.dstReg >= 0) th.regs[op.dstReg] = it->val;
                                fwd = true; break;
                            }}
                        }}
                        if (fwd) {{
                            th.pc++;
                        }} else {{
                            auto& cl = r.cache[op.addr];
                            if (cl.st != CState::I) {{
                                if (op.dstReg >= 0) th.regs[op.dstReg] = cl.val;
                                th.pc++;
                            }} else {{
                                bus.start_rnf_req(th.node, 0, op.addr);
                                th.waitingBus = true; th.pendingBusOp = 0;
                                th.pendingAddr = op.addr; th.pendingDstReg = op.dstReg;
                                th.pc++;
                            }}
                        }}
                    }}
                }}
            }}
            if (!th.done(bus)) all_done = false;
        }}
        if (all_done) return;
        bus.step();
    }}
    std::fprintf(stderr, "FAIL: Litmus threads timed out (possible deadlock)!\\n");
    std::exit(1);
}}

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    int trials = 150;
    int torture_txns = 52000;
    if (argc >= 2) trials = std::atoi(argv[1]);
    if (argc >= 3) torture_txns = std::atoi(argv[2]);
    if (argc >= 4) g_rng = std::strtoull(argv[3], nullptr, 0) | 1ULL;

    ChiBus bus;
    bus.dut = new V{top_name};
    bus.reset_all();
    bus.dma_noise_en = true;

    auto run_named = [&](const char* name, bool must_zero, auto fn) {{
        int forbidden = 0, interesting = 0;
        for (int t = 0; t < trials; ++t) {{
            bus.flush_and_reset_lines(0, 0, 0);
            // Randomize initial cacheline states so every litmus hits DCT, DMT, back-inv!
            bus.prep_line(ADDR_X, 0);
            bus.prep_line(ADDR_Y, 0);
            if ((t & 3) == 0) bus.prep_line(ADDR_Z, 0);
            if ((t & 7) == 0) bus.prep_line(ADDR_A, 0); // directory conflict alias
            auto res = fn(t);
            if (res.first) forbidden++;
            if (res.second) interesting++;
        }}
        std::printf("LITMUS %s trials=%d forbidden=%d interesting=%d must_zero=%d\\n",
                    name, trials, forbidden, interesting, must_zero ? 1 : 0);
        if (must_zero && forbidden > 0) {{
            std::fprintf(stderr, "FAIL: RVWMO litmus %s observed %d FORBIDDEN outcomes!\\n", name, forbidden);
            return false;
        }}
        return true;
    }};

    bool ok = true;
    // 1. MP+fence (unfencedSB=true so FENCE actively drains buffered stores over the fabric)
    ok &= run_named("MP+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_Y, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::LD, ADDR_Y, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_X, 0, 1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[1].regs[0] == 1 && th[1].regs[1] == 0);
        bool intr = (th[1].regs[0] == 1 && th[1].regs[1] == 1);
        return std::make_pair(forb, intr);
    }});
    // 2. MP (unfenced)
    ok &= run_named("MP", false, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::ST, ADDR_Y, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::LD, ADDR_Y, 0, 0}}, {{OpKind::LD, ADDR_X, 0, 1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[1].regs[0] == 1 && th[1].regs[1] == 0);
        bool intr = (th[1].regs[0] == 1 && th[1].regs[1] == 1);
        return std::make_pair(forb, intr);
    }});
    // 3. SB+fence
    ok &= run_named("SB+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_Y, 0, 0}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::ST, ADDR_Y, 1, -1}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_X, 0, 0}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[0].regs[0] == 0 && th[1].regs[0] == 0);
        bool intr = (th[0].regs[0] == 1 || th[1].regs[0] == 1);
        return std::make_pair(forb, intr);
    }});
    // 4. SB (unfenced)
    ok &= run_named("SB", false, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::LD, ADDR_Y, 0, 0}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::ST, ADDR_Y, 1, -1}}, {{OpKind::LD, ADDR_X, 0, 0}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[0].regs[0] == 0 && th[1].regs[0] == 0);
        bool intr = forb;
        return std::make_pair(forb, intr);
    }});
    // 5. LB+fence
    ok &= run_named("LB+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_Y, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::LD, ADDR_Y, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_X, 1, -1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[0].regs[0] == 1 && th[1].regs[0] == 1);
        bool intr = (th[0].regs[0] == 1 || th[1].regs[0] == 1);
        return std::make_pair(forb, intr);
    }});
    // 6. LB (unfenced)
    ok &= run_named("LB", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}, {{OpKind::ST, ADDR_Y, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::LD, ADDR_Y, 0, 0}}, {{OpKind::ST, ADDR_X, 1, -1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[0].regs[0] == 1 && th[1].regs[0] == 1);
        bool intr = (th[0].regs[0] == 1 || th[1].regs[0] == 1);
        return std::make_pair(forb, intr);
    }});
    // 7. IRIW+fence (4 threads!)
    ok &= run_named("IRIW+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(4);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2; th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2; th[1].ops = {{{{OpKind::ST, ADDR_Y, 1, -1}}}};
        th[2].node = 2; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2; th[2].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_Y, 0, 1}}}};
        th[3].node = 3; th[3].unfencedSB = true; th[3].startDelay = rng32() % 2; th[3].ops = {{{{OpKind::LD, ADDR_Y, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_X, 0, 1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[2].regs[0] == 1 && th[2].regs[1] == 0 && th[3].regs[0] == 1 && th[3].regs[1] == 0);
        bool intr = (th[2].regs[0] == 1 && th[3].regs[0] == 1);
        return std::make_pair(forb, intr);
    }});
    // 8. WRC+fence (3 threads)
    ok &= run_named("WRC+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(3);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2; th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2; th[1].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_Y, 1, -1}}}};
        th[2].node = 2; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2; th[2].ops = {{{{OpKind::LD, ADDR_Y, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_X, 0, 1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 0);
        bool intr = (th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 1);
        return std::make_pair(forb, intr);
    }});
    // 9. RWC+fence (3 threads)
    ok &= run_named("RWC+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(3);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2; th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2; th[1].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_Y, 0, 1}}}};
        th[2].node = 2; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2; th[2].ops = {{{{OpKind::ST, ADDR_Y, 1, -1}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_X, 0, 0}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[1].regs[0] == 1 && th[1].regs[1] == 0 && th[2].regs[0] == 0);
        bool intr = (th[1].regs[0] == 1 && th[2].regs[0] == 1);
        return std::make_pair(forb, intr);
    }});
    // 10. 2+2W+fence
    ok &= run_named("2+2W+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_Y, 2, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::ST, ADDR_Y, 1, -1}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_X, 2, -1}}}};
        run_litmus_threads(bus, th);
        uint64_t fx = bus.sync_read(2, ADDR_X);
        uint64_t fy = bus.sync_read(3, ADDR_Y);
        bool forb = (fx == 1 && fy == 1);
        bool intr = (fx == 2 && fy == 2);
        return std::make_pair(forb, intr);
    }});
    // 11. ISA2+fence (3 threads, 3 addresses X/Y/Z)
    ok &= run_named("ISA2+fence", true, [&](int) {{
        std::vector<ThreadRunner> th(3);
        th[0].node = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_Y, 1, -1}}}};
        th[1].node = 1; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{{{OpKind::LD, ADDR_Y, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::ST, ADDR_Z, 1, -1}}}};
        th[2].node = 2; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2;
        th[2].ops = {{{{OpKind::LD, ADDR_Z, 0, 0}}, {{OpKind::FENCE, 0, 0, -1}}, {{OpKind::LD, ADDR_X, 0, 1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 0);
        bool intr = (th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 1);
        return std::make_pair(forb, intr);
    }});
    // 12. CoRR (same address, NO fence!)
    ok &= run_named("CoRR", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].startDelay = rng32() % 2; th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}}};
        th[1].node = 1; th[1].startDelay = rng32() % 2; th[1].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}, {{OpKind::LD, ADDR_X, 0, 1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[1].regs[0] == 1 && th[1].regs[1] == 0);
        bool intr = (th[1].regs[0] == 0 && th[1].regs[1] == 1);
        return std::make_pair(forb, intr);
    }});
    // 13. CoRW (same address, NO fence!)
    ok &= run_named("CoRW", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].startDelay = rng32() % 2; th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}}};
        th[1].node = 1; th[1].startDelay = rng32() % 2; th[1].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}, {{OpKind::ST, ADDR_X, 2, -1}}}};
        run_litmus_threads(bus, th);
        uint64_t fx = bus.sync_read(2, ADDR_X);
        bool forb = (th[1].regs[0] == 2) || (th[1].regs[0] == 1 && fx == 1);
        bool intr = (th[1].regs[0] == 1 && fx == 2);
        return std::make_pair(forb, intr);
    }});
    // 14. CoWR (same address, NO fence!)
    ok &= run_named("CoWR", true, [&](int) {{
        std::vector<ThreadRunner> th(2);
        th[0].node = 0; th[0].startDelay = rng32() % 2; th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::LD, ADDR_X, 0, 0}}}};
        th[1].node = 1; th[1].startDelay = rng32() % 2; th[1].ops = {{{{OpKind::ST, ADDR_X, 2, -1}}}};
        run_litmus_threads(bus, th);
        bool forb = (th[0].regs[0] == 0);
        bool intr = (th[0].regs[0] == 2);
        return std::make_pair(forb, intr);
    }});
    // 15. CoWW (same address, NO fence!)
    ok &= run_named("CoWW", true, [&](int) {{
        std::vector<ThreadRunner> th(3);
        th[0].node = 0; th[0].startDelay = 0; th[0].ops = {{{{OpKind::ST, ADDR_X, 1, -1}}, {{OpKind::ST, ADDR_X, 2, -1}}}};
        th[1].node = 1; th[1].startDelay = rng32() % 2; th[1].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}}};
        th[2].node = 2; th[2].startDelay = rng32() % 2; th[2].ops = {{{{OpKind::LD, ADDR_X, 0, 0}}}};
        run_litmus_threads(bus, th);
        uint64_t fx = bus.sync_read(3, ADDR_X);
        bool forb = (fx == 1);
        bool intr = (th[1].regs[0] == 1 && fx == 2);
        return std::make_pair(forb, intr);
    }});

    // Scope note: CHI-E AMOADD/AMOSWAP/LR_SC verify CHI cache-ownership SWMR and snoop-invalidation
    // atomicity across 4 RN-Fs; hardware AMO ALU and hardware reservation registers are verified in
    // the detached ClusterL2+HomeNode fabric below.
    // 16. AMOADD (4 concurrent RN-Fs, 64 increments each = 256 total, exclusive ownership RMW)
    {{
        bus.flush_and_reset_lines(0, 0, 0);
        const int per_node = 64;
        std::array<int, N_RNF> done_cnt = {{0, 0, 0, 0}};
        std::array<bool, N_RNF> wait_own = {{false, false, false, false}};
        std::set<uint64_t> seen_old;
        int forb = 0;
        int lim = 200000;
        while (lim-- > 0) {{
            bool all = true;
            for (int i = 0; i < N_RNF; ++i) {{
                auto& r = bus.rnfs[i];
                if (wait_own[i] && !r.reqBusy) {{
                    if (r.reqOp == 2 && r.reqSnpInv) {{
                        // CleanUnique/MakeUnique was invalidated by a racing peer before Comp -> re-acquire with ReadUnique!
                        bus.start_rnf_req(i, 1, ADDR_X);
                    }} else {{
                        wait_own[i] = false;
                        auto& cl = r.cache[ADDR_X];
                        if (r.reqOp == 1) cl.val = r.reqRdVal;
                        cl.st = CState::UD;
                        uint64_t oldv = cl.val;
                        if (!seen_old.insert(oldv).second) forb++;
                        cl.val = oldv + 1;
                        done_cnt[i]++;
                    }}
                }}
                if (!wait_own[i] && !r.reqBusy && done_cnt[i] < per_node) {{
                    auto& cl = r.cache[ADDR_X];
                    if (cl.st == CState::UC || cl.st == CState::UD) {{
                        cl.st = CState::UD;
                        uint64_t oldv = cl.val;
                        if (!seen_old.insert(oldv).second) forb++;
                        cl.val = oldv + 1;
                        done_cnt[i]++;
                    }} else {{
                        uint8_t op = (cl.st == CState::SC || cl.st == CState::SD) ? 2 : 1;
                        bus.start_rnf_req(i, op, ADDR_X);
                        wait_own[i] = true;
                    }}
                }}
                if (done_cnt[i] < per_node || wait_own[i]) all = false;
            }}
            if (all) break;
            bus.step();
        }}
        uint64_t final_x = bus.sync_read(0, ADDR_X);
        if (final_x != (uint64_t)(N_RNF * per_node) || (int)seen_old.size() != N_RNF * per_node) forb++;
        std::printf("LITMUS AMOADD trials=%d forbidden=%d interesting=%d must_zero=1\\n",
                    N_RNF * per_node, forb, (int)seen_old.size());
        if (forb > 0) ok = false;
    }}

    // 17. AMOSWAP (4 concurrent RN-Fs swapping unique tokens 1..256 -> exact permutation!)
    {{
        bus.flush_and_reset_lines(0, 0, 0);
        const int per_node = 64;
        std::array<int, N_RNF> done_cnt = {{0, 0, 0, 0}};
        std::array<bool, N_RNF> wait_own = {{false, false, false, false}};
        std::set<uint64_t> tokens;
        int forb = 0;
        int lim = 200000;
        while (lim-- > 0) {{
            bool all = true;
            for (int i = 0; i < N_RNF; ++i) {{
                auto& r = bus.rnfs[i];
                if (wait_own[i] && !r.reqBusy) {{
                    if (r.reqOp == 2 && r.reqSnpInv) {{
                        bus.start_rnf_req(i, 1, ADDR_X);
                    }} else {{
                        wait_own[i] = false;
                        auto& cl = r.cache[ADDR_X];
                        if (r.reqOp == 1) cl.val = r.reqRdVal;
                        cl.st = CState::UD;
                        uint64_t oldv = cl.val;
                        if (!tokens.insert(oldv).second) forb++;
                        cl.val = (uint64_t)(i * per_node + done_cnt[i] + 1);
                        done_cnt[i]++;
                    }}
                }}
                if (!wait_own[i] && !r.reqBusy && done_cnt[i] < per_node) {{
                    auto& cl = r.cache[ADDR_X];
                    if (cl.st == CState::UC || cl.st == CState::UD) {{
                        cl.st = CState::UD;
                        uint64_t oldv = cl.val;
                        if (!tokens.insert(oldv).second) forb++;
                        cl.val = (uint64_t)(i * per_node + done_cnt[i] + 1);
                        done_cnt[i]++;
                    }} else {{
                        uint8_t op = (cl.st == CState::SC || cl.st == CState::SD) ? 2 : 1;
                        bus.start_rnf_req(i, op, ADDR_X);
                        wait_own[i] = true;
                    }}
                }}
                if (done_cnt[i] < per_node || wait_own[i]) all = false;
            }}
            if (all) break;
            bus.step();
        }}
        uint64_t final_x = bus.sync_read(0, ADDR_X);
        if (!tokens.insert(final_x).second) forb++;
        if ((int)tokens.size() != N_RNF * per_node + 1) forb++;
        std::printf("LITMUS AMOSWAP trials=%d forbidden=%d interesting=%d must_zero=1\\n",
                    N_RNF * per_node, forb, (int)tokens.size());
        if (forb > 0) ok = false;
    }}

    // 18. LR_SC (4 concurrent RN-Fs doing LR/SC increment + non-zero reservation delay window!)
    {{
        bus.flush_and_reset_lines(0, 0, 0);
        const int target_succ = 128;
        int succ_total = 0, sc_fail_total = 0, forb = 0;
        std::array<int, N_RNF> phase = {{0, 0, 0, 0}}; // 0=issue LR, 1=wait LR, 2=wait SC own, 3=LR->SC delay window
        std::array<int, N_RNF> lr_delay = {{0, 0, 0, 0}};
        std::array<uint64_t, N_RNF> lr_val = {{0, 0, 0, 0}};
        int lim = 300000;
        while (succ_total < target_succ && lim-- > 0) {{
            for (int i = 0; i < N_RNF; ++i) {{
                auto& r = bus.rnfs[i];
                if (phase[i] == 1 && !r.reqBusy) {{
                    auto& cl = r.cache[ADDR_X];
                    cl.st = r.reqRdExcl ? (r.reqRdDirty ? CState::UD : CState::UC)
                                        : (r.reqRdDirty ? CState::SD : CState::SC);
                    cl.val = r.reqRdVal;
                    lr_val[i] = cl.val;
                    r.resValid = true; r.resAddr = ADDR_X;
                    // Always expose reservation for 1..4 bus cycles so peer RN-Fs can snoop-invalidate it
                    lr_delay[i] = 1 + (int)(rng32() & 3u);
                    phase[i] = 3;
                }} else if (phase[i] == 3) {{
                    if (lr_delay[i] > 0) {{
                        lr_delay[i]--;
                    }} else if (!r.reqBusy) {{
                        auto& cl = r.cache[ADDR_X];
                        if (!r.resValid || r.resAddr != ADDR_X || cl.st == CState::I) {{
                            r.resValid = false;
                            sc_fail_total++;
                            phase[i] = 0;
                        }} else if (cl.st == CState::UC || cl.st == CState::UD) {{
                            cl.st = CState::UD; cl.val = lr_val[i] + 1;
                            r.resValid = false;
                            succ_total++;
                            phase[i] = 0;
                        }} else {{
                            bus.start_rnf_req(i, 2, ADDR_X); // MakeUnique
                            phase[i] = 2;
                        }}
                    }}
                }} else if (phase[i] == 2 && !r.reqBusy) {{
                    auto& cl = r.cache[ADDR_X];
                    if (r.reqSnpInv) {{
                        cl.st = CState::I; cl.val = 0;
                        sc_fail_total++;
                        bus.start_rnf_req(i, 7, ADDR_X, 0); // Evict stale exclusive grant
                    }} else if (r.resValid && r.resAddr == ADDR_X) {{
                        cl.st = CState::UD; cl.val = lr_val[i] + 1;
                        r.resValid = false;
                        succ_total++;
                    }} else {{
                        cl.st = CState::UC;
                        sc_fail_total++;
                    }}
                    phase[i] = 0;
                }} else if (phase[i] == 0 && !r.reqBusy && succ_total < target_succ) {{
                    auto& cl = r.cache[ADDR_X];
                    if (cl.st != CState::I && (rng32() & 3u) != 0) {{
                        lr_val[i] = cl.val;
                        r.resValid = true; r.resAddr = ADDR_X;
                        // Even on UC/UD cache hit, wait 1..4 cycles before SC so peer snoops can race
                        lr_delay[i] = 1 + (int)(rng32() & 3u);
                        phase[i] = 3;
                    }} else {{
                        if (cl.st == CState::UD || cl.st == CState::SD) {{
                            uint64_t wbv = cl.val; cl.st = CState::I; cl.val = 0;
                            bus.start_rnf_req(i, 3, ADDR_X, wbv);
                        }} else {{
                            bus.start_rnf_req(i, 0, ADDR_X);
                            phase[i] = 1;
                        }}
                    }}
                }}
            }}
            bus.step();
        }}
        // Drain any in-flight phase 1/2/3
        int drain = 10000;
        while (drain-- > 0) {{
            bool any = false;
            for (int i = 0; i < N_RNF; ++i) {{
                auto& r = bus.rnfs[i];
                if (r.reqBusy) {{ any = true; continue; }}
                if (phase[i] == 2) {{
                    auto& cl = r.cache[ADDR_X];
                    if (r.reqSnpInv) {{ cl.st = CState::I; cl.val = 0; sc_fail_total++; bus.start_rnf_req(i, 7, ADDR_X, 0); }}
                    else if (r.resValid && r.resAddr == ADDR_X) {{ cl.st = CState::UD; cl.val = lr_val[i] + 1; r.resValid = false; succ_total++; }}
                    else {{ cl.st = CState::UC; sc_fail_total++; }}
                    phase[i] = 0;
                }} else if (phase[i] == 1) {{
                    auto& cl = r.cache[ADDR_X];
                    cl.st = r.reqRdExcl ? (r.reqRdDirty ? CState::UD : CState::UC)
                                        : (r.reqRdDirty ? CState::SD : CState::SC);
                    cl.val = r.reqRdVal;
                    phase[i] = 0;
                }} else if (phase[i] == 3) {{
                    r.resValid = false;
                    phase[i] = 0;
                }}
            }}
            if (!any) break;
            bus.step();
        }}
        uint64_t final_x = bus.sync_read(0, ADDR_X);
        if (final_x != (uint64_t)succ_total) forb++;
        std::printf("LITMUS LR_SC trials=%d forbidden=%d interesting=%d must_zero=1\\n",
                    succ_total + sc_fail_total, forb, sc_fail_total);
        if (forb > 0) ok = false;
    }}

    // 19. High-Density Same-Cycle Multi-Node Cacheline Torture (50,000+ txns + SYSCOREQ + RN-I DMA!)
    {{
        bus.flush_and_reset_lines(0, 0, 0);
        bus.dma_noise_en = true;
        std::array<uint64_t, 4> addrs = {{ADDR_X, ADDR_Y, ADDR_Z, ADDR_A}};
        std::map<uint64_t, uint64_t> arch;
        for (uint64_t a : addrs) arch[a] = 0;
        // Track valid values written during an in-flight read [issue, complete] for strict linearizability
        std::array<std::set<uint64_t>, N_RNF> rd_allowed;
        std::array<uint8_t, N_RNF> t_kind = {{0, 0, 0, 0}}; // 0=idle, 1=RD, 2=RU_WR, 3=MU_WR, 4=WB, 5=EVICT
        std::array<uint64_t, N_RNF> t_addr = {{0, 0, 0, 0}};
        std::array<uint64_t, N_RNF> t_wval = {{0, 0, 0, 0}};
        uint64_t next_val = 1;
        int txns = 0;
        int sysco_partial_cnt = 0, sysco_full_cnt = 0;

        auto commit_arch = [&](uint64_t a, uint64_t v) {{
            arch[a] = v;
            for (int k = 0; k < N_RNF; ++k) {{
                if (t_kind[k] == 1 && t_addr[k] == a) rd_allowed[k].insert(v);
            }}
        }};

        // Periodic partial & all-RN-F SYSCOREQ disconnect torture state
        int sysco_mode = 0; // 0=normal, 1=partial(rnf0), 2=all-rnf-disconn+dma
        int sysco_hold = 0;
        int next_sysco_txn = 10000;
        int sysco_phase_idx = 0;

        while (txns < torture_txns) {{
            // Handle SYSCOREQ partial & full disconnect phases periodically (threshold-based so multi-completion cycles never skip!)
            if (sysco_mode == 0 && txns >= next_sysco_txn) {{
                sysco_phase_idx++;
                next_sysco_txn += 10000;
                sysco_mode = (sysco_phase_idx & 1) ? 1 : 2;
                sysco_hold = 1;
            }}
            if (sysco_mode == 1) {{
                // Partial disconnect: flush dirty on rnf0, leave clean line (tests silent clean drop!), disconnect rnf0 while rnf1..3 hammer the SAME line!
                auto& r0 = bus.rnfs[0];
                if (t_kind[0] == 0 && !r0.reqBusy && r0.syscoReq) {{
                    bool flushed_any = false;
                    for (uint64_t a : addrs) {{
                        if (r0.cache[a].st == CState::UD || r0.cache[a].st == CState::SD) {{
                            uint64_t wbv = r0.cache[a].val;
                            r0.cache[a].st = CState::I; r0.cache[a].val = 0;
                            bus.start_rnf_req(0, 3, a, wbv);
                            t_kind[0] = 4; t_addr[0] = a;
                            flushed_any = true; break;
                        }}
                    }}
                    if (!flushed_any) {{
                        // Ensure rnf0 has a clean directory sharer bit on ADDR_X, silently drop it (models L2 clean flush),
                        // disconnect rnf0, and let rnf1..3 hammer ADDR_X so ICN clean-miss proxy is stressed!
                        if (r0.cache[ADDR_X].st == CState::I) {{
                            bus.start_rnf_req(0, 0, ADDR_X);
                            t_kind[0] = 1; t_addr[0] = ADDR_X;
                            rd_allowed[0].clear(); rd_allowed[0].insert(arch[ADDR_X]);
                        }} else {{
                            for (uint64_t a : addrs) {{ r0.cache[a].st = CState::I; r0.cache[a].val = 0; }}
                            r0.syscoReq = false;
                            sysco_hold = 120;
                            sysco_partial_cnt++;
                            bus.sysco_toggles++;
                        }}
                    }}
                }} else if (!r0.syscoReq) {{
                    if (bus.rnf_sysco_ack(0) == false && sysco_hold > 0) sysco_hold--;
                    if (bus.rnf_sysco_ack(0) == false && sysco_hold == 0) {{
                        r0.syscoReq = true;
                        sysco_mode = 0;
                        bus.sysco_toggles++;
                    }}
                }}
            }} else if (sysco_mode == 2) {{
                // Full disconnect: flush all 4 RN-Fs, drop all 4 syscoReq, verify RN-I DMA still completes!
                bool all_clean = true;
                for (int i = 0; i < N_RNF; ++i) {{
                    auto& r = bus.rnfs[i];
                    if (t_kind[i] != 0 || r.reqBusy) {{ all_clean = false; continue; }}
                    for (uint64_t a : addrs) {{
                        if (r.cache[a].st == CState::UD || r.cache[a].st == CState::SD) {{
                            uint64_t wbv = r.cache[a].val;
                            r.cache[a].st = CState::I; r.cache[a].val = 0;
                            bus.start_rnf_req(i, 3, a, wbv);
                            t_kind[i] = 4; t_addr[i] = a;
                            all_clean = false; break;
                        }}
                    }}
                }}
                if (all_clean && bus.rnfs[0].syscoReq) {{
                    for (int i = 0; i < N_RNF; ++i) {{
                        for (uint64_t a : addrs) {{ bus.rnfs[i].cache[a].st = CState::I; bus.rnfs[i].cache[a].val = 0; }}
                        bus.rnfs[i].syscoReq = false;
                    }}
                    sysco_hold = 60;
                    sysco_full_cnt++;
                    bus.sysco_toggles++;
                }} else if (!bus.rnfs[0].syscoReq) {{
                    bool all_ack0 = !bus.rnf_sysco_ack(0) && !bus.rnf_sysco_ack(1) && !bus.rnf_sysco_ack(2) && !bus.rnf_sysco_ack(3);
                    if (all_ack0) {{
                        uint64_t d0 = bus.dma_txns;
                        int dlim = 3000;
                        while (bus.dma_txns < d0 + 4 && dlim-- > 0) bus.step();
                        if (dlim <= 0) {{
                            std::fprintf(stderr, "FAIL: RN-I DMA deadlocked while all 4 RN-Fs disconnected!\\n");
                            return 1;
                        }}
                        for (int i = 0; i < N_RNF; ++i) bus.rnfs[i].syscoReq = true;
                        int rlim = 3000;
                        while ((!bus.rnf_sysco_ack(0) || !bus.rnf_sysco_ack(1) || !bus.rnf_sysco_ack(2) || !bus.rnf_sysco_ack(3)) && rlim-- > 0) bus.step();
                        if (rlim <= 0) {{ std::fprintf(stderr, "FAIL: Timeout reconnecting 4 RN-Fs!\\n"); return 1; }}
                        sysco_mode = 0; sysco_hold = 0;
                        bus.sysco_toggles++;
                    }}
                }}
            }}

            for (int i = 0; i < N_RNF; ++i) {{
                auto& r = bus.rnfs[i];
                if (t_kind[i] != 0 && !r.reqBusy) {{
                    uint64_t a = t_addr[i];
                    auto& cl = r.cache[a];
                    if (t_kind[i] == 1) {{
                        if (rd_allowed[i].find(r.reqRdVal) == rd_allowed[i].end()) {{
                            std::fprintf(stderr, "FAIL: Torture rnf%d READ(0x%llx) got %llu not in allowed set (arch=%llu, txn=%d)!\\n",
                                         i, (unsigned long long)a, (unsigned long long)r.reqRdVal, (unsigned long long)arch[a], txns);
                            return 1;
                        }}
                        cl.st = r.reqRdExcl ? (r.reqRdDirty ? CState::UD : CState::UC)
                                            : (r.reqRdDirty ? CState::SD : CState::SC);
                        cl.val = r.reqRdVal;
                    }} else if (t_kind[i] == 2 || t_kind[i] == 3) {{
                        cl.st = CState::UD;
                        cl.val = t_wval[i];
                        commit_arch(a, t_wval[i]);
                    }}
                    t_kind[i] = 0;
                    txns++;
                }}
                if (t_kind[i] == 0 && !r.reqBusy && r.syscoReq && bus.rnf_sysco_ack(i)) {{
                    if (sysco_mode == 1 && i == 0) continue;
                    if (sysco_mode == 2) continue;
                    uint64_t a = addrs[rng32() & 3u];
                    auto& cl = r.cache[a];
                    uint32_t act = rng32() % 10;
                    if (act < 4) {{
                        // Read
                        if (cl.st != CState::I) {{
                            if (cl.val != arch[a]) {{
                                std::fprintf(stderr, "FAIL: Torture rnf%d cache hit stale (0x%llx): got %llu != arch %llu!\\n",
                                             i, (unsigned long long)a, (unsigned long long)cl.val, (unsigned long long)arch[a]);
                                return 1;
                            }}
                            txns++;
                        }} else {{
                            rd_allowed[i].clear(); rd_allowed[i].insert(arch[a]);
                            bus.start_rnf_req(i, 0, a);
                            t_kind[i] = 1; t_addr[i] = a;
                        }}
                    }} else if (act < 8) {{
                        // Write
                        uint64_t nv = next_val++;
                        if (cl.st == CState::UC || cl.st == CState::UD) {{
                            cl.st = CState::UD; cl.val = nv;
                            commit_arch(a, nv);
                            txns++;
                        }} else if (cl.st == CState::SC || cl.st == CState::SD) {{
                            bus.start_rnf_req(i, 2, a);
                            t_kind[i] = 3; t_addr[i] = a; t_wval[i] = nv;
                        }} else {{
                            bus.start_rnf_req(i, 1, a);
                            t_kind[i] = 2; t_addr[i] = a; t_wval[i] = nv;
                        }}
                    }} else {{
                        // Evict or WriteBackFull
                        if (cl.st == CState::UD || cl.st == CState::SD) {{
                            uint64_t wbv = cl.val; cl.st = CState::I; cl.val = 0;
                            bus.start_rnf_req(i, 3, a, wbv);
                            t_kind[i] = 4; t_addr[i] = a;
                        }} else if (cl.st == CState::SC || cl.st == CState::UC) {{
                            cl.st = CState::I; cl.val = 0;
                            bus.start_rnf_req(i, 7, a, 0);
                            t_kind[i] = 5; t_addr[i] = a;
                        }}
                    }}
                }}
            }}
            bus.step();
        }}

        // Final drain: first reconnect all 4 RN-Fs and complete all in-flight torture txns in exact hardware order
        for (int i = 0; i < N_RNF; ++i) {{
            if (!bus.rnfs[i].syscoReq) {{
                bus.rnfs[i].syscoReq = true;
                int slim = 3000;
                while (!bus.rnf_sysco_ack(i) && slim-- > 0) bus.step();
            }}
        }}
        int flim = 10000;
        while (flim-- > 0) {{
            bool any_pend = false;
            for (int i = 0; i < N_RNF; ++i) {{
                auto& r = bus.rnfs[i];
                if (t_kind[i] != 0 && !r.reqBusy) {{
                    uint64_t a = t_addr[i];
                    auto& cl = r.cache[a];
                    if (t_kind[i] == 1) {{
                        if (rd_allowed[i].find(r.reqRdVal) == rd_allowed[i].end()) {{
                            std::fprintf(stderr, "FAIL: Torture drain rnf%d READ(0x%llx) got %llu not in allowed set (arch=%llu)!\\n",
                                         i, (unsigned long long)a, (unsigned long long)r.reqRdVal, (unsigned long long)arch[a]);
                            return 1;
                        }}
                        cl.st = r.reqRdExcl ? (r.reqRdDirty ? CState::UD : CState::UC)
                                            : (r.reqRdDirty ? CState::SD : CState::SC);
                        cl.val = r.reqRdVal;
                    }} else if (t_kind[i] == 2 || t_kind[i] == 3) {{
                        cl.st = CState::UD; cl.val = t_wval[i];
                        commit_arch(a, t_wval[i]);
                    }}
                    t_kind[i] = 0;
                }}
                if (t_kind[i] != 0 || r.reqBusy) any_pend = true;
            }}
            if (!any_pend) break;
            bus.step();
        }}
        for (int i = 0; i < N_RNF; ++i) {{
            for (uint64_t a : addrs) {{
                auto& cl = bus.rnfs[i].cache[a];
                if (cl.st == CState::UD || cl.st == CState::SD) {{
                    uint64_t wbv = cl.val; cl.st = CState::I; cl.val = 0;
                    bus.start_rnf_req(i, 3, a, wbv);
                    bus.wait_rnf(i, "TortureFinalWB");
                }}
            }}
        }}
        bus.dma_noise_en = false;
        int dlim = 4000;
        while ((bus.dma_busy || bus.aw_hold || bus.b_pend || !bus.axi_rds.empty() ||
                !bus.dut->rnf0_idle || !bus.dut->rnf1_idle || !bus.dut->rnf2_idle || !bus.dut->rnf3_idle ||
                !bus.dut->rni0_idle || !bus.dut->icn_idle || !bus.dut->hnf0_idle || !bus.dut->snf0_idle) && dlim-- > 0) {{
            bus.step();
        }}
        for (int k = 0; k < 20; ++k) bus.step();
        for (uint64_t a : addrs) {{
            if (bus.dram[a] != arch[a]) {{
                std::fprintf(stderr, "FAIL: Torture final DRAM(0x%llx)=%llu != arch=%llu!\\n",
                             (unsigned long long)a, (unsigned long long)bus.dram[a], (unsigned long long)arch[a]);
                return 1;
            }}
        }}
        std::printf("TORTURE txns=%d dma_txns=%llu sysco_partial=%d sysco_full=%d snoops=%llu cycles=%llu\\n",
                    txns, (unsigned long long)bus.dma_txns, sysco_partial_cnt, sysco_full_cnt,
                    (unsigned long long)bus.snoops, (unsigned long long)bus.cycles);
    }}

    delete bus.dut;
    return ok ? 0 : 1;
}}
"""


# ---------------------------------------------------------------------------
# C++ Driver 2: Detached 2-Cluster L1D/L2 + HomeNode + AxiBridge Litmus & Torture
# ---------------------------------------------------------------------------

def _cluster_l2_litmus_cpp() -> str:
    return r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
// Detached 2-cluster (4-hart) DitDahA1ClusterL2Bank + DitDahA1HomeNode RVWMO litmus & torture driver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <set>
#include <string>
#include <vector>
#include "VDetachedClusterHomeNodeTop.h"
#include "verilated.h"

// Bank 0 (PA[7:6]==0), HN 0 (PA[8]==0): stride 0x200 keeps all lines in bank 0 & HN 0!
// L2 set stride = 0x8000 (128 sets x 4 banks x 64B) -> ADDR_A aliases ADDR_X's L2 set!
static constexpr uint64_t ADDR_X = 0x00000000ULL;
static constexpr uint64_t ADDR_Y = 0x00000200ULL;
static constexpr uint64_t ADDR_Z = 0x00000400ULL;
static constexpr uint64_t ADDR_A = 0x00008000ULL;

static constexpr int N_HARTS = 4; // Global harts 0,1 -> cluster 0 (local 0,1); global harts 2,3 -> cluster 1 (local 0,1)

enum class L1St { I, S, M };
struct L1Line { L1St st = L1St::I; uint64_t val = 0; };

struct ProbeJob {
    bool active = false;
    uint64_t addr = 0;
    bool inv = false;
    int delay = 0;
    int beat = 0;
    bool dirty = false;
    uint64_t data = 0;
};

struct BankJob {
    bool active = false;
    bool sent = false;
    int globalHart = 0;
    uint8_t localHart = 0;
    uint8_t mode = 0; // 0=LD, 1=ST, 2=LR, 3=SC, 4=AMOADD, 5=AMOSWAP
    uint64_t addr = 0;
    uint64_t wval = 0;
    uint64_t rval = 0;
    bool gotResBegin = false;
    bool done = false;
};

struct AxiRdJob {
    uint64_t addr;
    uint8_t id;
    uint8_t len;
    uint8_t beat;
    int delay;
};

static uint64_t g_rng = 0x20261216BEEF01ULL;
static uint32_t rng32() {
    g_rng ^= g_rng << 13; g_rng ^= g_rng >> 7; g_rng ^= g_rng << 17;
    return static_cast<uint32_t>(g_rng & 0xffffffffULL);
}
static void fill_256(VlWide<8>& dst, uint64_t v) {
    for (int i = 0; i < 8; ++i) dst[i] = (i & 1) ? static_cast<uint32_t>(v >> 32) : static_cast<uint32_t>(v & 0xffffffffULL);
}
static uint64_t read_256(const VlWide<8>& src) {
    return static_cast<uint64_t>(src[0]) | (static_cast<uint64_t>(src[1]) << 32);
}

struct ClusterBus {
    VDetachedClusterHomeNodeTop* dut = nullptr;
    std::array<std::map<uint64_t, L1Line>, N_HARTS> l1;
    std::array<std::array<ProbeJob, 4>, 2> pjob;
    std::array<BankJob, 2> bjob;
    std::map<uint64_t, uint64_t> dram;
    std::vector<AxiRdJob> axi_rds;
    bool aw_hold = false;
    uint64_t aw_addr = 0;
    uint8_t aw_id = 0, aw_len = 0, aw_beat = 0;
    bool b_pend = false;
    uint8_t b_id = 0;
    int b_delay = 0;
    uint64_t cycles = 0;
    uint64_t probes = 0;
    uint64_t flushes = 0;

    void reset_all() {
        dut->reset = 1;
        for (int h = 0; h < N_HARTS; ++h) l1[h].clear();
        for (int c = 0; c < 2; ++c) {
            bjob[c] = BankJob{};
            for (int p = 0; p < 4; ++p) pjob[c][p] = ProbeJob{};
        }
        dram.clear();
        for (uint64_t a : {ADDR_X, ADDR_Y, ADDR_Z, ADDR_A}) dram[a] = 0;
        axi_rds.clear();
        aw_hold = false; b_pend = false;

        dut->c0_upReq_valid = 0; dut->c0_upResp_ready = 1; dut->c0_flushReq = 0;
        dut->c1_upReq_valid = 0; dut->c1_upResp_ready = 1; dut->c1_flushReq = 0;
        dut->c0_probe_0_request_ready = 1; dut->c0_probe_0_response_valid = 0;
        dut->c0_probe_1_request_ready = 1; dut->c0_probe_1_response_valid = 0;
        dut->c0_probe_2_request_ready = 1; dut->c0_probe_2_response_valid = 0;
        dut->c0_probe_3_request_ready = 1; dut->c0_probe_3_response_valid = 0;
        dut->c1_probe_0_request_ready = 1; dut->c1_probe_0_response_valid = 0;
        dut->c1_probe_1_request_ready = 1; dut->c1_probe_1_response_valid = 0;
        dut->c1_probe_2_request_ready = 1; dut->c1_probe_2_response_valid = 0;
        dut->c1_probe_3_request_ready = 1; dut->c1_probe_3_response_valid = 0;
        dut->axi_aw_ready = 1; dut->axi_w_ready = 1; dut->axi_b_valid = 0;
        dut->axi_ar_ready = 1; dut->axi_r_valid = 0;
        for (int i = 0; i < 10; ++i) { dut->clock = 0; dut->eval(); dut->clock = 1; dut->eval(); }
        dut->reset = 0;
    }

    void step() {
        cycles++;
        auto drive_bank = [&](int c, auto* reqV, auto* reqH, auto* reqCK, auto* reqA, auto* reqD,
                              auto* reqSz, auto* reqMsk, auto* reqTag, auto* reqF, auto* reqP,
                              auto* reqCO, auto* reqWr, auto* reqAt, auto* reqAtOp, auto* reqScEl, auto* reqRefSz) {
            auto& j = bjob[c];
            *reqV = (j.active && !j.sent) ? 1 : 0;
            *reqH = j.localHart;
            *reqCK = 1; // D$
            *reqA = j.addr;
            *reqD = j.wval;
            *reqSz = 3; // 8B scalar/atomic
            *reqMsk = 0xff;
            *reqTag = j.localHart;
            *reqF = 0;
            *reqP = 1;
            *reqCO = 0;
            *reqWr = (j.mode == 1) ? 1 : 0;
            *reqAt = (j.mode >= 2) ? 1 : 0;
            uint8_t aop = 0;
            if (j.mode == 2) aop = 2;      // LR
            else if (j.mode == 3) aop = 3; // SC
            else if (j.mode == 4) aop = 0; // AMOADD
            else if (j.mode == 5) aop = 1; // AMOSWAP
            *reqAtOp = aop;
            *reqScEl = (j.mode == 3) ? 1 : 0;
            *reqRefSz = 3;
        };
        #define DRIVE_BANK(C) drive_bank(C, &dut->c##C##_upReq_valid, &dut->c##C##_upReq_bits_hartId, &dut->c##C##_upReq_bits_clientKind, \
            &dut->c##C##_upReq_bits_mem_address, &dut->c##C##_upReq_bits_mem_data, &dut->c##C##_upReq_bits_mem_size, &dut->c##C##_upReq_bits_mem_mask, \
            &dut->c##C##_upReq_bits_mem_tag, &dut->c##C##_upReq_bits_mem_fetch, &dut->c##C##_upReq_bits_mem_privileged, &dut->c##C##_upReq_bits_mem_cacheOperation, \
            &dut->c##C##_upReq_bits_mem_write, &dut->c##C##_upReq_bits_mem_atomic, &dut->c##C##_upReq_bits_mem_atomicOperation, &dut->c##C##_upReq_bits_mem_scEligible, &dut->c##C##_upReq_bits_mem_refillSize);
        DRIVE_BANK(0) DRIVE_BANK(1)
        #undef DRIVE_BANK

        auto drive_probe = [&](int c, int p, uint8_t* req_rdy, uint8_t* rsp_v, VlWide<8>& rsp_d, uint32_t* rsp_m, uint8_t* rsp_w, uint8_t* rsp_l) {
            auto& pj = pjob[c][p];
            *req_rdy = (!pj.active) ? 1 : 0;
            bool send = pj.active && pj.delay == 0;
            *rsp_v = send ? 1 : 0;
            if (send) {
                if (pj.dirty) {
                    fill_256(rsp_d, pj.data);
                    *rsp_m = 0xffffffffu;
                    *rsp_w = pj.beat * 4;
                    *rsp_l = (pj.beat == 1) ? 1 : 0;
                } else {
                    fill_256(rsp_d, 0);
                    *rsp_m = 0; *rsp_w = 0; *rsp_l = 1;
                }
            }
        };
        #define DRIVE_PR(C, P) drive_probe(C, P, &dut->c##C##_probe_##P##_request_ready, &dut->c##C##_probe_##P##_response_valid, \
            dut->c##C##_probe_##P##_response_bits_data, &dut->c##C##_probe_##P##_response_bits_mask, &dut->c##C##_probe_##P##_response_bits_word, &dut->c##C##_probe_##P##_response_bits_last);
        DRIVE_PR(0,0) DRIVE_PR(0,1) DRIVE_PR(0,2) DRIVE_PR(0,3)
        DRIVE_PR(1,0) DRIVE_PR(1,1) DRIVE_PR(1,2) DRIVE_PR(1,3)
        #undef DRIVE_PR

        // Drive AXI backing memory with randomized backpressure & OOO read latency
        dut->axi_aw_ready = (!aw_hold && !b_pend && ((rng32() & 3u) != 0)) ? 1 : 0;
        dut->axi_w_ready  = (aw_hold && ((rng32() & 3u) != 0)) ? 1 : 0;
        dut->axi_b_valid  = (b_pend && b_delay == 0) ? 1 : 0;
        dut->axi_b_bits_id = b_id; dut->axi_b_bits_resp = 0;
        dut->axi_ar_ready = (axi_rds.size() < 8 && ((rng32() & 3u) != 0)) ? 1 : 0;
        int rd_idx = -1;
        for (int k = 0; k < (int)axi_rds.size(); ++k) {
            if (axi_rds[k].delay == 0) {
                if (rd_idx < 0 || axi_rds[k].beat > 0) { rd_idx = k; if (axi_rds[k].beat > 0) break; }
            }
        }
        dut->axi_r_valid = (rd_idx >= 0) ? 1 : 0;
        if (rd_idx >= 0) {
            auto& j = axi_rds[rd_idx];
            dut->axi_r_bits_id = j.id;
            dut->axi_r_bits_resp = 0;
            dut->axi_r_bits_last = (j.beat == j.len) ? 1 : 0;
            fill_256(dut->axi_r_bits_data, dram[j.addr & ~63ULL]);
        }

        dut->clock = 0; dut->eval();

        bool req_fire[2] = { dut->c0_upReq_valid && dut->c0_upReq_ready, dut->c1_upReq_valid && dut->c1_upReq_ready };
        bool rsp_fire[2] = { dut->c0_upResp_valid && dut->c0_upResp_ready, dut->c1_upResp_valid && dut->c1_upResp_ready };
        uint64_t rsp_dat[2] = { dut->c0_upResp_bits_mem_data, dut->c1_upResp_bits_mem_data };
        bool rsp_last[2] = { dut->c0_upResp_bits_mem_last != 0, dut->c1_upResp_bits_mem_last != 0 };
        bool rsp_res[2]  = { dut->c0_upResp_bits_reservationBegin != 0, dut->c1_upResp_bits_reservationBegin != 0 };

        bool pr_req[2][4], pr_rsp[2][4], pr_inv[2][4];
        uint64_t pr_addr[2][4];
        #define SAMP_PR(C, P) \
            pr_req[C][P]  = dut->c##C##_probe_##P##_request_valid && dut->c##C##_probe_##P##_request_ready; \
            pr_addr[C][P] = dut->c##C##_probe_##P##_request_bits_address; \
            pr_inv[C][P]  = dut->c##C##_probe_##P##_request_bits_invalidate != 0; \
            pr_rsp[C][P]  = dut->c##C##_probe_##P##_response_valid && dut->c##C##_probe_##P##_response_ready;
        SAMP_PR(0,0) SAMP_PR(0,1) SAMP_PR(0,2) SAMP_PR(0,3)
        SAMP_PR(1,0) SAMP_PR(1,1) SAMP_PR(1,2) SAMP_PR(1,3)
        #undef SAMP_PR

        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t s_aw_addr = dut->axi_aw_bits_addr;
        uint8_t s_aw_id = dut->axi_aw_bits_id, s_aw_len = dut->axi_aw_bits_len;
        bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
        uint64_t s_w_val = read_256(dut->axi_w_bits_data);
        uint32_t s_w_strb = dut->axi_w_bits_strb;
        bool s_w_last = dut->axi_w_bits_last != 0;
        bool b_fire = dut->axi_b_valid && dut->axi_b_ready;
        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t s_ar_addr = dut->axi_ar_bits_addr;
        uint8_t s_ar_id = dut->axi_ar_bits_id, s_ar_len = dut->axi_ar_bits_len;
        bool r_fire = dut->axi_r_valid && dut->axi_r_ready;

        dut->clock = 1; dut->eval();

        // Update AXI slave
        if (b_pend && b_delay > 0) b_delay--;
        if (b_fire) b_pend = false;
        if (aw_fire) { aw_hold = true; aw_addr = s_aw_addr & ~63ULL; aw_id = s_aw_id; aw_len = s_aw_len; aw_beat = 0; }
        if (w_fire) {
            if (s_w_strb != 0xffffffffu) {
                std::fprintf(stderr, "FAIL: HomeNode AXI W strobe expected 0xffffffff on 64B line write, got 0x%08x!\n", s_w_strb);
                std::exit(1);
            }
            if (aw_beat == 0) dram[aw_addr] = s_w_val;
            aw_beat++;
            if (s_w_last) { aw_hold = false; b_pend = true; b_id = aw_id; b_delay = rng32() % 3; }
        }
        for (auto& j : axi_rds) if (j.delay > 0) j.delay--;
        if (ar_fire) axi_rds.push_back(AxiRdJob{s_ar_addr & ~63ULL, s_ar_id, s_ar_len, 0, (int)(rng32() % 5)});
        if (r_fire && rd_idx >= 0) {
            if (axi_rds[rd_idx].beat == axi_rds[rd_idx].len) axi_rds.erase(axi_rds.begin() + rd_idx);
            else axi_rds[rd_idx].beat++;
        }

        // Update probe jobs
        for (int c = 0; c < 2; ++c) {
            for (int p = 0; p < 4; ++p) {
                auto& pj = pjob[c][p];
                if (pj.active && pj.delay > 0) pj.delay--;
                if (pr_rsp[c][p]) {
                    if (!pj.dirty || pj.beat == 1) pj.active = false;
                    else pj.beat++;
                }
                if (pr_req[c][p]) {
                    probes++;
                    uint64_t line = pr_addr[c][p] & ~63ULL;
                    pj = ProbeJob{};
                    pj.active = true; pj.addr = line; pj.inv = pr_inv[c][p];
                    pj.delay = rng32() % 2;
                    if (p < 2) {
                        int gh = c * 2 + p;
                        auto& cl = l1[gh][line];
                        pj.dirty = (cl.st == L1St::M);
                        pj.data = cl.val;
                        if (cl.st != L1St::I) {
                            if (pr_inv[c][p]) { cl.st = L1St::I; cl.val = 0; }
                            else if (cl.st == L1St::M) { cl.st = L1St::S; }
                        }
                    }
                }
            }
            if (req_fire[c]) bjob[c].sent = true;
            if (rsp_fire[c] && rsp_last[c]) {
                bjob[c].rval = rsp_dat[c];
                bjob[c].gotResBegin = rsp_res[c];
                bjob[c].active = false;
                bjob[c].done = true;
            }
        }
    }

    uint64_t sync_op(int gh, uint8_t mode, uint64_t a, uint64_t wval = 0, bool* resOut = nullptr) {
        int c = gh / 2;
        int lim = 5000;
        while (bjob[c].active && lim-- > 0) step();
        bjob[c] = BankJob{};
        bjob[c].active = true; bjob[c].sent = false; bjob[c].globalHart = gh;
        bjob[c].localHart = gh % 2; bjob[c].mode = mode; bjob[c].addr = a; bjob[c].wval = wval;
        lim = 5000;
        while (bjob[c].active && lim-- > 0) step();
        if (lim <= 0) {
            std::fprintf(stderr, "FAIL: ClusterL2 timeout on hart %d mode=%u addr=0x%llx\\n", gh, mode, (unsigned long long)a);
            std::exit(1);
        }
        if (resOut) *resOut = bjob[c].gotResBegin;
        bjob[c].done = false;
        return bjob[c].rval;
    }

    void flush_both_clusters() {
        flushes++;
        dut->c0_flushReq = 1; dut->c1_flushReq = 1;
        int lim = 6000;
        while ((dut->c0_flushDone == 0 || dut->c1_flushDone == 0) && lim-- > 0) step();
        if (lim <= 0) { std::fprintf(stderr, "FAIL: ClusterL2 flush timeout!\\n"); std::exit(1); }
        dut->c0_flushReq = 0; dut->c1_flushReq = 0;
        int dlim = 1000;
        while ((aw_hold || b_pend || !axi_rds.empty()) && dlim-- > 0) step();
        for (int k = 0; k < 20; ++k) step();
        bjob[0].done = false; bjob[1].done = false;
        for (int h = 0; h < N_HARTS; ++h) l1[h].clear();
    }

    void reset_lines(uint64_t vx, uint64_t vy, uint64_t vz) {
        flush_both_clusters();
        dram[ADDR_X] = vx; dram[ADDR_Y] = vy; dram[ADDR_Z] = vz; dram[ADDR_A] = 0;
    }

    void prep_line(uint64_t a, uint64_t v) {
        uint32_t m = rng32() % 5;
        if (m == 1) sync_op(rng32() % N_HARTS, 0, a);
        else if (m == 2) sync_op(rng32() % N_HARTS, 1, a, v);
        else if (m == 3) { sync_op(0, 0, a); sync_op(2, 0, a); }
        else if (m == 4) { sync_op(0, 1, a, v); sync_op(2, 0, a); }
    }
};

enum class OpKind { LD, ST, FENCE };
struct MicroOp { OpKind kind; uint64_t addr; uint64_t wval; int dstReg; };

struct StoreEnt { uint64_t addr; uint64_t val; int delay; };
struct HartThread {
    int gh = 0;
    std::vector<MicroOp> ops;
    size_t pc = 0;
    int startDelay = 0;
    bool unfencedSB = false;
    std::deque<StoreEnt> sbuf;
    bool waiting = false;
    int waitDstReg = -1;
    std::array<uint64_t, 4> regs = {0, 0, 0, 0};
    bool done() const { return pc >= ops.size() && !waiting && sbuf.empty(); }
};

static void run_cluster_threads(ClusterBus& bus, std::vector<HartThread>& ths) {
    std::array<int, 2> owner = {-1, -1};
    int lim = 30000;
    while (lim-- > 0) {
        // Complete finished bank jobs
        for (int c = 0; c < 2; ++c) {
            if (owner[c] >= 0 && !bus.bjob[c].active) {
                auto& th = ths[owner[c]];
                if (th.waitDstReg >= 0) th.regs[th.waitDstReg] = bus.bjob[c].rval;
                th.waiting = false;
                owner[c] = -1;
            }
        }
        bool all_done = true;
        // Arbitrate per cluster round-robin
        for (int tidx = 0; tidx < (int)ths.size(); ++tidx) {
            auto& th = ths[tidx];
            int c = th.gh / 2;
            if (!th.waiting && !th.sbuf.empty()) {
                if (th.sbuf.front().delay > 0) {
                    th.sbuf.front().delay--;
                } else if (owner[c] < 0 && !bus.bjob[c].active) {
                    auto sb = th.sbuf.front(); th.sbuf.pop_front();
                    bus.bjob[c] = BankJob{true, false, th.gh, (uint8_t)(th.gh % 2), 1, sb.addr, sb.val, 0, false, false};
                    owner[c] = tidx; th.waiting = true; th.waitDstReg = -1;
                }
            }
            if (!th.waiting && th.pc < th.ops.size()) {
                if (th.startDelay > 0) {
                    th.startDelay--;
                } else {
                    const auto& op = th.ops[th.pc];
                    if (op.kind == OpKind::FENCE) {
                        if (th.sbuf.empty()) th.pc++;
                    } else if (op.kind == OpKind::ST) {
                        if (th.unfencedSB) {
                            th.sbuf.push_back(StoreEnt{op.addr, op.wval, (int)(2 + (rng32() % 5))});
                            th.pc++;
                        } else if (owner[c] < 0 && !bus.bjob[c].active) {
                            bus.bjob[c] = BankJob{true, false, th.gh, (uint8_t)(th.gh % 2), 1, op.addr, op.wval, 0, false, false};
                            owner[c] = tidx; th.waiting = true; th.waitDstReg = -1;
                            th.pc++;
                        }
                    } else {
                        bool fwd = false;
                        for (auto it = th.sbuf.rbegin(); it != th.sbuf.rend(); ++it) {
                            if (it->addr == op.addr) {
                                if (op.dstReg >= 0) th.regs[op.dstReg] = it->val;
                                fwd = true; break;
                            }
                        }
                        if (fwd) {
                            th.pc++;
                        } else if (owner[c] < 0 && !bus.bjob[c].active) {
                            bus.bjob[c] = BankJob{true, false, th.gh, (uint8_t)(th.gh % 2), 0, op.addr, 0, 0, false, false};
                            owner[c] = tidx; th.waiting = true; th.waitDstReg = op.dstReg;
                            th.pc++;
                        }
                    }
                }
            }
            if (!th.done()) all_done = false;
        }
        if (all_done) return;
        bus.step();
    }
    std::fprintf(stderr, "FAIL: ClusterL2 litmus threads timed out!\\n");
    std::exit(1);
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);
    int trials = 150;
    int torture_txns = 52000;
    if (argc >= 2) trials = std::atoi(argv[1]);
    if (argc >= 3) torture_txns = std::atoi(argv[2]);
    if (argc >= 4) g_rng = std::strtoull(argv[3], nullptr, 0) | 1ULL;

    ClusterBus bus;
    bus.dut = new VDetachedClusterHomeNodeTop;
    bus.reset_all();

    auto run_named = [&](const char* name, bool must_zero, auto fn) {
        int forbidden = 0, interesting = 0;
        for (int t = 0; t < trials; ++t) {
            bus.reset_lines(0, 0, 0);
            bus.prep_line(ADDR_X, 0);
            bus.prep_line(ADDR_Y, 0);
            if ((t & 3) == 0) bus.prep_line(ADDR_Z, 0);
            auto res = fn(t);
            if (res.first) forbidden++;
            if (res.second) interesting++;
        }
        std::printf("LITMUS %s trials=%d forbidden=%d interesting=%d must_zero=%d\n",
                    name, trials, forbidden, interesting, must_zero ? 1 : 0);
        if (must_zero && forbidden > 0) {
            std::fprintf(stderr, "FAIL: ClusterL2 RVWMO litmus %s observed %d FORBIDDEN outcomes!\n", name, forbidden);
            return false;
        }
        return true;
    };

    bool ok = true;
    // Cross-cluster pairs (harts 0 & 2 live in Cluster 0 & Cluster 1 -> exercises HomeNode + C2C!)
    // unfencedSB=true on +fence tests so FENCE actively drains buffered stores over the fabric.
    ok &= run_named("MP+fence", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_Y, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::LD, ADDR_Y, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_X, 0, 1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[1].regs[0] == 1 && th[1].regs[1] == 0, th[1].regs[0] == 1 && th[1].regs[1] == 1);
    });
    ok &= run_named("MP", false, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::ST, ADDR_Y, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::LD, ADDR_Y, 0, 0}, {OpKind::LD, ADDR_X, 0, 1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[1].regs[0] == 1 && th[1].regs[1] == 0, th[1].regs[0] == 1 && th[1].regs[1] == 1);
    });
    ok &= run_named("SB+fence", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_Y, 0, 0}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::ST, ADDR_Y, 1, -1}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_X, 0, 0}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[0].regs[0] == 0 && th[1].regs[0] == 0, th[0].regs[0] == 1 || th[1].regs[0] == 1);
    });
    ok &= run_named("SB", false, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::LD, ADDR_Y, 0, 0}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::ST, ADDR_Y, 1, -1}, {OpKind::LD, ADDR_X, 0, 0}};
        run_cluster_threads(bus, th);
        bool forb = (th[0].regs[0] == 0 && th[1].regs[0] == 0);
        return std::make_pair(forb, forb);
    });
    ok &= run_named("LB+fence", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::LD, ADDR_X, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_Y, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::LD, ADDR_Y, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_X, 1, -1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[0].regs[0] == 1 && th[1].regs[0] == 1, th[0].regs[0] == 1 || th[1].regs[0] == 1);
    });
    ok &= run_named("LB", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::LD, ADDR_X, 0, 0}, {OpKind::ST, ADDR_Y, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::LD, ADDR_Y, 0, 0}, {OpKind::ST, ADDR_X, 1, -1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[0].regs[0] == 1 && th[1].regs[0] == 1, th[0].regs[0] == 1 || th[1].regs[0] == 1);
    });
    ok &= run_named("IRIW+fence", true, [&](int) {
        std::vector<HartThread> th(4);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2; th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2; th[1].ops = {{OpKind::ST, ADDR_Y, 1, -1}};
        th[2].gh = 1; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2; th[2].ops = {{OpKind::LD, ADDR_X, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_Y, 0, 1}};
        th[3].gh = 3; th[3].unfencedSB = true; th[3].startDelay = rng32() % 2; th[3].ops = {{OpKind::LD, ADDR_Y, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_X, 0, 1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[2].regs[0] == 1 && th[2].regs[1] == 0 && th[3].regs[0] == 1 && th[3].regs[1] == 0,
                              th[2].regs[0] == 1 && th[3].regs[0] == 1);
    });
    ok &= run_named("WRC+fence", true, [&](int) {
        std::vector<HartThread> th(3);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2; th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2; th[1].ops = {{OpKind::LD, ADDR_X, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_Y, 1, -1}};
        th[2].gh = 1; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2; th[2].ops = {{OpKind::LD, ADDR_Y, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_X, 0, 1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 0,
                              th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 1);
    });
    ok &= run_named("RWC+fence", true, [&](int) {
        std::vector<HartThread> th(3);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2; th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2; th[1].ops = {{OpKind::LD, ADDR_X, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_Y, 0, 1}};
        th[2].gh = 1; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2; th[2].ops = {{OpKind::ST, ADDR_Y, 1, -1}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_X, 0, 0}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[1].regs[0] == 1 && th[1].regs[1] == 0 && th[2].regs[0] == 0,
                              th[1].regs[0] == 1 && th[2].regs[0] == 1);
    });
    ok &= run_named("2+2W+fence", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_Y, 2, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::ST, ADDR_Y, 1, -1}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_X, 2, -1}};
        run_cluster_threads(bus, th);
        uint64_t fx = bus.sync_op(1, 0, ADDR_X), fy = bus.sync_op(3, 0, ADDR_Y);
        return std::make_pair(fx == 1 && fy == 1, fx == 2 && fy == 2);
    });
    ok &= run_named("ISA2+fence", true, [&](int) {
        std::vector<HartThread> th(3);
        th[0].gh = 0; th[0].unfencedSB = true; th[0].startDelay = rng32() % 2;
        th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_Y, 1, -1}};
        th[1].gh = 2; th[1].unfencedSB = true; th[1].startDelay = rng32() % 2;
        th[1].ops = {{OpKind::LD, ADDR_Y, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::ST, ADDR_Z, 1, -1}};
        th[2].gh = 1; th[2].unfencedSB = true; th[2].startDelay = rng32() % 2;
        th[2].ops = {{OpKind::LD, ADDR_Z, 0, 0}, {OpKind::FENCE, 0, 0, -1}, {OpKind::LD, ADDR_X, 0, 1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 0,
                              th[1].regs[0] == 1 && th[2].regs[0] == 1 && th[2].regs[1] == 1);
    });
    ok &= run_named("CoRR", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].startDelay = rng32() % 2; th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}};
        th[1].gh = 2; th[1].startDelay = rng32() % 2; th[1].ops = {{OpKind::LD, ADDR_X, 0, 0}, {OpKind::LD, ADDR_X, 0, 1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[1].regs[0] == 1 && th[1].regs[1] == 0, th[1].regs[0] == 0 && th[1].regs[1] == 1);
    });
    ok &= run_named("CoRW", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].startDelay = rng32() % 2; th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}};
        th[1].gh = 2; th[1].startDelay = rng32() % 2; th[1].ops = {{OpKind::LD, ADDR_X, 0, 0}, {OpKind::ST, ADDR_X, 2, -1}};
        run_cluster_threads(bus, th);
        uint64_t fx = bus.sync_op(1, 0, ADDR_X);
        return std::make_pair((th[1].regs[0] == 2) || (th[1].regs[0] == 1 && fx == 1), th[1].regs[0] == 1 && fx == 2);
    });
    ok &= run_named("CoWR", true, [&](int) {
        std::vector<HartThread> th(2);
        th[0].gh = 0; th[0].startDelay = rng32() % 2; th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::LD, ADDR_X, 0, 0}};
        th[1].gh = 2; th[1].startDelay = rng32() % 2; th[1].ops = {{OpKind::ST, ADDR_X, 2, -1}};
        run_cluster_threads(bus, th);
        return std::make_pair(th[0].regs[0] == 0, th[0].regs[0] == 2);
    });
    ok &= run_named("CoWW", true, [&](int) {
        std::vector<HartThread> th(3);
        th[0].gh = 0; th[0].startDelay = 0; th[0].ops = {{OpKind::ST, ADDR_X, 1, -1}, {OpKind::ST, ADDR_X, 2, -1}};
        th[1].gh = 2; th[1].startDelay = rng32() % 2; th[1].ops = {{OpKind::LD, ADDR_X, 0, 0}};
        th[2].gh = 3; th[2].startDelay = rng32() % 2; th[2].ops = {{OpKind::LD, ADDR_X, 0, 0}};
        run_cluster_threads(bus, th);
        uint64_t fx = bus.sync_op(1, 0, ADDR_X);
        return std::make_pair(fx == 1, th[1].regs[0] == 1 && fx == 2);
    });

    // 16. Real hardware AMOADD across 2 clusters (harts 0, 1 in C0; harts 2, 3 in C1)
    {
        bus.reset_lines(0, 0, 0);
        const int per_cluster = 128; // 64 per hart -> 256 total
        std::array<int, 2> cnt = {0, 0};
        std::set<uint64_t> old_vals;
        int forb = 0, lim = 200000;
        while ((cnt[0] < per_cluster || cnt[1] < per_cluster || bus.bjob[0].active || bus.bjob[1].active) && lim-- > 0) {
            for (int c = 0; c < 2; ++c) {
                if (bus.bjob[c].done) {
                    bus.bjob[c].done = false;
                    if (!old_vals.insert(bus.bjob[c].rval).second) forb++;
                    cnt[c]++;
                }
                if (!bus.bjob[c].active && cnt[c] < per_cluster) {
                    int lh = cnt[c] & 1;
                    bus.bjob[c] = BankJob{true, false, c * 2 + lh, (uint8_t)lh, 4, ADDR_X, 1, 0, false, false};
                }
            }
            bus.step();
        }
        uint64_t fx = bus.sync_op(0, 0, ADDR_X);
        if (fx != (uint64_t)(2 * per_cluster) || (int)old_vals.size() != 2 * per_cluster) forb++;
        std::printf("LITMUS AMOADD trials=%d forbidden=%d interesting=%d must_zero=1\n",
                    2 * per_cluster, forb, (int)old_vals.size());
        if (forb > 0) ok = false;
    }

    // 17. Real hardware AMOSWAP across 2 clusters -> exact permutation of {0..256}
    {
        bus.reset_lines(0, 0, 0);
        const int per_cluster = 128;
        std::array<int, 2> cnt = {0, 0};
        std::set<uint64_t> tokens;
        int forb = 0, lim = 200000;
        while ((cnt[0] < per_cluster || cnt[1] < per_cluster || bus.bjob[0].active || bus.bjob[1].active) && lim-- > 0) {
            for (int c = 0; c < 2; ++c) {
                if (bus.bjob[c].done) {
                    bus.bjob[c].done = false;
                    if (!tokens.insert(bus.bjob[c].rval).second) forb++;
                    cnt[c]++;
                }
                if (!bus.bjob[c].active && cnt[c] < per_cluster) {
                    int lh = cnt[c] & 1;
                    uint64_t tok = (uint64_t)(c * per_cluster + cnt[c] + 1);
                    bus.bjob[c] = BankJob{true, false, c * 2 + lh, (uint8_t)lh, 5, ADDR_X, tok, 0, false, false};
                }
            }
            bus.step();
        }
        uint64_t fx = bus.sync_op(0, 0, ADDR_X);
        if (!tokens.insert(fx).second || (int)tokens.size() != 2 * per_cluster + 1) forb++;
        std::printf("LITMUS AMOSWAP trials=%d forbidden=%d interesting=%d must_zero=1\n",
                    2 * per_cluster, forb, (int)tokens.size());
        if (forb > 0) ok = false;
    }

    // 18. Real hardware LR.D / SC.D across 2 clusters (both same-cluster & cross-cluster contention!)
    {
        bus.reset_lines(0, 0, 0);
        const int target_succ = 128;
        int succ_total = 0, fail_total = 0, forb = 0;
        std::array<int, 2> stage = {0, 0}; // 0=idle, 1=wait LR, 2=wait SC
        std::array<int, 2> cur_lh = {0, 0};
        std::array<uint64_t, 2> lr_v = {0, 0};
        int lim = 250000;
        while (succ_total < target_succ && lim-- > 0) {
            for (int c = 0; c < 2; ++c) {
                if (bus.bjob[c].done) {
                    bus.bjob[c].done = false;
                    if (stage[c] == 1) {
                        if (!bus.bjob[c].gotResBegin) forb++;
                        lr_v[c] = bus.bjob[c].rval;
                        // Issue SC.D immediately to race with peer cluster!
                        bus.bjob[c] = BankJob{true, false, c * 2 + cur_lh[c], (uint8_t)cur_lh[c], 3, ADDR_X, lr_v[c] + 1, 0, false, false};
                        stage[c] = 2;
                    } else if (stage[c] == 2) {
                        if (bus.bjob[c].rval == 0) succ_total++;
                        else fail_total++;
                        stage[c] = 0;
                    }
                }
                if (!bus.bjob[c].active && stage[c] == 0 && succ_total < target_succ) {
                    cur_lh[c] = rng32() & 1;
                    bus.bjob[c] = BankJob{true, false, c * 2 + cur_lh[c], (uint8_t)cur_lh[c], 2, ADDR_X, 0, 0, false, false};
                    stage[c] = 1;
                }
            }
            bus.step();
        }
        // Drain in-flight SC
        for (int d = 0; d < 5000 && (bus.bjob[0].active || bus.bjob[1].active); ++d) {
            for (int c = 0; c < 2; ++c) {
                if (bus.bjob[c].done) {
                    bus.bjob[c].done = false;
                    if (stage[c] == 2) { if (bus.bjob[c].rval == 0) succ_total++; else fail_total++; }
                    stage[c] = 0;
                }
            }
            bus.step();
        }
        uint64_t fx = bus.sync_op(0, 0, ADDR_X);
        if (fx != (uint64_t)succ_total) forb++;
        std::printf("LITMUS LR_SC trials=%d forbidden=%d interesting=%d must_zero=1\n",
                    succ_total + fail_total, forb, fail_total);
        if (forb > 0) ok = false;
    }

    // 19. High-Density Single-Cycle Multi-Cluster Torture (50,000+ txns + AMOs + LR/SC + L2 Flushes!)
    {
        bus.reset_lines(0, 0, 0);
        std::array<uint64_t, 4> addrs = {ADDR_X, ADDR_Y, ADDR_Z, ADDR_A};
        std::map<uint64_t, uint64_t> arch;
        for (uint64_t a : addrs) arch[a] = 0;
        // Strict linearizability sets per active cluster bank job
        std::array<std::set<uint64_t>, 2> allowed;
        std::array<bool, 2> had_lr = {false, false};
        std::array<uint64_t, 2> lr_addr = {0, 0};
        uint64_t next_val = 1;
        int txns = 0;
        int flush_interval = std::max(500, torture_txns / 5);
        int next_flush_txn = flush_interval;
        int torture_flushes = 0;
        int flush_mode = 0; // 0=idle, 1=single-cluster C0 while C1 active, 2=single-cluster C1 while C0 active, 3=both+DRAM check
        int flush_cycles = 0;
        auto update_arch = [&](uint64_t a, uint64_t nv) {
            arch[a] = nv;
            for (int k = 0; k < 2; ++k) {
                if (bus.bjob[k].active && bus.bjob[k].addr == a) allowed[k].insert(nv);
            }
        };

        while (txns < torture_txns) {
            // Monotonic threshold guarantees >= 4 periodic L2 flushes during torture
            if (flush_mode == 0 && txns >= next_flush_txn) {
                int phase = torture_flushes & 3;
                flush_mode = (phase == 0) ? 1 : ((phase == 2) ? 2 : 3);
                next_flush_txn += flush_interval;
                flush_cycles = 0;
            }
            for (int c = 0; c < 2; ++c) {
                if (bus.bjob[c].done) {
                    bus.bjob[c].done = false;
                    auto& j = bus.bjob[c];
                    if (j.mode == 0 || j.mode == 2) {
                        if (allowed[c].find(j.rval) == allowed[c].end()) {
                            std::fprintf(stderr, "FAIL: ClusterL2 torture c%d LD/LR(0x%llx) got %llu not in allowed set (arch=%llu, txn=%d)!\n",
                                         c, (unsigned long long)j.addr, (unsigned long long)j.rval, (unsigned long long)arch[j.addr], txns);
                            return 1;
                        }
                        if (j.mode == 2) { had_lr[c] = true; lr_addr[c] = j.addr; }
                    } else if (j.mode == 1) {
                        update_arch(j.addr, j.wval);
                        for (int k = 0; k < 2; ++k) if (lr_addr[k] == j.addr) had_lr[k] = false;
                    } else if (j.mode == 3) {
                        if (j.rval == 0) {
                            update_arch(j.addr, j.wval);
                            for (int k = 0; k < 2; ++k) if (lr_addr[k] == j.addr) had_lr[k] = false;
                        }
                        had_lr[c] = false;
                    } else if (j.mode == 4) {
                        // AMOADD: j.rval is exact pre-increment value; arch becomes j.rval + j.wval!
                        if (allowed[c].find(j.rval) == allowed[c].end()) {
                            std::fprintf(stderr, "FAIL: ClusterL2 torture c%d AMOADD(0x%llx) old=%llu unexpected (arch=%llu)!\n",
                                         c, (unsigned long long)j.addr, (unsigned long long)j.rval, (unsigned long long)arch[j.addr]);
                            return 1;
                        }
                        update_arch(j.addr, j.rval + j.wval);
                        for (int k = 0; k < 2; ++k) if (lr_addr[k] == j.addr) had_lr[k] = false;
                    } else if (j.mode == 5) {
                        if (allowed[c].find(j.rval) == allowed[c].end()) {
                            std::fprintf(stderr, "FAIL: ClusterL2 torture c%d AMOSWAP(0x%llx) old=%llu unexpected (arch=%llu)!\n",
                                         c, (unsigned long long)j.addr, (unsigned long long)j.rval, (unsigned long long)arch[j.addr]);
                            return 1;
                        }
                        update_arch(j.addr, j.wval);
                        for (int k = 0; k < 2; ++k) if (lr_addr[k] == j.addr) had_lr[k] = false;
                    }
                    txns++;
                }
                bool cluster_flushing = (flush_mode == 3) || (flush_mode == 1 && c == 0) || (flush_mode == 2 && c == 1);
                if (!cluster_flushing && !bus.bjob[c].active && txns < torture_txns) {
                    // Pick an address not concurrently modified by the other cluster for deterministic arch check,
                    // while allowing concurrent same-address READS and concurrent different-address WRITES on the exact same cycle!
                    uint64_t a = addrs[rng32() & 3u];
                    uint32_t act = rng32() % 10;
                    uint8_t mode = 0;
                    if (act < 4) mode = 0;       // LD
                    else if (act < 7) mode = 1;  // ST
                    else if (act == 7) mode = 4; // AMOADD
                    else if (act == 8) mode = 5; // AMOSWAP
                    else mode = had_lr[c] ? 3 : 2; // LR / SC
                    if (mode == 3) a = lr_addr[c];
                    int other = 1 - c;
                    bool other_writing_same = bus.bjob[other].active && bus.bjob[other].addr == a && (bus.bjob[other].mode != 0 && bus.bjob[other].mode != 2);
                    if (mode != 0 && mode != 2 && bus.bjob[other].active && bus.bjob[other].addr == a) {
                        // Avoid two concurrent non-serialized scoreboard updates on identical address; switch to read or peer line
                        mode = 0;
                    }
                    if (other_writing_same) a = addrs[((rng32() & 3u) + 1) & 3u];
                    if (bus.bjob[other].active && bus.bjob[other].addr == a && mode != 0 && mode != 2) continue;

                    uint64_t wv = (mode == 4) ? 1ULL : ((mode == 1 || mode == 3 || mode == 5) ? next_val++ : 0ULL);
                    int lh = rng32() & 1;
                    allowed[c].clear(); allowed[c].insert(arch[a]);
                    bus.bjob[c] = BankJob{true, false, c * 2 + lh, (uint8_t)lh, mode, a, wv, 0, false, false};
                }
            }
            // Progress autonomous single-cluster or both-cluster flush
            if (flush_mode == 1 || flush_mode == 2) {
                int fc = (flush_mode == 1) ? 0 : 1;
                if (!bus.bjob[fc].active) {
                    if (fc == 0) bus.dut->c0_flushReq = 1;
                    else bus.dut->c1_flushReq = 1;
                    flush_cycles++;
                    if (flush_cycles > 8000) {
                        std::fprintf(stderr, "FAIL: ClusterL2 single-cluster torture flush c%d timed out!\n", fc);
                        return 1;
                    }
                    bool fdone = (fc == 0) ? (bus.dut->c0_flushDone != 0) : (bus.dut->c1_flushDone != 0);
                    if (fdone) {
                        if (fc == 0) bus.dut->c0_flushReq = 0;
                        else bus.dut->c1_flushReq = 0;
                        bus.l1[fc * 2].clear();
                        bus.l1[fc * 2 + 1].clear();
                        had_lr[fc] = false;
                        bus.flushes++;
                        torture_flushes++;
                        flush_mode = 0;
                    }
                }
            } else if (flush_mode == 3 && !bus.bjob[0].active && !bus.bjob[1].active) {
                bus.flush_both_clusters();
                torture_flushes++;
                for (uint64_t a : addrs) {
                    if (bus.dram[a] != arch[a]) {
                        std::fprintf(stderr, "FAIL: ClusterL2 torture flush DRAM(0x%llx)=%llu != arch=%llu at txn=%d!\n",
                                     (unsigned long long)a, (unsigned long long)bus.dram[a], (unsigned long long)arch[a], txns);
                        return 1;
                    }
                }
                had_lr[0] = had_lr[1] = false;
                flush_mode = 0;
            }
            bus.step();
        }
        // Cleanly release any in-progress single-cluster flush before final drain
        if (flush_mode == 1 || flush_mode == 2) {
            bus.dut->c0_flushReq = 0;
            bus.dut->c1_flushReq = 0;
            for (int k = 0; k < 4; ++k) bus.step();
        }
        // Drain final ops and verify final flush DRAM == arch
        for (int d = 0; d < 5000 && (bus.bjob[0].active || bus.bjob[1].active); ++d) {
            for (int c = 0; c < 2; ++c) {
                if (bus.bjob[c].done) {
                    bus.bjob[c].done = false;
                    auto& j = bus.bjob[c];
                    if (j.mode == 1 || j.mode == 5) arch[j.addr] = j.wval;
                    else if (j.mode == 3 && j.rval == 0) arch[j.addr] = j.wval;
                    else if (j.mode == 4) arch[j.addr] = j.rval + j.wval;
                }
            }
            bus.step();
        }
        bus.flush_both_clusters();
        if (torture_flushes < 4) {
            std::fprintf(stderr, "FAIL: ClusterL2 torture executed only %d periodic flushes (expected >= 4)!\n", torture_flushes);
            return 1;
        }
        for (uint64_t a : addrs) {
            if (bus.dram[a] != arch[a]) {
                std::fprintf(stderr, "FAIL: ClusterL2 torture final DRAM(0x%llx)=%llu != arch=%llu!\n",
                             (unsigned long long)a, (unsigned long long)bus.dram[a], (unsigned long long)arch[a]);
                return 1;
            }
        }
        std::printf("TORTURE txns=%d flushes=%llu torture_flushes=%d probes=%llu cycles=%llu\n",
                    txns, (unsigned long long)bus.flushes, torture_flushes, (unsigned long long)bus.probes, (unsigned long long)bus.cycles);
    }

    delete bus.dut;
    return ok ? 0 : 1;
}
"""


def _parse_litmus_output(out: str) -> dict:
    litmus: dict[str, dict] = {}
    torture: dict[str, int] = {}
    for raw in out.splitlines():
        toks = raw.strip().split()
        if not toks:
            continue
        if toks[0] == "LITMUS" and len(toks) >= 5:
            name = toks[1]
            rec: dict[str, int] = {}
            for kv in toks[2:]:
                if "=" in kv:
                    k, v = kv.split("=", 1)
                    rec[k] = int(v)
            litmus[name] = rec
        elif toks[0] == "TORTURE":
            for kv in toks[1:]:
                if "=" in kv:
                    k, v = kv.split("=", 1)
                    torture[k] = int(v)
    return {"litmus": litmus, "torture": torture}


def run_chi_litmus(
    work_dir: Path,
    topology: str,
    trials: int,
    torture_txns: int,
    seed: int,
) -> dict:
    tag = f"chi_{topology.lower()}_4rnf"
    fdir = work_dir / tag
    print(f"[Litmus] Elaborating & compiling detached CHI-E {topology} (4 RN-F + 1 RN-I, Formal/Safety --assert)...", flush=True)
    manifest = elaborate_detached_chi_fabric(
        fdir / "rtl",
        topology=topology,
        num_rnf=4,
        dir_entries=8,
        poc_entries=4,
        lcredit_depth=4,
        enable_sysco=True,
        formal_layers=True,
    )
    cpp_path = fdir / f"{tag}_litmus_main.cpp"
    cpp_path.write_text(_chi_litmus_cpp(manifest["top"]))
    exe = compile_verilator_with_sva(manifest, cpp_path, fdir / "build", enable_assert=True)
    t0 = time.monotonic()
    res = subprocess.run([str(exe), str(trials), str(torture_txns), str(seed)], capture_output=True, text=True)
    elapsed = round(time.monotonic() - t0, 3)
    if res.returncode != 0:
        raise RuntimeError(
            f"CHI-E {topology} litmus/torture FAILED (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    parsed = _parse_litmus_output(res.stdout)
    # Cross-check every RVWMO catalog entry against official allowed/forbidden specification
    for spec in RVWMO_CATALOG:
        n = spec["name"]
        if n not in parsed["litmus"]:
            raise RuntimeError(f"CHI-E {topology} missing litmus result for {n}")
        if spec["must_be_zero"] and parsed["litmus"][n]["forbidden"] != 0:
            raise RuntimeError(f"CHI-E {topology} RVWMO VIOLATION on {n}: {parsed['litmus'][n]}")
    print(
        f"  PASS CHI-E {topology} ({elapsed:.2f}s): {len(parsed['litmus'])} RVWMO litmus tests (0 forbidden), "
        f"torture={parsed['torture']}",
        flush=True,
    )
    return {"fabric": f"CHI-E {topology}", "elapsed_s": elapsed, **parsed}


def run_cluster_l2_litmus(
    work_dir: Path,
    trials: int,
    torture_txns: int,
    seed: int,
) -> dict:
    fdir = work_dir / "cluster_l2_hn"
    print("[Litmus] Elaborating & compiling detached 2-Cluster L1D/L2 + HomeNode (Formal/Safety --assert)...", flush=True)
    manifest = elaborate_detached_cluster_homenode(
        fdir / "rtl",
        harts_per_cluster=4,
        l2_bytes=131072,
        enable_power_ctrl=True,
        formal_layers=True,
    )
    cpp_path = fdir / "cluster_l2_litmus_main.cpp"
    cpp_path.write_text(_cluster_l2_litmus_cpp())
    exe = compile_verilator_with_sva(manifest, cpp_path, fdir / "build", enable_assert=True)
    t0 = time.monotonic()
    res = subprocess.run([str(exe), str(trials), str(torture_txns), str(seed)], capture_output=True, text=True)
    elapsed = round(time.monotonic() - t0, 3)
    if res.returncode != 0:
        raise RuntimeError(
            f"ClusterL2+HomeNode litmus/torture FAILED (rc={res.returncode}):\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )
    parsed = _parse_litmus_output(res.stdout)
    for spec in RVWMO_CATALOG:
        n = spec["name"]
        if n not in parsed["litmus"]:
            raise RuntimeError(f"ClusterL2+HomeNode missing litmus result for {n}")
        if spec["must_be_zero"] and parsed["litmus"][n]["forbidden"] != 0:
            raise RuntimeError(f"ClusterL2+HomeNode RVWMO VIOLATION on {n}: {parsed['litmus'][n]}")
    print(
        f"  PASS ClusterL2+HomeNode ({elapsed:.2f}s): {len(parsed['litmus'])} RVWMO litmus tests (0 forbidden), "
        f"torture={parsed['torture']}",
        flush=True,
    )
    return {"fabric": "ClusterL2+HomeNode", "elapsed_s": elapsed, **parsed}


def main() -> int:
    ap = argparse.ArgumentParser(description="Detached-CPU single-cycle RVWMO litmus suite & coherence torture")
    ap.add_argument("--output", type=Path, default=None, help="Output/work directory (default: temporary dir)")
    ap.add_argument("--only", choices=["all", "chi_xbar", "chi_ring", "cluster_l2"], default="all")
    ap.add_argument("--trials", type=int, default=150, help="Randomized trials per RVWMO litmus test")
    ap.add_argument("--torture", type=int, default=52000, help="Single-cycle torture transactions per fabric")
    ap.add_argument("--seed", type=int, default=20261216)
    args = ap.parse_args()

    cleanup = False
    if args.output is None:
        work_dir = Path(tempfile.mkdtemp(prefix="ditdah_a1_litmus_"))
        cleanup = True
    else:
        work_dir = args.output.resolve()
        work_dir.mkdir(parents=True, exist_ok=True)

    summary: dict = {"catalog": RVWMO_CATALOG, "results": {}}
    try:
        if args.only in ("all", "chi_xbar"):
            summary["results"]["chi_xbar"] = run_chi_litmus(work_dir, "Crossbar", args.trials, args.torture, args.seed)
        if args.only in ("all", "chi_ring"):
            summary["results"]["chi_ring"] = run_chi_litmus(work_dir, "Ring", args.trials, args.torture, args.seed + 1)
        if args.only in ("all", "cluster_l2"):
            summary["results"]["cluster_l2"] = run_cluster_l2_litmus(work_dir, args.trials, args.torture, args.seed + 2)
        summary_path = work_dir / "litmus_summary.json"
        summary_path.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"[DONE] All detached-bus RVWMO litmus & torture suites PASSED -> {summary_path}", flush=True)
        return 0
    finally:
        if cleanup and work_dir.exists():
            shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
