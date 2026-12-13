#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Verification suite for L2 hardware prefetching, multi-outstanding coherent DMA
(INCR/WRAP/FIXED with OOO cross-ID return), multi-slot AXI bridge writes,
Formal-layer SVA proofs with negative controls, and Yosys logic-depth audits.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent


def find_riscv_prefix() -> str:
    prefix = next(
        (p for p in ("riscv64-unknown-elf-", "riscv64-none-elf-", "riscv64-elf-") if shutil.which(f"{p}gcc")),
        None,
    )
    assert prefix is not None, "No riscv64 bare-metal gcc toolchain found in PATH"
    return prefix


def build_rtl(cfg: dict, top: str, out_dir: Path, *, formal_layers: bool = False) -> Tuple[Path, float]:
    t0 = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    cmd = [
        "build-ditdah-a1",
        "--top", top,
        "--config", str(cfg_path),
        "--no-trace",
        "--formal-layers" if formal_layers else "--no-formal-layers",
        "--output", str(rtl_dir),
    ]
    subprocess.run(cmd, check=True, cwd=ROOT, stdout=subprocess.DEVNULL)
    return rtl_dir, round(monotonic() - t0, 2)


def assemble_bin(case_dir: Path, name: str, asm_src: str) -> Path:
    prefix = find_riscv_prefix()
    asm = case_dir / f"{name}.S"
    asm.write_text(asm_src)
    ld = case_dir / f"{name}.ld"
    ld.write_text("ENTRY(_start)\nSECTIONS { . = 0x0; .text : { *(.text*) } }\n")
    elf = case_dir / f"{name}.elf"
    bin_path = case_dir / f"{name}.bin"
    subprocess.run(
        [f"{prefix}gcc", "-march=rv64ima_zicsr", "-mabi=lp64", "-nostdlib", "-T", str(ld), str(asm), "-o", str(elf)],
        check=True,
    )
    subprocess.run([f"{prefix}objcopy", "-O", "binary", str(elf), str(bin_path)], check=True)
    return bin_path


def base_memory_regions() -> List[dict]:
    return [
        {
            "base": "0",
            "size": "16777216",
            "readable": True,
            "writable": True,
            "executable": True,
            "device": False,
            "atomic": True,
            "dataCacheable": True,
        },
        {
            "base": "33554432",  # 0x0200_0000 CLINT
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
        {
            "base": "268435456",  # 0x1000_0000 MMIO device
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
    ]


def cluster_cfg(
    *,
    harts: int,
    dma_max_out: int = 1,
    axi_write_slots: int = 1,
    enable_l2_prefetch: bool = False,
    enable_dma: bool = False,
    enable_split_mmio: bool = False,
    axi_data_bits: int = 256,
    coherent_data_bits: int = 256,
    l2_bytes: int = 262144,
    l3_bytes: int = 0,
    regions: Optional[List[dict]] = None,
) -> dict:
    return {
        "hartCount": harts,
        "physicalAddressBits": 56,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "iCacheBytes": 8192,
        "enableBurstRefill": True,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": l2_bytes,
        "l3CacheBytes": l3_bytes,
        "clusterInterconnect": True,
        "coherentDataBits": coherent_data_bits,
        "axiDataBits": axi_data_bits,
        "axiMemPorts": 1,
        "axiWriteSlots": axi_write_slots,
        "enableSplitMmioAxi": enable_split_mmio,
        "enableCoherentDmaPort": enable_dma,
        "dmaMaxOutstanding": dma_max_out,
        "enableL2Prefetch": enable_l2_prefetch,
        "enableM": True,
        "enableA": True,
        "enableCounters": True,
        "enableInterrupts": True,
        "localInterruptBase": "33554432",
        "memoryRegions": regions if regions is not None else base_memory_regions(),
    }


# ---------------------------------------------------------------------------
# Staging helpers
# ---------------------------------------------------------------------------
def stage_formal(work: Path) -> dict:
    fdir = work / "formal"
    fdir.mkdir(parents=True, exist_ok=True)
    meta: dict = {}

    # 1. L2 Bank with hardware stride prefetcher + adjacent Device region (tests 4 KiB page + PMA bounds!)
    l2_regions = [
        {
            "base": "0",
            "size": "4096",  # 1 page RAM right before a Device page!
            "readable": True,
            "writable": True,
            "executable": True,
            "device": False,
            "atomic": True,
            "dataCacheable": True,
        },
        {
            "base": "4096",
            "size": "4096",  # Adjacent Device region at 0x1000..0x1FFF
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
        {
            "base": "8192",
            "size": "4096",  # Non-dataCacheable ROM-like region at 0x2000..0x2FFF
            "readable": True,
            "writable": False,
            "executable": True,
            "device": False,
            "atomic": False,
            "dataCacheable": False,
        },
        {
            "base": "16384",
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": True,
            "device": False,
            "atomic": True,
            "dataCacheable": True,
        },
        {
            "base": "33554432",
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
    ]
    cfg_l2 = cluster_cfg(
        harts=4, enable_l2_prefetch=True, l2_bytes=131072, coherent_data_bits=256,
        axi_data_bits=256, regions=l2_regions,
    )
    l2_rtl, l2_s = build_rtl(cfg_l2, "DitDahA1ClusterL2Bank", fdir / "l2_pf", formal_layers=True)
    meta["l2_pf"] = {"rtl": str(l2_rtl.relative_to(work)), "top": "DitDahA1ClusterL2Bank", "rtlGenSeconds": l2_s}

    # 2. DMA Coherence Bridge (dmaMaxOutstanding=4 and dmaMaxOutstanding=1)
    cfg_dma4 = cluster_cfg(
        harts=8, enable_dma=True, dma_max_out=4, axi_data_bits=256, coherent_data_bits=256,
    )
    dma4_rtl, dma4_s = build_rtl(cfg_dma4, "DitDahA1DmaCoherenceBridge", fdir / "dma4", formal_layers=True)
    meta["dma4"] = {"rtl": str(dma4_rtl.relative_to(work)), "top": "DitDahA1DmaCoherenceBridge", "rtlGenSeconds": dma4_s}

    cfg_dma1 = cluster_cfg(
        harts=4, enable_dma=True, dma_max_out=1, axi_data_bits=256, coherent_data_bits=256,
    )
    dma1_rtl, dma1_s = build_rtl(cfg_dma1, "DitDahA1DmaCoherenceBridge", fdir / "dma1", formal_layers=True)
    meta["dma1"] = {"rtl": str(dma1_rtl.relative_to(work)), "top": "DitDahA1DmaCoherenceBridge", "rtlGenSeconds": dma1_s}

    # Non-power-of-2, non-64B-aligned RAM region [0x20020, 0x22000) -> legal 64B lines are [0x20040, 0x21FC0]
    np2_regions = [
        {
            "base": "0",
            "size": "4096",
            "readable": True,
            "writable": False,
            "executable": True,
            "device": False,
            "atomic": False,
            "dataCacheable": False,
        },
        {
            "base": "131104",
            "size": "8160",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": False,
            "atomic": True,
            "dataCacheable": True,
        },
        {
            "base": "268435456",
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
    ]
    cfg_dma_np2 = cluster_cfg(
        harts=4, enable_dma=True, dma_max_out=2, axi_data_bits=256, coherent_data_bits=256,
        regions=np2_regions,
    )
    dma_np2_rtl, dma_np2_s = build_rtl(cfg_dma_np2, "DitDahA1DmaCoherenceBridge", fdir / "dma_np2", formal_layers=True)
    meta["dma_np2"] = {"rtl": str(dma_np2_rtl.relative_to(work)), "top": "DitDahA1DmaCoherenceBridge", "rtlGenSeconds": dma_np2_s}

    # 3. AXI Bridge (axiWriteSlots=4, enableSplitMmioAxi=true)
    cfg_br4 = cluster_cfg(
        harts=4, axi_write_slots=4, enable_split_mmio=True, axi_data_bits=256, coherent_data_bits=256,
    )
    br4_rtl, br4_s = build_rtl(cfg_br4, "DitDahA1CoherentLinkAxiBridge", fdir / "br4", formal_layers=True)
    meta["br4"] = {"rtl": str(br4_rtl.relative_to(work)), "top": "DitDahA1CoherentLinkAxiBridge", "rtlGenSeconds": br4_s}
    return meta


def stage_dma_axi_multi(work: Path) -> dict:
    case_dir = work / "dma_axi_multi"
    cfg = cluster_cfg(
        harts=8,
        enable_dma=True,
        dma_max_out=4,
        axi_write_slots=4,
        enable_split_mmio=True,
        enable_l2_prefetch=True,
        axi_data_bits=256,
        coherent_data_bits=256,
        l2_bytes=131072,
    )
    rtl_dir, rtl_s = build_rtl(cfg, "DitDahA1", case_dir)

    # Hart 0 writes dirty lines (0x20000..0x200FF) for coherent DMA WRAP/INCR testing,
    # also generates 4 distinct dirty cache lines to evict concurrently into AXI write slots,
    # then signals MMIO phase=1, waits for tb_ack==1, verifies DMA writes, and sleeps.
    asm = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
    bnez t0, park

    # Setup: populate 4 dirty cache lines at 0x20000..0x200FF in CPU L1/L2 (not yet in DRAM)
    li s0, 0x00020000
    li s1, 32
    li t1, 0
    li t2, 0xCAFE000000000000
1:
    or t3, t2, t1
    sd t3, 0(s0)
    addi s0, s0, 8
    addi t1, t1, 1
    blt t1, s1, 1b

    # Also dirty 16 lines across different sets at 0x30000..0x303FF then conflict-evict
    # to drive concurrent multi-slot writebacks onto the AXI write channel.
    li s0, 0x00030000
    li s1, 16
    li t1, 0
    li t2, 0xBEEF000000000000
2:
    or t3, t2, t1
    sd t3, 0(s0)
    addi s0, s0, 64
    addi t1, t1, 1
    blt t1, s1, 2b

    # Evict L1 D$ (stride 0x1000) and L2 sets (128 KiB -> stride 0x8000) across all 4 banks
    # to drive concurrent multi-slot writebacks onto the AXI write channel.
    li s0, 0x00038000
    li t5, 0x00008000
    li s1, 6
    li t1, 0
3:
    ld t4, 0(s0)
    ld t4, 64(s0)
    ld t4, 128(s0)
    ld t4, 192(s0)
    add s0, s0, t5
    addi t1, t1, 1
    blt t1, s1, 3b

    # Signal TB phase=1 on MMIO 0x10000000
    li s2, 0x10000000
    li t0, 1
    sd t0, 0(s2)

    # Wait for TB ack==1 on MMIO 0x10000008
4:
    ld t0, 8(s2)
    beqz t0, 4b

    # Verify DMA WRAP write at 0x20040..0x2007F (4 x 16B WRAP starting at 0x20060:
    # beats 0..3 hit 0x20060, 0x20070, 0x20040, 0x20050 -> words 4,5,6,7,0,1,2,3)
    li s0, 0x00020040
    ld t0, 0(s0)
    li t1, 0xABCD000000000002
    bne t0, t1, fail
    ld t0, 16(s0)
    li t1, 0xABCD000000000003
    bne t0, t1, fail
    ld t0, 32(s0)
    li t1, 0xABCD000000000000
    bne t0, t1, fail
    ld t0, 48(s0)
    li t1, 0xABCD000000000001
    bne t0, t1, fail

    # Verify DMA FIXED write at 0x20080 (beat 0 wrote bytes 0..3 = 0x11223344,
    # beat 1 wrote bytes 4..7 = 0x55667788, beat 2 overwrote bytes 0..1 = 0xBEEF)
    li s0, 0x00020080
    ld t0, 0(s0)
    li t1, 0x556677881122BEEF
    bne t0, t1, fail

    # Signal phase=2 and sleep
    li t0, 2
    sd t0, 0(s2)
park:
    wfi
    j park
fail:
    unimp
"""
    bin_path = assemble_bin(case_dir, "dma_axi_multi", asm)

    cpp = f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdReq {{
    uint64_t addr;
    uint32_t id;
    uint32_t len;
    uint32_t size;
    uint32_t beat;
    int delay;
}};

struct WrReq {{
    uint64_t addr;
    uint32_t id;
    uint32_t len;
    uint32_t size;
    uint32_t beat;
    bool w_done;
    int b_delay;
}};

struct DmaCmd {{
    bool is_wr;
    uint32_t id;
    uint64_t addr;
    uint32_t len;
    uint32_t size;
    uint32_t burst;
    uint32_t exp_resp;
    std::vector<std::array<uint32_t, 8>> w_data;
    std::vector<uint32_t> w_strb;
    std::vector<uint64_t> exp_words;
    bool ar_sent = false;
    bool aw_sent = false;
    uint32_t w_sent = 0;
    uint32_t r_recv = 0;
    bool done = false;
    int seq = 0;
}};

int main() {{
    auto *dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    FILE *fp = fopen("{bin_path.name}", "rb");
    if (!fp) {{ fprintf(stderr, "Missing firmware binary\\n"); return 1; }}
    size_t n = fread(mem.data(), 1, mem.size(), fp);
    fclose(fp);
    (void)n;

    // Seed pre-initialized DRAM lines at 0x100000..0x101FFF for concurrent DMA tests
    for (uint64_t a = 0x100000; a < 0x102000; a += 8) {{
        uint64_t v = 0x5A5A000000000000ULL | a;
        memcpy(&mem[a], &v, 8);
    }}

    // DRAM AXI4 slave supporting concurrent OOO reads AND concurrent OOO writes (axiWriteSlots=4)
    std::vector<RdReq> mem_rds;
    std::vector<WrReq> mem_wrs;
    std::deque<size_t> mem_w_order;
    int max_inflight_aw = 0;
    bool ooo_mem_b_sent = false;

    // MMIO slave state
    bool m_rd_act = false, m_wr_act = false, m_b_pend = false;
    uint64_t m_rd_addr = 0, m_wr_addr = 0;
    uint32_t m_rd_id = 0, m_wr_id = 0, m_b_id = 0;
    uint64_t cpu_phase = 0, tb_ack = 0;

    // Build DMA test batches
    // Batch A: 4 concurrent multi-ID reads (IDs 0,1,2,3) across different HNs with skewed DRAM latencies
    //   ID 0 -> 0x100000 (latency 48), ID 1 -> 0x100100 (latency 36), ID 2 -> 0x100200 (latency 10), ID 3 -> 0x100300 (latency 4)
    //   Expect ID 3 / ID 2 to return R BEFORE ID 0 (proving OOO cross-ID completion!)
    // Batch B: 2 back-to-back SAME-ID reads (both ID=1): 1st slow (0x100400, lat 48), 2nd fast (0x100500, lat 4)
    //   Expect 1st to complete strictly BEFORE 2nd (proving strict same-ID ordering!)
    // Batch C: Same-line RAW/WAW hazard: WR (ID=0) then RD (ID=2) to same 64B line 0x100600
    // Batch D: Coherent WRAP read of CPU dirty lines 0x20000 (4-beat 16B WRAP starting at 0x20020)
    //          + multi-line WRAP read (4-beat 32B WRAP = 128B boundary starting at 0x20060 across 0x20040/0x20000!)
    //          + Coherent WRAP write at 0x20060 (4-beat 16B WRAP in [0x20040, 0x20080))
    //          + Coherent FIXED write (3 beats) & FIXED read (4 beats) at 0x20080
    // Batch E: Illegal bursts & PMA SLVERR checks (burst=3, WRAP len=2, unaligned WRAP, size=6>5, Device PMA, unmapped PMA)

    auto make_word_data = [](uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3) {{
        std::array<uint32_t, 8> d{{}};
        uint64_t ws[4] = {{w0, w1, w2, w3}};
        for (int i = 0; i < 4; i++) {{
            d[i * 2] = (uint32_t)(ws[i] & 0xffffffffULL);
            d[i * 2 + 1] = (uint32_t)(ws[i] >> 32);
        }}
        return d;
    }};

    int batch = 0; // 0=wait cpu_phase==1, 1=A, 2=B, 3=C, 4=D, 5=E, 6=done
    std::vector<DmaCmd> cmds;
    bool ooo_dma_r_observed = false;
    bool same_id_order_ok = false;
    bool raw_hazard_ok = false;
    bool wrap_ok = false;
    bool fixed_ok = false;
    bool slverr_all_ok = false;
    std::vector<int> completion_order;

    auto start_batch = [&](int b) {{
        cmds.clear();
        completion_order.clear();
        batch = b;
        if (b == 1) {{
            uint64_t addrs[4] = {{0x100000ULL, 0x100100ULL, 0x100200ULL, 0x100300ULL}};
            for (int i = 0; i < 4; i++) {{
                DmaCmd c;
                c.is_wr = false; c.id = i; c.addr = addrs[i]; c.len = 1; c.size = 5; c.burst = 1; c.exp_resp = 0; c.seq = i;
                for (int k = 0; k < 8; k++) c.exp_words.push_back(0x5A5A000000000000ULL | (addrs[i] + k * 8));
                cmds.push_back(c);
            }}
        }} else if (b == 2) {{
            uint64_t addrs[2] = {{0x100400ULL, 0x100500ULL}};
            for (int i = 0; i < 2; i++) {{
                DmaCmd c;
                c.is_wr = false; c.id = 1; c.addr = addrs[i]; c.len = 0; c.size = 5; c.burst = 1; c.exp_resp = 0; c.seq = i;
                for (int k = 0; k < 4; k++) c.exp_words.push_back(0x5A5A000000000000ULL | (addrs[i] + k * 8));
                cmds.push_back(c);
            }}
        }} else if (b == 3) {{
            DmaCmd w;
            w.is_wr = true; w.id = 0; w.addr = 0x100600ULL; w.len = 0; w.size = 5; w.burst = 1; w.exp_resp = 0; w.seq = 0;
            w.w_data.push_back(make_word_data(0x1111222233334444ULL, 0x5555666677778888ULL, 0x9999AAAABBBBCCCCULL, 0xDDDDEEEEFFFF0001ULL));
            w.w_strb.push_back(0xffffffffU);
            cmds.push_back(w);
            DmaCmd r;
            r.is_wr = false; r.id = 2; r.addr = 0x100600ULL; r.len = 0; r.size = 5; r.burst = 1; r.exp_resp = 0; r.seq = 1;
            r.exp_words = {{0x1111222233334444ULL, 0x5555666677778888ULL, 0x9999AAAABBBBCCCCULL, 0xDDDDEEEEFFFF0001ULL}};
            cmds.push_back(r);
        }} else if (b == 4) {{
            // 0: 4-beat 16B WRAP read starting at 0x20020 (wraps 0x20020->0x20030->0x20000->0x20010, reading CPU dirty words 4,5,6,7,0,1,2,3!)
            DmaCmd wrd1;
            wrd1.is_wr = false; wrd1.id = 0; wrd1.addr = 0x20020ULL; wrd1.len = 3; wrd1.size = 4; wrd1.burst = 2; wrd1.exp_resp = 0; wrd1.seq = 0;
            // For each 16B beat on 256b bus, bridge returns full 32B slice containing the 16B beat (words 0..3 or 4..7)
            wrd1.exp_words = {{
                0xCAFE000000000004ULL, 0xCAFE000000000005ULL, // beat 0 @ 0x20020 (slice 1, words 0..1)
                0xCAFE000000000006ULL, 0xCAFE000000000007ULL, // beat 1 @ 0x20030 (slice 1, words 2..3)
                0xCAFE000000000000ULL, 0xCAFE000000000001ULL, // beat 2 @ 0x20000 (slice 0, words 0..1)
                0xCAFE000000000002ULL, 0xCAFE000000000003ULL  // beat 3 @ 0x20010 (slice 0, words 2..3)
            }};
            cmds.push_back(wrd1);

            // 1: 4-beat 32B multi-line WRAP read (128B boundary [0x20000, 0x20080)) starting at 0x20060:
            //    beats hit 0x20060 (line 1 slice 1), 0x20000 (line 0 slice 0), 0x20020 (line 0 slice 1), 0x20040 (line 1 slice 0)
            DmaCmd wrd2;
            wrd2.is_wr = false; wrd2.id = 1; wrd2.addr = 0x20060ULL; wrd2.len = 3; wrd2.size = 5; wrd2.burst = 2; wrd2.exp_resp = 0; wrd2.seq = 1;
            int word_bases[4] = {{12, 0, 4, 8}};
            for (int bt = 0; bt < 4; bt++)
                for (int k = 0; k < 4; k++)
                    wrd2.exp_words.push_back(0xCAFE000000000000ULL | (uint64_t)(word_bases[bt] + k));
            cmds.push_back(wrd2);
        }} else if (b == 5) {{
            // 0: 4-beat 16B WRAP write starting at 0x20060 in [0x20040, 0x20080):
            //    beat 0 @ 0x20060 (slice 1, low 16B), beat 1 @ 0x20070 (slice 1, hi 16B),
            //    beat 2 @ 0x20040 (slice 0, low 16B), beat 3 @ 0x20050 (slice 0, hi 16B)
            DmaCmd wwr;
            wwr.is_wr = true; wwr.id = 2; wwr.addr = 0x20060ULL; wwr.len = 3; wwr.size = 4; wwr.burst = 2; wwr.exp_resp = 0; wwr.seq = 0;
            wwr.w_data.push_back(make_word_data(0xABCD000000000000ULL, 0xABCD000000000010ULL, 0, 0)); wwr.w_strb.push_back(0x0000ffffU);
            wwr.w_data.push_back(make_word_data(0, 0, 0xABCD000000000001ULL, 0xABCD000000000011ULL)); wwr.w_strb.push_back(0xffff0000U);
            wwr.w_data.push_back(make_word_data(0xABCD000000000002ULL, 0xABCD000000000012ULL, 0, 0)); wwr.w_strb.push_back(0x0000ffffU);
            wwr.w_data.push_back(make_word_data(0, 0, 0xABCD000000000003ULL, 0xABCD000000000013ULL)); wwr.w_strb.push_back(0xffff0000U);
            cmds.push_back(wwr);

            // 1: 3-beat FIXED write at 0x20080 (size=3 -> 8B) with overlapping partial strobes
            DmaCmd fwr;
            fwr.is_wr = true; fwr.id = 3; fwr.addr = 0x20080ULL; fwr.len = 2; fwr.size = 3; fwr.burst = 0; fwr.exp_resp = 0; fwr.seq = 1;
            fwr.w_data.push_back(make_word_data(0x0000000011223344ULL, 0, 0, 0)); fwr.w_strb.push_back(0x0000000fU);
            fwr.w_data.push_back(make_word_data(0x5566778800000000ULL, 0, 0, 0)); fwr.w_strb.push_back(0x000000f0U);
            fwr.w_data.push_back(make_word_data(0x000000000000BEEFULL, 0, 0, 0)); fwr.w_strb.push_back(0x00000003U);
            cmds.push_back(fwr);
        }} else if (b == 6) {{
            // 0: 4-beat FIXED read at 0x20080 -> every beat returns 0x556677881122BEEF
            DmaCmd frd;
            frd.is_wr = false; frd.id = 0; frd.addr = 0x20080ULL; frd.len = 3; frd.size = 3; frd.burst = 0; frd.exp_resp = 0; frd.seq = 0;
            for (int bt = 0; bt < 4; bt++) frd.exp_words.push_back(0x556677881122BEEFULL);
            cmds.push_back(frd);

            // 1: Reserved burst=3 -> SLVERR
            DmaCmd e1;
            e1.is_wr = false; e1.id = 1; e1.addr = 0x100000ULL; e1.len = 0; e1.size = 5; e1.burst = 3; e1.exp_resp = 2; e1.seq = 1;
            cmds.push_back(e1);

            // 2: Illegal WRAP len=2 (3 beats) -> SLVERR
            DmaCmd e2;
            e2.is_wr = false; e2.id = 2; e2.addr = 0x100000ULL; e2.len = 2; e2.size = 5; e2.burst = 2; e2.exp_resp = 2; e2.seq = 2;
            cmds.push_back(e2);

            // 3: Illegal unaligned WRAP write -> SLVERR
            DmaCmd e3;
            e3.is_wr = true; e3.id = 3; e3.addr = 0x100008ULL; e3.len = 1; e3.size = 4; e3.burst = 2; e3.exp_resp = 2; e3.seq = 3;
            e3.w_data.push_back(make_word_data(0, 0, 0, 0)); e3.w_strb.push_back(0);
            e3.w_data.push_back(make_word_data(0, 0, 0, 0)); e3.w_strb.push_back(0);
            cmds.push_back(e3);
        }} else if (b == 7) {{
            // 0: Size > axiSizeLog (size=6 > 5) -> SLVERR
            DmaCmd e4;
            e4.is_wr = false; e4.id = 0; e4.addr = 0x100000ULL; e4.len = 0; e4.size = 6; e4.burst = 1; e4.exp_resp = 2; e4.seq = 0;
            cmds.push_back(e4);

            // 1: Device PMA read -> SLVERR
            DmaCmd e5;
            e5.is_wr = false; e5.id = 1; e5.addr = 0x10000000ULL; e5.len = 0; e5.size = 5; e5.burst = 1; e5.exp_resp = 2; e5.seq = 1;
            cmds.push_back(e5);

            // 2: Unmapped PMA write -> SLVERR
            DmaCmd e6;
            e6.is_wr = true; e6.id = 2; e6.addr = 0x30000000ULL; e6.len = 0; e6.size = 5; e6.burst = 1; e6.exp_resp = 2; e6.seq = 2;
            e6.w_data.push_back(make_word_data(0, 0, 0, 0)); e6.w_strb.push_back(0xffU);
            cmds.push_back(e6);
        }} else if (b == 8) {{
            // Multi-line RAW hazard: older 128B (2-line) write to 0x20100..0x2017F (id=0) +
            // younger single-line read to Line B 0x20140 (id=1) -> must observe new Line B data!
            DmaCmd mlw;
            mlw.is_wr = true; mlw.id = 0; mlw.addr = 0x20100ULL; mlw.len = 3; mlw.size = 5; mlw.burst = 1; mlw.exp_resp = 0; mlw.seq = 0;
            mlw.w_data.push_back(make_word_data(0xAAAA0001ULL, 0xAAAA0002ULL, 0xAAAA0003ULL, 0xAAAA0004ULL)); mlw.w_strb.push_back(0xffffffffU);
            mlw.w_data.push_back(make_word_data(0xAAAA0005ULL, 0xAAAA0006ULL, 0xAAAA0007ULL, 0xAAAA0008ULL)); mlw.w_strb.push_back(0xffffffffU);
            mlw.w_data.push_back(make_word_data(0xBBBB0001ULL, 0xBBBB0002ULL, 0xBBBB0003ULL, 0xBBBB0004ULL)); mlw.w_strb.push_back(0xffffffffU);
            mlw.w_data.push_back(make_word_data(0xBBBB0005ULL, 0xBBBB0006ULL, 0xBBBB0007ULL, 0xBBBB0008ULL)); mlw.w_strb.push_back(0xffffffffU);
            cmds.push_back(mlw);

            DmaCmd yrd;
            yrd.is_wr = false; yrd.id = 1; yrd.addr = 0x20140ULL; yrd.len = 1; yrd.size = 5; yrd.burst = 1; yrd.exp_resp = 0; yrd.seq = 1;
            yrd.exp_words = {{
                0xBBBB0001ULL, 0xBBBB0002ULL, 0xBBBB0003ULL, 0xBBBB0004ULL,
                0xBBBB0005ULL, 0xBBBB0006ULL, 0xBBBB0007ULL, 0xBBBB0008ULL
            }};
            cmds.push_back(yrd);
        }} else if (b == 9) {{
            // Multi-line WAR hazard: older 128B (2-line) read from 0x20100..0x2017F (id=2) +
            // younger single-line write overwriting Line B 0x20140 (id=3) -> older read must observe 0xBBBB!
            DmaCmd mlr;
            mlr.is_wr = false; mlr.id = 2; mlr.addr = 0x20100ULL; mlr.len = 3; mlr.size = 5; mlr.burst = 1; mlr.exp_resp = 0; mlr.seq = 0;
            mlr.exp_words = {{
                0xAAAA0001ULL, 0xAAAA0002ULL, 0xAAAA0003ULL, 0xAAAA0004ULL,
                0xAAAA0005ULL, 0xAAAA0006ULL, 0xAAAA0007ULL, 0xAAAA0008ULL,
                0xBBBB0001ULL, 0xBBBB0002ULL, 0xBBBB0003ULL, 0xBBBB0004ULL,
                0xBBBB0005ULL, 0xBBBB0006ULL, 0xBBBB0007ULL, 0xBBBB0008ULL
            }};
            cmds.push_back(mlr);

            DmaCmd ywr;
            ywr.is_wr = true; ywr.id = 3; ywr.addr = 0x20140ULL; ywr.len = 1; ywr.size = 5; ywr.burst = 1; ywr.exp_resp = 0; ywr.seq = 1;
            ywr.w_data.push_back(make_word_data(0xCCCC0001ULL, 0xCCCC0002ULL, 0xCCCC0003ULL, 0xCCCC0004ULL)); ywr.w_strb.push_back(0xffffffffU);
            ywr.w_data.push_back(make_word_data(0xCCCC0005ULL, 0xCCCC0006ULL, 0xCCCC0007ULL, 0xCCCC0008ULL)); ywr.w_strb.push_back(0xffffffffU);
            cmds.push_back(ywr);
        }}
    }};

    dut->reset_reset = 1;
    dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1; dut->axi_aw_ready = 1; dut->axi_w_ready = 1;
    dut->axi_r_valid = 0; dut->axi_b_valid = 0;
    dut->mmioAxi_ar_ready = 1; dut->mmioAxi_aw_ready = 1; dut->mmioAxi_w_ready = 1;
    dut->mmioAxi_r_valid = 0; dut->mmioAxi_b_valid = 0;
    dut->dmaAxi_ar_valid = 0; dut->dmaAxi_aw_valid = 0; dut->dmaAxi_w_valid = 0;
    dut->dmaAxi_r_ready = 1; dut->dmaAxi_b_ready = 1;

    for (int i = 0; i < 8; i++) {{
        dut->clock_clock = 0; dut->eval();
        dut->clock_clock = 1; dut->eval();
    }}
    dut->reset_reset = 0;

    for (uint64_t cyc = 0; cyc < 200000; cyc++) {{
        dut->timeTick_tick = ((cyc & 31) == 0) ? 1 : 0;

        // Drive DRAM AXI4 slave (multi-slot AR + multi-slot AW with OOO B responses!)
        dut->axi_ar_ready = (mem_rds.size() < 8) ? 1 : 0;
        dut->axi_aw_ready = (mem_wrs.size() < 8) ? 1 : 0;
        dut->axi_w_ready = !mem_w_order.empty() ? 1 : 0;

        int r_sel = -1;
        for (int i = 0; i < (int)mem_rds.size(); i++) {{
            if (mem_rds[i].delay <= 0) {{ r_sel = i; break; }}
        }}
        dut->axi_r_valid = (r_sel >= 0) ? 1 : 0;
        for (int w = 0; w < 8; w++) dut->axi_r_bits_data[w] = 0;
        dut->axi_r_bits_id = 0; dut->axi_r_bits_resp = 0; dut->axi_r_bits_last = 0;
        if (r_sel >= 0) {{
            auto &r = mem_rds[r_sel];
            uint64_t ba = (r.addr & ~31ULL) + (uint64_t)r.beat * 32ULL;
            if (ba + 32 <= mem.size()) {{
                uint32_t tmp[8];
                memcpy(tmp, &mem[ba], 32);
                for (int w = 0; w < 8; w++) dut->axi_r_bits_data[w] = tmp[w];
            }}
            dut->axi_r_bits_id = r.id;
            dut->axi_r_bits_resp = 0;
            dut->axi_r_bits_last = (r.beat == r.len) ? 1 : 0;
        }}

        // Pick B response in REVERSE order when >= 2 writes are ready -> exercises OOO BID demux!
        int b_sel = -1;
        for (int i = (int)mem_wrs.size() - 1; i >= 0; i--) {{
            if (mem_wrs[i].w_done && mem_wrs[i].b_delay <= 0) {{ b_sel = i; break; }}
        }}
        dut->axi_b_valid = (b_sel >= 0) ? 1 : 0;
        dut->axi_b_bits_id = (b_sel >= 0) ? mem_wrs[b_sel].id : 0;
        dut->axi_b_bits_resp = 0;

        // Drive MMIO slave
        dut->mmioAxi_ar_ready = !m_rd_act;
        dut->mmioAxi_aw_ready = !m_wr_act && !m_b_pend;
        dut->mmioAxi_w_ready = m_wr_act;
        dut->mmioAxi_r_valid = m_rd_act;
        dut->mmioAxi_r_bits_id = m_rd_id;
        dut->mmioAxi_r_bits_resp = 0;
        dut->mmioAxi_r_bits_last = 1;
        for (int w = 0; w < 8; w++) dut->mmioAxi_r_bits_data[w] = 0;
        if (m_rd_act) {{
            uint64_t val = ((m_rd_addr & 15) == 8) ? tb_ack : cpu_phase;
            int lane = (int)((m_rd_addr & 31) >> 2);
            dut->mmioAxi_r_bits_data[lane] = (uint32_t)(val & 0xffffffffULL);
            dut->mmioAxi_r_bits_data[lane + 1] = (uint32_t)(val >> 32);
        }}
        dut->mmioAxi_b_valid = m_b_pend;
        dut->mmioAxi_b_bits_id = m_b_id;
        dut->mmioAxi_b_bits_resp = 0;

        // Drive DMA master: issue ALL commands in current batch back-to-back to saturate multi-outstanding slots!
        dut->dmaAxi_ar_valid = 0; dut->dmaAxi_aw_valid = 0; dut->dmaAxi_w_valid = 0;
        dut->dmaAxi_r_ready = 1; dut->dmaAxi_b_ready = 1;
        dut->dmaAxi_ar_bits_lock = 0; dut->dmaAxi_ar_bits_prot = 0; dut->dmaAxi_ar_bits_cache = 0; dut->dmaAxi_ar_bits_region = 0;
        dut->dmaAxi_aw_bits_lock = 0; dut->dmaAxi_aw_bits_prot = 0; dut->dmaAxi_aw_bits_cache = 0; dut->dmaAxi_aw_bits_region = 0;
        for (int w = 0; w < 8; w++) dut->dmaAxi_w_bits_data[w] = 0;
        dut->dmaAxi_w_bits_strb = 0; dut->dmaAxi_w_bits_last = 0;

        int ar_idx = -1, aw_idx = -1, w_idx = -1;
        for (int i = 0; i < (int)cmds.size(); i++) {{
            if (!cmds[i].is_wr && !cmds[i].ar_sent) {{ ar_idx = i; break; }}
        }}
        for (int i = 0; i < (int)cmds.size(); i++) {{
            if (cmds[i].is_wr && !cmds[i].aw_sent) {{ aw_idx = i; break; }}
        }}
        for (int i = 0; i < (int)cmds.size(); i++) {{
            if (cmds[i].is_wr && cmds[i].aw_sent && cmds[i].w_sent < cmds[i].w_data.size()) {{ w_idx = i; break; }}
        }}
        // For ordered RAW (batch 3/8) and WAR (batch 9), issue younger txn 1 cycle after older AW/AR handshake!
        if ((batch == 3 || batch == 8) && !cmds.empty() && !cmds[0].aw_sent) ar_idx = -1;
        if (batch == 9 && !cmds.empty() && !cmds[0].ar_sent) aw_idx = -1;

        if (ar_idx >= 0) {{
            auto &c = cmds[ar_idx];
            dut->dmaAxi_ar_valid = 1;
            dut->dmaAxi_ar_bits_id = c.id;
            dut->dmaAxi_ar_bits_addr = c.addr;
            dut->dmaAxi_ar_bits_len = c.len;
            dut->dmaAxi_ar_bits_size = c.size;
            dut->dmaAxi_ar_bits_burst = c.burst;
        }}
        if (aw_idx >= 0) {{
            auto &c = cmds[aw_idx];
            dut->dmaAxi_aw_valid = 1;
            dut->dmaAxi_aw_bits_id = c.id;
            dut->dmaAxi_aw_bits_addr = c.addr;
            dut->dmaAxi_aw_bits_len = c.len;
            dut->dmaAxi_aw_bits_size = c.size;
            dut->dmaAxi_aw_bits_burst = c.burst;
        }}
        if (w_idx >= 0) {{
            auto &c = cmds[w_idx];
            dut->dmaAxi_w_valid = 1;
            for (int w = 0; w < 8; w++) dut->dmaAxi_w_bits_data[w] = c.w_data[c.w_sent][w];
            dut->dmaAxi_w_bits_strb = c.w_strb[c.w_sent];
            dut->dmaAxi_w_bits_last = (c.w_sent + 1 == c.w_data.size()) ? 1 : 0;
        }}

        dut->clock_clock = 0; dut->eval();

        // Sample handshakes before posedge
        bool ar_f = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_a = dut->axi_ar_bits_addr; uint32_t ar_i = dut->axi_ar_bits_id;
        uint32_t ar_l = dut->axi_ar_bits_len; uint32_t ar_s = dut->axi_ar_bits_size;
        bool r_f = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_f = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr; uint32_t aw_i = dut->axi_aw_bits_id;
        uint32_t aw_l = dut->axi_aw_bits_len; uint32_t aw_s = dut->axi_aw_bits_size;
        bool w_f = dut->axi_w_valid && dut->axi_w_ready;
        uint32_t w_d[8]; for (int k = 0; k < 8; k++) w_d[k] = dut->axi_w_bits_data[k];
        uint32_t w_st = dut->axi_w_bits_strb; bool w_la = dut->axi_w_bits_last;
        bool b_f = dut->axi_b_valid && dut->axi_b_ready;

        bool mar_f = dut->mmioAxi_ar_valid && dut->mmioAxi_ar_ready;
        uint64_t mar_a = dut->mmioAxi_ar_bits_addr; uint32_t mar_i = dut->mmioAxi_ar_bits_id;
        bool mr_f = dut->mmioAxi_r_valid && dut->mmioAxi_r_ready;
        bool maw_f = dut->mmioAxi_aw_valid && dut->mmioAxi_aw_ready;
        uint64_t maw_a = dut->mmioAxi_aw_bits_addr; uint32_t maw_i = dut->mmioAxi_aw_bits_id;
        bool mw_f = dut->mmioAxi_w_valid && dut->mmioAxi_w_ready;
        uint32_t mw_words[8]; for (int k = 0; k < 8; k++) mw_words[k] = dut->mmioAxi_w_bits_data[k];
        bool mb_f = dut->mmioAxi_b_valid && dut->mmioAxi_b_ready;

        bool dar_f = dut->dmaAxi_ar_valid && dut->dmaAxi_ar_ready;
        bool daw_f = dut->dmaAxi_aw_valid && dut->dmaAxi_aw_ready;
        bool dw_f = dut->dmaAxi_w_valid && dut->dmaAxi_w_ready;
        bool dr_f = dut->dmaAxi_r_valid && dut->dmaAxi_r_ready;
        uint32_t dr_id = dut->dmaAxi_r_bits_id, dr_resp = dut->dmaAxi_r_bits_resp;
        bool dr_last = dut->dmaAxi_r_bits_last;
        uint32_t dr_d[8]; for (int k = 0; k < 8; k++) dr_d[k] = dut->dmaAxi_r_bits_data[k];
        bool db_f = dut->dmaAxi_b_valid && dut->dmaAxi_b_ready;
        uint32_t db_id = dut->dmaAxi_b_bits_id, db_resp = dut->dmaAxi_b_bits_resp;

        dut->clock_clock = 1; dut->eval();

        // Update DRAM slave
        for (auto &r : mem_rds) if (r.delay > 0) r.delay--;
        for (auto &w : mem_wrs) if (w.w_done && w.b_delay > 0) w.b_delay--;
        if (ar_f) {{
            // Skew latency by address so OOO cross-ID & same-ID ordering tests trigger strongly!
            int lat = 4;
            if ((ar_a & ~63ULL) == 0x100000ULL || (ar_a & ~63ULL) == 0x100400ULL) lat = 48;
            else if ((ar_a & ~63ULL) == 0x100100ULL) lat = 36;
            else if ((ar_a & ~63ULL) == 0x100200ULL) lat = 10;
            mem_rds.push_back(RdReq{{ar_a, ar_i, ar_l, ar_s, 0, lat}});
        }}
        if (r_f && r_sel >= 0) {{
            if (mem_rds[r_sel].beat == mem_rds[r_sel].len) mem_rds.erase(mem_rds.begin() + r_sel);
            else mem_rds[r_sel].beat++;
        }}
        if (aw_f) {{
            // Give earlier writes slightly longer B delay so later AWIDs finish B first!
            int b_lat = (mem_wrs.empty()) ? 16 : 2;
            mem_wrs.push_back(WrReq{{aw_a, aw_i, aw_l, aw_s, 0, false, b_lat}});
            mem_w_order.push_back(mem_wrs.size() - 1);
            if ((int)mem_wrs.size() > max_inflight_aw) max_inflight_aw = (int)mem_wrs.size();
        }}
        if (w_f && !mem_w_order.empty()) {{
            size_t wi = mem_w_order.front();
            auto &w = mem_wrs[wi];
            uint64_t ba = (w.addr & ~31ULL) + (uint64_t)w.beat * 32ULL;
            uint8_t bytes[32];
            memcpy(bytes, w_d, 32);
            for (int b = 0; b < 32; b++) {{
                if ((w_st & (1U << b)) && (ba + b < mem.size())) mem[ba + b] = bytes[b];
            }}
            if (w_la || w.beat == w.len) {{
                w.w_done = true;
                mem_w_order.pop_front();
            }} else {{
                w.beat++;
            }}
        }}
        if (b_f && b_sel >= 0) {{
            if (b_sel > 0) ooo_mem_b_sent = true;
            mem_wrs.erase(mem_wrs.begin() + b_sel);
            // Fix up indices in mem_w_order after erase
            for (auto &idx : mem_w_order) if ((int)idx > b_sel) idx--;
        }}

        // Update MMIO slave
        if (mar_f) {{ m_rd_act = true; m_rd_addr = mar_a; m_rd_id = mar_i; }}
        if (mr_f) m_rd_act = false;
        if (maw_f) {{ m_wr_act = true; m_wr_addr = maw_a; m_wr_id = maw_i; }}
        if (mw_f) {{
            int lane = (int)((m_wr_addr & 31) >> 2);
            uint64_t v = (uint64_t)mw_words[lane] | ((uint64_t)mw_words[lane + 1] << 32);
            if ((m_wr_addr & 15) == 0) cpu_phase = v;
            m_wr_act = false; m_b_pend = true; m_b_id = m_wr_id;
        }}
        if (mb_f) m_b_pend = false;

        // Update DMA master
        if (dar_f && ar_idx >= 0) cmds[ar_idx].ar_sent = true;
        if (daw_f && aw_idx >= 0) cmds[aw_idx].aw_sent = true;
        if (dw_f && w_idx >= 0) cmds[w_idx].w_sent++;

        if (dr_f) {{
            // Find oldest incomplete read command with matching ID
            int hit = -1;
            for (int i = 0; i < (int)cmds.size(); i++) {{
                if (!cmds[i].is_wr && cmds[i].ar_sent && !cmds[i].done && cmds[i].id == dr_id) {{
                    hit = i; break;
                }}
            }}
            if (hit < 0) {{ fprintf(stderr, "FAIL: unexpected DMA R id=%u batch=%d\\n", dr_id, batch); return 10; }}
            auto &c = cmds[hit];
            if (dr_resp != c.exp_resp) {{
                fprintf(stderr, "FAIL: DMA R resp=%u exp=%u batch=%d seq=%d\\n", dr_resp, c.exp_resp, batch, c.seq);
                return 11;
            }}
            if (c.exp_resp == 0) {{
                uint64_t got[4];
                for (int k = 0; k < 4; k++) got[k] = (uint64_t)dr_d[k * 2] | ((uint64_t)dr_d[k * 2 + 1] << 32);
                if (c.size == 5) {{
                    for (int k = 0; k < 4; k++) {{
                        uint64_t exp = c.exp_words[c.r_recv * 4 + k];
                        if (got[k] != exp) {{
                            fprintf(stderr, "FAIL: DMA R data mismatch batch=%d seq=%d beat=%u w=%d got=0x%llx exp=0x%llx\\n",
                                    batch, c.seq, c.r_recv, k, (unsigned long long)got[k], (unsigned long long)exp);
                            return 12;
                        }}
                    }}
                }} else if (c.size == 4) {{
                    // 16B beat in 32B bus (even beats in words 0..1, odd beats in words 2..3 based on bit 4 of beat addr)
                    int half = ((c.r_recv & 1) == 0) ? 0 : 2;
                    for (int k = 0; k < 2; k++) {{
                        uint64_t exp = c.exp_words[c.r_recv * 2 + k];
                        if (got[half + k] != exp) {{
                            fprintf(stderr, "FAIL: DMA 16B WRAP R mismatch batch=%d seq=%d beat=%u k=%d got=0x%llx exp=0x%llx\\n",
                                    batch, c.seq, c.r_recv, k, (unsigned long long)got[half + k], (unsigned long long)exp);
                            return 13;
                        }}
                    }}
                }} else if (c.size == 3) {{
                    uint64_t exp = c.exp_words[c.r_recv];
                    if (got[0] != exp) {{
                        fprintf(stderr, "FAIL: DMA FIXED R mismatch batch=%d beat=%u got=0x%llx exp=0x%llx\\n",
                                batch, c.r_recv, (unsigned long long)got[0], (unsigned long long)exp);
                        return 14;
                    }}
                }}
            }}
            c.r_recv++;
            if (dr_last) {{
                if (c.r_recv != c.len + 1) {{
                    fprintf(stderr, "FAIL: DMA R beat count=%u exp=%u\\n", c.r_recv, c.len + 1);
                    return 15;
                }}
                c.done = true;
                completion_order.push_back(c.seq);
            }}
        }}

        if (db_f) {{
            int hit = -1;
            for (int i = 0; i < (int)cmds.size(); i++) {{
                if (cmds[i].is_wr && cmds[i].aw_sent && !cmds[i].done && cmds[i].id == db_id) {{
                    hit = i; break;
                }}
            }}
            if (hit < 0) {{ fprintf(stderr, "FAIL: unexpected DMA B id=%u batch=%d\\n", db_id, batch); return 16; }}
            auto &c = cmds[hit];
            if (db_resp != c.exp_resp) {{
                fprintf(stderr, "FAIL: DMA B resp=%u exp=%u batch=%d seq=%d\\n", db_resp, c.exp_resp, batch, c.seq);
                return 17;
            }}
            c.done = true;
            completion_order.push_back(c.seq);
        }}

        // Batch state machine
        if (batch == 0 && cpu_phase == 1) {{
            start_batch(1);
        }} else if (batch >= 1 && batch <= 9) {{
            bool all_done = !cmds.empty();
            for (auto &c : cmds) if (!c.done) all_done = false;
            if (all_done) {{
                if (batch == 1) {{
                    // Verify OOO completion: seq 3 or 2 finished BEFORE seq 0!
                    int pos0 = -1, pos3 = -1;
                    for (int i = 0; i < (int)completion_order.size(); i++) {{
                        if (completion_order[i] == 0) pos0 = i;
                        if (completion_order[i] == 3) pos3 = i;
                    }}
                    if (pos3 < pos0) ooo_dma_r_observed = true;
                    start_batch(2);
                }} else if (batch == 2) {{
                    if (completion_order.size() != 2 || completion_order[0] != 0 || completion_order[1] != 1) {{
                        fprintf(stderr, "FAIL: Same-ID ordering violated!\\n");
                        return 18;
                    }}
                    same_id_order_ok = true;
                    start_batch(3);
                }} else if (batch == 3) {{
                    raw_hazard_ok = true;
                    start_batch(4);
                }} else if (batch == 4) {{
                    start_batch(5);
                }} else if (batch == 5) {{
                    wrap_ok = true;
                    start_batch(6);
                }} else if (batch == 6) {{
                    fixed_ok = true;
                    start_batch(7);
                }} else if (batch == 7) {{
                    slverr_all_ok = true;
                    start_batch(8);
                }} else if (batch == 8) {{
                    start_batch(9);
                }} else if (batch == 9) {{
                    tb_ack = 1;
                    batch = 10;
                }}
            }}
        }}

        if (dut->status_trap) {{
            fprintf(stderr, "FAIL: CPU trapped at cyc=%llu batch=%d cpu_phase=%llu\\n",
                    (unsigned long long)cyc, batch, (unsigned long long)cpu_phase);
            return 2;
        }}
        if (batch == 10 && cpu_phase == 2 && dut->status_sleep) {{
            if (!ooo_dma_r_observed) {{
                fprintf(stderr, "FAIL: Expected OOO cross-ID DMA read completion!\\n");
                return 19;
            }}
            if (max_inflight_aw < 2) {{
                fprintf(stderr, "FAIL: Expected multi-slot AXI writes >= 2, got %d\\n", max_inflight_aw);
                return 20;
            }}
            printf("PASS_DMA_AXI_MULTI cycles=%llu ooo_dma_r=%d same_id_ok=%d raw_ok=%d wrap_ok=%d fixed_ok=%d slverr_ok=%d max_aw=%d ooo_mem_b=%d\\n",
                   (unsigned long long)cyc, ooo_dma_r_observed ? 1 : 0, same_id_order_ok ? 1 : 0,
                   raw_hazard_ok ? 1 : 0, wrap_ok ? 1 : 0, fixed_ok ? 1 : 0, slverr_all_ok ? 1 : 0,
                   max_inflight_aw, ooo_mem_b_sent ? 1 : 0);
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout batch=%d cpu_phase=%llu max_aw=%d\\n", batch, (unsigned long long)cpu_phase, max_inflight_aw);
    return 3;
}}
"""
    (case_dir / "sim_main.cpp").write_text(cpp)
    return {"dir": str(case_dir.relative_to(work)), "top": "DitDahA1", "rtlGenSeconds": rtl_s}


def stage_l2_prefetch_bw(work: Path) -> dict:
    meta: dict = {}
    # 4 KiB-aligned RAM ends at 0x0003_0000 right next to a Device region at 0x0003_0000..0x0003_FFFF
    # so streaming right up to the end of page 0x0002_F000 tests 4 KiB page + Device PMA isolation live!
    regions = [
        {
            "base": "0",
            "size": "196608",  # 0x0000_0000 .. 0x0002_FFFF (192 KiB RAM)
            "readable": True,
            "writable": True,
            "executable": True,
            "device": False,
            "atomic": True,
            "dataCacheable": True,
        },
        {
            "base": "196608",  # 0x0003_0000 .. 0x0003_FFFF (Device region immediately adjacent to stream end!)
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
        {
            "base": "33554432",  # 0x0200_0000 CLINT
            "size": "65536",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
    ]

    # Streaming read kernel: streams across 8 contiguous 4 KiB pages (0x0002_8000 .. 0x0002_FFFF = 32 KiB = 512 cache lines),
    # doing a few ALU ops per line (realistic compute-to-memory ratio so prefetches hide DRAM latency cleanly!)
    # and stores final checksum + elapsed mcycle to 0x0001_0000 / 0x0001_0008.
    asm = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
    bnez t0, park

    # Warm instruction cache loop briefly, then read mcycle
    csrr s4, mcycle

    # Pass 1: sequential 64B streaming read over 8 pages (0x0002_8000 .. 0x0002_FFFF, 512 lines)
    li s0, 0x00028000
    li s1, 0x00030000
    li s2, 0
1:
    ld t0, 0(s0)
    ld t1, 8(s0)
    ld t2, 16(s0)
    ld t3, 24(s0)
    xor s2, s2, t0
    add s2, s2, t1
    xor s2, s2, t2
    add s2, s2, t3
    ld t0, 32(s0)
    ld t1, 40(s0)
    ld t2, 48(s0)
    ld t3, 56(s0)
    xor s2, s2, t0
    add s2, s2, t1
    xor s2, s2, t2
    add s2, s2, t3
    addi s0, s0, 64
    blt s0, s1, 1b

    # Pass 2: strided +512B read over 0x0002_0000 .. 0x0002_7FFF (8 pages, 64 strided lines)
    li s0, 0x00020000
    li s1, 0x00028000
2:
    ld t0, 0(s0)
    ld t1, 32(s0)
    xor s2, s2, t0
    add s2, s2, t1
    addi s0, s0, 512
    blt s0, s1, 2b

    csrr s5, mcycle
    sub s5, s5, s4

    # Write checksum & kernel cycles to MMIO device at 0x0003_0000 (uncached so TB observes immediately!)
    li s3, 0x00030000
    sd s2, 0(s3)
    sd s5, 8(s3)
park:
    wfi
    j park
"""
    for label, pf_en in (("baseline", False), ("prefetch", True)):
        case_dir = work / f"l2_bw_{label}"
        cfg = cluster_cfg(
            harts=4,
            enable_l2_prefetch=pf_en,
            axi_write_slots=4,
            axi_data_bits=256,
            coherent_data_bits=256,
            l2_bytes=262144,
            regions=regions,
        )
        rtl_dir, rtl_s = build_rtl(cfg, "DitDahA1", case_dir)
        bin_path = assemble_bin(case_dir, "stream_kernel", asm)

        cpp = f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdReq {{
    uint64_t addr;
    uint32_t id;
    uint32_t len;
    uint32_t beat;
    int delay;
}};

int main() {{
    auto *dut = new VDitDahA1;
    std::vector<uint8_t> mem(256 * 1024, 0);
    FILE *fp = fopen("{bin_path.name}", "rb");
    if (!fp) {{ fprintf(stderr, "Missing stream_kernel.bin\\n"); return 1; }}
    size_t n = fread(mem.data(), 1, mem.size(), fp);
    fclose(fp);
    (void)n;

    // Seed streaming regions 0x20000..0x2FFFF
    for (uint64_t a = 0x20000; a < 0x30000; a += 8) {{
        uint64_t v = (a * 0x9E3779B97F4A7C15ULL) ^ 0xA5A55A5AF0F00F0FULL;
        memcpy(&mem[a], &v, 8);
    }}

    std::vector<RdReq> rds;
    bool wr_act = false, b_pend = false;
    uint64_t wr_addr = 0; uint32_t wr_id = 0, b_id = 0;
    uint64_t checksum = 0, kernel_cycles = 0;
    bool got_cycles = false;
    uint64_t ar_count = 0;
    uint64_t device_ar_count = 0;

    dut->reset_reset = 1;
    dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1; dut->axi_aw_ready = 1; dut->axi_w_ready = 1;
    dut->axi_r_valid = 0; dut->axi_b_valid = 0;
    for (int i = 0; i < 8; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    for (uint64_t cyc = 0; cyc < 200000; cyc++) {{
        dut->timeTick_tick = ((cyc & 31) == 0) ? 1 : 0;
        dut->axi_ar_ready = (rds.size() < 8) ? 1 : 0;
        dut->axi_aw_ready = !wr_act && !b_pend;
        dut->axi_w_ready = wr_act;

        int r_sel = -1;
        for (int i = 0; i < (int)rds.size(); i++) {{
            if (rds[i].delay <= 0) {{ r_sel = i; break; }}
        }}
        dut->axi_r_valid = (r_sel >= 0) ? 1 : 0;
        for (int w = 0; w < 8; w++) dut->axi_r_bits_data[w] = 0;
        dut->axi_r_bits_id = 0; dut->axi_r_bits_resp = 0; dut->axi_r_bits_last = 0;
        if (r_sel >= 0) {{
            auto &r = rds[r_sel];
            uint64_t ba = (r.addr & ~31ULL) + (uint64_t)r.beat * 32ULL;
            if (ba + 32 <= mem.size()) {{
                uint32_t tmp[8];
                memcpy(tmp, &mem[ba], 32);
                for (int w = 0; w < 8; w++) dut->axi_r_bits_data[w] = tmp[w];
            }}
            dut->axi_r_bits_id = r.id;
            dut->axi_r_bits_resp = 0;
            dut->axi_r_bits_last = (r.beat == r.len) ? 1 : 0;
        }}
        dut->axi_b_valid = b_pend;
        dut->axi_b_bits_id = b_id;
        dut->axi_b_bits_resp = 0;

        dut->clock_clock = 0; dut->eval();

        bool ar_f = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_a = dut->axi_ar_bits_addr; uint32_t ar_i = dut->axi_ar_bits_id; uint32_t ar_l = dut->axi_ar_bits_len;
        bool r_f = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_f = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr; uint32_t aw_i = dut->axi_aw_bits_id;
        bool w_f = dut->axi_w_valid && dut->axi_w_ready;
        uint32_t w_d[8]; for (int k = 0; k < 8; k++) w_d[k] = dut->axi_w_bits_data[k];
        bool w_la = dut->axi_w_bits_last;
        bool b_f = dut->axi_b_valid && dut->axi_b_ready;

        dut->clock_clock = 1; dut->eval();

        for (auto &r : rds) if (r.delay > 0) r.delay--;
        if (ar_f) {{
            ar_count++;
            if (ar_a >= 0x30000ULL && ar_a < 0x40000ULL) device_ar_count++;
            // Realistic 36-cycle DRAM read latency (4-slot concurrent AXI ARs!)
            int lat = (ar_a >= 0x20000ULL) ? 36 : 4;
            rds.push_back(RdReq{{ar_a, ar_i, ar_l, 0, lat}});
        }}
        if (r_f && r_sel >= 0) {{
            if (rds[r_sel].beat == rds[r_sel].len) rds.erase(rds.begin() + r_sel);
            else rds[r_sel].beat++;
        }}
        if (aw_f) {{ wr_act = true; wr_addr = aw_a; wr_id = aw_i; }}
        if (w_f) {{
            if (wr_addr == 0x30000ULL) {{
                checksum = (uint64_t)w_d[0] | ((uint64_t)w_d[1] << 32);
            }} else if (wr_addr == 0x30008ULL) {{
                kernel_cycles = (uint64_t)w_d[2] | ((uint64_t)w_d[3] << 32);
                got_cycles = true;
            }}
            if (w_la) {{ wr_act = false; b_pend = true; b_id = wr_id; }}
        }}
        if (b_f) b_pend = false;

        if (dut->status_trap) {{ fprintf(stderr, "FAIL: Trap at %llu\\n", (unsigned long long)cyc); return 2; }}
        if (got_cycles && dut->status_sleep) {{
            if (device_ar_count != 0) {{
                fprintf(stderr, "FAIL: Speculative AR hit adjacent Device region (%llu)!\\n", (unsigned long long)device_ar_count);
                return 4;
            }}
            printf("PASS_BW label={label} kernel_cycles=%llu total_cycles=%llu checksum=0x%016llx ar_count=%llu device_ars=%llu\\n",
                   (unsigned long long)kernel_cycles, (unsigned long long)cyc,
                   (unsigned long long)checksum, (unsigned long long)ar_count, (unsigned long long)device_ar_count);
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout label={label}\\n");
    return 3;
}}
"""
        (case_dir / "sim_main.cpp").write_text(cpp)
        meta[label] = {"dir": str(case_dir.relative_to(work)), "top": "DitDahA1", "rtlGenSeconds": rtl_s}
    return meta


def stage_logic_depth(work: Path) -> dict:
    ddir = work / "depth"
    ddir.mkdir(parents=True, exist_ok=True)
    meta: dict = {}
    specs = [
        ("dma_bridge_4", "DitDahA1DmaCoherenceBridge",
         cluster_cfg(harts=8, enable_dma=True, dma_max_out=4, axi_data_bits=256, coherent_data_bits=256)),
        ("axi_bridge_4", "DitDahA1CoherentLinkAxiBridge",
         cluster_cfg(harts=4, axi_write_slots=4, enable_split_mmio=True, axi_data_bits=256, coherent_data_bits=256)),
        ("l2_bank_nopf", "DitDahA1ClusterL2Bank",
         cluster_cfg(harts=4, enable_l2_prefetch=False, l2_bytes=262144, axi_data_bits=256, coherent_data_bits=256)),
        ("l2_bank_pf", "DitDahA1ClusterL2Bank",
         cluster_cfg(harts=4, enable_l2_prefetch=True, l2_bytes=262144, axi_data_bits=256, coherent_data_bits=256)),
    ]
    for name, top, cfg in specs:
        rtl_dir, rtl_s = build_rtl(cfg, top, ddir / name, formal_layers=False)
        meta[name] = {"rtl": str(rtl_dir.relative_to(work)), "top": top, "rtlGenSeconds": rtl_s}
    return meta


# ---------------------------------------------------------------------------
# Execution helpers (run locally or remotely on staged work_dir)
# ---------------------------------------------------------------------------
SYNC_RESET_SV = """\
module ditdah_formal_sync_reset(
  input logic clock,
  input logic reset
);
  reg f_init = 1'b1;
  always @(posedge clock) begin
    f_init <= 1'b0;
    if (f_init) assume (reset);
    else assume (!reset);
  end
endmodule
"""


def _read_list(path: Path) -> List[str]:
    if not path.is_file():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip()]


def run_sby_task(
    *,
    work_dir: Path,
    rtl_dir: Path,
    top: str,
    tag: str,
    mode: str,
    depth: int,
    expect_pass: bool = True,
    engine: str = "smtbmc bitwuzla",
    include_safety: bool = True,
    include_cover: bool = False,
    mutated_files: Optional[Dict[str, str]] = None,
) -> dict:
    t0 = monotonic()
    task_root = work_dir / f"sby_{tag}"
    task_root.mkdir(parents=True, exist_ok=True)
    rtl_files = [rtl_dir / name for name in _read_list(rtl_dir / "filelist.f")]
    formal_dir = rtl_dir / "formal"
    selected = []  # type: List[str]
    if include_safety:
        selected.extend(_read_list(formal_dir / "safety.f"))
    selected.extend(_read_list(formal_dir / "assume.f"))
    if include_cover:
        selected.extend(_read_list(formal_dir / "cover.f"))
    seen = set()
    formal_files = []
    for name in selected:
        if name not in seen:
            seen.add(name)
            formal_files.append(formal_dir / name)

    mutated_files = mutated_files or {}
    staged_rtl = []
    for src in rtl_files:
        if src.name in mutated_files:
            dst = task_root / src.name
            dst.write_text(mutated_files[src.name])
            staged_rtl.append(dst)
        else:
            staged_rtl.append(src)

    included_layers = set()
    for src in formal_files:
        if src.name.startswith("layers-"):
            for m in re.finditer(r'`include\s+"([^"]+)"', src.read_text()):
                included_layers.add(m.group(1))
    top_formal = [src for src in formal_files if src.name not in included_layers]
    extra_headers = [src for src in formal_files if src.name in included_layers]
    header_files = sorted(formal_dir.glob("layers-*-Formal.sv")) if formal_dir.is_dir() else []
    parent_formal_mods = sorted(formal_dir.glob("*_Formal.sv")) if formal_dir.is_dir() else []

    reset_sv = task_root / "ditdah_formal_sync_reset.sv"
    reset_sv.write_text(
        SYNC_RESET_SV + f"bind {top} ditdah_formal_sync_reset u_rst (.clock(clock), .reset(reset));\n"
    )
    all_inputs = list(dict.fromkeys([*staged_rtl, *parent_formal_mods, *top_formal, reset_sv]))
    sby_files = list(dict.fromkeys([*all_inputs, *extra_headers, *header_files]))

    slang_inputs = " ".join(p.name for p in all_inputs)
    chk = subprocess.run(["yosys", "-p", "help read_slang"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    needs_slang_plugin = ("No help topic" in (chk.stdout + chk.stderr)) or ("read_slang [" not in chk.stdout)
    script_lines = (["plugin -i slang"] if needs_slang_plugin else []) + [
        f"read_slang --single-unit --top {top} -I . {slang_inputs}",
        f"prep -top {top}",
    ]
    if mode in ("bmc", "prove") and not include_cover:
        script_lines.append("chformal -cover -remove")
    sby_text = (
        f"[options]\nmode {mode}\ndepth {depth}\nvcd off\n\n"
        f"[engines]\n{engine}\n\n"
        f"[script]\n" + "\n".join(script_lines) + "\n\n"
        f"[files]\n" + "\n".join(str(p.resolve()) for p in sby_files) + "\n"
    )
    sby_path = task_root / f"{tag}.sby"
    sby_path.write_text(sby_text)

    sby_cmd = ["sby", "-f"]
    yosys_bin = shutil.which("yosys")
    if yosys_bin:
        sby_cmd.extend(["--yosys", yosys_bin])
    sby_cmd.append(str(sby_path))

    proc = subprocess.run(sby_cmd, cwd=str(task_root), stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    elapsed = round(monotonic() - t0, 2)
    status_path = task_root / tag / "status"
    status_word = status_path.read_text().split()[0] if status_path.is_file() else "ERROR"
    if expect_pass:
        if proc.returncode != 0 or status_word != "PASS":
            dlog = task_root / tag / "model" / "design.log"
            dlog_tail = dlog.read_text()[-1500:] if dlog.is_file() else ""
            raise AssertionError(
                f"SBY {tag} ({mode} d={depth}) failed (rc={proc.returncode}, status={status_word}):\n"
                f"{proc.stdout[-2500:]}\n{proc.stderr[-1000:]}\n{dlog_tail}"
            )
    else:
        traces = sorted((task_root / tag / "engine_0").glob("trace*.yw"))
        if proc.returncode != 2 or status_word != "FAIL" or not traces:
            raise AssertionError(
                f"Negative control {tag} did not fail with counterexample "
                f"(rc={proc.returncode}, status={status_word}, traces={len(traces)}):\n"
                f"{proc.stdout[-2000:]}\n{proc.stderr[-1000:]}"
            )
    print(f"  [SBY {'PASS' if expect_pass else 'CAUGHT'}] {tag} ({mode} d={depth}) in {elapsed}s", flush=True)
    return {"tag": tag, "mode": mode, "depth": depth, "status": "PASS" if expect_pass else "CAUGHT", "seconds": elapsed}


def _mutate_first(path: Path, pattern: str, repl: str, label: str) -> str:
    text = path.read_text()
    mut, n = re.subn(pattern, repl, text, count=1)
    assert n == 1, f"Failed to inject negative control '{label}' in {path.name} (pattern={pattern})"
    return mut


def exec_formal(work: Path, manifest: dict, jobs: int) -> dict:
    t0 = monotonic()
    fmeta = manifest["formal"]
    sby_root = work / "formal" / "sby_runs"
    sby_root.mkdir(parents=True, exist_ok=True)

    l2_rtl = work / fmeta["l2_pf"]["rtl"]
    dma4_rtl = work / fmeta["dma4"]["rtl"]
    dma1_rtl = work / fmeta["dma1"]["rtl"]
    dma_np2_rtl = work / fmeta["dma_np2"]["rtl"]
    br4_rtl = work / fmeta["br4"]["rtl"]

    # Negative controls:
    # 1. L2 prefetcher 4 KiB page boundary bypass: corrupt cand1Addr page bits to increment page by 1
    l2_sv = l2_rtl / "DitDahA1ClusterL2Bank.sv"
    l2_mut_page = _mutate_first(
        l2_sv,
        r"(wire \[63:0\]\s+(?:cand1Addr|inTail)(?:_\d+)?\s*=\s*)\{([^,]+),",
        r"\1{(\2 + 52'h1),",
        "l2_pf_page_cross",
    )
    # 2. L2 prefetcher PMA Device/non-dataCacheable bypass: widen prefetcher's PMA check so Device
    #    page 0x1000..0x1FFF is accepted by prefetcher while Formal SVA still checks true PMA!
    l2_txt = l2_sv.read_text()
    l2_mut_pma, n_pma = re.subn(r"< 64'hFC1\b", "< 64'h1FC1", l2_txt)
    if n_pma < 2:
        l2_mut_pma, n_pma = re.subn(
            r"\|\((?:inPrefix_layerCapture\[51:2\]|predPage\[51:2\]|inTail_layerCapture_0\[63:14\]|pfTrainAddr\[63:14\]|inTail_layerCapture\[63:14\])\)",
            "1'h1",
            l2_txt,
        )
    assert n_pma >= 2, f"Failed to inject l2_pf_pma_bypass (matches={n_pma})"
    # 2b. L2 prefetcher dirty-data loss bug: invalidating snoop faults an in-flight prefetch MSHR
    l2_mut_dirty, n_dirty = re.subn(
        r"(mFault\s*<=\s*\n)(.*?);",
        r"\1        (snpState == 3'h1 & snpReg_invalidate & mState == 3'h3 & mIsPf) | (\2);",
        l2_txt,
        count=1,
        flags=re.DOTALL,
    )
    assert n_dirty == 1, "Failed to inject l2_pf_dirty_loss_inject"

    # 3. DMA WRAP boundary bypass: drop wrapMask10 masking in wrapNext for slot 0
    dma4_sv = dma4_rtl / "DitDahA1DmaCoherenceBridge.sv"
    dma_mut_wrap = _mutate_first(
        dma4_sv,
        r"(?:incremented & \{2'h0, sWrapMask\} \| sAddr_0\[11:0\] & \{2'h3, ~sWrapMask\}|sAddr_0\[9:0\] \+ \{3'h0, sStep\} & sWrapMask \| sAddr_0\[9:0\] & ~sWrapMask)",
        "incremented",
        "dma_wrap_boundary_bypass",
    )
    # 4. DMA multi-outstanding same-line serialization bypass between slot 0 and slot 1
    dma_mut_sameline = _mutate_first(
        dma4_sv,
        r"(wire\s+kInFlight\s*=\s*)[^;]+;",
        r"\1 1'h0;",
        "dma_same_line_bypass_inflight",
    )
    dma_mut_sameline, n_oa = re.subn(
        r"(wire\s+kOlderActive_0\s*=\s*)[^;]+;",
        r"\1 1'h0;",
        dma_mut_sameline,
        count=1,
    )
    assert n_oa == 1, "Failed to inject dma_same_line_bypass_older"

    # 4b. DMA non-power-of-2 / non-64B-aligned PMA floor-division bug (allows 0x20000 inside [0x20020, 0x22000))
    dma_np2_sv = dma_np2_rtl / "DitDahA1DmaCoherenceBridge.sv"
    dma_np2_txt = dma_np2_sv.read_text()
    dma_mut_np2_pma, n_np2 = re.subn(r"> 58'h800\b", ">= 58'h800", dma_np2_txt)
    assert n_np2 >= 2, f"Failed to inject dma_np2_pma_floor (matches={n_np2})"

    # 5. AXI bridge B-channel BID match bypass (allow any BID to wake slot 0)
    br4_sv = br4_rtl / "DitDahA1CoherentLinkAxiBridge.sv"
    br_mut_bid = _mutate_first(
        br4_sv,
        r"(axi_b_valid & wrState == 3'h3) & axi_b_bits_id == 2'h0;",
        r"\1;",
        "bridge_bid_bypass",
    )
    # 6. AXI bridge multi-write-slot same-line WAW hazard bypass on write slot 0
    br_mut_waw = _mutate_first(
        br4_sv,
        r"wrReq_addr\[55:6\] == link_req_bits_addr\[55:6\]",
        "1'h0",
        "bridge_waw_bypass",
    )

    tasks = [
        # Positive proofs & covers
        dict(work_dir=sby_root, rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="l2_pf_bmc", mode="bmc", depth=14, expect_pass=True),
        dict(work_dir=sby_root, rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="l2_pf_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=sby_root, rtl_dir=dma4_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="dma4_prove", mode="prove", depth=14, expect_pass=True),
        dict(work_dir=sby_root, rtl_dir=dma4_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="dma4_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        dict(work_dir=sby_root, rtl_dir=dma1_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="dma1_prove", mode="prove", depth=14, expect_pass=True),
        dict(work_dir=sby_root, rtl_dir=dma_np2_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="dma_np2_prove", mode="prove", depth=14, expect_pass=True),
        dict(work_dir=sby_root, rtl_dir=br4_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="br4_prove", mode="prove", depth=14, expect_pass=True),
        dict(work_dir=sby_root, rtl_dir=br4_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="br4_cover", mode="cover", depth=14, include_safety=False, include_cover=True, expect_pass=True),
        # Negative controls (must fail with rc==2 + counterexample trace)
        dict(work_dir=sby_root, rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="neg_l2_pf_page", mode="bmc", depth=14, expect_pass=False,
             mutated_files={"DitDahA1ClusterL2Bank.sv": l2_mut_page}),
        dict(work_dir=sby_root, rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="neg_l2_pf_pma", mode="bmc", depth=14, expect_pass=False,
             mutated_files={"DitDahA1ClusterL2Bank.sv": l2_mut_pma}),
        dict(work_dir=sby_root, rtl_dir=l2_rtl, top="DitDahA1ClusterL2Bank",
             tag="neg_l2_pf_dirty_loss", mode="bmc", depth=14, expect_pass=False,
             mutated_files={"DitDahA1ClusterL2Bank.sv": l2_mut_dirty}),
        dict(work_dir=sby_root, rtl_dir=dma4_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="neg_dma4_wrap", mode="bmc", depth=10, expect_pass=False,
             mutated_files={"DitDahA1DmaCoherenceBridge.sv": dma_mut_wrap}),
        dict(work_dir=sby_root, rtl_dir=dma4_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="neg_dma4_sameline", mode="bmc", depth=10, expect_pass=False,
             mutated_files={"DitDahA1DmaCoherenceBridge.sv": dma_mut_sameline}),
        dict(work_dir=sby_root, rtl_dir=dma_np2_rtl, top="DitDahA1DmaCoherenceBridge",
             tag="neg_dma_np2_pma", mode="bmc", depth=10, expect_pass=False,
             mutated_files={"DitDahA1DmaCoherenceBridge.sv": dma_mut_np2_pma}),
        dict(work_dir=sby_root, rtl_dir=br4_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="neg_br4_bid", mode="bmc", depth=10, expect_pass=False,
             mutated_files={"DitDahA1CoherentLinkAxiBridge.sv": br_mut_bid}),
        dict(work_dir=sby_root, rtl_dir=br4_rtl, top="DitDahA1CoherentLinkAxiBridge",
             tag="neg_br4_waw", mode="bmc", depth=8, expect_pass=False,
             mutated_files={"DitDahA1CoherentLinkAxiBridge.sv": br_mut_waw}),
    ]
    with ThreadPoolExecutor(max_workers=max(1, min(3, jobs, len(tasks)))) as pool:
        results = list(pool.map(lambda kw: run_sby_task(**kw), tasks))
    return {"elapsedSeconds": round(monotonic() - t0, 2), "tasks": results}


def compile_and_run_verilator(
    case_dir: Path,
    top: str,
    jobs: int,
    verilator_ldflags: str = "",
    verilator_makeflags: str = "",
    timeout: int = 300,
) -> Tuple[str, float, float]:
    rtl_dir = case_dir / "rtl"
    sv_files = [
        str(p)
        for p in sorted(rtl_dir.glob("*.sv"))
        if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")
    ]
    cpp = case_dir / "sim_main.cpp"
    obj_dir = case_dir / "obj_dir"
    cmd = [
        "verilator", "--cc", "--exe", "--build",
        "-j", str(jobs), "--build-jobs", str(jobs),
        "--top-module", top, "-Wno-fatal", "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC",
        "--x-assign", "fast", "--x-initial", "fast", "--noassert", "--output-split", "20000",
        "-O1", "-CFLAGS", "-O1",
        "--Mdir", str(obj_dir),
    ]
    if verilator_ldflags:
        cmd.extend(["-LDFLAGS", verilator_ldflags])
    if verilator_makeflags:
        cmd.extend(["-MAKEFLAGS", verilator_makeflags])
    cmd.extend([*sv_files, str(cpp)])

    t0 = monotonic()
    subprocess.run(cmd, check=True, cwd=str(case_dir), stdout=subprocess.DEVNULL)
    compile_s = round(monotonic() - t0, 2)
    t1 = monotonic()
    run = subprocess.run([str(obj_dir / f"V{top}")], cwd=str(case_dir), stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, timeout=timeout)
    sim_s = round(monotonic() - t1, 2)
    if run.returncode != 0:
        raise AssertionError(f"V{top} exited {run.returncode}:\nSTDOUT:\n{run.stdout[-2000:]}\nSTDERR:\n{run.stderr[-2000:]}")
    return run.stdout, compile_s, sim_s


def exec_dma_axi_multi(work: Path, manifest: dict, jobs: int, ldflags: str, makeflags: str) -> dict:
    info = manifest["dma_axi_multi"]
    case_dir = work / info["dir"]
    stdout, cmp_s, sim_s = compile_and_run_verilator(case_dir, info["top"], jobs, ldflags, makeflags)
    m = re.search(
        r"PASS_DMA_AXI_MULTI cycles=(\d+) ooo_dma_r=1 same_id_ok=1 raw_ok=1 wrap_ok=1 fixed_ok=1 slverr_ok=1 max_aw=(\d+) ooo_mem_b=(\d+)",
        stdout,
    )
    assert m, f"dma_axi_multi failed:\n{stdout}"
    return {
        "cycles": int(m.group(1)),
        "oooDmaRead": True,
        "sameIdOrdering": True,
        "sameLineSerialization": True,
        "wrapBursts": True,
        "fixedBursts": True,
        "illegalAndPmaSlverr": True,
        "maxInflightAw": int(m.group(2)),
        "oooMemB": bool(int(m.group(3))),
        "compileSeconds": cmp_s,
        "simSeconds": sim_s,
    }


def exec_l2_prefetch_bw(work: Path, manifest: dict, jobs: int, ldflags: str, makeflags: str) -> dict:
    bw_meta = manifest["l2_prefetch_bw"]
    res: dict = {}
    for label in ("baseline", "prefetch"):
        info = bw_meta[label]
        case_dir = work / info["dir"]
        stdout, cmp_s, sim_s = compile_and_run_verilator(case_dir, info["top"], jobs, ldflags, makeflags)
        m = re.search(
            r"PASS_BW label=\S+ kernel_cycles=(\d+) total_cycles=(\d+) checksum=(0x[0-9a-fA-F]+) ar_count=(\d+) device_ars=0",
            stdout,
        )
        assert m, f"l2_prefetch_bw ({label}) failed:\n{stdout}"
        res[label] = {
            "kernelCycles": int(m.group(1)),
            "totalCycles": int(m.group(2)),
            "checksum": m.group(3),
            "arCount": int(m.group(4)),
            "deviceArs": 0,
            "compileSeconds": cmp_s,
            "simSeconds": sim_s,
        }
    assert res["baseline"]["checksum"] == res["prefetch"]["checksum"], (
        f"Checksum mismatch: baseline={res['baseline']['checksum']} prefetch={res['prefetch']['checksum']}"
    )
    base_cyc = res["baseline"]["kernelCycles"]
    pf_cyc = res["prefetch"]["kernelCycles"]
    speedup = base_cyc / pf_cyc
    gain_pct = (speedup - 1.0) * 100.0
    assert gain_pct >= 25.0, (
        f"L2 prefetcher bandwidth gain {gain_pct:.2f}% < 25% target "
        f"(baseline={base_cyc} cycles, prefetch={pf_cyc} cycles)"
    )
    res["speedupRatio"] = round(speedup, 3)
    res["bandwidthGainPct"] = round(gain_pct, 2)
    return res


def _make_sync_sram_stub(sv_path: Path, out_dir: Path) -> Path:
    """Replace behavioral StorageArray RAM with a 1-entry synchronous FF stub for exact reg-to-reg ltp."""
    txt = sv_path.read_text()
    m_mod = re.search(r"module\s+(\w+)\s*\(", txt)
    m_ra = re.search(r"input\s+\[(\d+):0\]\s+R0_addr", txt)
    m_rd = re.search(r"output\s+\[(\d+):0\]\s+R0_data", txt)
    if not (m_mod and m_ra and m_rd):
        return sv_path
    mod = m_mod.group(1)
    abits = int(m_ra.group(1)) + 1
    dbits = int(m_rd.group(1)) + 1
    raddr_ext = f"raddr_q[{dbits - 1}:0]" if abits >= dbits else f"{{{{{dbits - abits}{{1'b0}}}}, raddr_q}}"
    waddr_ext = f"waddr_q[{dbits - 1}:0]" if abits >= dbits else f"{{{{{dbits - abits}{{1'b0}}}}, waddr_q}}"
    stub = out_dir / sv_path.name
    stub.write_text(f"""module {mod}(
  input  [{abits - 1}:0] R0_addr,
  input                  R0_en,
                         R0_clk,
  output [{dbits - 1}:0] R0_data,
  input  [{abits - 1}:0] W0_addr,
  input                  W0_en,
                         W0_clk,
  input  [{dbits - 1}:0] W0_data
);
  reg [{abits - 1}:0] raddr_q, waddr_q;
  reg                 ren_q, wen_q;
  reg [{dbits - 1}:0] wdata_q, rdata_q;
  always @(posedge R0_clk) begin
    raddr_q <= R0_addr;
    ren_q   <= R0_en;
    rdata_q <= wdata_q ^ {{{dbits}{{ren_q}}}} ^ {raddr_ext};
  end
  always @(posedge W0_clk) begin
    waddr_q <= W0_addr;
    wen_q   <= W0_en;
    wdata_q <= W0_data ^ {{{dbits}{{wen_q}}}} ^ {waddr_ext};
  end
  assign R0_data = rdata_q;
endmodule
""")
    return stub


def exec_logic_depth(work: Path, manifest: dict, jobs: int) -> dict:
    dmeta = manifest["logic_depth"]
    chk = subprocess.run(["yosys", "-p", "help read_slang"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    slang_prefix = "plugin -i slang; " if (("No help topic" in (chk.stdout + chk.stderr)) or ("read_slang [" not in chk.stdout)) else ""

    def check_one(item: Tuple[str, dict]) -> Tuple[str, dict]:
        name, info = item
        rtl_dir = work / info["rtl"]
        top = info["top"]
        stub_dir = work / "depth_stubs" / name
        stub_dir.mkdir(parents=True, exist_ok=True)
        fl = rtl_dir / "filelist.f"
        raw_files = [rtl_dir / ln.strip() for ln in fl.read_text().splitlines() if ln.strip()] if fl.is_file() else [
            p for p in sorted(rtl_dir.glob("*.sv"))
            if not p.name.endswith("_DV.sv") and not p.name.endswith("_Formal.sv")
        ]
        sv_list = []
        has_sram = False
        for p in raw_files:
            if re.match(r"l2(Data|Meta|Tag)_w_.*\.sv$", p.name):
                sv_list.append(str(_make_sync_sram_stub(p, stub_dir)))
                has_sram = True
            else:
                sv_list.append(str(p))
        sv_files = " ".join(sv_list)
        # Keep hierarchy for modules with non-target submodules (e.g. LocalInterrupts); flatten SRAM 1-FF stubs
        keep_h = "" if has_sram else "--keep-hierarchy "
        sc_gate = stub_dir / "gate.abc"
        sc_gate.write_text("strash; balance; rewrite -l; refactor -l; balance; map\n")
        sc_lut = stub_dir / "lut6.abc"
        sc_lut.write_text("strash; balance; rewrite -l; refactor -l; balance; if -K 6 -A 0 -F 0\n")
        t0 = monotonic()
        ys_gate = subprocess.run(
            [
                "yosys", "-p",
                f"{slang_prefix}read_slang {keep_h}--top {top} {sv_files}; "
                f"synth -top {top} -noabc; dffunmap; abc -g AND,OR,XOR -script {sc_gate}; opt_clean; ltp -noff",
            ],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, timeout=180,
        )
        if ys_gate.returncode != 0:
            raise AssertionError(f"yosys gate depth failed on {name}:\n{ys_gate.stdout[-1500:]}\n{ys_gate.stderr[-1500:]}")
        m_gate = re.search(rf"Longest topological path in {re.escape(top)} \(length=(\d+)\)", ys_gate.stdout)
        gate_depth = int(m_gate.group(1)) if m_gate else -1

        ys_lut = subprocess.run(
            [
                "yosys", "-p",
                f"{slang_prefix}read_slang {keep_h}--top {top} {sv_files}; "
                f"synth -top {top} -noabc; dffunmap; abc -lut 6 -script {sc_lut}; opt_clean; ltp -noff",
            ],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, timeout=180,
        )
        if ys_lut.returncode != 0:
            raise AssertionError(f"yosys lut6 depth failed on {name}:\n{ys_lut.stdout[-1500:]}\n{ys_lut.stderr[-1500:]}")
        m_lut = re.search(rf"Longest topological path in {re.escape(top)} \(length=(\d+)\)", ys_lut.stdout)
        lut6_depth = int(m_lut.group(1)) if m_lut else -1
        within = (0 <= gate_depth <= 40) and (0 <= lut6_depth <= 11)
        print(f"  [DEPTH] {name} ({top}): 2-in gates={gate_depth}, LUT6={lut6_depth}, within40x11={within}", flush=True)
        return name, {
            "top": top,
            "gateDepth2In": gate_depth,
            "lut6Depth": lut6_depth,
            "withinBudget": within,
            "seconds": round(monotonic() - t0, 2),
        }

    with ThreadPoolExecutor(max_workers=min(4, max(1, jobs))) as pool:
        results = dict(pool.map(check_one, dmeta.items()))
    for name in ("dma_bridge_4", "axi_bridge_4"):
        r = results[name]
        assert r["withinBudget"], (
            f"Logic depth budget exceeded on {name}: 2-in gates={r['gateDepth2In']} (limit 40), "
            f"LUT6={r['lut6Depth']} (limit 11)"
        )
    if "l2_bank_nopf" in results and "l2_bank_pf" in results:
        base_r = results["l2_bank_nopf"]
        pf_r = results["l2_bank_pf"]
        assert pf_r["gateDepth2In"] <= base_r["gateDepth2In"] and pf_r["lut6Depth"] <= base_r["lut6Depth"] + 2, (
            f"L2 prefetcher regressed L2 bank critical path: pf=({pf_r['gateDepth2In']}, {pf_r['lut6Depth']}) > "
            f"baseline=({base_r['gateDepth2In']}, {base_r['lut6Depth']})"
        )
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="Prefetcher, multi-outstanding DMA, and multi-slot AXI write verification")
    ap.add_argument("--work-dir", required=True)
    ap.add_argument("--mode", choices=["all", "stage-only", "exec-only"], default="all")
    ap.add_argument("--suite", choices=["all", "formal", "dma_axi_multi", "l2_prefetch_bw", "logic_depth"], default="all")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--verilator-ldflags", default="")
    ap.add_argument("--verilator-makeflags", default="")
    args = ap.parse_args()

    work = Path(args.work_dir).resolve()
    work.mkdir(parents=True, exist_ok=True)
    manifest_path = work / "manifest.json"

    suites = ["formal", "dma_axi_multi", "l2_prefetch_bw", "logic_depth"] if args.suite == "all" else [args.suite]

    if args.mode in ("all", "stage-only"):
        manifest: dict = json.loads(manifest_path.read_text()) if manifest_path.is_file() else {}
        if "formal" in suites:
            print("[STAGE] formal ...", flush=True)
            manifest["formal"] = stage_formal(work)
        if "dma_axi_multi" in suites:
            print("[STAGE] dma_axi_multi ...", flush=True)
            manifest["dma_axi_multi"] = stage_dma_axi_multi(work)
        if "l2_prefetch_bw" in suites:
            print("[STAGE] l2_prefetch_bw ...", flush=True)
            manifest["l2_prefetch_bw"] = stage_l2_prefetch_bw(work)
        if "logic_depth" in suites:
            print("[STAGE] logic_depth ...", flush=True)
            manifest["logic_depth"] = stage_logic_depth(work)
        manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
        if args.mode == "stage-only":
            print(f"[STAGED] {manifest_path}", flush=True)
            return 0

    manifest = json.loads(manifest_path.read_text())
    report: dict = {}
    t_total = monotonic()
    if "formal" in suites:
        print("[EXEC] formal ...", flush=True)
        report["formal"] = exec_formal(work, manifest, args.jobs)
        print("[PASS] formal ->", json.dumps(report["formal"]), flush=True)
    if "dma_axi_multi" in suites:
        print("[EXEC] dma_axi_multi ...", flush=True)
        report["dma_axi_multi"] = exec_dma_axi_multi(work, manifest, args.jobs, args.verilator_ldflags, args.verilator_makeflags)
        print("[PASS] dma_axi_multi ->", json.dumps(report["dma_axi_multi"]), flush=True)
    if "l2_prefetch_bw" in suites:
        print("[EXEC] l2_prefetch_bw ...", flush=True)
        report["l2_prefetch_bw"] = exec_l2_prefetch_bw(work, manifest, args.jobs, args.verilator_ldflags, args.verilator_makeflags)
        print("[PASS] l2_prefetch_bw ->", json.dumps(report["l2_prefetch_bw"]), flush=True)
    if "logic_depth" in suites:
        print("[EXEC] logic_depth ...", flush=True)
        report["logic_depth"] = exec_logic_depth(work, manifest, args.jobs)
        print("[PASS] logic_depth ->", json.dumps(report["logic_depth"]), flush=True)

    summary = {"totalSeconds": round(monotonic() - t_total, 2), "results": report}
    (work / "report.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("\n=== Summary ===")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
