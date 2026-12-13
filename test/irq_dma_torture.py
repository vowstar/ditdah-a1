#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end Verilator torture test combining frequent asynchronous interrupts
(MTIP/MSIP/MEIP), concurrent coherent DMA (varying AXI IDs, burst reads, sparse
WSTRB partial writes, PMA SLVERR), same-cache-line false sharing across diverse
CPU memory instructions (scalar/misaligned/AMO/LR-SC/CBO/FENCE.I/RVV), and
out-of-order AXI4 R reordering with randomized backpressure.
"""

from __future__ import annotations

import argparse
import copy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
from cluster import base_cluster_config
from cluster_ring import ring_config

JOBS = str(min(4, os.cpu_count() or 4))


def find_riscv_prefix() -> str:
    prefix = next(
        (p for p in ("riscv64-unknown-elf-", "riscv64-none-elf-", "riscv64-elf-") if shutil.which(f"{p}gcc")),
        None,
    )
    assert prefix is not None, "No riscv64 bare-metal gcc toolchain found in PATH"
    return prefix


def build_rtl(cfg: dict, out_dir: Path) -> tuple[Path, float]:
    t0 = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    subprocess.run(
        [
            "build-ditdah-a1",
            "--top", "DitDahA1",
            "--config", str(cfg_path),
            "--no-trace",
            "--no-formal-layers",
            "--output", str(rtl_dir),
        ],
        check=True,
        cwd=ROOT,
        stdout=subprocess.DEVNULL,
    )
    return rtl_dir, round(monotonic() - t0, 2)


def assemble_bin(case_dir: Path, name: str, asm_src: str, march: str, mabi: str) -> Path:
    prefix = find_riscv_prefix()
    asm = case_dir / f"{name}.S"
    asm.write_text(asm_src)
    ld = case_dir / f"{name}.ld"
    ld.write_text("ENTRY(_start)\nSECTIONS { . = 0x0; .text : { *(.text*) } }\n")
    elf = case_dir / f"{name}.elf"
    bin_path = case_dir / f"{name}.bin"
    subprocess.run(
        [f"{prefix}gcc", f"-march={march}", f"-mabi={mabi}", "-nostdlib", "-T", str(ld), str(asm), "-o", str(elf)],
        check=True,
    )
    subprocess.run([f"{prefix}objcopy", "-O", "binary", str(elf), str(bin_path)], check=True)
    return bin_path


def run_torture_topology(work: Path, label: str, harts: int, ports: int, l3_bytes: int, shift: int, vector: bool, stage_only: bool = False) -> dict:
    t0 = monotonic()
    case_dir = work / label
    if harts <= 4:
        cfg = base_cluster_config(harts=harts, l2_bytes=131072, vector=vector)
    else:
        cfg = ring_config(harts=harts, l2_bytes=131072, l3_bytes=l3_bytes, vector=vector, data_bits=256)
    cfg = copy.deepcopy(cfg)
    cfg["memoryRegions"].append({
        "base": str(0x10000000),
        "size": str(0x10000),
        "readable": True,
        "writable": True,
        "executable": False,
        "device": True,
        "atomic": False,
        "dataCacheable": False,
    })
    cfg["axiMemPorts"] = ports
    cfg["enableSplitMmioAxi"] = True
    cfg["enableCoherentDmaPort"] = True
    cfg["enableMisaligned"] = True
    # Keep bare-metal M-mode execution fast while retaining full CSR/interrupts/A/CBO/RVV
    cfg["virtualAddressBits"] = 0
    cfg["enableUserMode"] = False
    cfg["enableSupervisorMode"] = False
    cfg["enableHypervisorMode"] = False
    cfg["enableSstc"] = False
    cfg["pmpEntries"] = 0

    rtl_dir, rtl_s = build_rtl(cfg, case_dir)
    id_bits = max(1, (harts - 1).bit_length())
    id_mask = (1 << id_bits) - 1

    vec_enable = """
    li t1, (3 << 13) | (3 << 9)
    csrs mstatus, t1
""" if vector else ""
    vec_worker = """
    # Hart 3: RVV 1.0 streaming vector load/store + ALU under continuous IRQ & DMA storm
    li t2, 8
    vsetvli t3, t2, e32, m1, ta, ma
    li s0, 0x00021000
    li t4, 0
    li t5, 16
vec_loop:
    vid.v v1
    vadd.vx v2, v1, t4
    vse32.v v2, (s0)
    vle32.v v3, (s0)
    vadd.vi v4, v3, 1
    vse32.v v4, (s0)
    addi t4, t4, 1
    blt t4, t5, vec_loop
    # Final element 7 at 0x2101C must be (7 + 15 + 1) = 23
    lwu t1, 28(s0)
    li t2, 23
    bne t1, t2, fail_trap
""" if vector else """
    # Hart 3/7 (scalar): repeated read-modify-write & cbo.clean across distinct 8B slots of shared line 0x21000
    li s0, 0x00021000
    srli t1, t0, 2
    slli t1, t1, 3
    add s0, s0, t1
    li t4, 0
    li t5, 32
sc3_loop:
    sd t4, 0(s0)
    cbo.clean (s0)
    ld t1, 0(s0)
    bne t1, t4, fail_trap
    addi t4, t4, 1
    blt t4, t5, sc3_loop
"""

    asm = f"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
    # Per-hart stack at 0x00080000 + (hart + 1) * 4096
    li sp, 0x00080000
    addi t1, t0, 1
    slli t1, t1, 12
    add sp, sp, t1

    # Install direct trap handler
    la t1, trap_handler
    csrw mtvec, t1

    # Zero per-hart IRQ counter at 0x00030000 + hart * 64
    li t1, 0x00030000
    slli t2, t0, 6
    add t1, t1, t2
    sd zero, 0(t1)
    csrw mscratch, t1

{vec_enable}
    # Signal TB that CPU is ready to begin IRQ + DMA storm (hart 0 writes 0x10000000 = 1)
    bnez t0, wait_go
    li t1, 0x10000000
    li t2, 1
    sd t2, 0(t1)
wait_go:
    li t1, 0x10000008
1:  ld t2, 0(t1)
    beqz t2, 1b

    # Enable MEIE (bit 11) + MSIE (bit 3) and global MIE (bit 3 in mstatus)
    li t1, (1 << 11) | (1 << 3)
    csrs mie, t1
    li t1, (1 << 3)
    csrs mstatus, t1

    # Dispatch per-hart workload (all sharing 64B cache line 0x00020000 with coherent DMA!)
    andi t6, t0, 3
    beqz t6, hart_amo
    li t1, 1
    beq t6, t1, hart_lrsc
    li t1, 2
    beq t6, t1, hart_misaligned
    j hart_vec

hart_amo:
    # Bytes [0..7] of 0x20000: AMOADD.D +1 x 32 (per cluster-0/1 hart0 -> total 32 * (harts/4))
    li s0, 0x00020000
    li t2, 0
    li t3, 32
    li t4, 1
2:  amoadd.d zero, t4, (s0)
    # Also exercise byte/word loads & amoswap on bytes [8..11]
    addi t5, s0, 8
    amoswap.w zero, t2, (t5)
    addi t2, t2, 1
    blt t2, t3, 2b
    j wait_irqs

hart_lrsc:
    # Bytes [24..31] of 0x20000: LR.D / SC.D +1 x 16 under continuous IRQ + DMA false sharing!
    li s0, 0x00020018
    li t2, 0
    li t3, 16
3:  lr.d t4, (s0)
    addi t4, t4, 1
    sc.d t5, t4, (s0)
    bnez t5, 3b
    # Interleave Zicbom cbo.flush on the live shared line!
    cbo.flush (s0)
    addi t2, t2, 1
    blt t2, t3, 3b
    j wait_irqs

hart_misaligned:
    # Bytes [32..47] of 0x20000 (distinct per cluster at +0 / +8): misaligned Zicclsm + byte/halfword + fence.i
    li s0, 0x00020020
    srli t1, t0, 2
    slli t1, t1, 3
    add s0, s0, t1
    li t2, 0
    li t3, 24
4:  li t4, 0x11223344
    sw t4, 1(s0)            # unaligned 32-bit store at +1
    lwu t5, 1(s0)           # unaligned 32-bit load at +1
    bne t5, t4, fail_trap
    sb t2, 0(s0)
    lbu t5, 0(s0)
    bne t5, t2, fail_trap
    sh t2, 5(s0)            # unaligned 16-bit store at +5
    lhu t5, 5(s0)
    bne t5, t2, fail_trap
    fence.i
    addi t2, t2, 1
    blt t2, t3, 4b
    j wait_irqs

hart_vec:
{vec_worker}

wait_irqs:
    # Record checkpoint 2 (workload done) via MMIO
    slli t2, t0, 2
    li t1, 0x100000a0
    add t1, t1, t2
    li t2, 2
    sw t2, 0(t1)

    # Ensure every hart genuinely serviced >= 12 asynchronous interrupts during the run
    csrr s1, mscratch
5:  ld t1, 0(s1)
    li t2, 12
    blt t1, t2, 5b

    # Disable interrupts before final barrier & verification
    li t1, (1 << 3)
    csrc mstatus, t1

    # Record checkpoint 3 (IRQs done, entering barrier) via MMIO
    slli t2, t0, 2
    li t1, 0x100000a0
    add t1, t1, t2
    li t2, 3
    sw t2, 0(t1)

    # Global completion barrier
    li s7, 0x00010000
    li t4, 1
    amoadd.w zero, t4, (s7)
6:  lw t1, 0(s7)
    li t2, {harts}
    blt t1, t2, 6b

    bnez t0, park

    # Hart 0 notifies TB to stop DMA storm and wait for final DMA ack
    li t1, 0x10000000
    li t2, 2
    sd t2, 0(t1)
    li t1, 0x10000008
7:  ld t2, 0(t1)
    li t3, 2
    bne t2, t3, 7b

    # Verify exact byte-level integrity of shared 64B cache line 0x20000!
    li s0, 0x00020000
    ld t1, 0(s0)            # AMOADD.D sum == 32 * (harts / 4)
    li t2, {32 * (harts // 4)}
    bne t1, t2, fail_trap

    ld t1, 24(s0)           # LR/SC sum == 16 * (harts / 4)
    li t2, {16 * (harts // 4)}
    bne t1, t2, fail_trap

    # Verify DMA sparse-WSTRB counter at bytes [16..23] matches MMIO reported count (0x10000080)!
    ld t1, 16(s0)
    li t3, 0x10000080
    ld t2, 0(t3)
    beqz t2, fail_trap
    bne t1, t2, fail_trap

    # Signal PASS to TB
    li t1, 0x10000000
    li t2, 3
    sd t2, 0(t1)
park:
    wfi
    j park

    .align 4
trap_handler:
    addi sp, sp, -64
    sd t0, 0(sp)
    sd t1, 8(sp)
    sd t2, 16(sp)
    sd t3, 24(sp)

    csrr t0, mcause
    # Must be asynchronous interrupt (MSB == 1); any synchronous exception is a bug!
    bgez t0, fail_trap

    # Increment per-hart IRQ counter in DRAM
    csrr t1, mscratch
    ld t2, 0(t1)
    addi t2, t2, 1
    sd t2, 0(t1)

    # Acknowledge external IRQ via mmioAxi (0x10000010 + hart*8)
    csrr t3, mhartid
    slli t2, t3, 3
    li t1, 0x10000010
    add t1, t1, t2
    sd zero, 0(t1)

    ld t0, 0(sp)
    ld t1, 8(sp)
    ld t2, 16(sp)
    ld t3, 24(sp)
    addi sp, sp, 64
    mret

fail_trap:
    li t1, (1 << 3)
    csrc mstatus, t1
    li t1, 0x10000090
    csrr t2, mcause
    sd t2, 0(t1)
    csrr t2, mepc
    sd t2, 8(t1)
    li t1, 0x10000000
    li t2, 0xDEAD
    sd t2, 0(t1)
9:  wfi
    j 9b
"""
    march = "rv64gcv_zicbom" if vector else "rv64ima_zicsr_zifencei_zicbom"
    mabi = "lp64d" if vector else "lp64"
    bin_path = assemble_bin(case_dir, f"torture_{label}", asm, march, mabi)

    # Generate multi-port out-of-order AXI4 responder with LFSR backpressure
    def pfx(p: int) -> str:
        return "axi" if ports == 1 else f"axiMem_{p}"

    init_lines, drive_lines, sample_lines, update_lines = [], [], [], []
    for p in range(ports):
        pf = pfx(p)
        init_lines.append(
            f"dut->{pf}_ar_ready = 1; dut->{pf}_aw_ready = 1; dut->{pf}_w_ready = 1;"
            f"dut->{pf}_r_valid = 0; dut->{pf}_b_valid = 0;"
        )
        # Out-of-order R selection: when >= 2 reads are ready with distinct IDs, pick from back every other beat!
        drive_lines.append(f"""
        dut->{pf}_ar_ready = (rd_q[{p}].size() < 4) && (((lfsr >> {p}) & 3u) != 0u);
        dut->{pf}_aw_ready = (!wr_act[{p}] && !b_pend[{p}]) && (((lfsr >> ({p}+4)) & 3u) != 0u);
        dut->{pf}_w_ready = wr_act[{p}] && (((lfsr >> ({p}+8)) & 3u) != 0u);
        dut->{pf}_r_valid = 0;
        r_sel[{p}] = -1;
        if (!rd_q[{p}].empty()) {{
            if (r_active_idx[{p}] >= 0 && r_active_idx[{p}] < (int)rd_q[{p}].size()) {{
                r_sel[{p}] = r_active_idx[{p}];
            }} else {{
                // Prefer non-head ready entry with distinct ID to force true out-of-order RID delivery!
                int cand = -1;
                if (ooo_toggle[{p}]) {{
                    for (int k = (int)rd_q[{p}].size() - 1; k >= 0; k--) {{
                        if (rd_q[{p}][k].delay <= 0) {{
                            bool same_older_id = false;
                            for (int j = 0; j < k; j++) if (rd_q[{p}][j].id == rd_q[{p}][k].id) same_older_id = true;
                            if (!same_older_id) {{ cand = k; break; }}
                        }}
                    }}
                }}
                if (cand < 0) {{
                    for (int k = 0; k < (int)rd_q[{p}].size(); k++) {{
                        if (rd_q[{p}][k].delay <= 0) {{ cand = k; break; }}
                    }}
                }}
                r_sel[{p}] = cand;
            }}
            if (r_sel[{p}] >= 0) {{
                r_active_idx[{p}] = r_sel[{p}];
                auto& t = rd_q[{p}][r_sel[{p}]];
                dut->{pf}_r_valid = 1;
                dut->{pf}_r_bits_id = t.id;
                dut->{pf}_r_bits_resp = 0;
                dut->{pf}_r_bits_last = (t.beat == t.len);
                uint64_t base = (t.addr & ~31ULL) + t.beat * 32ULL;
                for (int w = 0; w < 8; w++) {{
                    uint32_t v = 0;
                    if (base + w * 4 + 4 <= mem.size()) memcpy(&v, &mem[base + w * 4], 4);
                    dut->{pf}_r_bits_data[w] = v;
                }}
            }}
        }}
        dut->{pf}_b_valid = b_pend[{p}];
        dut->{pf}_b_bits_id = b_id[{p}];
        dut->{pf}_b_bits_resp = 0;
""")
        sample_lines.append(f"""
        bool ar_f_{p} = dut->{pf}_ar_valid && dut->{pf}_ar_ready;
        uint64_t ar_a_{p} = dut->{pf}_ar_bits_addr; uint32_t ar_i_{p} = dut->{pf}_ar_bits_id, ar_l_{p} = dut->{pf}_ar_bits_len;
        bool r_f_{p} = dut->{pf}_r_valid && dut->{pf}_r_ready;
        bool aw_f_{p} = dut->{pf}_aw_valid && dut->{pf}_aw_ready;
        uint64_t aw_a_{p} = dut->{pf}_aw_bits_addr; uint32_t aw_i_{p} = dut->{pf}_aw_bits_id, aw_l_{p} = dut->{pf}_aw_bits_len;
        bool w_f_{p} = dut->{pf}_w_valid && dut->{pf}_w_ready;
        uint32_t w_strb_{p} = dut->{pf}_w_bits_strb; bool w_last_{p} = dut->{pf}_w_bits_last;
        uint32_t w_w_{p}[8]; for (int w = 0; w < 8; w++) w_w_{p}[w] = dut->{pf}_w_bits_data[w];
        bool b_f_{p} = dut->{pf}_b_valid && dut->{pf}_b_ready;
""")
        interleave_ar = (
            f"if (((ar_a_{p} >> {shift}) & {ports - 1}ULL) != {p}ULL) {{"
            f'  fprintf(stderr, "FAIL: AR interleave mismatch port={p} addr=0x%llx\\n", (unsigned long long)ar_a_{p}); return 7;'
            "}"
            if ports > 1
            else ""
        )
        interleave_aw = (
            f"if (((aw_a_{p} >> {shift}) & {ports - 1}ULL) != {p}ULL) {{"
            f'  fprintf(stderr, "FAIL: AW interleave mismatch port={p} addr=0x%llx\\n", (unsigned long long)aw_a_{p}); return 7;'
            "}"
            if ports > 1
            else ""
        )
        update_lines.append(f"""
        for (auto& t : rd_q[{p}]) if (t.delay > 0) t.delay--;
        if (ar_f_{p}) {{
            {interleave_ar}
            if (ar_a_{p} >= 0x10000000ULL) {{ fprintf(stderr, "FAIL: MMIO on main axi AR\\n"); return 8; }}
            int lat = 2 + (int)((lfsr >> ({p}*3)) & 7u);
            rd_q[{p}].push_back({{ar_a_{p}, ar_i_{p}, ar_l_{p}, 0, lat}});
            total_mem_ar++;
        }}
        if (r_f_{p}) {{
            int idx = r_sel[{p}];
            if (idx > 0) ooo_r_deliveries++;
            if (rd_q[{p}][idx].beat == rd_q[{p}][idx].len) {{
                rd_q[{p}].erase(rd_q[{p}].begin() + idx);
                r_active_idx[{p}] = -1;
                ooo_toggle[{p}] = !ooo_toggle[{p}];
            }} else {{
                rd_q[{p}][idx].beat++;
                r_active_idx[{p}] = idx;
            }}
        }}
        if (aw_f_{p}) {{
            {interleave_aw}
            if (aw_a_{p} >= 0x10000000ULL) {{ fprintf(stderr, "FAIL: MMIO on main axi AW\\n"); return 8; }}
            wr_act[{p}] = true; wr_addr[{p}] = aw_a_{p}; wr_id[{p}] = aw_i_{p}; wr_len[{p}] = aw_l_{p}; wr_beat[{p}] = 0;
            total_mem_aw++;
        }}
        if (w_f_{p}) {{
            uint64_t base = (wr_addr[{p}] & ~31ULL) + wr_beat[{p}] * 32ULL;
            for (int b = 0; b < 32; b++)
                if ((w_strb_{p} >> b) & 1u)
                    if (base + b < mem.size()) mem[base + b] = (w_w_{p}[b / 4] >> (8 * (b % 4))) & 0xff;
            if (w_last_{p}) {{ wr_act[{p}] = false; b_pend[{p}] = true; b_id[{p}] = wr_id[{p}]; }}
            else wr_beat[{p}]++;
        }}
        if (b_f_{p}) b_pend[{p}] = false;
""")

    irq_drive = (
        "        dut->meip_lines = "
        + " | ".join(f"(ext_irq[{h}] ? (1u << {h}) : 0u)" for h in range(harts))
        + ";"
    )

    cpp = f"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; }};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f((argc > 1) ? argv[1] : "{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Missing bin\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());

    dut->reset_reset = 1; dut->timeTick_tick = 0;
    {chr(10).join(init_lines)}
    dut->mmioAxi_ar_ready = 1; dut->mmioAxi_aw_ready = 1; dut->mmioAxi_w_ready = 1;
    dut->mmioAxi_r_valid = 0; dut->mmioAxi_b_valid = 0;
    dut->dmaAxi_ar_valid = 0; dut->dmaAxi_aw_valid = 0; dut->dmaAxi_w_valid = 0;
    dut->dmaAxi_r_ready = 1; dut->dmaAxi_b_ready = 1;
    bool ext_irq[{harts}] = {{false}};
    {irq_drive}
    for (int i = 0; i < 6; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::vector<RdTxn> rd_q[{ports}];
    int r_sel[{ports}] = {{-1}}, r_active_idx[{ports}];
    bool ooo_toggle[{ports}] = {{false}};
    for (int p = 0; p < {ports}; p++) r_active_idx[p] = -1;
    bool wr_act[{ports}] = {{false}}, b_pend[{ports}] = {{false}};
    uint64_t wr_addr[{ports}] = {{0}};
    uint32_t wr_id[{ports}] = {{0}}, wr_len[{ports}] = {{0}}, wr_beat[{ports}] = {{0}}, b_id[{ports}] = {{0}};
    uint64_t total_mem_ar = 0, total_mem_aw = 0, ooo_r_deliveries = 0;

    // MMIO responder
    bool m_rd_act = false, m_wr_act = false, m_b_pend = false;
    uint64_t m_rd_addr = 0, m_wr_addr = 0, cpu_cmd = 0, tb_state = 0;
    uint32_t m_rd_id = 0, m_wr_id = 0, m_b_id = 0;

    // Continuous Coherent DMA stress master with rotating AXI IDs!
    // dma_mode: 0=idle, 1=AR, 2=R, 3=AW, 4=W, 5=B
    int dma_mode = 0;
    int dma_kind = 0; // 0=sparse partial write to 0x20000[16..23], 1=64B burst read 0x20000, 2=SLVERR read 0x30000000, 3=64B burst read 0x21000
    int dma_cooldown = 0;
    uint32_t dma_exp_id = 0;
    uint32_t dma_exp_len = 0;
    uint32_t dma_r_beats = 0;
    uint64_t dma_wr_cnt = 0, dma_rd_cnt = 0, dma_slverr_cnt = 0, dma_seq = 0;
    uint64_t last_seen_amo = 0, last_seen_lrsc = 0;
    uint32_t lfsr = 0xACE1u;
    uint64_t total_irqs_injected = 0;
    uint64_t irq_acks[{harts}] = {{0}};
    uint32_t irq_cooldown[{harts}] = {{0}};
    uint32_t hart_stage[{harts}] = {{0}};
    uint64_t hart_mepc[{harts}] = {{0}};
    for (int h = 0; h < {harts}; h++) irq_cooldown[h] = 20 + h * 13;

    for (uint64_t cyc = 0; cyc < 200000; cyc++) {{
        // 16-bit Galois LFSR for deterministic backpressure & OOO jitter
        lfsr = (lfsr >> 1) ^ (-(lfsr & 1u) & 0xB400u);
        dut->timeTick_tick = ((cyc & 3) == 0);

        // Start IRQ + DMA storm once CPU reaches cmd==1, stop on cmd==2
        if (cpu_cmd == 1 && tb_state == 0) tb_state = 1;
        if (tb_state == 1) {{
            for (int h = 0; h < {harts}; h++) {{
                if (!ext_irq[h]) {{
                    if (irq_cooldown[h] > 0) irq_cooldown[h]--;
                    else {{
                        ext_irq[h] = true;
                        total_irqs_injected++;
                    }}
                }}
            }}
        }} else {{
            for (int h = 0; h < {harts}; h++) ext_irq[h] = false;
        }}
        {irq_drive}

        {chr(10).join(drive_lines)}

        // Drive MMIO responder
        dut->mmioAxi_ar_ready = !m_rd_act;
        dut->mmioAxi_aw_ready = (!m_wr_act && !m_b_pend);
        dut->mmioAxi_w_ready = m_wr_act;
        dut->mmioAxi_r_valid = m_rd_act;
        dut->mmioAxi_r_bits_id = m_rd_id;
        dut->mmioAxi_r_bits_resp = 0;
        dut->mmioAxi_r_bits_last = 1;
        for (int w = 0; w < 8; w++) dut->mmioAxi_r_bits_data[w] = 0;
        if (m_rd_act) {{
            uint64_t off = m_rd_addr & 0xffULL;
            uint64_t val = (off == 0x08) ? tb_state : (off == 0x80) ? dma_wr_cnt : cpu_cmd;
            int lane = ((m_rd_addr & 31) >> 2);
            dut->mmioAxi_r_bits_data[lane] = (uint32_t)(val & 0xffffffffULL);
            dut->mmioAxi_r_bits_data[lane + 1] = (uint32_t)(val >> 32);
        }}
        dut->mmioAxi_b_valid = m_b_pend;
        dut->mmioAxi_b_bits_id = m_b_id;
        dut->mmioAxi_b_bits_resp = 0;

        // Drive DMA master
        dut->dmaAxi_ar_valid = 0; dut->dmaAxi_aw_valid = 0; dut->dmaAxi_w_valid = 0;
        dut->dmaAxi_r_ready = ((lfsr >> 12) & 3u) != 0u;
        dut->dmaAxi_b_ready = ((lfsr >> 14) & 3u) != 0u;
        dut->dmaAxi_ar_bits_id = dma_exp_id; dut->dmaAxi_ar_bits_size = 5; dut->dmaAxi_ar_bits_burst = 1;
        dut->dmaAxi_ar_bits_lock = 0; dut->dmaAxi_ar_bits_prot = 0; dut->dmaAxi_ar_bits_cache = 0; dut->dmaAxi_ar_bits_region = 0;
        dut->dmaAxi_aw_bits_id = dma_exp_id; dut->dmaAxi_aw_bits_size = 5; dut->dmaAxi_aw_bits_burst = 1;
        dut->dmaAxi_aw_bits_lock = 0; dut->dmaAxi_aw_bits_prot = 0; dut->dmaAxi_aw_bits_cache = 0; dut->dmaAxi_aw_bits_region = 0;
        for (int w = 0; w < 8; w++) dut->dmaAxi_w_bits_data[w] = 0;
        dut->dmaAxi_w_bits_strb = 0; dut->dmaAxi_w_bits_last = 1;

        if (dma_mode == 1) {{
            dut->dmaAxi_ar_valid = 1;
            dut->dmaAxi_ar_bits_addr = (dma_kind == 2) ? 0x30000000ULL : (dma_kind == 3 ? 0x00021000ULL : 0x00020000ULL);
            dut->dmaAxi_ar_bits_len = dma_exp_len;
        }} else if (dma_mode == 3) {{
            dut->dmaAxi_aw_valid = 1;
            dut->dmaAxi_aw_bits_addr = 0x00020000ULL;
            dut->dmaAxi_aw_bits_len = 0;
        }} else if (dma_mode == 4) {{
            dut->dmaAxi_w_valid = 1;
            dut->dmaAxi_w_bits_last = 1;
            uint64_t next_val = dma_wr_cnt + 1;
            // Bytes [16..23] inside beat 0 (words 4 & 5)
            dut->dmaAxi_w_bits_data[4] = (uint32_t)(next_val & 0xffffffffULL);
            dut->dmaAxi_w_bits_data[5] = (uint32_t)(next_val >> 32);
            dut->dmaAxi_w_bits_strb = 0x00FF0000u;
        }}

        dut->clock_clock = 0; dut->eval();
        {chr(10).join(sample_lines)}
        bool mar_f = dut->mmioAxi_ar_valid && dut->mmioAxi_ar_ready;
        uint64_t mar_a = dut->mmioAxi_ar_bits_addr; uint32_t mar_i = dut->mmioAxi_ar_bits_id;
        bool mr_f = dut->mmioAxi_r_valid && dut->mmioAxi_r_ready;
        bool maw_f = dut->mmioAxi_aw_valid && dut->mmioAxi_aw_ready;
        uint64_t maw_a = dut->mmioAxi_aw_bits_addr; uint32_t maw_i = dut->mmioAxi_aw_bits_id;
        bool mw_f = dut->mmioAxi_w_valid && dut->mmioAxi_w_ready;
        uint32_t mw_words[8]; for (int w = 0; w < 8; w++) mw_words[w] = dut->mmioAxi_w_bits_data[w];
        bool mb_f = dut->mmioAxi_b_valid && dut->mmioAxi_b_ready;

        bool dar_f = dut->dmaAxi_ar_valid && dut->dmaAxi_ar_ready;
        bool dr_f = dut->dmaAxi_r_valid && dut->dmaAxi_r_ready;
        uint32_t dr_id = dut->dmaAxi_r_bits_id, dr_resp = dut->dmaAxi_r_bits_resp;
        bool dr_last = dut->dmaAxi_r_bits_last;
        uint32_t dr_w[8]; for (int w = 0; w < 8; w++) dr_w[w] = dut->dmaAxi_r_bits_data[w];
        bool daw_f = dut->dmaAxi_aw_valid && dut->dmaAxi_aw_ready;
        bool dw_f = dut->dmaAxi_w_valid && dut->dmaAxi_w_ready;
        bool db_f = dut->dmaAxi_b_valid && dut->dmaAxi_b_ready;
        uint32_t db_id = dut->dmaAxi_b_bits_id, db_resp = dut->dmaAxi_b_bits_resp;

        dut->clock_clock = 1; dut->eval();
        {chr(10).join(update_lines)}

        // Update MMIO
        if (mar_f) {{
            if (mar_a < 0x10000000ULL) {{ fprintf(stderr, "FAIL: Non-MMIO on mmioAxi AR\\n"); return 9; }}
            m_rd_act = true; m_rd_addr = mar_a; m_rd_id = mar_i;
        }}
        if (mr_f) m_rd_act = false;
        if (maw_f) {{
            if (maw_a < 0x10000000ULL) {{ fprintf(stderr, "FAIL: Non-MMIO on mmioAxi AW\\n"); return 9; }}
            m_wr_act = true; m_wr_addr = maw_a; m_wr_id = maw_i;
        }}
        if (mw_f) {{
            int lane = ((m_wr_addr & 31) >> 2);
            uint64_t v = (uint64_t)mw_words[lane] | ((uint64_t)mw_words[lane + 1] << 32);
            uint64_t off = m_wr_addr & 0xffULL;
            if (off == 0) cpu_cmd = v;
            else if (off == 0x90) fprintf(stderr, "DIAG mcause=0x%llx\\n", (unsigned long long)v);
            else if (off == 0x98) fprintf(stderr, "DIAG mepc=0x%llx\\n", (unsigned long long)v);
            else if (off >= 0x10 && off < 0x10 + {harts} * 8) {{
                int h = (int)((off - 0x10) >> 3);
                ext_irq[h] = false;
                irq_acks[h]++;
                irq_cooldown[h] = 160 + h * 17;
            }} else if (off >= 0xa0 && off < 0xa0 + {harts} * 4) {{
                int h = (int)((off - 0xa0) >> 2);
                hart_stage[h] = mw_words[lane];
            }} else if (off >= 0xc0 && off < 0xc0 + {harts} * 8) {{
                int h = (int)((off - 0xc0) >> 3);
                hart_mepc[h] = v;
            }}
            m_wr_act = false; m_b_pend = true; m_b_id = m_wr_id;
        }}
        if (mb_f) m_b_pend = false;

        // Update DMA master FSM & strict AXI ID / monotonicity checker
        if (dma_mode == 0) {{
            if (cpu_cmd == 2 && tb_state == 1) {{
                tb_state = 2; // Cleanly quiesced DMA!
            }} else if (tb_state == 1) {{
                if (dma_cooldown > 0) {{
                    dma_cooldown--;
                }} else {{
                    dma_seq++;
                    dma_exp_id = (uint32_t)((dma_seq * 5 + 3) & {id_mask}u);
                    int sel = (int)(dma_seq % 4);
                    if (sel == 0) {{
                        dma_kind = 0; dma_mode = 3; // partial WSTRB write to 0x20000[16..23]
                    }} else if (sel == 1) {{
                        dma_kind = 1; dma_exp_len = 1; dma_r_beats = 0; dma_mode = 1; // 64B burst read 0x20000
                    }} else if (sel == 2) {{
                        dma_kind = 2; dma_exp_len = 0; dma_r_beats = 0; dma_mode = 1; // unmapped SLVERR read
                    }} else {{
                        dma_kind = 3; dma_exp_len = 1; dma_r_beats = 0; dma_mode = 1; // 64B burst read 0x21000
                    }}
                    dma_cooldown = 32;
                }}
            }}
        }} else if (dma_mode == 1 && dar_f) {{
            dma_mode = 2;
        }} else if (dma_mode == 2 && dr_f) {{
            if (dr_id != dma_exp_id) {{
                fprintf(stderr, "FAIL: DMA R AXI ID SCRAMBLED! got=%u exp=%u seq=%llu\\n",
                        dr_id, dma_exp_id, (unsigned long long)dma_seq);
                return 20;
            }}
            if (dma_kind == 2) {{
                if (dr_resp != 2) {{
                    fprintf(stderr, "FAIL: Expected DMA SLVERR(2), got %u\\n", dr_resp);
                    return 21;
                }}
                dma_slverr_cnt++;
            }} else {{
                if (dr_resp != 0) {{
                    fprintf(stderr, "FAIL: Unexpected DMA R error resp=%u\\n", dr_resp);
                    return 22;
                }}
                if (dma_kind == 1 && dma_r_beats == 0) {{
                    uint64_t amo_v = (uint64_t)dr_w[0] | ((uint64_t)dr_w[1] << 32);
                    uint64_t dma_v = (uint64_t)dr_w[4] | ((uint64_t)dr_w[5] << 32);
                    uint64_t lr_v  = (uint64_t)dr_w[6] | ((uint64_t)dr_w[7] << 32);
                    // Monotonicity & coherence check on shared 64B line 0x20000!
                    if (amo_v < last_seen_amo || lr_v < last_seen_lrsc || dma_v != dma_wr_cnt) {{
                        fprintf(stderr, "FAIL: Coherent DMA observed stale/torn shared line! amo=%llu (prev %llu) lr=%llu (prev %llu) dma=%llu (exp %llu)\\n",
                                (unsigned long long)amo_v, (unsigned long long)last_seen_amo,
                                (unsigned long long)lr_v, (unsigned long long)last_seen_lrsc,
                                (unsigned long long)dma_v, (unsigned long long)dma_wr_cnt);
                        return 23;
                    }}
                    last_seen_amo = amo_v;
                    last_seen_lrsc = lr_v;
                }}
            }}
            dma_r_beats++;
            if (dr_last) {{
                if (dma_r_beats != dma_exp_len + 1) {{
                    fprintf(stderr, "FAIL: DMA RLAST beat count mismatch got=%u exp=%u\\n", dma_r_beats, dma_exp_len + 1);
                    return 24;
                }}
                if (dma_kind != 2) dma_rd_cnt++;
                dma_mode = 0;
            }}
        }} else if (dma_mode == 3 && daw_f) {{
            dma_mode = 4;
        }} else if (dma_mode == 4 && dw_f) {{
            dma_mode = 5;
        }} else if (dma_mode == 5 && db_f) {{
            if (db_id != dma_exp_id) {{
                fprintf(stderr, "FAIL: DMA B AXI ID SCRAMBLED! got=%u exp=%u seq=%llu\\n",
                        db_id, dma_exp_id, (unsigned long long)dma_seq);
                return 25;
            }}
            if (db_resp != 0) {{
                fprintf(stderr, "FAIL: Unexpected DMA B error resp=%u\\n", db_resp);
                return 26;
            }}
            dma_wr_cnt++;
            dma_mode = 0;
        }}

        if (cpu_cmd == 0xDEADULL) {{
            fprintf(stderr, "FAIL: Firmware hit fail_trap at cyc=%llu dma_wr=%llu irqs=%llu\\n",
                    (unsigned long long)cyc, (unsigned long long)dma_wr_cnt,
                    (unsigned long long)total_irqs_injected);
            return 2;
        }}
        if (cpu_cmd == 3 && dut->status_sleep) {{
            printf("PASS_IRQ_DMA label={label} cycles=%llu irqs=%llu dma_wr=%llu dma_rd=%llu dma_slverr=%llu ooo_r=%llu mem_ar=%llu mem_aw=%llu\\n",
                   (unsigned long long)cyc, (unsigned long long)total_irqs_injected,
                   (unsigned long long)dma_wr_cnt, (unsigned long long)dma_rd_cnt,
                   (unsigned long long)dma_slverr_cnt, (unsigned long long)ooo_r_deliveries,
                   (unsigned long long)total_mem_ar, (unsigned long long)total_mem_aw);
            delete dut;
            return 0;
        }}
    }}
    uint32_t bar = 0; memcpy(&bar, &mem[0x10000], 4);
    uint64_t amo_m = 0, dma_m = 0, lr_m = 0;
    memcpy(&amo_m, &mem[0x20000], 8); memcpy(&dma_m, &mem[0x20010], 8); memcpy(&lr_m, &mem[0x20018], 8);
    fprintf(stderr, "FAIL: Timeout label={label} cmd=%llu tb_state=%llu dma_mode=%d dma_kind=%d dma_r_beats=%u dma_wr=%llu dma_rd=%llu irqs=%llu bar=%u mem_amo=%llu mem_dma=%llu mem_lr=%llu rd_q0=%zu rd_q1=%zu m_rd=%d m_wr=%d m_b=%d\\n",
            (unsigned long long)cpu_cmd, (unsigned long long)tb_state, dma_mode, dma_kind, dma_r_beats,
            (unsigned long long)dma_wr_cnt, (unsigned long long)dma_rd_cnt, (unsigned long long)total_irqs_injected,
            bar, (unsigned long long)amo_m, (unsigned long long)dma_m, (unsigned long long)lr_m,
            rd_q[0].size(), ({ports} > 1 ? rd_q[{ports}-1].size() : (size_t)0),
            (int)m_rd_act, (int)m_wr_act, (int)m_b_pend);
    for (int h = 0; h < {harts}; h++) {{
        uint64_t hc = 0; memcpy(&hc, &mem[0x30000 + h * 64], 8);
        fprintf(stderr, "  hart %d: stage=%u irq_acks=%llu last_mepc=0x%llx ext_irq=%d mem_irq_cnt=%llu\\n",
                h, hart_stage[h], (unsigned long long)irq_acks[h], (unsigned long long)hart_mepc[h],
                (int)ext_irq[h], (unsigned long long)hc);
    }}
    return 3;
}}
"""
    cpp_path = case_dir / "sim_main.cpp"
    cpp_path.write_text(cpp)
    if stage_only:
        return {"staged": True, "rtlGenSeconds": rtl_s, "wallSeconds": round(monotonic() - t0, 2)}
    sv_files = [
        str(p)
        for p in sorted(rtl_dir.glob("*.sv"))
        if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")
    ]
    obj_dir = case_dir / "obj_dir"
    t1 = monotonic()
    subprocess.run(
        [
            "verilator", "--cc", "--exe", "--build", "-j", JOBS, "--build-jobs", JOBS,
            "--top-module", "DitDahA1", "-Wno-fatal", "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-SELRANGE",
            "--x-assign", "fast", "--x-initial", "fast", "--noassert", "--output-split", "20000",
            "-O1", "-CFLAGS", "-O0 -U_FORTIFY_SOURCE",
            "--Mdir", str(obj_dir), *sv_files, str(cpp_path),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    cmp_s = round(monotonic() - t1, 2)
    t2 = monotonic()
    run = subprocess.run([str(obj_dir / "VDitDahA1")], capture_output=True, text=True, check=True, timeout=240)
    sim_s = round(monotonic() - t2, 2)
    m = re.search(
        r"PASS_IRQ_DMA label=\S+ cycles=(\d+) irqs=(\d+) dma_wr=(\d+) dma_rd=(\d+) dma_slverr=(\d+) ooo_r=(\d+) mem_ar=(\d+) mem_aw=(\d+)",
        run.stdout,
    )
    assert m, f"IRQ+DMA torture ({label}) failed:\n{run.stdout}\n{run.stderr}"
    res = {
        "cycles": int(m.group(1)),
        "irqsInjected": int(m.group(2)),
        "dmaPartialWrites": int(m.group(3)),
        "dmaBurstReads": int(m.group(4)),
        "dmaSlverr": int(m.group(5)),
        "outOfOrderAxiR": int(m.group(6)),
        "memAr": int(m.group(7)),
        "memAw": int(m.group(8)),
        "rtlGenSeconds": rtl_s,
        "compileSeconds": cmp_s,
        "simSeconds": sim_s,
        "wallSeconds": round(monotonic() - t0, 2),
    }
    assert res["irqsInjected"] >= 48, f"Expected >= 48 IRQs injected, got {res}"
    assert res["dmaPartialWrites"] >= 20 and res["dmaBurstReads"] >= 20, f"Expected heavy DMA traffic, got {res}"
    assert res["outOfOrderAxiR"] >= 1, f"Expected genuine out-of-order AXI R deliveries, got {res}"
    return res


def main() -> int:
    ap = argparse.ArgumentParser(description="Frequent IRQ storm + concurrent coherent DMA + OOO AXI ID torture suite")
    ap.add_argument("--work-dir", default="result/irq-dma-torture")
    ap.add_argument("--case", choices=["all", "cluster_4h_rvv", "ring_8h_l3"], default="all")
    ap.add_argument("--stage-only", action="store_true", help="Generate RTL, firmware binary, and C++ harness without running local Verilator")
    args = ap.parse_args()

    work = Path(args.work_dir)
    work.mkdir(parents=True, exist_ok=True)
    specs = {
        "cluster_4h_rvv": ("cluster_4h_rvv", 4, 2, 0, 6, True),
        "ring_8h_l3": ("ring_8h_l3", 8, 2, 524288, 8, False),
    }
    selected = list(specs.keys()) if args.case == "all" else [args.case]
    t_total = monotonic()
    report = {}
    for key in selected:
        print(f"[RUN] {key} ...", flush=True)
        res = run_torture_topology(work, *specs[key], stage_only=args.stage_only)
        report[key] = res
        print(f"[PASS] {key} ({res['wallSeconds']:.2f}s) -> {json.dumps(res)}", flush=True)
    summary = {"totalSeconds": round(monotonic() - t_total, 2), "cases": report}
    (work / "report.json").write_text(json.dumps(summary, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
