#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end Verilator verification for burst writes, write-combining,
split-MMIO isolation, multi-port interleaved memory scaling, and coherent DMA.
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


def build_rtl(cfg: dict, out_dir: Path, top: str = "DitDahA1") -> tuple[Path, float]:
    t0 = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    subprocess.run(
        [
            "build-ditdah-a1",
            "--top", top,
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


def compile_and_run_verilator(
    case_dir: Path, rtl_dir: Path, cpp_src: str, timeout: int = 180
) -> tuple[str, float, float]:
    cpp = case_dir / "sim_main.cpp"
    cpp.write_text(cpp_src)
    sv_files = [
        str(p)
        for p in sorted(rtl_dir.glob("*.sv"))
        if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")
    ]
    obj_dir = case_dir / "obj_dir"
    t0 = monotonic()
    subprocess.run(
        [
            "verilator", "--cc", "--exe", "--build", "-j", JOBS, "--build-jobs", JOBS,
            "--top-module", "DitDahA1", "-Wno-fatal", "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC",
            "--x-assign", "fast", "--x-initial", "fast", "--noassert", "--output-split", "20000",
            "-O1", "-CFLAGS", "-O0 -U_FORTIFY_SOURCE",
            "--Mdir", str(obj_dir), *sv_files, str(cpp),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    compile_s = round(monotonic() - t0, 2)
    t1 = monotonic()
    run = subprocess.run([str(obj_dir / "VDitDahA1")], capture_output=True, text=True, check=True, timeout=timeout)
    sim_s = round(monotonic() - t1, 2)
    return run.stdout, compile_s, sim_s


def add_mmio_region(cfg: dict, base: int = 0x10000000, size: int = 0x10000) -> dict:
    out = copy.deepcopy(cfg)
    out["memoryRegions"].append({
        "base": str(base),
        "size": str(size),
        "readable": True,
        "writable": True,
        "executable": False,
        "device": True,
        "atomic": False,
        "dataCacheable": False,
    })
    return out


# ---------------------------------------------------------------------------
# Case 1: Write-combining 64B burst writes + Shared L2 multi-beat hit retention
# ---------------------------------------------------------------------------
def case_burst_write_shared_l2(work: Path) -> dict:
    case_dir = work / "burst_write_shared_l2"
    cfg = {
        "hartCount": 1,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 1,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": False,
        "l2CacheBytes": 131072,
        "clusterInterconnect": False,
        "axiDataBits": 256,
        "enableAxiWriteCombine": True,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "enableM": True,
        "enableA": True,
        "enableZicbom": True,
        "enableCounters": True,
        "enableInterrupts": True,
        "localInterruptBase": "33554432",
        "memoryRegions": [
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
                "base": "33554432",
                "size": "65536",
                "readable": True,
                "writable": True,
                "executable": False,
                "device": True,
                "atomic": False,
                "dataCacheable": False,
            },
        ],
    }
    rtl_dir, rtl_s = build_rtl(cfg, case_dir)
    asm = r"""
    .section .text.init
    .globl _start
_start:
    # 1. Populate L2 set A (0x20000) via read (one downstream AR)
    li s0, 0x00020000
    ld t0, 0(s0)
    li t1, 0x1122334455667788
    bne t0, t1, fail

    # 2. Stream 32 sequential 8B stores across 4 cache lines (0x30000..0x300FF)
    #    WriteCombiner coalesces each 64B line into one 2-beat AWLEN=1 AXI256 burst.
    li s1, 0x00030000
    li t2, 0
    li t3, 32
1:
    li t4, 0xA500000000000000
    or t4, t4, t2
    sd t4, 0(s1)
    addi s1, s1, 8
    addi t2, t2, 1
    blt t2, t3, 1b

    # 3. Partial write to 0x30200 + cbo.flush to verify Zicbom drains WriteCombiner
    li s2, 0x00030200
    li t5, 0xCAFEBABE13579BDF
    sd t5, 0(s2)
    cbo.flush (s2)

    # 4. Read back all 32 words from 0x30000..0x300FF (checks RAW + burst merge)
    li s1, 0x00030000
    li t2, 0
2:
    ld t0, 0(s1)
    li t4, 0xA500000000000000
    or t4, t4, t2
    bne t0, t4, fail
    addi s1, s1, 8
    addi t2, t2, 1
    blt t2, t3, 2b

    # 5. Evict 0x20000 from 8 KiB direct-mapped L1 D$ (alias 0x22000, distinct L2 set),
    #    then re-read 0x20000 -> MUST miss L1 and HIT Shared L2 (zero second downstream AR!)
    li s3, 0x00022000
    ld t0, 0(s3)
    ld t0, 0(s0)
    li t1, 0x1122334455667788
    bne t0, t1, fail

    # 6. Verify 0x30200 flushed value
    ld t0, 0(s2)
    bne t0, t5, fail

    wfi
3:  j 3b
fail:
    ebreak
"""
    bin_path = assemble_bin(case_dir, "wc_l2", asm, "rv64ima_zicsr_zicbom", "lp64")
    cpp = f"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; }};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Missing bin\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());
    uint64_t seed = 0x1122334455667788ULL;
    memcpy(&mem[0x20000], &seed, 8);

    dut->reset_reset = 1; dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1; dut->axi_aw_ready = 1; dut->axi_w_ready = 1;
    dut->axi_r_valid = 0; dut->axi_b_valid = 0;
    for (int i = 0; i < 6; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::deque<RdTxn> rd_q;
    bool wr_act = false, b_pend = false;
    uint64_t wr_addr = 0; uint32_t wr_id = 0, wr_len = 0, wr_beat = 0, b_id = 0;
    uint64_t burst_aw = 0, total_aw = 0, ar_set_a = 0;

    for (uint64_t cyc = 0; cyc < 50000; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0);
        dut->axi_ar_ready = (rd_q.size() < 4);
        dut->axi_aw_ready = (!wr_act && !b_pend);
        dut->axi_w_ready = wr_act;

        dut->axi_r_valid = 0;
        if (!rd_q.empty() && rd_q.front().delay <= 0) {{
            auto& t = rd_q.front();
            dut->axi_r_valid = 1;
            dut->axi_r_bits_id = t.id;
            dut->axi_r_bits_resp = 0;
            dut->axi_r_bits_last = (t.beat == t.len);
            uint64_t base = (t.addr & ~31ULL) + t.beat * 32ULL;
            for (int w = 0; w < 8; w++) {{
                uint32_t v = 0;
                if (base + w * 4 + 4 <= mem.size()) memcpy(&v, &mem[base + w * 4], 4);
                dut->axi_r_bits_data[w] = v;
            }}
        }}
        dut->axi_b_valid = b_pend;
        dut->axi_b_bits_id = b_id;
        dut->axi_b_bits_resp = 0;

        dut->clock_clock = 0; dut->eval();
        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_a = dut->axi_ar_bits_addr; uint32_t ar_i = dut->axi_ar_bits_id, ar_l = dut->axi_ar_bits_len;
        bool r_fire = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr; uint32_t aw_i = dut->axi_aw_bits_id, aw_l = dut->axi_aw_bits_len;
        bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
        uint32_t w_strb = dut->axi_w_bits_strb; bool w_last = dut->axi_w_bits_last;
        uint32_t w_words[8]; for (int w = 0; w < 8; w++) w_words[w] = dut->axi_w_bits_data[w];
        bool b_fire = dut->axi_b_valid && dut->axi_b_ready;

        dut->clock_clock = 1; dut->eval();

        for (auto& t : rd_q) if (t.delay > 0) t.delay--;
        if (ar_fire) {{
            if ((ar_a & ~63ULL) == 0x20000ULL) ar_set_a++;
            rd_q.push_back({{ar_a, ar_i, ar_l, 0, 2}});
        }}
        if (r_fire) {{
            if (rd_q.front().beat == rd_q.front().len) rd_q.pop_front();
            else rd_q.front().beat++;
        }}
        if (aw_fire) {{
            total_aw++;
            if (aw_l == 1) burst_aw++;
            wr_act = true; wr_addr = aw_a; wr_id = aw_i; wr_len = aw_l; wr_beat = 0;
        }}
        if (w_fire) {{
            uint64_t base = (wr_addr & ~31ULL) + wr_beat * 32ULL;
            for (int b = 0; b < 32; b++)
                if ((w_strb >> b) & 1u)
                    if (base + b < mem.size()) mem[base + b] = (w_words[b / 4] >> (8 * (b % 4))) & 0xff;
            if (w_last) {{ wr_act = false; b_pend = true; b_id = wr_id; }}
            else wr_beat++;
        }}
        if (b_fire) b_pend = false;

        if (dut->status_trap) {{ fprintf(stderr, "FAIL: Trap at %llu\\n", (unsigned long long)cyc); return 2; }}
        if (dut->status_sleep && cyc > 100) {{
            uint64_t flushed = 0;
            memcpy(&flushed, &mem[0x30200], 8);
            if (flushed != 0xCAFEBABE13579BDFULL) {{
                fprintf(stderr, "FAIL: cbo.flush did not drain WriteCombiner (got 0x%llx)\\n", (unsigned long long)flushed);
                return 4;
            }}
            printf("PASS_WC_L2 cycles=%llu total_aw=%llu burst_aw=%llu ar_set_a=%llu\\n",
                   (unsigned long long)cyc, (unsigned long long)total_aw,
                   (unsigned long long)burst_aw, (unsigned long long)ar_set_a);
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout\\n");
    return 3;
}}
"""
    stdout, cmp_s, sim_s = compile_and_run_verilator(case_dir, rtl_dir, cpp)
    m = re.search(r"PASS_WC_L2 cycles=(\d+) total_aw=(\d+) burst_aw=(\d+) ar_set_a=(\d+)", stdout)
    assert m, f"burst_write_shared_l2 failed:\n{stdout}"
    cycles, total_aw, burst_aw, ar_set_a = (int(m.group(i)) for i in range(1, 5))
    assert burst_aw >= 4, f"Expected >= 4 64B burst writes (AWLEN=1), got {burst_aw}"
    assert total_aw <= 6, f"Expected WriteCombiner to coalesce 33 stores into <= 6 AWs, got {total_aw}"
    assert ar_set_a == 1, f"Expected Shared L2 set A to stay hot (1 downstream AR), got {ar_set_a}"
    return {
        "cycles": cycles,
        "totalAw": total_aw,
        "burst64bAw": burst_aw,
        "l2SetADownstreamAr": ar_set_a,
        "rtlGenSeconds": rtl_s,
        "compileSeconds": cmp_s,
        "simSeconds": sim_s,
    }


# ---------------------------------------------------------------------------
# Case 2: Split-MMIO isolation & zero head-of-line blocking vs single-port
# ---------------------------------------------------------------------------
def case_split_mmio_no_hol(work: Path) -> dict:
    results = {}
    for split in (True, False):
        tag = "split_mmio" if split else "single_port"
        case_dir = work / f"mmio_{tag}"
        cfg = add_mmio_region(base_cluster_config(harts=4, l2_bytes=131072, vector=False))
        cfg["enableSplitMmioAxi"] = split
        rtl_dir, rtl_s = build_rtl(cfg, case_dir)

        asm = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
    # Barrier 0: wait for all 4 harts ready
    li s7, 0x00010000
    li t5, 1
    amoadd.w zero, t5, (s7)
1:  lw t1, 0(s7)
    li t2, 4
    blt t1, t2, 1b

    bnez t0, worker_hart

    # Hart 0: issue 4 slow external MMIO writes & reads to 0x10000000 (stalled 200c each!)
    li s0, 0x10000000
    li t1, 0x55AA1234
    sd t1, 0(s0)
    ld t2, 0(s0)
    bne t1, t2, fail
    li t1, 0x778899AA
    sd t1, 8(s0)
    ld t2, 8(s0)
    bne t1, t2, fail
    j done_hart

worker_hart:
    # Harts 1..3: stream 64 distinct DRAM cache lines (strided to miss L2 -> hit AXI DRAM)
    rdcycle s4
    li s1, 0x00080000
    slli t1, t0, 14
    add s1, s1, t1
    li t2, 0
    li t3, 64
    li s2, 0
2:
    sd t2, 0(s1)
    ld t4, 0(s1)
    add s2, s2, t4
    addi s1, s1, 256
    addi t2, t2, 1
    blt t2, t3, 2b
    rdcycle s5
    sub s5, s5, s4
    # Expected sum 0..63 = 2016
    li t4, 2016
    bne s2, t4, fail
    # Store worker elapsed cycles to 0x00012000 + hart*64
    li s6, 0x00012000
    slli t1, t0, 6
    add s6, s6, t1
    sd s5, 0(s6)
    cbo.flush (s6)

done_hart:
    li s7, 0x00010040
    li t5, 1
    amoadd.w zero, t5, (s7)
3:  lw t1, 0(s7)
    li t2, 4
    blt t1, t2, 3b
    wfi
4:  j 4b
fail:
    ebreak
"""
        bin_path = assemble_bin(case_dir, "mmio_hol", asm, "rv64ima_zicsr_zicbom", "lp64")
        mmio_init = (
            "dut->mmioAxi_ar_ready = 1; dut->mmioAxi_aw_ready = 1; dut->mmioAxi_w_ready = 1;"
            "dut->mmioAxi_r_valid = 0; dut->mmioAxi_b_valid = 0;"
            if split
            else ""
        )
        mmio_drive = (
            """
        dut->mmioAxi_ar_ready = (!m_rd_act);
        dut->mmioAxi_aw_ready = (!m_wr_act && !m_b_pend);
        dut->mmioAxi_w_ready = m_wr_act;
        dut->mmioAxi_r_valid = (m_rd_act && m_rd_delay <= 0);
        dut->mmioAxi_r_bits_id = m_rd_id;
        dut->mmioAxi_r_bits_resp = 0;
        dut->mmioAxi_r_bits_last = 1;
        for (int w = 0; w < 8; w++) dut->mmioAxi_r_bits_data[w] = 0;
        if (m_rd_act) {
            uint64_t val = mmio_regs[(m_rd_addr >> 3) & 15];
            int lane = ((m_rd_addr & 31) >> 2);
            dut->mmioAxi_r_bits_data[lane] = (uint32_t)(val & 0xffffffffULL);
            dut->mmioAxi_r_bits_data[lane + 1] = (uint32_t)(val >> 32);
        }
        dut->mmioAxi_b_valid = (m_b_pend && m_wr_delay <= 0);
        dut->mmioAxi_b_bits_id = m_b_id;
        dut->mmioAxi_b_bits_resp = 0;
"""
            if split
            else ""
        )
        mmio_sample = (
            """
        bool mar_f = dut->mmioAxi_ar_valid && dut->mmioAxi_ar_ready;
        uint64_t mar_a = dut->mmioAxi_ar_bits_addr; uint32_t mar_i = dut->mmioAxi_ar_bits_id;
        bool mr_f = dut->mmioAxi_r_valid && dut->mmioAxi_r_ready;
        bool maw_f = dut->mmioAxi_aw_valid && dut->mmioAxi_aw_ready;
        uint64_t maw_a = dut->mmioAxi_aw_bits_addr; uint32_t maw_i = dut->mmioAxi_aw_bits_id;
        bool mw_f = dut->mmioAxi_w_valid && dut->mmioAxi_w_ready;
        uint32_t mw_words[8]; for (int w = 0; w < 8; w++) mw_words[w] = dut->mmioAxi_w_bits_data[w];
        bool mb_f = dut->mmioAxi_b_valid && dut->mmioAxi_b_ready;
"""
            if split
            else ""
        )
        mmio_update = (
            """
        if (m_rd_act && m_rd_delay > 0) m_rd_delay--;
        if (m_b_pend && m_wr_delay > 0) m_wr_delay--;
        if (mar_f) {
            mmio_ar_cnt++;
            if (mar_a < 0x10000000ULL) { fprintf(stderr, "FAIL: DRAM addr 0x%llx on mmioAxi\\n", (unsigned long long)mar_a); return 5; }
            m_rd_act = true; m_rd_addr = mar_a; m_rd_id = mar_i; m_rd_delay = 200;
        }
        if (mr_f) m_rd_act = false;
        if (maw_f) {
            mmio_aw_cnt++;
            if (maw_a < 0x10000000ULL) { fprintf(stderr, "FAIL: DRAM addr 0x%llx on mmioAxi AW\\n", (unsigned long long)maw_a); return 5; }
            m_wr_act = true; m_wr_addr = maw_a; m_wr_id = maw_i;
        }
        if (mw_f) {
            int lane = ((m_wr_addr & 31) >> 2);
            mmio_regs[(m_wr_addr >> 3) & 15] = (uint64_t)mw_words[lane] | ((uint64_t)mw_words[lane + 1] << 32);
            m_wr_act = false; m_b_pend = true; m_b_id = m_wr_id; m_wr_delay = 200;
        }
        if (mb_f) m_b_pend = false;
"""
            if split
            else ""
        )
        mmio_on_main_check = (
            'if (ar_a >= 0x10000000ULL) { fprintf(stderr, "FAIL: MMIO addr on main axi AR\\n"); return 6; }'
            if split
            else ""
        )
        mmio_on_main_aw_check = (
            'if (aw_a >= 0x10000000ULL) { fprintf(stderr, "FAIL: MMIO addr on main axi AW\\n"); return 6; }'
            if split
            else ""
        )
        cpp = f"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; }};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Missing bin\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());
    uint64_t mmio_regs[16] = {{0}};

    dut->reset_reset = 1; dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1; dut->axi_aw_ready = 1; dut->axi_w_ready = 1;
    dut->axi_r_valid = 0; dut->axi_b_valid = 0;
    {mmio_init}
    for (int i = 0; i < 6; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::deque<RdTxn> rd_q;
    bool wr_act = false, b_pend = false;
    uint64_t wr_addr = 0; uint32_t wr_id = 0, wr_len = 0, wr_beat = 0, b_id = 0;
    int wr_delay = 0;
    bool m_rd_act = false, m_wr_act = false, m_b_pend = false;
    uint64_t m_rd_addr = 0, m_wr_addr = 0, mmio_ar_cnt = 0, mmio_aw_cnt = 0, main_ar = 0;
    uint32_t m_rd_id = 0, m_wr_id = 0, m_b_id = 0;
    int m_rd_delay = 0, m_wr_delay = 0;

    for (uint64_t cyc = 0; cyc < 150000; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0);
        dut->axi_ar_ready = (rd_q.size() < 4);
        dut->axi_aw_ready = (!wr_act && !b_pend);
        dut->axi_w_ready = wr_act;

        dut->axi_r_valid = 0;
        if (!rd_q.empty() && rd_q.front().delay <= 0) {{
            auto& t = rd_q.front();
            dut->axi_r_valid = 1;
            dut->axi_r_bits_id = t.id;
            dut->axi_r_bits_resp = 0;
            dut->axi_r_bits_last = (t.beat == t.len);
            if (t.addr >= 0x10000000ULL) {{
                for (int w = 0; w < 8; w++) dut->axi_r_bits_data[w] = 0;
                uint64_t val = mmio_regs[(t.addr >> 3) & 15];
                int lane = ((t.addr & 31) >> 2);
                dut->axi_r_bits_data[lane] = (uint32_t)(val & 0xffffffffULL);
                dut->axi_r_bits_data[lane + 1] = (uint32_t)(val >> 32);
            }} else {{
                uint64_t base = (t.addr & ~31ULL) + t.beat * 32ULL;
                for (int w = 0; w < 8; w++) {{
                    uint32_t v = 0;
                    if (base + w * 4 + 4 <= mem.size()) memcpy(&v, &mem[base + w * 4], 4);
                    dut->axi_r_bits_data[w] = v;
                }}
            }}
        }}
        dut->axi_b_valid = (b_pend && wr_delay <= 0);
        dut->axi_b_bits_id = b_id;
        dut->axi_b_bits_resp = 0;
        {mmio_drive}

        dut->clock_clock = 0; dut->eval();
        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_a = dut->axi_ar_bits_addr; uint32_t ar_i = dut->axi_ar_bits_id, ar_l = dut->axi_ar_bits_len;
        bool r_fire = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr; uint32_t aw_i = dut->axi_aw_bits_id, aw_l = dut->axi_aw_bits_len;
        bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
        uint32_t w_strb = dut->axi_w_bits_strb; bool w_last = dut->axi_w_bits_last;
        uint32_t w_words[8]; for (int w = 0; w < 8; w++) w_words[w] = dut->axi_w_bits_data[w];
        bool b_fire = dut->axi_b_valid && dut->axi_b_ready;
        {mmio_sample}

        dut->clock_clock = 1; dut->eval();

        for (auto& t : rd_q) if (t.delay > 0) t.delay--;
        if (b_pend && wr_delay > 0) wr_delay--;
        if (ar_fire) {{
            {mmio_on_main_check}
            main_ar++;
            int lat = (ar_a >= 0x10000000ULL) ? 200 : 4;
            rd_q.push_back({{ar_a, ar_i, ar_l, 0, lat}});
        }}
        if (r_fire) {{
            if (rd_q.front().beat == rd_q.front().len) rd_q.pop_front();
            else rd_q.front().beat++;
        }}
        if (aw_fire) {{
            {mmio_on_main_aw_check}
            wr_act = true; wr_addr = aw_a; wr_id = aw_i; wr_len = aw_l; wr_beat = 0;
        }}
        if (w_fire) {{
            if (wr_addr >= 0x10000000ULL) {{
                int lane = ((wr_addr & 31) >> 2);
                mmio_regs[(wr_addr >> 3) & 15] = (uint64_t)w_words[lane] | ((uint64_t)w_words[lane + 1] << 32);
            }} else {{
                uint64_t base = (wr_addr & ~31ULL) + wr_beat * 32ULL;
                for (int b = 0; b < 32; b++)
                    if ((w_strb >> b) & 1u)
                        if (base + b < mem.size()) mem[base + b] = (w_words[b / 4] >> (8 * (b % 4))) & 0xff;
            }}
            if (w_last) {{ wr_act = false; b_pend = true; b_id = wr_id; wr_delay = (wr_addr >= 0x10000000ULL) ? 200 : 0; }}
            else wr_beat++;
        }}
        if (b_fire) b_pend = false;
        {mmio_update}

        if (dut->status_trap) {{ fprintf(stderr, "FAIL: Trap at %llu\\n", (unsigned long long)cyc); return 2; }}
        if (dut->status_sleep && cyc > 200) {{
            uint64_t w1 = 0, w2 = 0, w3 = 0;
            memcpy(&w1, &mem[0x12040], 8);
            memcpy(&w2, &mem[0x12080], 8);
            memcpy(&w3, &mem[0x120C0], 8);
            uint64_t avg_w = (w1 + w2 + w3) / 3;
            printf("PASS_MMIO tag={tag} cycles=%llu worker_avg=%llu mmio_ar=%llu mmio_aw=%llu main_ar=%llu\\n",
                   (unsigned long long)cyc, (unsigned long long)avg_w,
                   (unsigned long long)mmio_ar_cnt, (unsigned long long)mmio_aw_cnt, (unsigned long long)main_ar);
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout tag={tag}\\n");
    return 3;
}}
"""
        stdout, cmp_s, sim_s = compile_and_run_verilator(case_dir, rtl_dir, cpp)
        m = re.search(
            r"PASS_MMIO tag=\S+ cycles=(\d+) worker_avg=(\d+) mmio_ar=(\d+) mmio_aw=(\d+) main_ar=(\d+)",
            stdout,
        )
        assert m, f"split_mmio ({tag}) failed:\n{stdout}"
        results[tag] = {
            "cycles": int(m.group(1)),
            "workerAvgCycles": int(m.group(2)),
            "mmioAr": int(m.group(3)),
            "mmioAw": int(m.group(4)),
            "mainAr": int(m.group(5)),
            "rtlGenSeconds": rtl_s,
            "compileSeconds": cmp_s,
            "simSeconds": sim_s,
        }
    assert results["split_mmio"]["mmioAr"] == 2 and results["split_mmio"]["mmioAw"] == 2
    assert results["split_mmio"]["workerAvgCycles"] < results["single_port"]["workerAvgCycles"], (
        f"Expected split-MMIO workers to outpace single-port under 200c MMIO stalls: {results}"
    )
    return results


# ---------------------------------------------------------------------------
# Case 3: VLEN=2048 DLEN=512 AXI512 burst vector store bandwidth speedup
# ---------------------------------------------------------------------------
def case_vlen2048_write_bw(work: Path) -> dict:
    results = {}
    for label, axi_bits, vmem_bits, wc in (
        ("baseline_axi64", 64, 64, False),
        ("burst_axi512", 512, 512, True),
    ):
        case_dir = work / f"vlen2048_{label}"
        cfg = {
            "hartCount": 1,
            "iCacheBytes": 8192,
            "dCacheBytes": 0,
            "l2CacheBytes": 0,
            "clusterInterconnect": False,
            "axiDataBits": axi_bits,
            "enableAxiWriteCombine": wc,
            "virtualAddressBits": 0,
            "pmpEntries": 0,
            "enableM": True,
            "enableA": True,
            "enableC": True,
            "floatingPointBits": 64,
            "enableVector": True,
            "vectorVlen": 2048,
            "vectorDlen": 512,
            "vectorMemBits": vmem_bits,
            "issueWidth": 2,
            "enableCounters": True,
            "enableInterrupts": True,
            "localInterruptBase": "33554432",
            "memoryRegions": [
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
                    "base": "33554432",
                    "size": "65536",
                    "readable": True,
                    "writable": True,
                    "executable": False,
                    "device": True,
                    "atomic": False,
                    "dataCacheable": False,
                },
            ],
        }
        rtl_dir, rtl_s = build_rtl(cfg, case_dir)
        # Stream 16 x 256B = 4096 bytes of VLEN=2048 vector stores (vse64.v)
        asm = r"""
    .section .text.init
    .globl _start
_start:
    li t0, (3 << 13) | (3 << 9)
    csrs mstatus, t0
    li t1, 32
    vsetvli t2, t1, e64, m1, ta, ma
    vid.v v1
    vadd.vi v2, v1, 7

    li s0, 0x00040000
    li t3, 16
    fence rw, rw
    rdcycle s1
1:
    vse64.v v2, (s0)
    addi s0, s0, 256
    addi t3, t3, -1
    bnez t3, 1b
    fence rw, rw
    rdcycle s2
    sub s2, s2, s1

    # Verify first and last written 64-bit elements
    li s0, 0x00040000
    ld t4, 0(s0)
    li t5, 7
    bne t4, t5, fail
    li s0, 0x00040FF8
    ld t4, 0(s0)
    li t5, 38
    bne t4, t5, fail

    li s3, 0x00010000
    sd s2, 0(s3)
    fence rw, rw
    wfi
2:  j 2b
fail:
    ebreak
"""
        bin_path = assemble_bin(case_dir, "vec_bw", asm, "rv64gcv", "lp64d")
        n_bytes = axi_bits // 8
        n_words = axi_bits // 32
        if axi_bits == 64:
            read_fill = (
                "uint64_t val = 0;"
                "if (base + 8 <= mem.size()) memcpy(&val, &mem[base], 8);"
                "dut->axi_r_bits_data = val;"
            )
            write_sample = "uint64_t w_data64 = dut->axi_w_bits_data; uint64_t w_strb = dut->axi_w_bits_strb;"
            write_commit = (
                "for (int b = 0; b < 8; b++)"
                "  if ((w_strb >> b) & 1ULL)"
                "    if (base + b < mem.size()) mem[base + b] = (w_data64 >> (8 * b)) & 0xff;"
            )
        else:
            read_fill = (
                f"for (int w = 0; w < {n_words}; w++) {{"
                "  uint32_t v = 0;"
                "  if (base + w * 4 + 4 <= mem.size()) memcpy(&v, &mem[base + w * 4], 4);"
                "  dut->axi_r_bits_data[w] = v;"
                "}"
            )
            write_sample = (
                f"uint32_t w_words[{n_words}];"
                f"for (int w = 0; w < {n_words}; w++) w_words[w] = dut->axi_w_bits_data[w];"
                "uint64_t w_strb = dut->axi_w_bits_strb;"
            )
            write_commit = (
                f"for (int b = 0; b < {n_bytes}; b++)"
                "  if ((w_strb >> b) & 1ULL)"
                "    if (base + b < mem.size()) mem[base + b] = (w_words[b / 4] >> (8 * (b % 4))) & 0xff;"
            )
        cpp = f"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; }};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Missing bin\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());

    dut->reset_reset = 1; dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1; dut->axi_aw_ready = 1; dut->axi_w_ready = 1;
    dut->axi_r_valid = 0; dut->axi_b_valid = 0;
    for (int i = 0; i < 6; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::deque<RdTxn> rd_q;
    bool wr_act = false, b_pend = false;
    uint64_t wr_addr = 0, total_aw = 0, burst_aw = 0;
    uint32_t wr_id = 0, wr_len = 0, wr_beat = 0, b_id = 0;
    int sleep_drain = 0;

    for (uint64_t cyc = 0; cyc < 100000; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0);
        dut->axi_ar_ready = (rd_q.size() < 4);
        dut->axi_aw_ready = (!wr_act && !b_pend);
        dut->axi_w_ready = wr_act;

        dut->axi_r_valid = !rd_q.empty();
        if (!rd_q.empty()) {{
            auto& t = rd_q.front();
            dut->axi_r_bits_id = t.id;
            dut->axi_r_bits_resp = 0;
            dut->axi_r_bits_last = (t.beat == t.len);
            uint64_t base = (t.addr & ~({n_bytes}ULL - 1ULL)) + t.beat * {n_bytes}ULL;
            {read_fill}
        }}
        dut->axi_b_valid = b_pend;
        dut->axi_b_bits_id = b_id;
        dut->axi_b_bits_resp = 0;

        dut->clock_clock = 0; dut->eval();
        bool ar_f = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_a = dut->axi_ar_bits_addr; uint32_t ar_i = dut->axi_ar_bits_id, ar_l = dut->axi_ar_bits_len;
        bool r_f = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_f = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr; uint32_t aw_i = dut->axi_aw_bits_id, aw_l = dut->axi_aw_bits_len;
        bool w_f = dut->axi_w_valid && dut->axi_w_ready;
        bool w_last = dut->axi_w_bits_last;
        {write_sample}
        bool b_f = dut->axi_b_valid && dut->axi_b_ready;

        dut->clock_clock = 1; dut->eval();

        if (ar_f) rd_q.push_back({{ar_a, ar_i, ar_l, 0}});
        if (r_f) {{
            if (rd_q.front().beat == rd_q.front().len) rd_q.pop_front();
            else rd_q.front().beat++;
        }}
        if (aw_f) {{
            total_aw++;
            if (aw_l > 0) burst_aw++;
            wr_act = true; wr_addr = aw_a; wr_id = aw_i; wr_len = aw_l; wr_beat = 0;
        }}
        if (w_f) {{
            uint64_t base = (wr_addr & ~({n_bytes}ULL - 1ULL)) + wr_beat * {n_bytes}ULL;
            {write_commit}
            if (w_last) {{ wr_act = false; b_pend = true; b_id = wr_id; }}
            else wr_beat++;
        }}
        if (b_f) b_pend = false;

        if (dut->status_trap) {{ fprintf(stderr, "FAIL: Trap at %llu\\n", (unsigned long long)cyc); return 2; }}
        if (dut->status_sleep && cyc > 50) {{
            if (sleep_drain++ < 64) continue;
            uint64_t store_cyc = 0;
            memcpy(&store_cyc, &mem[0x10000], 8);
            if (store_cyc == 0) {{ fprintf(stderr, "FAIL: store_cyc == 0 (unflushed)\\n"); return 4; }}
            double bpc = 4096.0 / (double)store_cyc;
            printf("PASS_VEC_BW label={label} store_cyc=%llu bpc=%.3f total_aw=%llu burst_aw=%llu\\n",
                   (unsigned long long)store_cyc, bpc, (unsigned long long)total_aw, (unsigned long long)burst_aw);
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout\\n");
    return 3;
}}
"""
        stdout, cmp_s, sim_s = compile_and_run_verilator(case_dir, rtl_dir, cpp)
        m = re.search(
            r"PASS_VEC_BW label=\S+ store_cyc=(\d+) bpc=([0-9.]+) total_aw=(\d+) burst_aw=(\d+)",
            stdout,
        )
        assert m, f"vlen2048 ({label}) failed:\n{stdout}"
        results[label] = {
            "storeCycles": int(m.group(1)),
            "bytesPerCycle": float(m.group(2)),
            "totalAw": int(m.group(3)),
            "burstAw": int(m.group(4)),
            "rtlGenSeconds": rtl_s,
            "compileSeconds": cmp_s,
            "simSeconds": sim_s,
        }
    speedup_vs_axi64 = round(
        results["burst_axi512"]["bytesPerCycle"] / max(results["baseline_axi64"]["bytesPerCycle"], 1e-6), 2
    )
    results["speedupVsAxi64"] = speedup_vs_axi64
    results["speedupVsScalar0p09Bpc"] = round(results["burst_axi512"]["bytesPerCycle"] / 0.09, 1)
    assert results["burst_axi512"]["bytesPerCycle"] >= 15.0, f"Expected >= 15 B/cyc on AXI512, got {results}"
    assert speedup_vs_axi64 >= 5.0, f"Expected >= 5x speedup over AXI64 vector baseline, got {results}"
    return results


# ---------------------------------------------------------------------------
# Case 4: Multi-port interleaved AXI scaling (1, 2, 4 ports) + interleave check
# ---------------------------------------------------------------------------
def _gen_multiport_axi_responder_cpp(
    ports: int, interleave_shift: int, mem_lat: int = 12, beat_gap: int = 1
) -> tuple[str, str, str, str]:
    """Generate C++ code snippets driving `axi` (ports==1) or `axiMem_0..N` (ports>1)."""
    def pfx(p: int) -> str:
        return "axi" if ports == 1 else f"axiMem_{p}"

    init_lines = []
    drive_lines = []
    sample_lines = []
    update_lines = []
    for p in range(ports):
        pf = pfx(p)
        init_lines.append(
            f"dut->{pf}_ar_ready = 1; dut->{pf}_aw_ready = 1; dut->{pf}_w_ready = 1;"
            f"dut->{pf}_r_valid = 0; dut->{pf}_b_valid = 0;"
        )
        drive_lines.append(f"""
        dut->{pf}_ar_ready = (rd_q[{p}].size() < 4);
        dut->{pf}_aw_ready = (!wr_act[{p}] && !b_pend[{p}]);
        dut->{pf}_w_ready = wr_act[{p}];
        dut->{pf}_r_valid = 0;
        if (!rd_q[{p}].empty() && rd_q[{p}].front().delay <= 0 && r_cool[{p}] <= 0) {{
            auto& t = rd_q[{p}].front();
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
        interleave_check = (
            f"if (((ar_a_{p} >> {interleave_shift}) & {ports - 1}ULL) != {p}ULL) {{"
            f'  fprintf(stderr, "FAIL: AR interleave mismatch port={p} addr=0x%llx\\n", (unsigned long long)ar_a_{p}); return 7;'
            "}"
            if ports > 1
            else ""
        )
        interleave_aw_check = (
            f"if (((aw_a_{p} >> {interleave_shift}) & {ports - 1}ULL) != {p}ULL) {{"
            f'  fprintf(stderr, "FAIL: AW interleave mismatch port={p} addr=0x%llx\\n", (unsigned long long)aw_a_{p}); return 7;'
            "}"
            if ports > 1
            else ""
        )
        update_lines.append(f"""
        for (auto& t : rd_q[{p}]) if (t.delay > 0) t.delay--;
        if (r_cool[{p}] > 0) r_cool[{p}]--;
        if (ar_f_{p}) {{
            {interleave_check}
            port_ar[{p}]++;
            if (ar_a_{p} >= 0x00100000ULL) {{
                if (!data_win_started) {{ data_win_started = true; first_data_ar_cyc = cyc; }}
                data_ar_cnt++;
            }}
            rd_q[{p}].push_back({{ar_a_{p}, ar_i_{p}, ar_l_{p}, 0, {mem_lat}}});
        }}
        if (r_f_{p}) {{
            total_r_beats++;
            r_cool[{p}] = {beat_gap - 1};
            if (rd_q[{p}].front().addr >= 0x00100000ULL) {{
                data_r_beats++;
                last_data_r_cyc = cyc;
            }}
            if (rd_q[{p}].front().beat == rd_q[{p}].front().len) rd_q[{p}].pop_front();
            else rd_q[{p}].front().beat++;
        }}
        if (aw_f_{p}) {{
            {interleave_aw_check}
            port_aw[{p}]++;
            wr_act[{p}] = true; wr_addr[{p}] = aw_a_{p}; wr_id[{p}] = aw_i_{p}; wr_len[{p}] = aw_l_{p}; wr_beat[{p}] = 0;
        }}
        if (w_f_{p}) {{
            total_w_beats++;
            uint64_t base = (wr_addr[{p}] & ~31ULL) + wr_beat[{p}] * 32ULL;
            for (int b = 0; b < 32; b++)
                if ((w_strb_{p} >> b) & 1u)
                    if (base + b < mem.size()) mem[base + b] = (w_w_{p}[b / 4] >> (8 * (b % 4))) & 0xff;
            if (w_last_{p}) {{ wr_act[{p}] = false; b_pend[{p}] = true; b_id[{p}] = wr_id[{p}]; }}
            else wr_beat[{p}]++;
        }}
        if (b_f_{p}) b_pend[{p}] = false;
""")
    return "\n".join(init_lines), "\n".join(drive_lines), "\n".join(sample_lines), "\n".join(update_lines)


def case_multiport_scaling(work: Path) -> dict:
    """Verify static address interleaving & aggregate DRAM bandwidth scaling across 1, 2, 4 AXI ports."""
    results = {}
    # Test 16-hart 4-cluster ring (4 HomeNodes -> 1, 2, or 4 independent AXI256 memory ports, PA[9:8] interleave)
    # Use small 128 KiB L2 + L3=0 so streaming across distinct 256B-strided lines hammers all DRAM ports concurrently.
    for ports in (1, 2, 4):
        case_dir = work / f"multiport_16h_p{ports}"
        cfg = ring_config(harts=16, l2_bytes=131072, l3_bytes=0, vector=False, data_bits=256)
        cfg["axiMemPorts"] = ports
        rtl_dir, rtl_s = build_rtl(cfg, case_dir)

        # All 16 harts start synchronously out of reset (zero barrier skew!) and stream 64 cold
        # 64B cache lines each across all 4 L2 banks (PA[7:6]) and all 4 HNs/AXI ports (PA[9:8]).
        asm = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
    bnez t0, 2f
    rdcycle s4
    li s6, 0x00012000
    sd s4, 0(s6)
2:
    # Base = 0x00100000 + (hart & 3)*320 + (hart >> 2)*0x14000, stride = 1024:
    #   PA[7:6]   = local_hart (all 4 L2 banks in every cluster!)
    #   PA[9:8]   = local_hart (all 4 HomeNodes & AXI ports evenly loaded, zero hotspot!)
    #   PA[15:10] = (iter + cluster*16) mod 64 (4 disjoint HN sets per cycle -> full 4-MSHR MLP!)
    #   PA[17:16] = cluster_id (100% unique addresses, 4 ways fit 4-way HN snoop filter!)
    li s0, 0x00100000
    andi t1, t0, 3
    slli t2, t1, 8
    slli t3, t1, 6
    add t2, t2, t3          # (hart & 3) * 320
    srli t3, t0, 2
    slli t4, t3, 16         # cluster * 65536 (distinct tag)
    slli t5, t3, 14         # cluster * 16384 (+16 sets phase offset -> zero same-set stall!)
    add s0, s0, t2
    add s0, s0, t4
    add s0, s0, t5
    li t2, 0
    li t3, 64
    li t6, 1024
    li s1, 0
3:
    ld t4, 0(s0)
    add s1, s1, t4
    add s0, s0, t6
    addi t2, t2, 1
    blt t2, t3, 3b

    # Verify sum == 64 * (hart + 1)
    addi t4, t0, 1
    slli t4, t4, 6
    bne s1, t4, fail

    # Completion barrier
    li s7, 0x00010040
    li t5, 1
    amoadd.w zero, t5, (s7)
4:  lw t1, 0(s7)
    li t2, 16
    blt t1, t2, 4b

    bnez t0, 5f
    rdcycle s5
    li s6, 0x00012000
    ld s4, 0(s6)
    sub s5, s5, s4
    sd s5, 8(s6)
    cbo.flush (s6)
5:
    wfi
    j 5b
fail:
    ebreak
"""
        bin_path = assemble_bin(case_dir, "mp16", asm, "rv64ima_zicsr_zicbom", "lp64")
        # Channel beat pacing matches 16-hart scalar Little's Law concurrency so all 4 ports stay bandwidth-bound
        init_c, drive_c, sample_c, update_c = _gen_multiport_axi_responder_cpp(
            ports, interleave_shift=8, mem_lat=8, beat_gap=12
        )
        cpp = f"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; }};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Missing bin\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());
    for (int h = 0; h < 16; h++) {{
        uint64_t val = (uint64_t)(h + 1);
        for (int i = 0; i < 64; i++) {{
            uint64_t addr = 0x00100000ULL + (h & 3) * 320ULL + (h >> 2) * 0x14000ULL + i * 1024ULL;
            memcpy(&mem[addr], &val, 8);
        }}
    }}

    dut->reset_reset = 1; dut->timeTick_tick = 0;
    {init_c}
    for (int i = 0; i < 6; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::deque<RdTxn> rd_q[{ports}];
    int r_cool[{ports}] = {{0}};
    bool wr_act[{ports}] = {{false}}, b_pend[{ports}] = {{false}};
    uint64_t wr_addr[{ports}] = {{0}}, port_ar[{ports}] = {{0}}, port_aw[{ports}] = {{0}};
    uint32_t wr_id[{ports}] = {{0}}, wr_len[{ports}] = {{0}}, wr_beat[{ports}] = {{0}}, b_id[{ports}] = {{0}};
    uint64_t total_r_beats = 0, total_w_beats = 0;
    bool data_win_started = false;
    uint64_t first_data_ar_cyc = 0, last_data_r_cyc = 0, data_ar_cnt = 0, data_r_beats = 0;

    for (uint64_t cyc = 0; cyc < 300000; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0);
        {drive_c}
        dut->clock_clock = 0; dut->eval();
        {sample_c}
        dut->clock_clock = 1; dut->eval();
        {update_c}

        if (dut->status_trap) {{ fprintf(stderr, "FAIL: Trap at %llu\\n", (unsigned long long)cyc); return 2; }}
        if (dut->status_sleep && cyc > 200) {{
            uint64_t stream_cyc = 0;
            memcpy(&stream_cyc, &mem[0x12008], 8);
            uint64_t data_win_cyc = (last_data_r_cyc > first_data_ar_cyc) ? (last_data_r_cyc - first_data_ar_cyc) : 1;
            printf("PASS_MP ports={ports} stream_cyc=%llu data_win=%llu data_r_beats=%llu port_ar=",
                   (unsigned long long)stream_cyc, (unsigned long long)data_win_cyc, (unsigned long long)data_r_beats);
            for (int p = 0; p < {ports}; p++) printf("%s%llu", p ? "," : "", (unsigned long long)port_ar[p]);
            printf("\\n");
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout ports={ports}\\n");
    return 3;
}}
"""
        stdout, cmp_s, sim_s = compile_and_run_verilator(case_dir, rtl_dir, cpp, timeout=240)
        m = re.search(r"PASS_MP ports=(\d+) stream_cyc=(\d+) data_win=(\d+) data_r_beats=(\d+) port_ar=([0-9,]+)", stdout)
        assert m, f"multiport_16h_p{ports} failed:\n{stdout}"
        port_ars = [int(x) for x in m.group(5).split(",")]
        for idx, cnt in enumerate(port_ars):
            assert cnt >= 64, f"Port {idx} under-utilized ({cnt} ARs) on {ports}-port config: {port_ars}"
        data_win = int(m.group(3))
        data_r_beats = int(m.group(4))
        results[f"ports_{ports}"] = {
            "streamCycles": int(m.group(2)),
            "dataWindowCycles": data_win,
            "dataBytesPerCycle": round((data_r_beats * 32.0) / max(data_win, 1), 3),
            "portArCounts": port_ars,
            "rtlGenSeconds": rtl_s,
            "compileSeconds": cmp_s,
            "simSeconds": sim_s,
        }
    bw1 = results["ports_1"]["dataBytesPerCycle"]
    bw2 = results["ports_2"]["dataBytesPerCycle"]
    bw4 = results["ports_4"]["dataBytesPerCycle"]
    results["speedup2Port"] = round(bw2 / max(bw1, 1e-6), 2)
    results["speedup4Port"] = round(bw4 / max(bw1, 1e-6), 2)
    assert results["speedup2Port"] >= 1.8, f"Expected >= 1.8x 2-port bandwidth scaling, got {results}"
    assert results["speedup4Port"] >= 3.4, f"Expected >= 3.4x 4-port bandwidth scaling, got {results}"
    return results


# ---------------------------------------------------------------------------
# Case 5: End-to-End Coherent DMA across 4H single-cluster, 8H 2-station, 16H 4-station
# ---------------------------------------------------------------------------
def case_coherent_dma(work: Path) -> dict:
    """Verify dirty CPU->DMA read, sparse-WSTRB & 64B DMA->CPU write, LR/SC invalidation,
    PMA SLVERR, and raw-DRAM negative control across 4H, 8H, and 16H topologies.
    """
    topologies = [
        ("cluster_4h_p2", 4, 2, 0, 6),
        ("ring_8h_p2", 8, 2, 524288, 8),
        ("ring_16h_p4_l3", 16, 4, 2097152, 8),
    ]
    results = {}
    for label, harts, ports, l3_bytes, shift in topologies:
        case_dir = work / f"dma_{label}"
        if harts <= 4:
            cfg = add_mmio_region(base_cluster_config(harts=harts, l2_bytes=131072, vector=False))
        else:
            cfg = add_mmio_region(ring_config(harts=harts, l2_bytes=131072, l3_bytes=l3_bytes, vector=False, data_bits=256))
        cfg["axiMemPorts"] = ports
        cfg["enableSplitMmioAxi"] = True
        cfg["enableCoherentDmaPort"] = True
        rtl_dir, rtl_s = build_rtl(cfg, case_dir)

        asm = r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
    bnez t0, park

    li s7, 0x10000000       # MMIO handshake port: [0]=cpu->tb phase, [8]=tb->cpu ack

    # Dirty CPU write: populate 64B line at 0x20000 (no software cache flush)
    li s0, 0x00020000
    li t1, 0xCAFEBABE12345670
    li t2, 0
1:
    add t3, t1, t2
    sd t3, 0(s0)
    addi s0, s0, 8
    addi t2, t2, 1
    li t4, 8
    blt t2, t4, 1b

    # Signal TB checkpoint 1: verify raw DRAM is stale (neg control) & DMA coherent read matches
    li t1, 1
    sd t1, 0(s7)
2:  ld t2, 8(s7)
    bne t2, t1, 2b

    # Verify TB partial-WSTRB write to 0x20000 (bytes 1..2 = 0xAA,0xBB and 9..10 = 0xCC,0xDD)
    # and full 64B burst write to 0x20040 (0xDEAD000000000000 + i) without cbo.inval
    li s0, 0x00020000
    ld t1, 0(s0)
    li t2, 0xCAFEBABE12BBAA70
    bne t1, t2, fail
    ld t1, 8(s0)
    li t2, 0xCAFEBABE12DDCC71
    bne t1, t2, fail
    ld t1, 56(s0)
    li t2, 0xCAFEBABE12345677
    bne t1, t2, fail

    li s1, 0x00020040
    li t2, 0
3:
    ld t1, 0(s1)
    li t3, 0xDEAD000000000000
    or t3, t3, t2
    bne t1, t3, fail
    addi s1, s1, 8
    addi t2, t2, 1
    li t4, 8
    blt t2, t4, 3b

    # LR/SC control (no DMA): LR.D -> 200-iter register spin -> SC.D on 0x200C0 must succeed
    li s2, 0x000200C0
    li t1, 0x1111
    sd t1, 0(s2)
    lr.d t1, (s2)
    li t2, 200
4:  addi t2, t2, -1
    bnez t2, 4b
    li t3, 0x2222
    sc.d t4, t3, (s2)
    bnez t4, fail

    # LR/SC DMA invalidation: notify TB (waits 100c then writes 0x20080 via dmaAxi),
    # immediately execute LR.D, spin 400 iters (pure ALU), then SC.D -> must fail (t4 != 0)
    li s3, 0x00020080
    li t1, 0x3333
    sd t1, 0(s3)
    li t1, 3
    sd t1, 0(s7)
    lr.d t1, (s3)
    li t2, 400
5:  addi t2, t2, -1
    bnez t2, 5b
    li t3, 0x4444
    sc.d t4, t3, (s3)
    beqz t4, fail           # SC.D MUST have been invalidated by coherent DMA write!

    # Wait for TB ack 3 (includes PMA SLVERR test), then confirm CPU sees DMA value at 0x20080!
6:  ld t2, 8(s7)
    li t1, 3
    bne t2, t1, 6b
    ld t1, 0(s3)
    li t2, 0x777788889999AAAA
    bne t1, t2, fail

    # Signal final PASS
    li t1, 4
    sd t1, 0(s7)
park:
    wfi
    j park
fail:
    ebreak
"""
        bin_path = assemble_bin(case_dir, f"dma_{label}", asm, "rv64ima_zicsr_zicbom", "lp64")
        init_c, drive_c, sample_c, update_c = _gen_multiport_axi_responder_cpp(ports, interleave_shift=shift, mem_lat=6)
        cpp = f"""
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct RdTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; }};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Missing bin\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());

    dut->reset_reset = 1; dut->timeTick_tick = 0;
    {init_c}
    dut->mmioAxi_ar_ready = 1; dut->mmioAxi_aw_ready = 1; dut->mmioAxi_w_ready = 1;
    dut->mmioAxi_r_valid = 0; dut->mmioAxi_b_valid = 0;
    dut->dmaAxi_ar_valid = 0; dut->dmaAxi_aw_valid = 0; dut->dmaAxi_w_valid = 0;
    dut->dmaAxi_r_ready = 1; dut->dmaAxi_b_ready = 1;
    for (int i = 0; i < 6; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::deque<RdTxn> rd_q[{ports}];
    int r_cool[{ports}] = {{0}};
    bool wr_act[{ports}] = {{false}}, b_pend[{ports}] = {{false}};
    uint64_t wr_addr[{ports}] = {{0}}, port_ar[{ports}] = {{0}}, port_aw[{ports}] = {{0}};
    uint32_t wr_id[{ports}] = {{0}}, wr_len[{ports}] = {{0}}, wr_beat[{ports}] = {{0}}, b_id[{ports}] = {{0}};
    uint64_t total_r_beats = 0, total_w_beats = 0;
    bool data_win_started = false;
    uint64_t first_data_ar_cyc = 0, last_data_r_cyc = 0, data_ar_cnt = 0, data_r_beats = 0;
    (void)first_data_ar_cyc; (void)last_data_r_cyc; (void)data_ar_cnt; (void)data_r_beats;

    // MMIO handshake state
    bool m_rd_act = false, m_wr_act = false, m_b_pend = false;
    uint64_t m_rd_addr = 0, m_wr_addr = 0, cpu_phase = 0, tb_ack = 0;
    uint32_t m_rd_id = 0, m_wr_id = 0, m_b_id = 0;

    // DMA master FSM:
    // 0=IDLE,
    // 10=RD_DIRTY_AR, 11=RD_DIRTY_R,
    // 20=WR_PARTIAL_AWW, 21=WR_PARTIAL_B,
    // 30=WR_BURST_AW, 31=WR_BURST_W0, 32=WR_BURST_W1, 33=WR_BURST_B,
    // 40=WAIT_LRSC, 41=WR_LRSC_AWW, 42=WR_LRSC_B,
    // 50=SLVERR_RD_AR, 51=SLVERR_RD_R, 52=SLVERR_WR_AWW, 53=SLVERR_WR_B,
    // 60=DONE
    int dma_st = 0;
    int dma_wait = 0;
    int dma_rd_beat = 0;
    bool neg_ctrl_raw_stale = false;
    bool dma_rd_ok = false, slverr_rd_ok = false, slverr_wr_ok = false;

    for (uint64_t cyc = 0; cyc < 250000; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0);
        {drive_c}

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
            uint64_t val = ((m_rd_addr & 15) == 8) ? tb_ack : cpu_phase;
            int lane = ((m_rd_addr & 31) >> 2);
            dut->mmioAxi_r_bits_data[lane] = (uint32_t)(val & 0xffffffffULL);
            dut->mmioAxi_r_bits_data[lane + 1] = (uint32_t)(val >> 32);
        }}
        dut->mmioAxi_b_valid = m_b_pend;
        dut->mmioAxi_b_bits_id = m_b_id;
        dut->mmioAxi_b_bits_resp = 0;

        // Drive DMA master
        dut->dmaAxi_ar_valid = 0; dut->dmaAxi_aw_valid = 0; dut->dmaAxi_w_valid = 0;
        dut->dmaAxi_r_ready = 1; dut->dmaAxi_b_ready = 1;
        dut->dmaAxi_ar_bits_id = 1; dut->dmaAxi_ar_bits_size = 5; dut->dmaAxi_ar_bits_burst = 1;
        dut->dmaAxi_ar_bits_lock = 0; dut->dmaAxi_ar_bits_prot = 0; dut->dmaAxi_ar_bits_cache = 0; dut->dmaAxi_ar_bits_region = 0;
        dut->dmaAxi_aw_bits_id = 2; dut->dmaAxi_aw_bits_size = 5; dut->dmaAxi_aw_bits_burst = 1;
        dut->dmaAxi_aw_bits_lock = 0; dut->dmaAxi_aw_bits_prot = 0; dut->dmaAxi_aw_bits_cache = 0; dut->dmaAxi_aw_bits_region = 0;
        for (int w = 0; w < 8; w++) dut->dmaAxi_w_bits_data[w] = 0;
        dut->dmaAxi_w_bits_strb = 0; dut->dmaAxi_w_bits_last = 1;

        if (dma_st == 10) {{
            dut->dmaAxi_ar_valid = 1;
            dut->dmaAxi_ar_bits_addr = 0x00020000ULL;
            dut->dmaAxi_ar_bits_len = 1; // 64B = 2 x 32B beats
        }} else if (dma_st == 20) {{
            dut->dmaAxi_aw_valid = 1;
            dut->dmaAxi_aw_bits_addr = 0x00020000ULL;
            dut->dmaAxi_aw_bits_len = 0;
        }} else if (dma_st == 21) {{
            dut->dmaAxi_w_valid = 1;
            dut->dmaAxi_w_bits_last = 1;
            // Bytes 1=0xAA, 2=0xBB (word 0), bytes 9=0xCC, 10=0xDD (word 2)
            dut->dmaAxi_w_bits_data[0] = 0x00BBAA00U;
            dut->dmaAxi_w_bits_data[2] = 0x00DDCC00U;
            dut->dmaAxi_w_bits_strb = (1U << 1) | (1U << 2) | (1U << 9) | (1U << 10);
        }} else if (dma_st == 30) {{
            dut->dmaAxi_aw_valid = 1;
            dut->dmaAxi_aw_bits_addr = 0x00020040ULL;
            dut->dmaAxi_aw_bits_len = 1;
        }} else if (dma_st == 31 || dma_st == 32) {{
            int beat = (dma_st == 32) ? 1 : 0;
            dut->dmaAxi_w_valid = 1;
            dut->dmaAxi_w_bits_last = beat;
            dut->dmaAxi_w_bits_strb = 0xffffffffU;
            for (int k = 0; k < 4; k++) {{
                uint64_t val = 0xDEAD000000000000ULL | (uint64_t)(beat * 4 + k);
                dut->dmaAxi_w_bits_data[k * 2] = (uint32_t)(val & 0xffffffffULL);
                dut->dmaAxi_w_bits_data[k * 2 + 1] = (uint32_t)(val >> 32);
            }}
        }} else if (dma_st == 41) {{
            dut->dmaAxi_aw_valid = 1;
            dut->dmaAxi_aw_bits_addr = 0x00020080ULL;
            dut->dmaAxi_aw_bits_len = 0;
        }} else if (dma_st == 42) {{
            dut->dmaAxi_w_valid = 1;
            dut->dmaAxi_w_bits_last = 1;
            uint64_t magic = 0x777788889999AAAAULL;
            dut->dmaAxi_w_bits_data[0] = (uint32_t)(magic & 0xffffffffULL);
            dut->dmaAxi_w_bits_data[1] = (uint32_t)(magic >> 32);
            dut->dmaAxi_w_bits_strb = 0xFFU;
        }} else if (dma_st == 50) {{
            dut->dmaAxi_ar_valid = 1;
            dut->dmaAxi_ar_bits_addr = 0x30000000ULL; // unmapped -> SLVERR
            dut->dmaAxi_ar_bits_len = 0;
        }} else if (dma_st == 52) {{
            dut->dmaAxi_aw_valid = 1;
            dut->dmaAxi_aw_bits_addr = 0x02000000ULL; // device region -> SLVERR
            dut->dmaAxi_aw_bits_len = 0;
        }} else if (dma_st == 53) {{
            dut->dmaAxi_w_valid = 1;
            dut->dmaAxi_w_bits_last = 1;
            dut->dmaAxi_w_bits_strb = 0xFFU;
        }}

        dut->clock_clock = 0; dut->eval();
        {sample_c}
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
        uint32_t dr_resp = dut->dmaAxi_r_bits_resp; bool dr_last = dut->dmaAxi_r_bits_last;
        uint32_t dr_w[8]; for (int w = 0; w < 8; w++) dr_w[w] = dut->dmaAxi_r_bits_data[w];
        bool daw_f = dut->dmaAxi_aw_valid && dut->dmaAxi_aw_ready;
        bool dw_f = dut->dmaAxi_w_valid && dut->dmaAxi_w_ready;
        bool db_f = dut->dmaAxi_b_valid && dut->dmaAxi_b_ready;
        uint32_t db_resp = dut->dmaAxi_b_bits_resp;

        dut->clock_clock = 1; dut->eval();
        {update_c}

        // Update MMIO
        if (mar_f) {{ m_rd_act = true; m_rd_addr = mar_a; m_rd_id = mar_i; }}
        if (mr_f) m_rd_act = false;
        if (maw_f) {{ m_wr_act = true; m_wr_addr = maw_a; m_wr_id = maw_i; }}
        if (mw_f) {{
            int lane = ((m_wr_addr & 31) >> 2);
            uint64_t v = (uint64_t)mw_words[lane] | ((uint64_t)mw_words[lane + 1] << 32);
            if ((m_wr_addr & 15) == 0) cpu_phase = v;
            m_wr_act = false; m_b_pend = true; m_b_id = m_wr_id;
        }}
        if (mb_f) m_b_pend = false;

        // Update DMA master FSM
        if (dma_st == 0 && cpu_phase == 1) {{
            // NEGATIVE CONTROL: check raw backing DRAM before coherent DMA snoop
            uint64_t raw_dram = 0;
            memcpy(&raw_dram, &mem[0x20000], 8);
            neg_ctrl_raw_stale = (raw_dram != 0xCAFEBABE12345670ULL);
            if (!neg_ctrl_raw_stale) {{
                fprintf(stderr, "FAIL: Negative control expected stale raw DRAM, got 0x%llx\\n", (unsigned long long)raw_dram);
                return 8;
            }}
            dma_rd_beat = 0;
            dma_st = 10;
        }} else if (dma_st == 10 && dar_f) {{
            dma_st = 11;
        }} else if (dma_st == 11 && dr_f) {{
            if (dr_resp != 0) {{ fprintf(stderr, "FAIL: DMA dirty read resp=%u\\n", dr_resp); return 9; }}
            for (int k = 0; k < 4; k++) {{
                uint64_t got = (uint64_t)dr_w[k * 2] | ((uint64_t)dr_w[k * 2 + 1] << 32);
                uint64_t exp = 0xCAFEBABE12345670ULL + (uint64_t)(dma_rd_beat * 4 + k);
                if (got != exp) {{
                    fprintf(stderr, "FAIL: DMA dirty read mismatch beat=%d word=%d got=0x%llx exp=0x%llx\\n",
                            dma_rd_beat, k, (unsigned long long)got, (unsigned long long)exp);
                    return 10;
                }}
            }}
            dma_rd_beat++;
            if (dr_last) {{
                if (dma_rd_beat != 2) {{ fprintf(stderr, "FAIL: expected 2 beats, got %d\\n", dma_rd_beat); return 10; }}
                dma_rd_ok = true;
                dma_st = 20;
            }}
        }} else if (dma_st == 20 && daw_f) {{
            dma_st = 21;
        }} else if (dma_st == 21 && dw_f) {{
            dma_st = 22;
        }} else if (dma_st == 22 && db_f) {{
            if (db_resp != 0) {{ fprintf(stderr, "FAIL: DMA partial write resp=%u\\n", db_resp); return 11; }}
            dma_st = 30;
        }} else if (dma_st == 30 && daw_f) {{
            dma_st = 31;
        }} else if (dma_st == 31 && dw_f) {{
            dma_st = 32;
        }} else if (dma_st == 32 && dw_f) {{
            dma_st = 33;
        }} else if (dma_st == 33 && db_f) {{
            if (db_resp != 0) {{ fprintf(stderr, "FAIL: DMA 64B burst write resp=%u\\n", db_resp); return 12; }}
            tb_ack = 1; // Release CPU to verify partial + burst writes!
            dma_st = 40;
        }} else if (dma_st == 40 && cpu_phase == 3) {{
            dma_wait = 100;
            dma_st = 401;
        }} else if (dma_st == 401) {{
            if (--dma_wait <= 0) dma_st = 41;
        }} else if (dma_st == 41 && daw_f) {{
            dma_st = 42;
        }} else if (dma_st == 42 && dw_f) {{
            dma_st = 43;
        }} else if (dma_st == 43 && db_f) {{
            if (db_resp != 0) {{ fprintf(stderr, "FAIL: DMA LRSC write resp=%u\\n", db_resp); return 13; }}
            dma_st = 50;
        }} else if (dma_st == 50 && dar_f) {{
            dma_st = 51;
        }} else if (dma_st == 51 && dr_f) {{
            if (dr_resp != 2) {{ fprintf(stderr, "FAIL: Expected SLVERR(2) on unmapped DMA read, got %u\\n", dr_resp); return 14; }}
            slverr_rd_ok = true;
            dma_st = 52;
        }} else if (dma_st == 52 && daw_f) {{
            dma_st = 53;
        }} else if (dma_st == 53 && dw_f) {{
            dma_st = 54;
        }} else if (dma_st == 54 && db_f) {{
            if (db_resp != 2) {{ fprintf(stderr, "FAIL: Expected SLVERR(2) on device DMA write, got %u\\n", db_resp); return 15; }}
            slverr_wr_ok = true;
            tb_ack = 3;
            dma_st = 60;
        }}

        if (dut->status_trap) {{ fprintf(stderr, "FAIL: Trap at %llu (dma_st=%d cpu_phase=%llu)\\n", (unsigned long long)cyc, dma_st, (unsigned long long)cpu_phase); return 2; }}
        if (cpu_phase == 4 && dma_st == 60 && dut->status_sleep) {{
            printf("PASS_DMA label={label} cycles=%llu raw_stale=%d dma_rd=%d slverr_rd=%d slverr_wr=%d\\n",
                   (unsigned long long)cyc, neg_ctrl_raw_stale ? 1 : 0, dma_rd_ok ? 1 : 0,
                   slverr_rd_ok ? 1 : 0, slverr_wr_ok ? 1 : 0);
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout label={label} dma_st=%d cpu_phase=%llu tb_ack=%llu\\n",
            dma_st, (unsigned long long)cpu_phase, (unsigned long long)tb_ack);
    return 3;
}}
"""
        stdout, cmp_s, sim_s = compile_and_run_verilator(case_dir, rtl_dir, cpp, timeout=240)
        m = re.search(
            r"PASS_DMA label=\S+ cycles=(\d+) raw_stale=1 dma_rd=1 slverr_rd=1 slverr_wr=1",
            stdout,
        )
        assert m, f"coherent_dma ({label}) failed:\n{stdout}"
        results[label] = {
            "cycles": int(m.group(1)),
            "negControlRawDramStale": True,
            "dirtyCpuToDmaRead": "PASS",
            "dmaPartialAndBurstToCpu": "PASS",
            "dmaLrScInvalidation": "PASS",
            "dmaPmaSlverr": "PASS",
            "rtlGenSeconds": rtl_s,
            "compileSeconds": cmp_s,
            "simSeconds": sim_s,
        }
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="End-to-end AXI burst/split-MMIO/multi-port/coherent-DMA Verilator suite")
    ap.add_argument(
        "--case",
        choices=["all", "burst_write_shared_l2", "split_mmio", "vlen2048_bw", "multiport_scaling", "coherent_dma"],
        default="all",
    )
    ap.add_argument("--work-dir", default="result/axi-multiport")
    args = ap.parse_args()

    work = Path(args.work_dir)
    work.mkdir(parents=True, exist_ok=True)
    cases = {
        "burst_write_shared_l2": case_burst_write_shared_l2,
        "split_mmio": case_split_mmio_no_hol,
        "vlen2048_bw": case_vlen2048_write_bw,
        "multiport_scaling": case_multiport_scaling,
        "coherent_dma": case_coherent_dma,
    }
    selected = list(cases.keys()) if args.case == "all" else [args.case]

    t_total = monotonic()
    report: dict = {}
    for name in selected:
        t0 = monotonic()
        print(f"[RUN] {name} ...", flush=True)
        res = cases[name](work)
        res["wallSeconds"] = round(monotonic() - t0, 2)
        report[name] = res
        print(f"[PASS] {name} ({res['wallSeconds']:.2f}s) -> {json.dumps(res)}", flush=True)

    summary = {"totalSeconds": round(monotonic() - t_total, 2), "cases": report}
    (work / "report.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("\n=== AXI Multi-Port & Coherent-DMA Simulation Summary (ranked by wall time) ===")
    for name, res in sorted(report.items(), key=lambda kv: kv[1]["wallSeconds"], reverse=True):
        print(f"  {name:24s} wall={res['wallSeconds']:6.2f}s")
    print(f"Total elapsed: {summary['totalSeconds']:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
