# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Unified single-config RVA23S64 full-profile integration verification."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import copy
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
from time import monotonic, perf_counter
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dag_runner import worker_limit  # noqa: E402
from simulator_cache import build_timing, compile_sim, copy_file, measure, rtl_dv_sources, rtl_probe_file  # noqa: E402
import vector_diff as vd  # noqa: E402


class _SlotBudget:
    """Bounded worker-slot pool preventing oversubscription across compile and sim tasks."""

    def __init__(self, total: int) -> None:
        self._total = max(1, total)
        self._free = self._total
        self._cond = threading.Condition()

    @contextmanager
    def acquire(self, count: int):
        need = max(1, min(count, self._total))
        with self._cond:
            while self._free < need:
                self._cond.wait()
            self._free -= need
        try:
            yield
        finally:
            with self._cond:
                self._free += need
                self._cond.notify_all()


def _resolve_jobs(requested: int | None) -> int:
    if requested is not None:
        if requested < 1:
            raise ValueError("--jobs must be positive")
        return requested
    env_slots = os.environ.get("DITDAH_PARALLEL_SLOTS")
    if env_slots:
        return max(1, int(env_slots))
    return worker_limit(min(6, os.cpu_count() or 1), 2)


RAM_BASE = 0x80000000
RAM_BYTES = 524288  # 512 KiB matching software/platform.json
CONSOLE_BASE = 0x10000000
TOHOST_ADDR = 0x80001000

GCC_MARCH_RVA23 = (
    "rv64imafdcv_zba_zbb_zbs_zicond_zimop_zcb_zcmop_zfa_zfhmin_"
    "zawrs_zicbom_zicboz_zicbop_svinval_zvfhmin_zvbb_zvkt"
)
SPIKE_ISA_RVA23 = (
    "rv64imafdcvh_zicsr_zifencei_zba_zbb_zbs_zicond_zimop_zcb_zcmop_"
    "zfa_zfhmin_zawrs_zicbom_zicboz_zicbop_zicntr_zihpm_sstc_sscofpmf_"
    "svinval_svpbmt_svnapot_smstateen_ssnpm_zvl512b_zvfhmin_zvbb_zvkt"
)

EXPECTED_MANIFEST_EXTENSIONS = {
    "I", "M", "A", "F", "D", "C",
    "Zicsr", "Zifencei", "Zihintpause", "Zihintntl", "Zkt",
    "Zba", "Zbb", "Zbs", "Zicond", "Zimop", "Zcb", "Zcmop",
    "Zfa", "Zfhmin", "Zawrs", "Zicbop", "Zicboz", "Zicbom", "Zic64b",
    "Zicntr", "Zihpm", "Sscounterenw", "Sscofpmf", "Sstc",
    "H", "Shvsatpa", "Shgatpa", "Svinval", "Svpbmt", "Svnapot", "Ssnpm", "Supm",
    "V", "Zvkt", "Zvfhmin", "Zvbb",
}


def make_rva23_config(base_config: Path, harts: int, trace: bool) -> dict[str, Any]:
    base = json.loads(base_config.read_text())
    cfg = dict(base.get("parameters", base))
    cfg.update({
        "hartCount": harts,
        "issueWidth": 3,
        "axiDataBits": 64,
        "pmpEntries": 16,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheWriteback": True,
        "dCacheRefillBytes": 64,
        "l2CacheBytes": 131072,
        "enableBurstRefill": True,
        "loadQueueEntries": 2,
        "fabricReadSlots": 4 if harts > 1 else 2,
        "enableM": True,
        "enableA": True,
        "enableC": True,
        "floatingPointBits": 64,
        "enableZba": True,
        "enableZbb": True,
        "enableZbs": True,
        "enableZicond": True,
        "enableZimop": True,
        "enableZcb": True,
        "enableZcmop": True,
        "enableZfa": True,
        "enableZfhmin": True,
        "enableZawrs": True,
        "enableZicbom": True,
        "enableZicboz": True,
        "enableMisaligned": True,
        "enableCounters": True,
        "hpmCounters": 2,
        "enableSstc": True,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": True,
        "virtualAddressBits": 48,
        "tlbEntries": 4,
        "iTlbEntries": 4,
        "dTlbEntries": 4,
        "asidBits": 4,
        "enableSvinval": True,
        "enableSvpbmt": True,
        "enableSvnapot": True,
        "enableSsnpm": True,
        "enableVector": True,
        "vectorVlen": 512,
        "vectorDlen": 512,
        "vectorMemBits": 256,
        "vectorQueueEntries": 8,
        "enableZvfhmin": True,
        "enableZvbb": True,
        "enableTrace": trace,
    })
    return cfg


def build_rva23_rtl(base_config: Path, rtl_dir: Path, harts: int, trace: bool) -> Path:
    cfg_path = rtl_dir / "input.json"
    cfg = make_rva23_config(base_config, harts, trace)
    rtl_dir.mkdir(parents=True, exist_ok=True)
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    flag = "--trace" if trace else "--no-trace"
    vd.run_cmd(
        ["build-ditdah-a1", flag, "--config", str(cfg_path), "--output", str(rtl_dir)],
        timeout=600,
    )
    return rtl_dir


def check_rva23_manifest(rtl_dir: Path, expected_harts: int) -> dict[str, Any]:
    manifest = json.loads((rtl_dir / "ditdah_a1_config.json").read_text())
    impl = manifest["implementation"]
    params = manifest["parameters"]
    exts = set(impl["extensions"])
    missing = EXPECTED_MANIFEST_EXTENSIONS - exts
    assert not missing, f"Missing mandatory extensions in manifest: {sorted(missing)}"
    assert impl["translation"] == "Sv39/Sv48/Sv39x4/Sv48x4/Svade", impl["translation"]
    assert impl["enableMisaligned"] is True
    assert impl["privilege"] == "MSU"
    assert impl["issueWidth"] == 3
    assert impl["dCacheRefillBytes"] == 64
    assert impl["enableBurstRefill"] is True
    assert impl["enableVector"] is True
    assert impl["vectorVlen"] == 512 and impl["vectorDlen"] == 512 and impl["vectorMemBits"] == 256
    assert params["hartCount"] == expected_harts
    assert params["dCacheWriteback"] is True and params["l2CacheBytes"] == 131072
    assert params["pmpEntries"] == 16 and params["hpmCounters"] == 2
    return manifest


def generate_rva23_diff_sv_wrapper(rtl_dir: Path, out_sv: Path) -> dict[str, Any]:
    cfg = json.loads((rtl_dir / "ditdah_a1_config.json").read_text())["parameters"]
    probes = dict(
        re.findall(
            r"`define\s+ref_DitDahA1Backend_(\w+)\s+(\S+)",
            rtl_probe_file(rtl_dir).read_text(),
        )
    )
    top_sv = (rtl_dir / "DitDahA1.sv").read_text()
    has_time_tick = "timeTick" in top_sv
    paddr_bits = cfg["physicalAddressBits"]
    lanes = cfg["vectorDlen"] // 64
    vlen = cfg["vectorVlen"]
    addr_bits = 5 + max(0, int(math.log2(vlen // cfg["vectorDlen"])))
    width = cfg["issueWidth"]
    axi_bits = cfg["axiDataBits"]
    axi_strb = axi_bits // 8
    header = top_sv.split(");", 1)[0]
    m_id = next(
        (m for m in re.finditer(r"\b(?:input|output)\s*(?:\[(\d+):0\])?([\s\S]*?)(?=\binput\b|\boutput\b|$)", header)
         if re.search(r"\baxi_aw_bits_id\b", m.group(2))),
        None,
    )
    id_hi = int(m_id.group(1)) if (m_id and m_id.group(1)) else 0
    id_decl = f"[{id_hi}:0] " if id_hi > 0 else ""
    be = "dut.core_0.backend"

    ports = [
        "  input wire clock",
        "  input wire reset",
        "  input wire timeTick",
        "  input wire interrupts_0_software",
        "  input wire interrupts_0_timer",
        "  input wire interrupts_0_external",
        "  output wire axi_ar_valid",
        "  input wire axi_ar_ready",
        f"  output wire [{paddr_bits - 1}:0] axi_ar_bits_addr",
        "  output wire [2:0] axi_ar_bits_size",
        "  output wire [7:0] axi_ar_bits_len",
        "  output wire [1:0] axi_ar_bits_burst",
        f"  output wire {id_decl}axi_ar_bits_id",
        "  output wire axi_ar_bits_lock",
        "  input wire axi_r_valid",
        "  output wire axi_r_ready",
        f"  input wire [{axi_bits - 1}:0] axi_r_bits_data",
        "  input wire [1:0] axi_r_bits_resp",
        f"  input wire {id_decl}axi_r_bits_id",
        "  input wire axi_r_bits_last",
        "  output wire axi_aw_valid",
        "  input wire axi_aw_ready",
        f"  output wire [{paddr_bits - 1}:0] axi_aw_bits_addr",
        "  output wire [2:0] axi_aw_bits_size",
        "  output wire [7:0] axi_aw_bits_len",
        "  output wire [1:0] axi_aw_bits_burst",
        f"  output wire {id_decl}axi_aw_bits_id",
        "  output wire axi_aw_bits_lock",
        "  output wire axi_w_valid",
        "  input wire axi_w_ready",
        f"  output wire [{axi_bits - 1}:0] axi_w_bits_data",
        f"  output wire [{axi_strb - 1}:0] axi_w_bits_strb",
        "  output wire axi_w_bits_last",
        "  input wire axi_b_valid",
        "  output wire axi_b_ready",
        "  input wire [1:0] axi_b_bits_resp",
        f"  input wire {id_decl}axi_b_bits_id",
        "  output wire tr_valid",
        "  output wire [3:0] tr_count",
        "  output wire [63:0] tr_order",
        "  output wire [1:0] tr_priv",
        "  output wire [1:0] tr_vec_vs",
        "  output wire [1:0] tr_vec_fs",
        "  output wire [63:0] tr_vec_vl",
        "  output wire [63:0] tr_vec_vtype",
        "  output wire [63:0] tr_vec_vstart",
        "  output wire [1:0] tr_vec_vxrm",
        "  output wire tr_vec_vxsat",
        "  output wire [4:0] tr_vec_fflags",
        "  output wire tr_dmem_fire",
        "  output wire tr_dmem_write",
        "  output wire [63:0] tr_dmem_addr",
        "  output wire [7:0] tr_dmem_mask",
        "  output wire [63:0] tr_dmem_data",
        f"  output wire [{lanes - 1}:0] tr_vrf_wvalid",
        f"  output wire [{lanes - 1}:0] tr_vrf_awvalid",
    ]
    for s in range(width):
        ports += [
            f"  output wire [63:0] tr_pc_{s}",
            f"  output wire [31:0] tr_insn_{s}",
            f"  output wire [63:0] tr_next_pc_{s}",
            f"  output wire [4:0] tr_rd_{s}",
            f"  output wire tr_rd_write_{s}",
            f"  output wire [63:0] tr_val_{s}",
            f"  output wire tr_fp_write_{s}",
            f"  output wire [63:0] tr_fp_val_{s}",
            f"  output wire [4:0] tr_fp_flags_{s}",
            f"  output wire tr_trap_{s}",
            f"  output wire [63:0] tr_cause_{s}",
            f"  output wire [63:0] tr_tval_{s}",
        ]
    for l in range(lanes):
        ports += [
            f"  output wire [15:0] tr_vrf_waddr_{l}",
            f"  output wire [7:0] tr_vrf_wmask_{l}",
            f"  output wire [63:0] tr_vrf_wdata_{l}",
            f"  output wire [15:0] tr_vrf_awaddr_{l}",
            f"  output wire [7:0] tr_vrf_awmask_{l}",
            f"  output wire [63:0] tr_vrf_awdata_{l}",
        ]

    def slot_sel(probe_name: str, slot: int, bits: int) -> str:
        ref = f"{be}.{probes[probe_name]}"
        if width == 1:
            return ref
        if bits == 1:
            return f"{ref}[{slot}]"
        return f"{ref}[{(slot + 1) * bits - 1}:{slot * bits}]"

    def lane_sel(probe_name: str, lane: int, bits: int) -> str:
        ref = f"{be}.{probes[probe_name]}"
        if lanes == 1:
            return ref
        if bits == 1:
            return f"{ref}[{lane}]"
        return f"{ref}[{(lane + 1) * bits - 1}:{lane * bits}]"

    assigns = [
        f"  assign tr_valid = {be}.{probes['valid']};",
        f"  assign tr_count = {{3'b0, {be}.{probes['count']}}};" if width == 1 else f"  assign tr_count = {{2'b0, {be}.{probes['count']}}};",
        f"  assign tr_order = {be}.{probes['order']};",
        f"  assign tr_priv = {be}.{probes['priv']};",
        f"  assign tr_vec_vs = {be}.{probes['vecVs']};",
        f"  assign tr_vec_fs = {be}.{probes['vecFs']};",
        f"  assign tr_vec_vl = {be}.{probes['vecVl']};",
        f"  assign tr_vec_vtype = {be}.{probes['vecVtype']};",
        f"  assign tr_vec_vstart = {be}.{probes['vecVstart']};",
        f"  assign tr_vec_vxrm = {be}.{probes['vecVxrm']};",
        f"  assign tr_vec_vxsat = {be}.{probes['vecVxsat']};",
        f"  assign tr_vec_fflags = {be}.{probes['vecFflags']};",
        f"  assign tr_dmem_fire = {be}.{probes['dataMemFire']};",
        f"  assign tr_dmem_write = {be}.{probes['dataMemWrite']};",
        f"  assign tr_dmem_addr = {be}.{probes['dataMemAddr']};",
        f"  assign tr_dmem_mask = {be}.{probes['dataMemMask']};",
        f"  assign tr_dmem_data = {be}.{probes['dataMemData']};",
        f"  assign tr_vrf_wvalid = {be}.{probes['vecVrfWriteValid']};",
        f"  assign tr_vrf_awvalid = {be}.{probes['vecVrfAuxWriteValid']};",
    ]
    for s in range(width):
        assigns += [
            f"  assign tr_pc_{s} = {slot_sel('pc', s, 64)};",
            f"  assign tr_insn_{s} = {slot_sel('instruction', s, 32)};",
            f"  assign tr_next_pc_{s} = {slot_sel('nextPc', s, 64)};",
            f"  assign tr_rd_{s} = {slot_sel('rd', s, 5)};",
            f"  assign tr_rd_write_{s} = {slot_sel('rdWrite', s, 1)};",
            f"  assign tr_val_{s} = {slot_sel('value', s, 64)};",
            f"  assign tr_fp_write_{s} = {slot_sel('fpWrite', s, 1)};",
            f"  assign tr_fp_val_{s} = {slot_sel('fpValue', s, 64)};",
            f"  assign tr_fp_flags_{s} = {slot_sel('fpFlags', s, 5)};",
            f"  assign tr_trap_{s} = {slot_sel('trap', s, 1)};",
            f"  assign tr_cause_{s} = {slot_sel('cause', s, 64)};",
            f"  assign tr_tval_{s} = {slot_sel('tval', s, 64)};",
        ]
    pad = 16 - addr_bits
    for l in range(lanes):
        assigns += [
            f"  assign tr_vrf_waddr_{l} = {{{pad}'b0, {lane_sel('vecVrfWriteAddr', l, addr_bits)}}};",
            f"  assign tr_vrf_wmask_{l} = {lane_sel('vecVrfWriteMask', l, 8)};",
            f"  assign tr_vrf_wdata_{l} = {lane_sel('vecVrfWriteData', l, 64)};",
            f"  assign tr_vrf_awaddr_{l} = {{{pad}'b0, {lane_sel('vecVrfAuxWriteAddr', l, addr_bits)}}};",
            f"  assign tr_vrf_awmask_{l} = {lane_sel('vecVrfAuxWriteMask', l, 8)};",
            f"  assign tr_vrf_awdata_{l} = {lane_sel('vecVrfAuxWriteData', l, 64)};",
        ]

    time_conn = "    .timeTick_tick(timeTick),\n" if has_time_tick else ""
    irq_conn = (
        "    .meip_lines(interrupts_0_external),\n"
        if has_time_tick
        else (
            "    .meip_lines(interrupts_0_external),\n"
            + "    .msip_lines(interrupts_0_software),\n"
            + "    .mtip_lines(interrupts_0_timer),\n"
        )
    )
    sv = (
        "module DitDahA1Rva23DiffTop (\n"
        + ",\n".join(ports)
        + "\n);\n"
        + "  DitDahA1 dut (\n"
        + time_conn
        + "    .clock_clock(clock),\n"
        + "    .reset_reset(reset),\n"
        + irq_conn
        + "    .axi_ar_valid(axi_ar_valid),\n"
        + "    .axi_ar_ready(axi_ar_ready),\n"
        + "    .axi_ar_bits_addr(axi_ar_bits_addr),\n"
        + "    .axi_ar_bits_size(axi_ar_bits_size),\n"
        + "    .axi_ar_bits_len(axi_ar_bits_len),\n"
        + "    .axi_ar_bits_burst(axi_ar_bits_burst),\n"
        + "    .axi_ar_bits_id(axi_ar_bits_id),\n"
        + "    .axi_ar_bits_lock(axi_ar_bits_lock),\n"
        + "    .axi_ar_bits_region(),\n"
        + "    .axi_r_valid(axi_r_valid),\n"
        + "    .axi_r_ready(axi_r_ready),\n"
        + "    .axi_r_bits_data(axi_r_bits_data),\n"
        + "    .axi_r_bits_resp(axi_r_bits_resp),\n"
        + "    .axi_r_bits_id(axi_r_bits_id),\n"
        + "    .axi_r_bits_last(axi_r_bits_last),\n"
        + "    .axi_aw_valid(axi_aw_valid),\n"
        + "    .axi_aw_ready(axi_aw_ready),\n"
        + "    .axi_aw_bits_addr(axi_aw_bits_addr),\n"
        + "    .axi_aw_bits_size(axi_aw_bits_size),\n"
        + "    .axi_aw_bits_len(axi_aw_bits_len),\n"
        + "    .axi_aw_bits_burst(axi_aw_bits_burst),\n"
        + "    .axi_aw_bits_id(axi_aw_bits_id),\n"
        + "    .axi_aw_bits_lock(axi_aw_bits_lock),\n"
        + "    .axi_aw_bits_region(),\n"
        + "    .axi_w_valid(axi_w_valid),\n"
        + "    .axi_w_ready(axi_w_ready),\n"
        + "    .axi_w_bits_data(axi_w_bits_data),\n"
        + "    .axi_w_bits_strb(axi_w_bits_strb),\n"
        + "    .axi_w_bits_last(axi_w_bits_last),\n"
        + "    .axi_b_valid(axi_b_valid),\n"
        + "    .axi_b_ready(axi_b_ready),\n"
        + "    .axi_b_bits_resp(axi_b_bits_resp),\n"
        + "    .axi_b_bits_id(axi_b_bits_id),\n"
        + "    .status_trap(),\n"
        + "    .status_busy(),\n"
        + "    .status_sleep()\n"
        + "  );\n"
        + "\n".join(assigns)
        + "\nendmodule\n"
    )
    out_sv.write_text(sv)
    return {
        "vlen": vlen,
        "dlen": cfg["vectorDlen"],
        "lanes": lanes,
        "words_shift": max(0, int(math.log2(vlen // cfg["vectorDlen"]))),
        "issue_width": width,
    }


def generate_rva23_diff_cpp_harness(meta: dict[str, Any], out_cpp: Path) -> None:
    vlen = meta["vlen"]
    vlenb = vlen // 8
    lanes = meta["lanes"]
    words_shift = meta["words_shift"]
    width = meta["issue_width"]

    lane_snoop_lines = []
    for l in range(lanes):
        lane_snoop_lines.append(
            f"        if ((dut.tr_vrf_wvalid >> {l}) & 1ULL) apply_vrf_write({l}, dut.tr_vrf_waddr_{l}, dut.tr_vrf_wmask_{l}, dut.tr_vrf_wdata_{l});"
        )
        lane_snoop_lines.append(
            f"        if ((dut.tr_vrf_awvalid >> {l}) & 1ULL) apply_vrf_write({l}, dut.tr_vrf_awaddr_{l}, dut.tr_vrf_awmask_{l}, dut.tr_vrf_awdata_{l});"
        )

    slot_capture_lines = []
    for s in range(width):
        slot_capture_lines.append(
            f"""        if (s == {s}) {{
                SlotRec r;
                r.order = dut.tr_order + {s};
                r.pc = dut.tr_pc_{s};
                r.insn = dut.tr_insn_{s};
                r.next_pc = dut.tr_next_pc_{s};
                r.rd = dut.tr_rd_{s};
                r.rd_write = dut.tr_rd_write_{s};
                r.val = dut.tr_val_{s};
                r.fp_write = dut.tr_fp_write_{s};
                r.fp_val = dut.tr_fp_val_{s};
                r.fp_flags = dut.tr_fp_flags_{s};
                r.trap = dut.tr_trap_{s};
                r.cause = dut.tr_cause_{s};
                r.tval = dut.tr_tval_{s};
                r.priv = dut.tr_priv;
                retired.push_back(r);
            }}"""
        )

    cpp = f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <string>
#include <vector>
#include "VDitDahA1Rva23DiffTop.h"
#include "verilated.h"

static constexpr uint64_t RAM_BASE = 0x{RAM_BASE:x}ULL;
static constexpr uint64_t RAM_BYTES = 0x{RAM_BYTES:x}ULL;
static constexpr uint64_t TOHOST_ADDR = 0x{TOHOST_ADDR:x}ULL;
static constexpr int VLENB = {vlenb};
static constexpr int LANES = {lanes};
static constexpr int WORDS_SHIFT = {words_shift};

struct ReadBeat {{ uint64_t data; uint32_t id; uint8_t resp; bool last; }};
struct WriteResp {{ uint32_t id; uint8_t resp; }};
struct ExclRes {{ bool valid; uint64_t addr; uint32_t bytes; }};
struct MemTxn {{ bool write; uint64_t addr; uint8_t mask; uint64_t data; }};
struct SlotRec {{
    uint64_t order; uint64_t pc; uint32_t insn; uint64_t next_pc;
    uint32_t rd; bool rd_write; uint64_t val;
    bool fp_write; uint64_t fp_val; uint32_t fp_flags;
    bool trap; uint64_t cause; uint64_t tval; uint32_t priv;
}};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    if (argc < 4) {{
        std::fprintf(stderr, "Usage: %s <bin> <max_cycles> <trace_jsonl> [tick_period]\\n", argv[0]);
        return 2;
    }}
    const char* bin_path = argv[1];
    uint64_t max_cycles = std::strtoull(argv[2], nullptr, 10);
    const char* trace_path = argv[3];
    uint64_t tick_period = (argc >= 5) ? std::strtoull(argv[4], nullptr, 10) : 0;

    uint64_t store_fault_addr = argc > 5 ? std::strtoull(argv[5], nullptr, 0) : 0;
    unsigned first_byte_writes = 0;
    bool injected = false;
    std::vector<uint8_t> ram(RAM_BYTES, 0);
    {{
        std::ifstream f(bin_path, std::ios::binary);
        if (!f) {{ std::fprintf(stderr, "Cannot open %s\\n", bin_path); return 2; }}
        f.read(reinterpret_cast<char*>(ram.data()), ram.size());
    }}
    std::FILE* tf = std::fopen(trace_path, "w");
    if (!tf) {{ std::fprintf(stderr, "Cannot open %s\\n", trace_path); return 2; }}

    VDitDahA1Rva23DiffTop dut;
    dut.clock = 0;
    dut.reset = 1;
    dut.timeTick = 0;
    dut.interrupts_0_software = 0;
    dut.interrupts_0_timer = 0;
    dut.interrupts_0_external = 0;
    dut.axi_ar_ready = 1;
    dut.axi_r_valid = 0;
    dut.axi_r_bits_data = 0;
    dut.axi_r_bits_resp = 0;
    dut.axi_r_bits_id = 0;
    dut.axi_r_bits_last = 0;
    dut.axi_aw_ready = 1;
    dut.axi_w_ready = 1;
    dut.axi_b_valid = 0;
    dut.axi_b_bits_resp = 0;
    dut.axi_b_bits_id = 0;

    for (int i = 0; i < 8; i++) {{
        dut.clock = 0; dut.eval();
        dut.clock = 1; dut.eval();
    }}
    dut.reset = 0;

    uint8_t shadow_vrf[32][VLENB];
    std::memset(shadow_vrf, 0, sizeof(shadow_vrf));
    uint32_t dirty_vregs = 0;
    std::vector<MemTxn> pending_mem;

    auto apply_vrf_write = [&](int lane, uint32_t addr, uint32_t mask, uint64_t data) {{
        uint32_t vreg = addr >> WORDS_SHIFT;
        uint32_t word_in_lane = addr & ((1u << WORDS_SHIFT) - 1u);
        uint32_t word_idx = word_in_lane * LANES + lane;
        uint32_t byte_base = word_idx * 8u;
        if (vreg < 32 && byte_base + 8 <= (uint32_t)VLENB && mask != 0) {{
            for (int b = 0; b < 8; b++) {{
                if ((mask >> b) & 1u) {{
                    shadow_vrf[vreg][byte_base + b] = static_cast<uint8_t>((data >> (8 * b)) & 0xffu);
                }}
            }}
            dirty_vregs |= (1u << vreg);
        }}
    }};

    auto read_u64 = [&](uint64_t addr) -> uint64_t {{
        uint64_t aligned = addr & ~7ULL;
        if (aligned >= RAM_BASE && aligned + 8 <= RAM_BASE + RAM_BYTES) {{
            uint64_t v = 0;
            std::memcpy(&v, &ram[aligned - RAM_BASE], 8);
            return v;
        }}
        return 0;
    }};

    bool aw_active = false;
    uint64_t aw_addr = 0;
    uint32_t aw_size = 0;
    uint32_t aw_id = 0;
    bool aw_lock = false;
    bool aw_excl_ok = false;
    ExclRes excl{{false, 0, 0}};
    std::deque<WriteResp> b_queue;
    std::deque<ReadBeat> r_queue;

    auto write_beat = [&](uint64_t addr, uint64_t data, uint8_t strb) {{
        uint64_t aligned = addr & ~7ULL;
        if (aligned >= RAM_BASE && aligned + 8 <= RAM_BASE + RAM_BYTES) {{
            uint64_t off = aligned - RAM_BASE;
            for (int b = 0; b < 8; b++) {{
                if ((strb >> b) & 1u) ram[off + b] = static_cast<uint8_t>((data >> (8 * b)) & 0xffu);
            }}
            if (excl.valid && !(aligned + 8 <= excl.addr || excl.addr + excl.bytes <= aligned)) {{
                excl.valid = false;
            }}
        }}
    }};

    bool tohost_written = false;
    uint64_t tohost_val = 0;
    bool stop_after_retire = false;

    for (uint64_t cyc = 0; cyc < max_cycles; cyc++) {{
        dut.timeTick = (tick_period > 0 && ((cyc % tick_period) == 0)) ? 1 : 0;
        dut.axi_aw_ready = !aw_active;
        dut.axi_w_ready = aw_active;
        dut.axi_b_valid = !b_queue.empty();
        dut.axi_b_bits_resp = b_queue.empty() ? 0 : b_queue.front().resp;
        dut.axi_b_bits_id = b_queue.empty() ? 0 : b_queue.front().id;
        dut.axi_ar_ready = r_queue.size() < 64;
        dut.axi_r_valid = !r_queue.empty();
        if (!r_queue.empty()) {{
            dut.axi_r_bits_data = r_queue.front().data;
            dut.axi_r_bits_resp = r_queue.front().resp;
            dut.axi_r_bits_id = r_queue.front().id;
            dut.axi_r_bits_last = r_queue.front().last ? 1 : 0;
        }} else {{
            dut.axi_r_bits_data = 0;
            dut.axi_r_bits_resp = 0;
            dut.axi_r_bits_id = 0;
            dut.axi_r_bits_last = 0;
        }}

        dut.clock = 0;
        dut.eval();

        bool aw_fire = dut.axi_aw_valid && dut.axi_aw_ready;
        uint64_t cur_aw_addr = dut.axi_aw_bits_addr;
        uint32_t cur_aw_size = dut.axi_aw_bits_size;
        uint32_t cur_aw_id = dut.axi_aw_bits_id;
        bool cur_aw_lock = dut.axi_aw_bits_lock != 0;
        bool w_fire = dut.axi_w_valid && dut.axi_w_ready;
        uint64_t cur_w_data = dut.axi_w_bits_data;
        uint8_t cur_w_strb = dut.axi_w_bits_strb;
        bool cur_w_last = dut.axi_w_bits_last != 0;
        bool b_fire = dut.axi_b_valid && dut.axi_b_ready;
        bool ar_fire = dut.axi_ar_valid && dut.axi_ar_ready;
        uint64_t cur_ar_addr = dut.axi_ar_bits_addr;
        uint32_t cur_ar_len = dut.axi_ar_bits_len;
        uint32_t cur_ar_size = dut.axi_ar_bits_size;
        uint32_t cur_ar_id = dut.axi_ar_bits_id;
        bool cur_ar_lock = dut.axi_ar_bits_lock != 0;
        bool r_fire = dut.axi_r_valid && dut.axi_r_ready;

{chr(10).join(lane_snoop_lines)}
        if (dut.tr_dmem_fire) {{
            pending_mem.push_back(MemTxn{{
                dut.tr_dmem_write != 0,
                dut.tr_dmem_addr,
                static_cast<uint8_t>(dut.tr_dmem_mask & 0xffu),
                dut.tr_dmem_data
            }});
            if (dut.tr_dmem_write && ((dut.tr_dmem_addr & ~7ULL) == TOHOST_ADDR) && dut.tr_dmem_data != 0) {{
                tohost_written = true;
                tohost_val = dut.tr_dmem_data;
            }}
        }}

        bool do_retire = dut.tr_valid && dut.tr_count > 0;
        std::vector<SlotRec> retired;
        if (do_retire) {{
            int cnt = dut.tr_count;
            for (int s = 0; s < cnt; s++) {{
{chr(10).join(slot_capture_lines)}
            }}
        }}

        dut.clock = 1;
        dut.eval();

        if (do_retire) {{
            uint64_t vl = dut.tr_vec_vl;
            uint64_t vtype = dut.tr_vec_vtype;
            uint64_t vstart = dut.tr_vec_vstart;
            uint32_t vxrm = dut.tr_vec_vxrm;
            uint32_t vxsat = dut.tr_vec_vxsat;
            uint32_t fflags = dut.tr_vec_fflags;
            uint32_t vs = dut.tr_vec_vs;
            uint32_t fs = dut.tr_vec_fs;
            auto is_mem_insn = [](uint32_t insn, bool trap) -> bool {{
                if (trap) return true;
                if ((insn & 3u) != 3u) {{
                    uint32_t q = insn & 3u;
                    uint32_t f3 = (insn >> 13) & 7u;
                    return (q == 0u && f3 != 0u) ||
                           (q == 2u && (f3 == 1u || f3 == 2u || f3 == 3u || f3 == 5u || f3 == 6u || f3 == 7u));
                }}
                uint32_t op7 = insn & 0x7fu;
                uint32_t f3 = (insn >> 12) & 7u;
                return op7 == 0x03u || op7 == 0x07u || op7 == 0x23u || op7 == 0x27u ||
                       op7 == 0x2fu || op7 == 0x0fu || (op7 == 0x73u && f3 == 4u);
            }};
            size_t mem_slot = retired.size();
            for (size_t j = 0; j < retired.size(); j++) {{
                uint32_t jop = retired[j].insn & 0x7fu;
                uint32_t jf3 = (retired[j].insn >> 12) & 0x7u;
                if ((jop == 0x07u || jop == 0x27u) && (jf3 == 0u || jf3 >= 5u)) {{
                    mem_slot = j;
                    break;
                }}
            }}
            if (mem_slot == retired.size()) {{
                for (size_t j = 0; j < retired.size(); j++) {{
                    if (is_mem_insn(retired[j].insn, retired[j].trap)) {{
                        mem_slot = j;
                        break;
                    }}
                }}
            }}
            for (size_t idx = 0; idx < retired.size(); idx++) {{
                const auto& r = retired[idx];
                bool mem_here = (idx == mem_slot);
                std::fprintf(
                    tf,
                    "{{\\"cycle\\":%llu,\\"order\\":%llu,\\"pc\\":%llu,\\"insn\\":%u,\\"next_pc\\":%llu,"
                    "\\"priv\\":%u,\\"rd\\":%u,\\"rd_write\\":%s,\\"rd_val\\":%llu,"
                    "\\"fp_write\\":%s,\\"fp_val\\":%llu,\\"fp_flags\\":%u,"
                    "\\"trap\\":%s,\\"cause\\":%llu,\\"tval\\":%llu,"
                    "\\"vl\\":%llu,\\"vtype\\":%llu,\\"vstart\\":%llu,"
                    "\\"vxrm\\":%u,\\"vxsat\\":%u,\\"fflags\\":%u,\\"vs\\":%u,\\"fs\\":%u,"
                    "\\"vregs\\":{{",
                    (unsigned long long)cyc, (unsigned long long)r.order, (unsigned long long)r.pc, (unsigned)r.insn,
                    (unsigned long long)r.next_pc, (unsigned)r.priv, (unsigned)r.rd,
                    r.rd_write ? "true" : "false", (unsigned long long)r.val,
                    r.fp_write ? "true" : "false", (unsigned long long)r.fp_val, (unsigned)r.fp_flags,
                    r.trap ? "true" : "false", (unsigned long long)r.cause, (unsigned long long)r.tval,
                    (unsigned long long)vl, (unsigned long long)vtype, (unsigned long long)vstart,
                    (unsigned)vxrm, (unsigned)vxsat, (unsigned)fflags, (unsigned)vs, (unsigned)fs
                );
                uint32_t op7 = r.insn & 0x7fu;
                uint32_t f3 = (r.insn >> 12) & 0x7u;
                bool vec_vrf_insn = (op7 == 0x57u && f3 != 7u && !r.trap) ||
                                    (op7 == 0x07u && (f3 == 0u || f3 >= 5u));
                if (idx == 0 && vec_vrf_insn && dirty_vregs != 0) {{
                    bool first = true;
                    for (int vr = 0; vr < 32; vr++) {{
                        if (!(dirty_vregs & (1u << vr))) continue;
                        if (!first) std::fputc(',', tf);
                        first = false;
                        std::fprintf(tf, "\\"v%d\\":\\"", vr);
                        for (int b = VLENB - 1; b >= 0; b--) {{
                            std::fprintf(tf, "%02x", shadow_vrf[vr][b]);
                        }}
                        std::fputc('"', tf);
                    }}
                    dirty_vregs = 0;
                }}
                if (r.trap) dirty_vregs = 0;
                std::fprintf(tf, "}},\\"mem\\":[");
                if (mem_here) {{
                    for (size_t m = 0; m < pending_mem.size(); m++) {{
                        if (m) std::fputc(',', tf);
                        const auto& t = pending_mem[m];
                        std::fprintf(
                            tf,
                            "{{\\"w\\":%s,\\"a\\":%llu,\\"m\\":%u,\\"d\\":%llu}}",
                            t.write ? "true" : "false",
                            (unsigned long long)t.addr,
                            (unsigned)t.mask,
                            (unsigned long long)t.data
                        );
                    }}
                }}
                std::fprintf(tf, "]}}\\n");
            }}
            if (mem_slot < retired.size()) pending_mem.clear();
            if (tohost_written) stop_after_retire = true;
        }}

        if (b_fire) b_queue.pop_front();
        if (r_fire) r_queue.pop_front();
        if (aw_fire) {{
            aw_active = true;
            aw_addr = cur_aw_addr;
            aw_size = 1u << cur_aw_size;
            aw_id = cur_aw_id;
            aw_lock = cur_aw_lock;
            aw_excl_ok = !aw_lock || (excl.valid && excl.addr == aw_addr && excl.bytes == aw_size);
        }}
        if (w_fire) {{
            bool fail_byte = store_fault_addr && aw_addr == store_fault_addr && aw_size == 1 && !injected;
            if (fail_byte) injected = true;
            else if (!aw_lock || aw_excl_ok) {{
                write_beat(aw_addr, cur_w_data, cur_w_strb);
                uint64_t first = store_fault_addr - 1;
                if (store_fault_addr && (aw_addr >> 3) == (first >> 3) && ((cur_w_strb >> (first & 7)) & 1))
                    ++first_byte_writes;
            }}
            aw_addr += aw_size;
            if (cur_w_last) {{
                aw_active = false;
                uint8_t bresp = (aw_lock && aw_excl_ok) ? 1 : 0;
                if (aw_lock) excl.valid = false;
                b_queue.push_back(WriteResp{{aw_id, static_cast<uint8_t>(fail_byte ? 2 : bresp)}});
            }}
        }}
        if (ar_fire) {{
            uint32_t step = 1u << cur_ar_size;
            uint64_t addr = cur_ar_addr;
            uint8_t rresp = 0;
            if (cur_ar_lock && cur_ar_len == 0 && addr >= RAM_BASE && addr + step <= RAM_BASE + RAM_BYTES) {{
                excl = ExclRes{{true, addr, step}};
                rresp = 1;
            }}
            for (uint32_t b = 0; b <= cur_ar_len; b++) {{
                r_queue.push_back(ReadBeat{{read_u64(addr), cur_ar_id, rresp, b == cur_ar_len}});
                addr += step;
            }}
        }}

        if (stop_after_retire) break;
    }}

    std::fclose(tf);
    if (store_fault_addr) std::printf("INJECTED=%d FIRST_BYTE_WRITES=%u\\n", injected, first_byte_writes);
    std::printf("TOHOST=%llu WRITTEN=%d\\n", (unsigned long long)tohost_val, tohost_written ? 1 : 0);
    return (tohost_written && tohost_val == 1) ? 0 : 1;
}}
"""
    out_cpp.write_text(cpp)


def compile_vector_sim(
    rtl: Path,
    output: Path,
    bench: Path,
    top: str,
    harness: list[Path],
    hier_blocks: tuple[str, ...] = (),
    build_jobs: int = 4,
    include_dv: bool = False,
) -> Path:
    output.mkdir(parents=True, exist_ok=True)
    dv_files, dv_inc = rtl_dv_sources(rtl) if include_dv else ([], [])
    files = [(rtl / name).resolve() for name in (rtl / "filelist.f").read_text().splitlines()
             if name.strip() and not name.startswith("ref_")] + dv_files
    extra_flags: list[str] = []
    extra_files: list[Path] = []
    if hier_blocks:
        vlt = bench / "hier_blocks.sv"
        vlt.write_text(
            "`verilator_config\n"
            + "".join(f'hier_block -module "{mod}"\n' for mod in hier_blocks)
        )
        extra_flags.append("--hierarchical")
        extra_files.append(vlt)
    command = [
        "verilator", "--cc", "--exe", "--build", "-j", str(build_jobs), "-Wno-fatal",
        *extra_flags,
        "--output-split", "20000",
        "-MAKEFLAGS", "OPT_FAST=-O1 OPT_SLOW=-O0 OPT_GLOBAL=-O1",
        f"-I{rtl.resolve()}", *dv_inc,
        "--top-module", top, "--Mdir", output / "obj",
        *extra_files, *files, *harness,
    ]
    binary = compile_sim(command, rtl, bench, output)
    for path in harness:
        copy_file(path, output / path.name)
    return binary


def compile_1h_diff_sim(rtl_dir: Path, build_dir: Path, build_jobs: int = 4) -> tuple[Path, dict[str, Any]]:
    with tempfile.TemporaryDirectory() as temp:
        bench = Path(temp)
        wrapper, harness = bench / "rva23_diff_top.sv", bench / "rva23_diff_harness.cpp"
        meta = generate_rva23_diff_sv_wrapper(rtl_dir, wrapper)
        generate_rva23_diff_cpp_harness(meta, harness)
        hier = ("DitDahA1VectorInt", "DitDahA1VectorFp") if meta["lanes"] > 1 else ()
        return compile_vector_sim(
            rtl_dir, build_dir, bench, "DitDahA1Rva23DiffTop", [wrapper, harness],
            hier_blocks=hier, build_jobs=build_jobs, include_dv=True,
        ), meta


def compile_2h_smp_sim(rtl_dir: Path, build_dir: Path, harts: int = 2, build_jobs: int = 4) -> Path:
    cfg = json.loads((rtl_dir / "ditdah_a1_config.json").read_text())["parameters"]
    hier_list: list[str] = []
    if harts > 1:
        hier_list.append("DitDahA1Core")
    if cfg.get("vectorDlen", 64) > 64:
        hier_list.extend(["DitDahA1VectorInt", "DitDahA1VectorFp"])
    with tempfile.TemporaryDirectory() as temp:
        bench = Path(temp)
        harness = bench / "rva23_smp_harness.cpp"
        write_smp_harness(harness, harts)
        return compile_vector_sim(
            rtl_dir, build_dir, bench, "DitDahA1", [harness],
            hier_blocks=tuple(hier_list), build_jobs=build_jobs,
        )


def write_smp_harness(cpp_path, harts):
    irq_ties = "    dut->meip_lines = 0;"
    cpp_src = f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <string>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

static constexpr uint64_t RAM_BASE = 0x{RAM_BASE:x}ULL;
static constexpr uint64_t RAM_BYTES = 0x{RAM_BYTES:x}ULL;
static constexpr uint64_t CONSOLE_BASE = 0x{CONSOLE_BASE:x}ULL;
static constexpr int HARTS = {harts};

struct ReadBeat {{ uint64_t data; uint32_t id; uint8_t resp; bool last; }};
struct WriteResp {{ uint32_t id; uint8_t resp; }};
struct ExclRes {{ bool valid; uint64_t addr; uint32_t bytes; }};

int main(int argc, char **argv) {{
  Verilated::commandArgs(argc, argv);
  if (argc < 4) {{
    std::fprintf(stderr, "Usage: %s <bin> <results_addr_hex> <max_cycles>\\n", argv[0]);
    return 2;
  }}
  std::string bin_path = argv[1];
  uint64_t results_addr = std::strtoull(argv[2], nullptr, 16);
  uint64_t max_cycles = std::strtoull(argv[3], nullptr, 10);

  std::vector<uint8_t> ram(RAM_BYTES, 0);
  {{
    std::ifstream ifs(bin_path, std::ios::binary);
    if (!ifs) {{ std::fprintf(stderr, "Failed to open %s\\n", bin_path.c_str()); return 2; }}
    ifs.read(reinterpret_cast<char *>(ram.data()), RAM_BYTES);
  }}

  auto *dut = new VDitDahA1();
  auto set_irqs = [&](int tick) {{
    dut->timeTick_tick = tick;
{irq_ties}
  }};

  dut->clock_clock = 0;
  dut->reset_reset = 1;
  set_irqs(0);
  dut->axi_aw_ready = 1;
  dut->axi_w_ready = 1;
  dut->axi_b_valid = 0;
  dut->axi_b_bits_resp = 0;
  dut->axi_b_bits_id = 0;
  dut->axi_ar_ready = 1;
  dut->axi_r_valid = 0;
  dut->axi_r_bits_data = 0;
  dut->axi_r_bits_resp = 0;
  dut->axi_r_bits_id = 0;
  dut->axi_r_bits_last = 0;
  for (int i = 0; i < 8; ++i) {{
    dut->clock_clock = 0; dut->eval();
    dut->clock_clock = 1; dut->eval();
  }}
  dut->reset_reset = 0;

  bool aw_active = false;
  uint64_t aw_addr = 0;
  uint32_t aw_size = 0;
  uint32_t aw_id = 0;
  bool aw_lock = false;
  bool aw_excl_ok = false;
  std::vector<ExclRes> excl(HARTS, ExclRes{{false, 0, 0}});
  std::deque<WriteResp> b_queue;
  std::deque<ReadBeat> r_queue;
  std::vector<std::string> console(HARTS);

  auto clear_excl_overlap = [&](uint64_t addr, uint32_t bytes) {{
    for (auto &r : excl) {{
      if (r.valid && !(addr + bytes <= r.addr || r.addr + r.bytes <= addr)) r.valid = false;
    }}
  }};
  auto read_u64 = [&](uint64_t addr) -> uint64_t {{
    uint64_t aligned = addr & ~7ULL;
    if (aligned >= RAM_BASE && aligned + 8 <= RAM_BASE + RAM_BYTES) {{
      uint64_t v = 0;
      std::memcpy(&v, &ram[aligned - RAM_BASE], 8);
      return v;
    }}
    return 0;
  }};
  auto write_beat = [&](uint64_t addr, uint64_t data, uint8_t strb) {{
    uint64_t aligned = addr & ~7ULL;
    if (aligned >= RAM_BASE && aligned + 8 <= RAM_BASE + RAM_BYTES) {{
      uint64_t off = aligned - RAM_BASE;
      for (int b = 0; b < 8; ++b) {{
        if ((strb >> b) & 1) ram[off + b] = static_cast<uint8_t>((data >> (b * 8)) & 0xFF);
      }}
      clear_excl_overlap(aligned, 8);
      return;
    }}
    if (addr >= CONSOLE_BASE && addr < CONSOLE_BASE + 4ULL * HARTS) {{
      int h = static_cast<int>((addr - CONSOLE_BASE) / 4);
      int shift = static_cast<int>((addr & 7ULL) * 8);
      console[h].push_back(static_cast<char>((data >> shift) & 0x7F));
    }}
  }};

  bool all_done = false;
  bool any_fail = false;
  uint64_t cyc = 0;
  for (; cyc < max_cycles; ++cyc) {{
    set_irqs((cyc & 7ULL) == 0 ? 1 : 0);
    dut->axi_aw_ready = !aw_active;
    dut->axi_w_ready = aw_active;
    dut->axi_b_valid = !b_queue.empty();
    dut->axi_b_bits_resp = b_queue.empty() ? 0 : b_queue.front().resp;
    dut->axi_b_bits_id = b_queue.empty() ? 0 : b_queue.front().id;
    dut->axi_ar_ready = r_queue.size() < 64;
    dut->axi_r_valid = !r_queue.empty();
    if (!r_queue.empty()) {{
      dut->axi_r_bits_data = r_queue.front().data;
      dut->axi_r_bits_resp = r_queue.front().resp;
      dut->axi_r_bits_id = r_queue.front().id;
      dut->axi_r_bits_last = r_queue.front().last ? 1 : 0;
    }} else {{
      dut->axi_r_bits_data = 0; dut->axi_r_bits_resp = 0; dut->axi_r_bits_id = 0; dut->axi_r_bits_last = 0;
    }}
    dut->clock_clock = 0; dut->eval();
    bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
    uint64_t cur_aw_addr = dut->axi_aw_bits_addr;
    uint32_t cur_aw_size = dut->axi_aw_bits_size;
    uint32_t cur_aw_id = dut->axi_aw_bits_id;
    bool cur_aw_lock = dut->axi_aw_bits_lock != 0;
    bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
    uint64_t cur_w_data = dut->axi_w_bits_data;
    uint8_t cur_w_strb = dut->axi_w_bits_strb;
    bool cur_w_last = dut->axi_w_bits_last != 0;
    bool b_fire = dut->axi_b_valid && dut->axi_b_ready;
    bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
    uint64_t cur_ar_addr = dut->axi_ar_bits_addr;
    uint32_t cur_ar_len = dut->axi_ar_bits_len;
    uint32_t cur_ar_size = dut->axi_ar_bits_size;
    uint32_t cur_ar_id = dut->axi_ar_bits_id;
    bool cur_ar_lock = dut->axi_ar_bits_lock != 0;
    bool r_fire = dut->axi_r_valid && dut->axi_r_ready;

    dut->clock_clock = 1; dut->eval();
    if (b_fire) b_queue.pop_front();
    if (r_fire) r_queue.pop_front();
    if (aw_fire) {{
      aw_active = true; aw_addr = cur_aw_addr; aw_size = 1u << cur_aw_size; aw_id = cur_aw_id; aw_lock = cur_aw_lock;
      aw_excl_ok = !aw_lock || (excl[aw_id % HARTS].valid && excl[aw_id % HARTS].addr == aw_addr && excl[aw_id % HARTS].bytes == aw_size);
    }}
    if (w_fire) {{
      if (!aw_lock || aw_excl_ok) write_beat(aw_addr, cur_w_data, cur_w_strb);
      aw_addr += aw_size;
      if (cur_w_last) {{
        aw_active = false;
        uint8_t bresp = (aw_lock && aw_excl_ok) ? 1 : 0;
        if (aw_lock) excl[aw_id % HARTS].valid = false;
        b_queue.push_back(WriteResp{{aw_id, bresp}});
      }}
    }}
    if (ar_fire) {{
      uint32_t step = 1u << cur_ar_size;
      uint64_t addr = cur_ar_addr;
      uint8_t rresp = 0;
      if (cur_ar_lock && cur_ar_len == 0 && addr >= RAM_BASE && addr + step <= RAM_BASE + RAM_BYTES) {{
        excl[cur_ar_id % HARTS] = ExclRes{{true, addr, step}};
        rresp = 1;
      }}
      for (uint32_t b = 0; b <= cur_ar_len; ++b) {{
        r_queue.push_back(ReadBeat{{read_u64(addr), cur_ar_id, rresp, b == cur_ar_len}});
        addr += step;
      }}
    }}
    if ((cyc & 255) == 255) {{
      int finished = 0;
      for (int h = 0; h < HARTS; ++h) {{
        uint64_t res = read_u64(results_addr + 8ULL * h);
        if (res != 0) {{
          finished++;
          if (res != 1) any_fail = true;
        }}
      }}
      if (finished == HARTS) {{ all_done = true; break; }}
    }}
  }}
  for (int h = 0; h < HARTS; ++h) {{
    uint64_t res = read_u64(results_addr + 8ULL * h);
    std::printf("HART %d RESULT=%llu CONSOLE=%s", h, (unsigned long long)res, console[h].c_str());
    if (console[h].empty() || console[h].back() != '\\n') std::printf("\\n");
  }}
  std::printf("SMP_DONE=%d FAIL=%d CYCLES=%llu\\n", all_done ? 1 : 0, any_fail ? 1 : 0, (unsigned long long)cyc);
  delete dut;
  return (all_done && !any_fail) ? 0 : 1;
}}
"""
    cpp_path.write_text(cpp_src)


def assemble_rva23_elf(asm_source: str, work_dir: Path, name: str) -> tuple[Path, Path]:
    work_dir.mkdir(parents=True, exist_ok=True)
    asm_path = work_dir / f"{name}.S"
    ld_path = work_dir / f"{name}.ld"
    elf_path = work_dir / f"{name}.elf"
    bin_path = work_dir / f"{name}.bin"
    asm_path.write_text(f'.file "{asm_path.name}"\n' + asm_source)
    ld_path.write_text(vd.LINKER_LD)
    vd.run_cmd([
        "riscv64-unknown-elf-gcc",
        f"-march={GCC_MARCH_RVA23}",
        "-mabi=lp64d",
        "-nostdlib",
        "-nostartfiles",
        "-static",
        "-T", str(ld_path),
        str(asm_path),
        "-o", str(elf_path),
    ])
    vd.elf_to_bin(elf_path, bin_path, ram_base=RAM_BASE, size=RAM_BYTES)
    return elf_path, bin_path


def check_split_store_restart(
    sim: Path,
    out: Path,
    timing,
    jobs: int = 1,
    budget: _SlotBudget | None = None,
) -> dict[str, float]:
    # Use a non-cacheable supervisor mapping so every accepted byte is visible at AXI.
    asm = r"""
.section .text.init,"ax"
.globl _start
_start:
  la t0, trap
  csrw mtvec, t0
  li t0, -1
  csrw pmpaddr0, t0
  li t0, 15
  csrw pmpcfg0, t0
  li t0, 1 << 62
  csrs menvcfg, t0
  li t0, 0x80018010
  li t1, (1<<61) | (0x80000<<10) | 0xcf
  sd t1, 0(t0)
  fence rw,rw
  li t0, (8<<60) | 0x80018
  csrw satp, t0
  sfence.vma
  li t0, (3<<9) | (1<<11)
  csrs mstatus, t0
.if nested
  la t0, trap
  csrw stvec, t0
.if nested == 1
  la t0, timer
  csrw mtvec, t0
.endif
  li t0, 1<<63
  csrs menvcfg, t0
  csrwi mcounteren, 2
  li t0, -1
  csrw stimecmp, t0
.if nested == 1
  li t0, 1<<7
  csrs medeleg, t0
.endif
  li t0, 1<<5
  csrc mideleg, t0
  csrs mie, t0
  li s3, 0
.endif
  la t0, run
  csrw mepc, t0
  li s1, 0
  mret
run:
  li s0, 0x8001233f
  vsetivli zero, 1, e32, m1, tu, mu
  li s2, 0x7654321f
  vmv.v.x v8, s2
store:
  vse32.v v8, (s0)
  li t0, 1
  bne s1,t0,fail
.if nested
  bne s3,t0,fail
.endif
  lw t1, 0(s0)
  bne s2,t1,fail
  li a0,1
  j done
.balign 4
trap:
.if nested == 2
  csrr t0,mcause
  bltz t0,timer
.endif
  addi s1,s1,1
  csrr t0,{level}cause
  li t1, 7
  bne t0,t1,fail
  csrr t0,{level}tval
  li t1, 0x80012340
  bne t0,t1,fail
  csrr t0,vstart
  bnez t0,fail
  csrr t0,{level}epc
  la t1,store
  bne t0,t1,fail
  csrw {level}epc, t0
.if nested
.if nested == 2
  csrr s4,mepc
  csrr s5,mstatus
.endif
  csrw stimecmp, zero
.if nested == 2
  csrsi mstatus,8
.endif
wait_timer:
  beqz s3, wait_timer
.if nested == 2
  csrci mstatus,8
  csrw mstatus,s5
  csrw mepc,s4
.endif
.endif
.if fresh_return
  la t0, fresh
  csrw {level}epc, t0
.endif
  {level}ret
.if nested
.balign 4
timer:
  csrr t0, mcause
  li t1, (1<<63) | 5
  bne t0,t1,fail
  csrr t0, mepc
.if nested == 2
  csrw mepc,t0
.endif
  la t1, wait_timer
  bne t0,t1,fail
  li t0, -1
  csrw stimecmp, t0
  addi s3,s3,1
  mret
.endif
fresh:
  li s2, 0x43210aa5
  vmv.v.x v8, s2
  j store
fail:
  li a0,3
done:
  li t0,0x80001000
  sd a0,0(t0)
  j .
"""
    cases = (("retry", 0), ("fresh", 0), ("supervisor_handler", 1), ("machine_handler", 2))

    def _run_case(item: tuple[str, int]) -> tuple[str, float, float]:
        case, nested = item
        work = out / case
        fresh = int(case == "fresh")
        program = f".equ fresh_return, {fresh}\n.equ nested, {nested}\n" + asm.format(level="s" if nested == 1 else "m")
        t_case = monotonic()
        _, image = assemble_rva23_elf(program, work, "split_store")
        t0 = perf_counter()
        if budget is not None:
            with budget.acquire(1):
                result = vd.run_cmd([str(sim), str(image), "100000", str(work / "dut.jsonl"), "0", "0x80012340"])
        else:
            result = vd.run_cmd([str(sim), str(image), "100000", str(work / "dut.jsonl"), "0", "0x80012340"])
        sim_dt = perf_counter() - t0
        assert f"INJECTED=1 FIRST_BYTE_WRITES={1 + fresh}" in result.stdout.splitlines(), result.stdout
        assert "TOHOST=1 WRITTEN=1" in result.stdout.splitlines(), result.stdout
        return case, round(monotonic() - t_case, 3), sim_dt

    case_secs: dict[str, float] = {}
    if jobs <= 1:
        results = [_run_case(c) for c in cases]
    else:
        with ThreadPoolExecutor(max_workers=min(jobs, len(cases))) as pool:
            results = list(pool.map(_run_case, cases))
    for case, sec, sim_dt in results:
        case_secs[case] = sec
        timing["sim"] = timing.get("sim", 0.0) + sim_dt
    return case_secs


def run_spike_rva23(elf_path: Path, vlen: int, log_path: Path) -> list[dict[str, Any]]:
    spike = vd.find_tool("spike", "SPIKE", "/nix/store/*-spike-*/bin/spike")
    vd.run_cmd(
        [
            spike,
            "--misaligned",
            f"--isa={SPIKE_ISA_RVA23}",
            f"--pc=0x{RAM_BASE:x}",
            f"-m0x{RAM_BASE:x}:0x{RAM_BYTES:x}",
            "-l",
            "--log-commits",
            f"--log={log_path}",
            str(elf_path),
        ],
        timeout=120,
    )
    return vd.parse_spike_log(log_path, vlen)


def run_dut_rva23(sim_bin: Path, bin_path: Path, trace_path: Path, max_cycles: int = 400000, tick_period: int = 0, timing=None) -> list[dict[str, Any]]:
    cmd = [str(sim_bin), str(bin_path), str(max_cycles), str(trace_path)]
    if tick_period > 0:
        cmd.append(str(tick_period))
    timing = {} if timing is None else timing
    with measure(timing, "sim"):
        res = vd.run_cmd(cmd, timeout=180)
    with measure(timing, "check"):
        assert "TOHOST=1 WRITTEN=1" in res.stdout, f"DUT did not pass tohost: {res.stdout}"
        records: list[dict[str, Any]] = []
        for line in trace_path.read_text().splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            records.append(rec)
            if any(mt["w"] and mt["a"] == vd.TOHOST_ADDR for mt in rec["mem"]):
                break
        return records


def vector_elem_bytes(insn: int, vtype: int) -> int:
    """Return element width in bytes for a vector load/store instruction."""
    mop = (insn >> 26) & 3
    f3 = (insn >> 12) & 7
    eew_map = {0: 1, 5: 2, 6: 4, 7: 8}
    if mop in (1, 3):  # indexed: data EEW comes from vtype.vsew
        sew = (vtype >> 3) & 7
        return 1 << sew
    return eew_map[f3]


def coalesce_dut_vec_mem(dmem: list[dict[str, Any]], insn: int, vtype: int) -> list[dict[str, Any]]:
    """Coalesce byte-fragmented misaligned DUT vector memory transactions into logical element txns."""
    ebytes = vector_elem_bytes(insn, vtype)
    out: list[dict[str, Any]] = []
    i = 0
    while i < len(dmem):
        cur = dmem[i]
        # Single-byte fragment of a multi-byte misaligned element?
        is_byte_frag = (ebytes > 1) and ((cur["w"] and cur["m"] == 1) or (not cur["w"]))
        if is_byte_frag and (cur["a"] & (ebytes - 1)) != 0:
            if i + ebytes > len(dmem):
                # Partial fragment sequence (e.g. partial store emitted before fault!)
                raise AssertionError(
                    f"Partial uncoalesced misaligned vector mem fragment before fault: "
                    f"need {ebytes} bytes from addr=0x{cur['a']:x}, got {len(dmem) - i} ({dmem[i:]})"
                )
            val = 0
            for b in range(ebytes):
                t = dmem[i + b]
                if t["w"] != cur["w"]:
                    raise AssertionError(f"Mixed R/W inside misaligned fragment at 0x{cur['a']:x}: {dmem[i:i+ebytes]}")
                if b > 0 and ((t["a"] & 0xFFF) != ((cur["a"] + b) & 0xFFF)):
                    raise AssertionError(f"Non-contiguous misaligned fragment at 0x{cur['a']:x}: {dmem[i:i+ebytes]}")
                if cur["w"]:
                    val |= (t["d"] & 0xFF) << (8 * b)
            out.append({"w": cur["w"], "a": cur["a"], "m": (1 << ebytes) - 1, "d": val})
            i += ebytes
        else:
            out.append(cur)
            i += 1
    return out


def compare_rva23_traces(
    dut_events: list[dict[str, Any]],
    ref_events: list[dict[str, Any]],
    vlen: int,
    check_zero_dup_store_pcs: set[int] | None = None,
) -> dict[str, Any]:
    """Compare DUT vs Spike commit traces with misaligned vector fragment coalescing and zero-dup store checks."""
    vlenb = vlen // 8
    if len(dut_events) != len(ref_events):
        min_n = min(len(dut_events), len(ref_events))
        first_div = None
        for idx in range(min_n):
            if dut_events[idx]["pc"] != ref_events[idx]["pc"] or dut_events[idx]["trap"] != ref_events[idx]["trap"]:
                first_div = (idx, hex(dut_events[idx]["pc"]), hex(ref_events[idx]["pc"]), dut_events[idx]["trap"], ref_events[idx]["trap"])
                break
        raise AssertionError(
            f"Trace length mismatch: DUT={len(dut_events)} vs REF={len(ref_events)} (first_div={first_div})"
        )

    dut_vrf = {f"v{r}": "00" * vlenb for r in range(32)}
    ref_vrf = {f"v{r}": "00" * vlenb for r in range(32)}
    vec_insns = 0
    vec_mem_txns_checked = 0
    store_bytes_by_pc: dict[int, list[int]] = {}

    for idx, (d, r) in enumerate(zip(dut_events, ref_events)):
        ctx = f"step={idx} pc=0x{d['pc']:08x} insn=0x{d['insn']:08x}"
        if d["pc"] != r["pc"]:
            raise AssertionError(f"[{ctx}] PC mismatch: DUT=0x{d['pc']:x} REF=0x{r['pc']:x}")
        if d["trap"] != r["trap"]:
            raise AssertionError(f"[{ctx}] trap mismatch: DUT={d['trap']}(cause={d['cause']}) REF={r['trap']}(cause={r['cause']})")
        if d["trap"]:
            if d["cause"] != r["cause"]:
                raise AssertionError(f"[{ctx}] cause mismatch: DUT={d['cause']} REF={r['cause']}")
            if d["tval"] != r["tval"]:
                raise AssertionError(f"[{ctx}] tval mismatch: DUT=0x{d['tval']:x} REF=0x{r['tval']:x}")
        else:
            if d["rd_write"] and d["rd"] != 0:
                if not r["rd_write"] or d["rd"] != r["rd"] or d["rd_val"] != r["rd_val"]:
                    raise AssertionError(
                        f"[{ctx}] GPR mismatch: DUT=x{d['rd']}=0x{d['rd_val']:x} "
                        f"REF=({r['rd_write']}, x{r['rd']}=0x{r['rd_val']:x})"
                    )
            elif r["rd_write"] and r["rd"] != 0:
                raise AssertionError(f"[{ctx}] Missing GPR write in DUT: REF=x{r['rd']}=0x{r['rd_val']:x}")
            if d["fp_write"] or r["fp_write"]:
                if d["fp_write"] != r["fp_write"] or d["rd"] != r["rd"] or d["fp_val"] != r["fp_val"]:
                    raise AssertionError(
                        f"[{ctx}] FPR mismatch: DUT=({d['fp_write']},f{d['rd']}=0x{d['fp_val']:x}) "
                        f"REF=({r['fp_write']},f{r['rd']}=0x{r['fp_val']:x})"
                    )

        for field in ("vl", "vtype", "vstart", "vxrm", "vxsat", "fflags"):
            if d[field] != r[field]:
                raise AssertionError(f"[{ctx}] CSR {field} mismatch: DUT=0x{d[field]:x} REF=0x{r[field]:x}")

        if d["vregs"] and d["vs"] != 3:
            raise AssertionError(f"[{ctx}] VRF updated without VS==Dirty (got {d['vs']})")

        all_vregs = sorted(set(d["vregs"].keys()) | set(r["vregs"].keys()))
        if all_vregs:
            vec_insns += 1
        for vr in all_vregs:
            dut_hex = d["vregs"].get(vr, dut_vrf[vr])
            ref_hex = r["vregs"].get(vr, ref_vrf[vr])
            if dut_hex != ref_hex:
                raise AssertionError(f"[{ctx}] VRF {vr} mismatch:\n  DUT={dut_hex}\n  REF={ref_hex}")
            dut_vrf[vr] = dut_hex
            ref_vrf[vr] = ref_hex

        # On vector memory ops, verify exact coalesced bus parity + zero duplicate stores
        if vd.is_vector_mem_insn(d["insn"]):
            raw_dmem = d["mem"]
            for t in raw_dmem:
                if t["w"]:
                    width_b = bin(t["m"]).count("1")
                    for b in range(width_b):
                        store_bytes_by_pc.setdefault(d["pc"], []).append(t["a"] + b)
            dmem = coalesce_dut_vec_mem(raw_dmem, d["insn"], r["vtype"])
            rmem = r["mem"]
            if len(dmem) != len(rmem):
                raise AssertionError(
                    f"[{ctx}] Vector mem txn count mismatch: DUT={len(dmem)} ({dmem}) vs REF={len(rmem)} ({rmem})"
                )
            for mi, (dt, rt) in enumerate(zip(dmem, rmem)):
                if dt["w"] != rt["w"]:
                    raise AssertionError(f"[{ctx}] Vector mem[{mi}] R/W mismatch: DUT={dt} REF={rt}")
                if (dt["a"] & 0xFFF) != (rt["a"] & 0xFFF):
                    raise AssertionError(
                        f"[{ctx}] Vector mem[{mi}] page-offset mismatch: DUT=0x{dt['a']:x} REF=0x{rt['a']:x}"
                    )
                if dt["w"]:
                    mask_bits = bin(dt["m"]).count("1") * 8
                    val_mask = (1 << mask_bits) - 1
                    dut_store_val = dt["d"] & val_mask
                    if dut_store_val != (rt["d"] & val_mask):
                        raise AssertionError(
                            f"[{ctx}] Vector store[{mi}] data mismatch at 0x{dt['a']:x}: "
                            f"DUT=0x{dut_store_val:x} REF=0x{rt['d'] & val_mask:x}"
                        )
            vec_mem_txns_checked += len(dmem)

    if check_zero_dup_store_pcs:
        for pc in sorted(check_zero_dup_store_pcs):
            addrs = store_bytes_by_pc.get(pc, [])
            if not addrs:
                raise AssertionError(f"Expected vector store bytes at pc=0x{pc:x}, found none")
            if len(addrs) != len(set(addrs)):
                dups = sorted({a for a in addrs if addrs.count(a) > 1})
                raise AssertionError(
                    f"Duplicate vector store bytes detected at pc=0x{pc:x}: dups={[hex(a) for a in dups]}"
                )

    return {
        "commits": len(dut_events),
        "vreg_updates": vec_insns,
        "vec_mem_txns": vec_mem_txns_checked,
        "store_bytes_by_pc": store_bytes_by_pc,
    }


# ---------------------------------------------------------------------------
# Suite A: V + Misaligned (Zicclsm) + C-ext 2B-aligned PCs
# ---------------------------------------------------------------------------
MISALIGNED_VECTOR_ASM = r"""
.section .text.init
.globl _start
_start:
    la t0, trap_handler
    csrw mtvec, t0
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0
    csrw fcsr, zero
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x0f
    csrw pmpcfg0, t0

    # Seed source pattern at 0x80003000..0x800031ff
    li a0, 0x80003000
    li t0, 0
    li t1, 512
seed_loop:
    add t2, a0, t0
    addi t3, t0, 0x11
    sb t3, 0(t2)
    addi t0, t0, 1
    blt t0, t1, seed_loop

    # 1. Unaligned unit-stride, strided, indexed, segment for e16 (+1), e32 (+1/+2/+3), e64 (+1..+7)
    li a1, 0x80003400

    # e16 at +1: unit, strided, indexed, segment
    vsetivli t0, 4, e16, m1, ta, ma
    addi s0, a0, 1
    addi s1, a1, 1
    vle16.v v1, (s0)
    vse16.v v1, (s1)
    vle16.v v2, (s1)

    li t2, 5
    vlse16.v v3, (s0), t2
    vsse16.v v3, (s1), t2
    vlse16.v v4, (s1), t2

    vid.v v10
    li t3, 3
    vmul.vx v10, v10, t3
    vadd.vi v10, v10, 1
    vluxei16.v v5, (a0), v10
    vsuxei16.v v5, (a1), v10
    vluxei16.v v6, (a1), v10

    vlseg2e16.v v8, (s0)
    vsseg2e16.v v8, (s1)
    vlseg2e16.v v12, (s1)

    # e32 at +1, +2, +3: unit, strided, indexed, segment
    vsetivli t0, 4, e32, m1, ta, ma
    addi s0, a0, 1; addi s1, a1, 1
    vle32.v v1, (s0); vse32.v v1, (s1); vle32.v v2, (s1)
    addi s0, a0, 2; addi s1, a1, 2
    vle32.v v3, (s0); vse32.v v3, (s1); vle32.v v4, (s1)
    addi s0, a0, 3; addi s1, a1, 3
    vle32.v v5, (s0); vse32.v v5, (s1); vle32.v v6, (s1)

    li t2, 7
    vlse32.v v7, (s0), t2
    vsse32.v v7, (s1), t2
    vlse32.v v8, (s1), t2

    vid.v v11
    li t3, 5
    vmul.vx v11, v11, t3
    vadd.vi v11, v11, 3
    vluxei32.v v12, (a0), v11
    vsuxei32.v v12, (a1), v11
    vluxei32.v v13, (a1), v11

    vlseg2e32.v v14, (s0)
    vsseg2e32.v v14, (s1)
    vlseg2e32.v v16, (s1)

    # e64 at +1..+7: unit + strided + indexed + segment
    vsetivli t0, 2, e64, m1, ta, ma
    li t4, 1
    li t5, 8
e64_off_loop:
    add s0, a0, t4
    add s1, a1, t4
    vle64.v v20, (s0)
    vse64.v v20, (s1)
    vle64.v v21, (s1)
    addi t4, t4, 1
    blt t4, t5, e64_off_loop

    addi s0, a0, 5; addi s1, a1, 5
    li t2, 11
    vlse64.v v22, (s0), t2
    vsse64.v v22, (s1), t2
    vlse64.v v23, (s1), t2

    vid.v v24
    li t3, 9
    vmul.vx v24, v24, t3
    vadd.vi v24, v24, 3
    vluxei64.v v25, (a0), v24
    vsuxei64.v v25, (a1), v24
    vluxei64.v v26, (a1), v24

    vlseg2e64.v v28, (s0)
    vsseg2e64.v v28, (s1)
    vlseg2e64.v v30, (s1)

    # 2. Setup Sv48 identity map for pages 0..4, leave page 5 (0x80005000) UNMAPPED
    li t0, 0x80010000
    li t1, 0x80014000
zero_pt:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, zero_pt

    li t0, 0x80013000
    li t1, ((0x80010000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80010000 + 16
    li t1, ((0x80011000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80011000
    li t1, ((0x80012000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t2, 0
    li t3, 5
    li t4, 0x80012000
map_pages:
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    ori t5, t5, 0xCF
    sd t5, 0(t4)
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, map_pages

    # Seed page 4 tail + page 5 head (physical) before entering S-mode
    li t0, 0x80004ff0
    li t1, 0
seed_cross:
    add t2, t0, t1
    addi t3, t1, 0x41
    sb t3, 0(t2)
    addi t1, t1, 1
    li t4, 48
    blt t1, t4, seed_cross

    li t0, (9 << 60) | (0x80013000 >> 12)
    csrw satp, t0
    sfence.vma

    # Enter S-mode via mret
    li t0, (3 << 11)
    csrc mstatus, t0
    li t0, (1 << 11)
    csrs mstatus, t0
    la t0, s_misaligned_entry
    csrw mepc, t0
    mret

.align 2
s_misaligned_entry:
    # 2a. Cross-page misaligned LOAD fault + vstart resume at 2-byte aligned PC (compressed prefix!)
    vsetivli t0, 4, e32, m1, ta, ma
    li a0, 0x80004ffa          # elem 0: 4ffa..4ffd (page 4); elem 1: 4ffe..5001 (crosses into unmapped page 5!)
    li s3, 0                   # trap count
.option rvc
.balign 4
    c.nop                      # pushes next 32-bit vector instruction to PC % 4 == 2!
.globl xpage_vle32_pc
xpage_vle32_pc:
    vle32.v v1, (a0)           # faults cause=13, tval=0x80005000, vstart=1; resumes cleanly
    c.nop
.option norvc
    li t0, 1
    bne s3, t0, s_fail
    csrr t0, vstart
    bnez t0, s_fail

    # Unmap page 5 via ecall a7=1
    li a7, 1
    ecall

    # 2b. Cross-page misaligned STORE fault + vstart resume + ZERO duplicate store bytes (at PC % 4 == 2!)
    vsetivli t0, 4, e32, m1, ta, ma
    li t1, 0x05040302
    vadd.vx v2, v1, t1
    li a0, 0x80004ffa
    li s3, 0
.option rvc
.balign 4
    c.nop                      # PC % 4 == 2 for vse32.v!
.globl xpage_vse32_pc
xpage_vse32_pc:
    vse32.v v2, (a0)           # elem 0 written once; elem 1 faults BEFORE writing 4ffe..4fff; resumes at vstart=1!
    c.nop
.option norvc
    li t0, 1
    bne s3, t0, s_fail
    csrr t0, vstart
    bnez t0, s_fail
    # Verify stored bytes read back identically
    vle32.v v3, (a0)
    vxor.vv v4, v2, v3
    vmv.v.i v5, 0
    vredor.vs v6, v4, v5
    vmv.x.s t0, v6
    bnez t0, s_fail

    # Unmap page 5 via ecall a7=1
    li a7, 1
    ecall

    # 2c. Cross-page misaligned fault-only-first (vle32ff.v): elem 0 succeeds, elem 1 crosses -> vl=1, NO trap!
    vsetivli t0, 4, e32, m1, ta, ma
    li s3, 0
    li a0, 0x80004ffa
    vle32ff.v v7, (a0)
    bnez s3, s_fail
    csrr t0, vl
    li t1, 1
    bne t0, t1, s_fail

    # 2d. Masked-off cross-page unaligned load & store: ZERO fault AND ZERO bus access to page 5!
    # Mask v0 = 0b0001 (only elem 0 at 0x80004ffa..4ffd is active; elems 1..3 touching page 5 are masked OFF)
    li t0, 0x01
    li t1, 0x80003f00
    sb t0, 0(t1)
    vsetivli t0, 1, e8, m1, ta, ma
    vle8.v v0, (t1)

    vsetivli t0, 4, e32, m1, ta, ma
    li s3, 0
    li a0, 0x80004ffa
    vle32.v v8, (a0), v0.t
    bnez s3, s_fail
    vse32.v v8, (a0), v0.t
    bnez s3, s_fail

    # Done! ecall a7=2 -> pass
    li a7, 2
    ecall

s_fail:
    li a7, 3
    ecall

.align 4
trap_handler:
    csrr t5, mcause
    csrr t6, mtval
    csrr t4, mepc
    li t3, 9
    beq t5, t3, handle_ecall
    addi s3, s3, 1
    li t3, 13
    beq t5, t3, map_page5
    li t3, 15
    beq t5, t3, map_page5
    j m_fail

map_page5:
    li t0, 0x80012000 + (5 * 8)
    li t1, ((0x80005000 >> 12) << 10) | 0xCF
    sd t1, 0(t0)
    sfence.vma
    mret

handle_ecall:
    li t0, 1
    beq a7, t0, unmap_page5
    li t0, 2
    beq a7, t0, m_pass
    j m_fail

unmap_page5:
    li t0, 0x80012000 + (5 * 8)
    sd zero, 0(t0)
    sfence.vma
    addi t4, t4, 4
    csrw mepc, t4
    mret

m_pass:
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
1:  j 1b

m_fail:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
2:  j 2b
"""


# ---------------------------------------------------------------------------
# Suite B: V + H (Sv39x4) + Ssstateen + Ssnpm/Supm + Svpbmt + Svnapot + Svinval
#          + C/Zcb/Zcmop + B + Zicond/Zimop + Zfa/Zfhmin + CBO/Zawrs + Counters/Sstc
# ---------------------------------------------------------------------------
HYPERVISOR_FULL_RVA23_ASM = r"""
.option norvc
.section .text.init
.globl _start
_start:
    la t0, m_trap_handler
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x0f
    csrw pmpcfg0, t0

    # Verify mideleg read-only-1 bits under H-ext (SGEI/VSEI/VSTI/VSSI = 0x1444)
    csrr t0, mideleg
    li t1, 0x1444
    bne t0, t1, m_fail
    csrw mideleg, zero
    csrr t0, mideleg
    bne t0, t1, m_fail
    li t0, -1
    csrw mideleg, t0
    csrr t0, mideleg
    li t2, 0x3666
    bne t0, t2, m_fail
    csrw mideleg, zero
    csrr t0, mideleg
    bne t0, t1, m_fail

    # Delegate VU ecall (8), VS ecall (10), guest page faults (20,21,23), virtual instruction (22) to HS-mode
    # Keep illegal instruction (2) in M-mode so M-mode distinguishes cause=2 vs HS-mode cause=22!
    li t0, (1 << 8) | (1 << 10) | (1 << 20) | (1 << 21) | (1 << 22) | (1 << 23)
    csrw medeleg, t0

    # Enable menvcfg: STCE(63) | PBMTE(62) | CBZE(7) | CBCFE(6) | CBIE=3(5:4)
    li t0, (1 << 63) | (1 << 62) | 0xf0
    csrw menvcfg, t0
    # Enable mcounteren: CY|TM|IR|HPM3|HPM4
    li t0, 0x1f
    csrw mcounteren, t0
    # Start with mstateen0 = 0 to test cause=2 trapping before enabling ENVCFG(62) and SE0(63)
    csrw mstateen0, zero
    # Start with mstatus.VS=0, FS=Initial(1)
    li t0, (1 << 13)
    csrs mstatus, t0
    csrw fcsr, zero

    # Build four-level identity mappings. The 16 KiB G root starts at 0x8003c000.
    li t0, 0x80030000
    li t1, 0x80040000
zero_hpt:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, zero_hpt

    li t0, 0x8003c000
    li t1, ((0x80030000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80039000
    li t1, ((0x80036000 >> 12) << 10) | 1
    sd t1, 0(t0)
    # G-stage L2[2] -> L1 (0x80034000), L1[0] -> L0 (0x80035000)
    li t0, 0x80030000 + 16
    li t1, ((0x80034000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80034000
    li t1, ((0x80035000 >> 12) << 10) | 1
    sd t1, 0(t0)

    # Map G-stage pages 0..0x3f (0x80000000..0x8003ffff) with U=1 RWXAD (0xDF), EXCEPT:
    # - Page 0x09 (0x80009000): UNMAPPED (G-stage fault target!)
    # - Page 0x0a (0x8000a000): Svpbmt NC (PBMT=1 << 61)
    # - Pages 0x20..0x2f (0x80020000..0x8002ffff): Svnapot 64 KiB contiguous PTE (N=1<<63, PPN[3:0]=8)
    li t2, 0
    li t3, 0x40
    li t4, 0x80035000
g_map_loop:
    li t5, 9
    beq t2, t5, g_map_next
    li t5, 0x20
    blt t2, t5, g_map_4k
    li t5, 0x30
    bge t2, t5, g_map_4k
    # Svnapot 64 KiB PTE for 0x80020000..0x8002ffff
    li t5, (0x80020 | 0x8)
    slli t5, t5, 10
    ori t5, t5, 0xDF
    li t6, (1 << 63)
    or t5, t5, t6
    sd t5, 0(t4)
    j g_map_next
g_map_4k:
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    ori t5, t5, 0xDF
    li t6, 0x0a
    bne t2, t6, g_store
    li t6, (1 << 61)           # Svpbmt NC
    or t5, t5, t6
g_store:
    sd t5, 0(t4)
g_map_next:
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, g_map_loop

    # VS-stage L2[2] -> L1 (0x80037000), L1[0] -> L0 (0x80038000)
    li t0, 0x80036000 + 16
    li t1, ((0x80037000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80037000
    li t1, ((0x80038000 >> 12) << 10) | 1
    sd t1, 0(t0)
    # Map VS-stage pages 0..0x3f:
    # - Pages 0..1: S-mode executable/RW (U=0 -> 0xCF) for VS-mode code/tohost
    # - Pages 2..0x1f: U=1 RWXAD (0xDF) for VU-mode code (page 2) & data (accessible from VS via SUM=1)
    # - Page 0x0a: Svpbmt NC (PBMT=1 << 61)
    # - Pages 0x20..0x2f: Svnapot 64 KiB PTE (N=1<<63, PPN[3:0]=8, U=1 -> 0xDF)
    li t2, 0
    li t3, 0x40
    li t4, 0x80038000
vs_map_loop:
    li t5, 0x20
    blt t2, t5, vs_map_4k
    li t5, 0x30
    bge t2, t5, vs_map_4k
    li t5, (0x80020 | 0x8)
    slli t5, t5, 10
    ori t5, t5, 0xDF
    li t6, (1 << 63)
    or t5, t5, t6
    sd t5, 0(t4)
    j vs_map_next
vs_map_4k:
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    li t6, 2
    blt t2, t6, vs_sup_leaf
    ori t5, t5, 0xDF
    j vs_chk_nc
vs_sup_leaf:
    ori t5, t5, 0xCF
vs_chk_nc:
    li t6, 0x0a
    bne t2, t6, vs_store
    li t6, (1 << 61)
    or t5, t5, t6
vs_store:
    sd t5, 0(t4)
vs_map_next:
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, vs_map_loop

    # Seed page 9 (physical 0x80009000) and page 0x0a (NC) and 0x20 (NAPOT)
    li t0, 0x80009000
    li t1, 0x11223344
    sw t1, 0(t0); sw t1, 4(t0); sw t1, 8(t0); sw t1, 12(t0)
    li t0, 0x8000a000
    li t1, 0x55667788
    sw t1, 0(t0); sw t1, 4(t0); sw t1, 8(t0); sw t1, 12(t0)
    li t0, 0x80020000
    li t1, 0x99aabbcc
    sw t1, 0(t0); sw t1, 4(t0); sw t1, 8(t0); sw t1, 12(t0)

    # Configure M-mode mcountinhibit (deterministic across DUT & Spike)
    li t0, 0x18                # inhibit HPM3 & HPM4
    csrw mcountinhibit, t0
    csrr t1, scountovf
    bnez t1, m_fail

    # Enter HS-mode via mret
    li t0, (3 << 11)
    csrc mstatus, t0
    li t0, (1 << 11)
    csrs mstatus, t0
    la t0, hs_entry
    csrw mepc, t0
    mret

hs_entry:
    la t0, hs_trap_handler
    csrw stvec, t0
    # Configure G-stage hgatp = Sv48x4 | (0x8003c000 >> 12)
    li t0, (9 << 60) | (0x8003c000 >> 12)
    csrw hgatp, t0
    # Configure VS-stage vsatp = Sv48 | (0x80039000 >> 12)
    li t0, (9 << 60) | (0x80039000 >> 12)
    csrw vsatp, t0
    .option push
    .option arch, +h
    hfence.vvma zero, zero
    hfence.gvma zero, zero
    .option pop
    # Exercise Svinval in HS-mode: sfence.w.inval, hinval.vvma, hinval.gvma, sfence.inval.ir
    sfence.w.inval
    hinval.vvma zero, zero
    hinval.gvma zero, zero
    sfence.inval.ir

    # Verify HS-mode access to henvcfg traps cause=2 when mstateen0.ENVCFG==0
    li s0, 0
    csrr t0, henvcfg
    li t1, 2
    bne s0, t1, hs_fail

    # Verify HS-mode access to hstateen0 traps cause=2 when mstateen0.SE0==0
    li s0, 0
    csrr t0, hstateen0
    li t1, 2
    bne s0, t1, hs_fail

    # Ask M-mode (ecall a7=20) to set mstateen0 = ENVCFG(62) | SE0(63)
    li a7, 20
    ecall

    # Now HS-mode can write henvcfg: STCE(63) | PBMTE(62) | PMM=2(33:32) | CBZE(7) | CBCFE(6) | CBIE=3(5:4)
    li t0, (1 << 63) | (1 << 62) | (2 << 32) | 0xf0
    csrw henvcfg, t0
    # Leave hstateen0 = 0 initially to test cause=22 in VS-mode!
    csrw hstateen0, zero
    # Leave hcounteren = 0 initially to test cause=22 for stimecmp in VS-mode!
    csrw hcounteren, zero
    li t0, -1
    csrw vstimecmp, t0
    li t0, 0x1000
    csrw htimedelta, t0

    # Set vsstatus.VS=Initial(1), FS=Initial(1), SUM=1(18) (while mstatus.VS is still 0!)
    li t0, (1 << 9) | (1 << 13) | (1 << 18)
    csrw vsstatus, t0

    # Prepare HS -> VS entry via sret (hstatus.SPV=1, hstatus.SPVP=1, sstatus.SPP=1)
    li t0, (1 << 7) | (1 << 8)
    csrs hstatus, t0
    li t0, (1 << 8)
    csrs sstatus, t0
    la t0, vs_entry
    csrw sepc, t0
    sret

vs_entry:
    la t0, vs_trap_handler
    csrw stvec, t0

    # 1. mstatus.VS==0, vsstatus.VS==1 -> vector op & CSR MUST trap cause=2 (handled in M-mode, s0=2)
    li s0, 0
    vsetivli t0, 4, e32, m1, ta, ma
    li t1, 2
    bne s0, t1, vs_fail
    li s0, 0
    csrr t0, vlenb
    li t1, 2
    bne s0, t1, vs_fail

    # Ask M-mode (via HS -> M or direct M-mode via a7=21): set mstatus.VS=1, vsstatus.VS=0
    li a7, 21
    ecall
    # 2. mstatus.VS==1, vsstatus.VS==0 -> vector op & CSR MUST trap cause=2!
    li s0, 0
    vsetivli t0, 4, e32, m1, ta, ma
    li t1, 2
    bne s0, t1, vs_fail
    li s0, 0
    csrr t0, vlenb
    li t1, 2
    bne s0, t1, vs_fail

    # Ask HS/M (ecall a7=22): set mstatus.VS=1, vsstatus.VS=1, mstateen0=0
    li a7, 22
    ecall
    # 3. mstateen0==0 -> VS-mode csrr senvcfg & sstateen0 trap cause=2!
    li s0, 0
    csrr t0, senvcfg
    li t1, 2
    bne s0, t1, vs_fail
    li s0, 0
    csrr t0, sstateen0
    li t1, 2
    bne s0, t1, vs_fail

    # Ask HS/M (ecall a7=23): set mstateen0=(SE0|ENVCFG), hstateen0=0
    li a7, 23
    ecall
    # 4. mstateen0=1, hstateen0=0 -> VS-mode csrr senvcfg & sstateen0 trap cause=22 (Virtual Instruction)!
    li s1, 0
    csrr t0, senvcfg
    li t1, 22
    bne s1, t1, vs_fail
    li s1, 0
    csrr t0, sstateen0
    li t1, 22
    bne s1, t1, vs_fail

    # Also hcounteren.TM==0 -> VS-mode csrr stimecmp traps cause=22!
    li s1, 0
    csrr t0, stimecmp
    li t1, 22
    bne s1, t1, vs_fail

    # Ask HS (ecall a7=24): enable hstateen0=(SE0|ENVCFG) and hcounteren=0x1f
    li a7, 24
    ecall
    # Now senvcfg, sstateen0, stimecmp (aliases vstimecmp) succeed in VS-mode!
    li t0, (2 << 32) | 0xf0    # Supm PMM=2 for VU-mode + CBZE|CBCFE|CBIE=3
    csrw senvcfg, t0
    csrr t1, senvcfg
    bne t0, t1, vs_fail
    csrr t0, sstateen0
    bnez t0, vs_fail
    li t0, 0x0000123456789abc
    csrw stimecmp, t0
    csrr t1, stimecmp
    bne t0, t1, vs_fail
    li t0, -1
    csrw stimecmp, t0
    li t0, 0x1f
    csrw scounteren, t0

    # 5. VS-mode vector execution across:
    #    - Normal WB page with Ssnpm tagged pointer (top 7 bits = 0x5a << 57 -> masked off by henvcfg.PMM=2!)
    #    - Svpbmt NC page (0x8000a000) with tagged pointer
    #    - Svnapot 64 KiB page (0x80020000) with tagged pointer + misaligned offset +2
    #    - V + Zvfhmin + Zvbb + Zvkt
    vsetivli t0, 4, e32, m1, ta, ma
    li s2, (0x5a << 57)

    # 5a. Svpbmt NC page vector load + Zvbb (vrev8, vrol, vandn, vclz) + store
    li t0, 0x8000a000
    or a0, t0, s2              # tagged VA: 0x5a << 57 | 0x8000a000
    vle32.v v1, (a0)
    vrev8.v v2, v1
    vror.vi v3, v2, 5
    vandn.vv v4, v3, v1
    vclz.v v5, v4
    vadd.vv v6, v4, v5
    addi a1, a0, 0x40
    vse32.v v6, (a1)
    vle32.v v7, (a1)
    vxor.vv v8, v6, v7
    vmv.v.i v9, 0
    vredor.vs v10, v8, v9
    vmv.x.s t0, v10
    bnez t0, vs_fail

    # 5b. Svnapot 64 KiB page (0x80020000 + 0x5002 -> misaligned inside NAPOT block!) with tagged pointer
    li t0, 0x80025002
    or a2, t0, s2
    vse32.v v6, (a2)
    vle32.v v11, (a2)
    vxor.vv v12, v6, v11
    vredor.vs v13, v12, v9
    vmv.x.s t0, v13
    bnez t0, vs_fail

    # 5c. Vector FP + Zvfhmin (FP32 -> FP16 -> FP32 -> FP64)
    li t0, 0x3fc00000          # 1.5f
    fmv.w.x ft0, t0
    li t0, 0x40000000          # 2.0f
    fmv.w.x ft1, t0
    vfmv.v.f v14, ft0
    vfmv.v.f v15, ft1
    vfmacc.vf v14, ft1, v15    # 5.5f
    vsetivli t0, 4, e16, mf2, ta, ma
    vfncvt.f.f.w v16, v14
    vfwcvt.f.f.v v17, v16
    vsetivli t0, 4, e32, m1, ta, ma
    vfwcvt.f.f.v v18, v17

    # Verify vsstatus.VS became Dirty (3 << 9) and SD == 1
    csrr t0, sstatus           # reads vsstatus in VS-mode
    srli t1, t0, 9
    andi t1, t1, 3
    li t2, 3
    bne t1, t2, vs_fail
    bgez t0, vs_fail           # SD bit 63 must be 1

    # 6. VS-mode G-stage Guest Page Fault on vector LOAD (cause=21) and STORE (cause=23)
    #    Check htval == (gpa >> 2), hstatus.GVA == 1, and vstart resume!
    vsetivli t0, 4, e32, m1, ta, ma
    li s1, 0                   # HS trap cause witness
    li s3, 0                   # HS htval witness
    li s4, 0                   # HS hstatus.GVA witness
    li t0, 0x80008ff8          # elem 0,1 on mapped page 8; elem 2,3 on UNMAPPED G-stage page 9 (0x80009000)!
    or a3, t0, s2              # tagged VA
    vle32.v v20, (a3)          # faults cause=21, htval=(0x80009000>>2), GVA=1, vstart=2 -> HS maps page 9 -> resumes!
    li t0, 21
    bne s1, t0, vs_fail
    li t0, (0x80009000 >> 2)
    bne s3, t0, vs_fail
    li t0, 1
    bne s4, t0, vs_fail
    csrr t0, vstart
    bnez t0, vs_fail

    # Ask HS (ecall a7=25) to unmap G-stage page 9
    li a7, 25
    ecall

    li s1, 0; li s3, 0; li s4, 0
    vse32.v v6, (a3)           # faults cause=23, htval=(0x80009000>>2), GVA=1, vstart=2 -> HS maps page 9 -> resumes!
    li t0, 23
    bne s1, t0, vs_fail
    li t0, (0x80009000 >> 2)
    bne s3, t0, vs_fail
    li t0, 1
    bne s4, t0, vs_fail
    csrr t0, vstart
    bnez t0, vs_fail

    # 7. VS-mode scalar RVA23 extensions: C + Zcb + Zcmop + Zba/Zbb/Zbs + Zicond + Zimop + Zfa + Zfhmin + CBO + Zawrs + Svinval
    # Zba / Zbb / Zbs
    li t0, 0x12345678
    li t1, 5
    sh2add t2, t1, t0
    add.uw t2, t2, t1
    rol t3, t2, t1
    rev8 t3, t3
    clz t4, t3
    cpop t5, t3
    bset t6, t4, t1
    bext t6, t6, t1
    binv t6, t6, t1
    bclr t6, t6, t1
    # Zicond
    czero.eqz t0, t2, t6
    czero.nez t1, t2, t5
    # Zimop + Zcmop
    mop.r.0 t0, t2
    bnez t0, vs_fail
    mop.rr.0 t0, t2, t3
    bnez t0, vs_fail
.option push
.option rvc
.option arch, +c, +zcb, +zcmop
    c.mop.1
    # C + Zcb
    li a0, 0x80008100
    li a1, 0xabcd
    c.sh a1, 0(a0)
    c.lhu a2, 0(a0)
    c.zext.h a2
    c.lh a3, 0(a0)
    c.sb a1, 2(a0)
    c.lbu a4, 2(a0)
    c.zext.b a4
    c.sext.b a4
    c.sext.h a2
    c.zext.w a2
    c.not a2
    c.mul a2, a4
.option pop
    # Zfa + Zfhmin
    fli.s ft2, 1.0
    fli.d ft3, 2.0
    fminm.s ft4, ft2, ft0
    fmaxm.d ft5, ft3, ft3
    fround.s ft6, ft4
    fleq.d t0, ft3, ft5
    fcvtmod.w.d t1, ft5, rtz
    fcvt.h.s ft7, ft2
    li a0, 0x80008120
    fsh ft7, 0(a0)
    flh ft8, 0(a0)
    fcvt.s.h ft9, ft8
    fcvt.d.h ft10, ft8
    fcvt.h.d ft11, ft10
    # Zicboz + Zicbom + Zicbop + Zawrs + Svinval
    li a0, 0x80008200
    li t0, -1
    sd t0, 0(a0)
    cbo.zero 0(a0)
    ld t0, 0(a0)
    bnez t0, vs_fail
    li t0, 0xdeadbeef
    sd t0, 0(a0)
    cbo.clean 0(a0)
    cbo.flush 0(a0)
    prefetch.r 0(a0)
    cbo.inval 0(a0)
    # Zawrs: lr.d then wrs.sto with cleared reservation (sc.d invalidates reservation first -> wrs.sto retires immediately!)
    lr.d t0, (a0)
    sc.d t1, t0, (a0)
    wrs.sto
    # Svinval in VS-mode
    sfence.w.inval
    sinval.vma zero, zero
    sfence.inval.ir

    # 8. Enter VU-mode via sret (vsstatus.SPP=0) and exercise Supm + V + Zcb + Zicond + Zfa!
    li t0, (1 << 8)
    csrc sstatus, t0
    la t0, vu_entry
    csrw sepc, t0
    sret

vs_fail:
    li a7, 98
    ecall

.align 4
vs_trap_handler:
    j vs_fail

.align 4
hs_trap_handler:
    csrr t5, scause
    csrr t4, sepc
    li t3, 22
    beq t5, t3, hs_virtual_insn
    li t3, 21
    beq t5, t3, hs_gpf
    li t3, 23
    beq t5, t3, hs_gpf
    li t3, 10
    beq t5, t3, hs_vs_ecall
    li t3, 8
    beq t5, t3, hs_vu_ecall
    j hs_fail

hs_virtual_insn:
    mv s1, t5
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_gpf:
    mv s1, t5
    csrr s3, htval
    csrr t0, hstatus
    srli s4, t0, 6
    andi s4, s4, 1
    # Map G-stage page 9 (0x80009000) and invalidate via Svinval
    li t0, 0x80035000 + (9 * 8)
    li t1, ((0x80009000 >> 12) << 10) | 0xDF
    sd t1, 0(t0)
    sfence.w.inval
    hinval.gvma zero, zero
    sfence.inval.ir
    sret

hs_vs_ecall:
    li t0, 24
    beq a7, t0, hs_enable_hstateen
    li t0, 25
    beq a7, t0, hs_unmap_g9
    li t0, 98
    beq a7, t0, hs_fail
    # Forward a7=21/22/23 to M-mode, then reload sepc (M-mode handler uses t4)
    ecall
    csrr t4, sepc
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_enable_hstateen:
    li t0, (1 << 63) | (1 << 62)
    csrw hstateen0, t0
    li t0, 0x1f
    csrw hcounteren, t0
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_unmap_g9:
    li t0, 0x80035000 + (9 * 8)
    sd zero, 0(t0)
    sfence.w.inval
    hinval.gvma zero, zero
    sfence.inval.ir
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_vu_ecall:
    li t0, 40
    beq a7, t0, hs_vu_cnt_s0
    li t0, 41
    beq a7, t0, hs_vu_cnt_h0
    li t0, 42
    beq a7, t0, hs_vu_cbo_s0
    li t0, 43
    beq a7, t0, hs_vu_cbo_h0
    li t0, 44
    beq a7, t0, hs_vu_m_zero
    li t0, 99
    bne a7, t0, hs_fail
    # Verify mstatus.VS is also Dirty(3) via M-mode (ecall a7=30) and pass!
    li a7, 30
    ecall
    j hs_fail

hs_vu_cnt_s0:
    li t0, 7
    csrw hcounteren, t0
    csrw scounteren, zero
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_vu_cnt_h0:
    csrw hcounteren, zero
    csrw scounteren, zero
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_vu_cbo_s0:
    li t0, (1 << 63) | (1 << 62) | (2 << 32) | 0xf0
    csrw henvcfg, t0
    li t0, (2 << 32)
    csrw senvcfg, t0
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_vu_cbo_h0:
    li t0, (1 << 63) | (1 << 62) | (2 << 32)
    csrw henvcfg, t0
    li t0, (2 << 32)
    csrw senvcfg, t0
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_vu_m_zero:
    ecall
    csrr t4, sepc
    addi t4, t4, 4
    csrw sepc, t4
    sret

hs_fail:
    li a7, 98
    ecall

.align 4
m_trap_handler:
    csrr t5, mcause
    csrr t4, mepc
    li t3, 2
    beq t5, t3, m_illegal
    li t3, 9
    beq t5, t3, m_hs_ecall
    j m_fail

m_illegal:
    mv s0, t5
    addi t4, t4, 4
    csrw mepc, t4
    mret

m_hs_ecall:
    li t0, 20
    beq a7, t0, m_set_mstateen
    li t0, 21
    beq a7, t0, m_vs1_gvs0
    li t0, 22
    beq a7, t0, m_vs1_gvs1_ms0
    li t0, 23
    beq a7, t0, m_ms1_hs0
    li t0, 30
    beq a7, t0, m_check_dirty_pass
    li t0, 44
    beq a7, t0, m_clear_cnt_cbo
    j m_fail

m_set_mstateen:
    li t0, (1 << 63) | (1 << 62)
    csrw mstateen0, t0
    addi t4, t4, 4
    csrw mepc, t4
    mret

m_vs1_gvs0:
    li t0, (3 << 9)
    csrc mstatus, t0
    csrc vsstatus, t0
    li t0, (1 << 9)
    csrs mstatus, t0
    addi t4, t4, 4
    csrw mepc, t4
    mret

m_vs1_gvs1_ms0:
    li t0, (3 << 9)
    csrc mstatus, t0
    csrc vsstatus, t0
    li t0, (1 << 9)
    csrs mstatus, t0
    csrs vsstatus, t0
    csrw mstateen0, zero
    addi t4, t4, 4
    csrw mepc, t4
    mret

m_ms1_hs0:
    li t0, (1 << 63) | (1 << 62)
    csrw mstateen0, t0
    csrw hstateen0, zero
    addi t4, t4, 4
    csrw mepc, t4
    mret

m_clear_cnt_cbo:
    csrw mcounteren, zero
    li t0, 0xf0
    csrc menvcfg, t0
    addi t4, t4, 4
    csrw mepc, t4
    mret

m_check_dirty_pass:
    csrr t0, mstatus
    srli t1, t0, 9
    andi t1, t1, 3
    li t2, 3
    bne t1, t2, m_fail
    bgez t0, m_fail
    j m_pass

m_pass:
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
1:  j 1b

m_fail:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
2:  j 2b

.section .data.vu,"ax",@progbits
.align 12
vu_entry:
    # VU-mode Supm (senvcfg.PMM=2) tagged vector load/store + V + Zcb + Zicond + Zfa
    vsetivli t0, 4, e32, m1, ta, ma
    li t0, (0x33 << 57) | 0x80025100   # tagged VA in Svnapot 64 KiB page!
    vse32.v v6, (t0)
    vle32.v v22, (t0)
    vxor.vv v23, v6, v22
    vmv.v.i v24, 0
    vredor.vs v25, v23, v24
    vmv.x.s t1, v25
    bnez t1, vu_fail
    czero.eqz t2, t0, t1
    fli.s ft0, 0.5
    # VU counter & CBO trap classification (verified against Spike 1.1.0):
    # HS-qualified counter/CBO traps raise cause=22; RO-CSR writes and m*=0 raise cause=2.
    li a0, 0x80025100
    li a7, 40
    ecall
    li s0, 0
    li s1, 0
    csrr t2, cycle
    li t1, 22
    bne s1, t1, vu_fail
    bnez s0, vu_fail
    li s0, 0
    li s1, 0
    csrrw t2, cycle, zero
    li t1, 2
    bne s0, t1, vu_fail
    bnez s1, vu_fail
    li a7, 41
    ecall
    li s0, 0
    li s1, 0
    csrr t2, cycle
    li t1, 22
    bne s1, t1, vu_fail
    bnez s0, vu_fail
    li s0, 0
    li s1, 0
    csrrw t2, cycle, zero
    li t1, 2
    bne s0, t1, vu_fail
    bnez s1, vu_fail
    li a7, 42
    ecall
    li s0, 0
    li s1, 0
    cbo.zero 0(a0)
    li t1, 22
    bne s1, t1, vu_fail
    bnez s0, vu_fail
    li s0, 0
    li s1, 0
    cbo.clean 0(a0)
    li t1, 22
    bne s1, t1, vu_fail
    bnez s0, vu_fail
    li s0, 0
    li s1, 0
    cbo.inval 0(a0)
    li t1, 22
    bne s1, t1, vu_fail
    bnez s0, vu_fail
    li a7, 43
    ecall
    li s0, 0
    li s1, 0
    cbo.zero 0(a0)
    li t1, 22
    bne s1, t1, vu_fail
    bnez s0, vu_fail
    li a7, 44
    ecall
    li s0, 0
    li s1, 0
    csrr t2, cycle
    li t1, 2
    bne s0, t1, vu_fail
    bnez s1, vu_fail
    li s0, 0
    li s1, 0
    cbo.zero 0(a0)
    li t1, 2
    bne s0, t1, vu_fail
    bnez s1, vu_fail
    # Return to HS-mode via VU ecall (cause=8, medeleg bit 8 -> wait: set medeleg bit 8 too!)
    li a7, 99
    ecall

vu_fail:
    li a7, 98
    ecall
"""


# ---------------------------------------------------------------------------
# Suite B2: Live Sstc Timer Interrupt Self-Check (STIP & VSTIP with timeTick)
# ---------------------------------------------------------------------------
SSTC_LIVE_ASM = r"""
.option norvc
.section .text.init
.globl _start
_start:
    la t0, m_trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x0f
    csrw pmpcfg0, t0
    # Delegate STIP(5) and VSTIP(6) to HS-mode; hideleg VSTIP(6) to VS-mode
    li t0, (1 << 5) | (1 << 6)
    csrw mideleg, t0
    li t0, (1 << 6)
    csrw hideleg, t0
    li t0, (1 << 63)
    csrw menvcfg, t0           # STCE=1
    li t0, 0x07
    csrw mcounteren, t0
    li t0, (1 << 63) | (1 << 62)
    csrw mstateen0, t0
    # Verify writable HPM3 counter + mhpmevent3 + scountovf on DUT
    li t0, 0x18
    csrw mcountinhibit, t0
    li t0, 2
    csrw mhpmevent3, t0
    li t0, 0x123456
    csrw mhpmcounter3, t0
    csrr t1, mhpmcounter3
    bne t0, t1, fail_trap
    csrr t1, scountovf
    bnez t1, fail_trap
    # Enter HS-mode
    li t0, (3 << 11)
    csrc mstatus, t0
    li t0, (1 << 11)
    csrs mstatus, t0
    la t0, hs_sstc
    csrw mepc, t0
    mret

hs_sstc:
    la t0, hs_trap
    csrw stvec, t0
    li t0, (1 << 63)
    csrw henvcfg, t0           # STCE=1 for VS
    li t0, 0x07
    csrw hcounteren, t0
    csrw htimedelta, zero
    li s0, 0                   # STIP witnessed
    # Arm stimecmp = time + 4
    rdtime t0
    addi t0, t0, 4
    csrw stimecmp, t0
    li t0, (1 << 5)
    csrs sie, t0
    li t0, (1 << 1)
    csrs sstatus, t0           # SIE=1
wait_stip:
    beqz s0, wait_stip
    # Disable STIP
    li t0, -1
    csrw stimecmp, t0
    li t0, (1 << 1)
    csrc sstatus, t0

    # Now enter VS-mode and verify vstimecmp -> VSTIP (delivered as cause=0x8000000000000005 in VS)
    li t0, (1 << 7) | (1 << 8)
    csrs hstatus, t0
    li t0, (1 << 8)
    csrs sstatus, t0
    la t0, vs_sstc
    csrw sepc, t0
    sret

vs_sstc:
    la t0, vs_trap
    csrw stvec, t0
    li s1, 0
    rdtime t0
    addi t0, t0, 4
    csrw stimecmp, t0          # writes vstimecmp
    li t0, (1 << 5)
    csrs sie, t0               # vsie.STIE
    li t0, (1 << 1)
    csrs sstatus, t0           # vsstatus.SIE
wait_vstip:
    beqz s1, wait_vstip
    li t0, -1
    csrw stimecmp, t0
    ecall                      # exits to M-mode via medeleg=0

.align 4
hs_trap:
    csrr t0, scause
    li t1, (1 << 63) | 5
    bne t0, t1, fail_trap
    li s0, 1
    li t0, -1
    csrw stimecmp, t0
    sret

.align 4
vs_trap:
    csrr t0, scause
    li t1, (1 << 63) | 5
    bne t0, t1, fail_trap
    li s1, 1
    li t0, -1
    csrw stimecmp, t0
    sret

.align 4
m_trap:
    csrr t0, mcause
    li t1, 10                  # VS ecall
    bne t0, t1, fail_trap
    li t0, 1
    bne s0, t0, fail_trap
    bne s1, t0, fail_trap
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
1:  j 1b

fail_trap:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
2:  j 2b
"""


VECTOR_TIMER_ASM = r"""
.option norvc
.section .text.init
.globl _start, irq_vsetvli, irq_vfmul, irq_vadd, irq_vfmacc, irq_store, signature
_start:
    la t0, unexpected_trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x0f
    csrw pmpcfg0, t0
    li t0, 1 << 5
    csrw mideleg, t0
    csrw mie, t0
    li t0, 1 << 63
    csrw menvcfg, t0
    csrwi mcounteren, 2           # Permit S-mode to disarm stimecmp
    li t0, 2
    csrw stimecmp, t0
    la t0, timer_handler
    csrw stvec, t0
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, (1 << 11) | (1 << 13) | (1 << 9) | (1 << 1)
    csrs mstatus, t0
    la t0, supervisor
    csrw mepc, t0
    mret

supervisor:
    vsetivli zero, 4, e64, m1, ta, ma
    li t0, 0x4008000000000000    # 3.0
    vmv.v.x v1, t0
    vmv.v.x v3, t0
    vmv.v.i v2, 3
    li t0, 0x4000000000000000    # 2.0
    vmv.v.x v4, t0
    fmv.d.x ft0, t0
    la s0, signature
    addi s1, s0, 16
    addi s2, s0, 32
    csrwi vstart, 1
    li t0, 1 << 9
    csrc sstatus, t0             # VS Dirty -> Clean
    li a0, 2
irq_vsetvli:
    vsetvli a0, a0, e64, m1, tu, mu
irq_vfmul:
    vfmul.vf v1, v1, ft0
irq_vadd:
    vadd.vv v2, v2, v2
irq_vfmacc:
    vfmacc.vv v3, v4, v4
irq_store:
    vse64.v v1, (s0)
    vse64.v v2, (s1)
    vse64.v v3, (s2)
    li t0, 1
exit_test:
    la t1, tohost
    sd t0, 0(t1)
1:  j 1b

.balign 4
timer_handler:
    li t6, -1
    csrw stimecmp, t6
    sret
unexpected_trap:
    li t0, 3
    j exit_test

.section .data
.balign 64
signature:
    .zero 48
"""


def run_vector_timer_sweep(
    sim: Path,
    work_dir: Path,
    timing,
    jobs: int = 1,
    budget: _SlotBudget | None = None,
) -> tuple[int, dict[str, float]]:
    elf, binary = assemble_rva23_elf(VECTOR_TIMER_ASM, work_dir, "vector_timer")
    ops = ("vsetvli", "vfmul", "vadd", "vfmacc", "store")
    pcs = {op: elf_symbol(elf, "irq_" + op) for op in ops}
    signature = elf_symbol(elf, "signature")
    # Two elements per store. Comparing all accepted writes catches even an
    # idempotent store replay that a final RAM signature would hide.
    expected = [0x4018000000000000] * 2 + [6] * 2 + [0x401c000000000000] * 2

    def check_result(events):
        stores = [(t["a"] - signature, t["m"], t["d"]) for e in events for t in e["mem"]
                  if t["w"] and t["a"] != TOHOST_ADDR]
        assert stores == [(8 * i, 0xff, value) for i, value in enumerate(expected)], (
            f"signature writes (offset, mask, value): {[(a, hex(m), hex(d)) for a, m, d in stores]}"
        )
        vset, = [e for e in events if e["pc"] == pcs["vsetvli"] and not e["trap"]]
        assert (vset["rd_val"], vset["vl"], vset["vtype"], vset["vstart"], vset["vs"]) == (2, 2, 0x18, 0, 3)

    ctrl_t: dict[str, float] = {"sim": 0.0, "check": 0.0}
    if budget is not None:
        with budget.acquire(1):
            control = run_dut_rva23(sim, binary, work_dir / "control.jsonl", max_cycles=5000, timing=ctrl_t)
    else:
        control = run_dut_rva23(sim, binary, work_dir / "control.jsonl", max_cycles=5000, timing=ctrl_t)
    t_chk = perf_counter()
    assert not any(e["trap"] for e in control)
    check_result(control)
    ctrl_t["check"] += perf_counter() - t_chk

    sweep_jobs: list[tuple[str, int, int, int]] = []
    for op, pc in pcs.items():
        retired, = [e["cycle"] for e in control if e["pc"] == pc]
        # The first tick is at reset release. The second raises STIP on
        # the following cycle. Sweep both sides of the three drain cycles.
        for offset in range(-4, 2):
            sweep_jobs.append((op, pc, offset, retired + offset))

    def _run_one(job: tuple[str, int, int, int]) -> tuple[str, float, float, float, str | None]:
        op, pc, offset, tick = job
        local_t: dict[str, float] = {"sim": 0.0, "check": 0.0}
        t_wall = monotonic()
        if budget is not None:
            with budget.acquire(1):
                events = run_dut_rva23(
                    sim, binary, work_dir / f"{op}_{offset}.jsonl",
                    max_cycles=5000, tick_period=tick, timing=local_t,
                )
        else:
            events = run_dut_rva23(
                sim, binary, work_dir / f"{op}_{offset}.jsonl",
                max_cycles=5000, tick_period=tick, timing=local_t,
            )
        t_c0 = perf_counter()
        irq, = [e for e in events if e["trap"]]
        assert (irq["priv"], irq["cause"]) == (1, (1 << 63) | 5), irq
        sret, = [e for e in events if e["insn"] == 0x10200073]
        assert sret["next_pc"] == irq["pc"], (irq, sret)
        failure: str | None = None
        try:
            check_result(events)
            if op == "vsetvli" and offset <= -4 and irq["pc"] == pc:
                # Direct vsetvli completes in under four cycles; an earlier tick may
                # trap cleanly before issue, leaving pre-vsetvli CSR state intact.
                assert (irq["vl"], irq["vtype"], irq["vstart"], irq["vs"]) == (4, 0xd8, 1, 2)
            else:
                # Once in flight, even vsetvli must retire before the trap.
                assert irq["pc"] > pc, "interrupted before vector retirement"
                assert (irq["vl"], irq["vtype"], irq["vstart"], irq["vs"]) == (2, 0x18, 0, 3)
        except AssertionError as exc:
            failure = f"{op} tick={tick} offset={offset} sepc={irq['pc']:#x}: {exc}"
        local_t["check"] += perf_counter() - t_c0
        return f"{op}_{offset}", round(monotonic() - t_wall, 3), local_t["sim"], local_t["check"], failure

    if jobs <= 1:
        results = [_run_one(j) for j in sweep_jobs]
    else:
        with ThreadPoolExecutor(max_workers=min(jobs, len(sweep_jobs))) as pool:
            results = list(pool.map(_run_one, sweep_jobs))

    failures: list[str] = []
    phase_seconds: dict[str, float] = {}
    sim_total = ctrl_t["sim"]
    check_total = ctrl_t["check"]
    for label, wall_dt, sim_dt, chk_dt, err in results:
        phase_seconds[label] = wall_dt
        sim_total += sim_dt
        check_total += chk_dt
        if err is not None:
            failures.append(err)
    phases = len(results)
    assert not failures, f"{len(failures)}/{phases} timer phases failed\n" + "\n".join(failures)
    timing["sim"] = timing.get("sim", 0.0) + sim_total
    timing["check"] = timing.get("check", 0.0) + check_total
    return phases, phase_seconds


def verify_vector_timer(
    sim: Path,
    out: Path,
    rtl: Path,
    jobs: int = 1,
    budget: _SlotBudget | None = None,
) -> dict[str, Any]:
    work_dir = out / "suite_b3_vector_timer"
    start = perf_counter()
    timing = build_timing(rtl, sim.parents[1])
    phases, phase_seconds = run_vector_timer_sweep(sim, work_dir, timing, jobs=jobs, budget=budget)
    seconds = perf_counter() - start
    assert phases == 30, f"Expected 30 timer phases, ran {phases}"
    print(f"[SUITE B3 PASS] Vector timer retirement: {phases}/30 phases ({seconds:.3f} s)")
    summary = {
        "timer_phases": phases,
        "seconds": round(seconds, 3),
        "timing": timing,
        "phase_seconds": phase_seconds,
    }
    (work_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


# ---------------------------------------------------------------------------
# Suite C: 2-Hart Coherent Full-On RVA23S64 SMP C+asm Software
# ---------------------------------------------------------------------------
SMP_RVA23_C = r"""/* SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> */
/* SPDX-License-Identifier: MIT */
#include <stdint.h>
#include <stddef.h>
#include <riscv_vector.h>

extern void console_putc(int character);

#ifndef DITDAH_HART_COUNT
#define DITDAH_HART_COUNT 2
#endif

static volatile uint32_t pt_ready __attribute__((aligned(64))) = 0;
static volatile uint32_t done_count __attribute__((aligned(64))) = 0;
static uint64_t pt_l2[512] __attribute__((aligned(4096)));
static uint64_t old_page[512] __attribute__((aligned(4096))) = {17};
static uint64_t new_page[512] __attribute__((aligned(4096))) = {29};
static volatile uint32_t alias_ready, mapping_changed;
static uint64_t pt_root[512] __attribute__((aligned(4096)));
static uint64_t pt_ram_l1[512] __attribute__((aligned(4096)));
static uint64_t pt_ram_l0[512] __attribute__((aligned(4096)));

static uint32_t shared_sigs[2][16] __attribute__((aligned(64)));
static uint32_t priv_in[2][16] __attribute__((aligned(64)));
static uint8_t misalign_buf[2][96] __attribute__((aligned(64)));
static uint64_t cbo_lines[2][8] __attribute__((aligned(64)));
static float priv_fx[2][16] __attribute__((aligned(64)));
static _Float16 priv_f16[2][16] __attribute__((aligned(64)));
static double priv_f64[2][16] __attribute__((aligned(64)));

static void put_text(const char *s) {
    while (*s) console_putc(*s++);
}

static uint32_t expected_lane(uint32_t hart, uint32_t i) {
    uint32_t x = 0x2468ace1u ^ ((hart + 1u) * 0x03020105u) ^ (i * 0x01020304u);
    uint32_t rev = ((x & 0xffu) << 24) | ((x & 0xff00u) << 8) |
                   ((x >> 8) & 0xff00u) | ((x >> 24) & 0xffu);
    uint32_t rot = (rev << 7) | (rev >> 25);
    return rot + (hart * 29u + i);
}

static void setup_sv48_tables(void) {
    /* 1 GiB gigapage for 0x00000000..0x3fffffff (console + local interrupts) */
    pt_root[0] = pt_root[1] = ((uintptr_t)pt_l2 >> 2) | 1;
    pt_ram_l0[256] = ((uintptr_t)old_page >> 2) | 0xcf;
    pt_l2[0] = ((0x00000000UL >> 12) << 10) | 0xCFUL;
    pt_l2[2] = (((uint64_t)(uintptr_t)pt_ram_l1 >> 12) << 10) | 0x01UL;
    pt_ram_l1[0] = (((uint64_t)(uintptr_t)pt_ram_l0 >> 12) << 10) | 0x01UL;
    for (uint64_t p = 0; p < 128; ++p) {
        uint64_t pa = 0x80000000UL + (p << 12);
        pt_ram_l0[p] = ((pa >> 12) << 10) | 0xCFUL;
    }
    __asm__ volatile ("fence rw, rw" ::: "memory");
    __atomic_store_n(&pt_ready, 1u, __ATOMIC_RELEASE);
}

int main(void) {
    unsigned long hart;
    __asm__ volatile ("csrr %0, mhartid" : "=r"(hart));

    /* Enable VS=Initial, FS=Initial, PMP0 TOR RWX, menvcfg STCE|PBMTE|CBZE|CBCFE|CBIE=3 */
    __asm__ volatile ("csrs mstatus, %0" :: "r"((1UL << 9) | (1UL << 13)));
    __asm__ volatile ("csrw pmpaddr0, %0; csrw pmpcfg0, %1" :: "r"(~0UL), "r"(0x0FUL));
    __asm__ volatile ("csrw menvcfg, %0" :: "r"((1UL << 63) | (1UL << 62) | 0xF0UL));
    __asm__ volatile ("csrw mcounteren, %0" :: "r"(0x1FUL));

    if (hart == 0) {
        setup_sv48_tables();
    } else {
        while (!__atomic_load_n(&pt_ready, __ATOMIC_ACQUIRE)) {}
    }

    /* Enable Sv48 for data accesses (MPRV=1, MPP=S) + Svinval */
    uint64_t satp_val = (9UL << 60) | (((uint64_t)(uintptr_t)pt_root) >> 12);
    __asm__ volatile (
        "csrw satp, %0\n"
        "sfence.w.inval\n"
        "sinval.vma zero, zero\n"
        "sfence.inval.ir\n"
        "li t0, (3 << 11)\n"
        "csrc mstatus, t0\n"
        "li t0, (1 << 11) | (1 << 17)\n"
        "csrs mstatus, t0\n"
        :: "r"(satp_val) : "t0", "memory"
    );

    /* Both harts cache the old high VA before the writer publishes a replacement PTE. */
    volatile uint64_t *alias = (volatile uint64_t *)((1UL << 39) + 0x80100000UL);
    if (*alias != 17) return 10;
    __atomic_fetch_add(&alias_ready, 1, __ATOMIC_ACQ_REL);
    if (hart == 0) {
        while (__atomic_load_n(&alias_ready, __ATOMIC_ACQUIRE) != 2) {}
        pt_ram_l0[256] = ((uintptr_t)new_page >> 2) | 0xcf;
        __atomic_store_n(&mapping_changed, 1, __ATOMIC_RELEASE);
    } else {
        while (!__atomic_load_n(&mapping_changed, __ATOMIC_ACQUIRE)) {}
    }
    __asm__ volatile ("sfence.vma %0, zero" :: "r"(alias) : "memory");
    if (*alias != 29) return 11;

    /* 1. Zba/Zbb/Zbs + Zicond + Zimop/Zcmop + Zfa/Zfhmin + Zicboz/Zicbom + Zawrs */
    uint64_t mop_res = 1;
    __asm__ volatile (
        "mop.r.0 %0, %1\n"
        "c.mop.1\n"
        : "=r"(mop_res) : "r"(hart + 1)
    );
    if (mop_res != 0) return 2;

    for (int i = 0; i < 8; ++i) cbo_lines[hart][i] = 0x5555555555555555ULL;
    __asm__ volatile ("cbo.zero 0(%0)" :: "r"(cbo_lines[hart]) : "memory");
    for (int i = 0; i < 8; ++i) {
        if (cbo_lines[hart][i] != 0ULL) return 3;
    }
    cbo_lines[hart][0] = 0xcafe0000ULL | hart;
    __asm__ volatile (
        "cbo.clean 0(%0)\n"
        "prefetch.r 0(%0)\n"
        "lr.d t0, (%0)\n"
        "sc.d t1, t0, (%0)\n"
        "wrs.sto\n"
        :: "r"(&cbo_lines[hart][0]) : "t0", "t1", "memory"
    );

    /* Check time ticks via Sstc/Zicntr */
    uint64_t t0 = 0, t1 = 0;
    __asm__ volatile ("rdtime %0" : "=r"(t0));
    for (volatile int k = 0; k < 32; ++k) {}
    __asm__ volatile ("rdtime %0" : "=r"(t1));
    if (t1 <= t0) return 4;

    /* 2. Per-hart V + Zvbb + misaligned vector store/load (+3 byte offset!) */
    for (uint32_t i = 0; i < 16; ++i) {
        priv_in[hart][i] = 0x2468ace1u ^ (((uint32_t)hart + 1u) * 0x03020105u) ^ (i * 0x01020304u);
    }
    uint8_t *unaligned_dst = &misalign_buf[hart][3];
    size_t off = 0;
    while (off < 16) {
        size_t vl = __riscv_vsetvl_e32m1(16 - off);
        vuint32m1_t v = __riscv_vle32_v_u32m1(&priv_in[hart][off], vl);
        vuint32m1_t rev = __riscv_vrev8_v_u32m1(v, vl);
        vuint32m1_t rot = __riscv_vrol_vx_u32m1(rev, 7, vl);
        vuint32m1_t idx = __riscv_vid_v_u32m1(vl);
        vuint32m1_t delta = __riscv_vadd_vx_u32m1(idx, (uint32_t)(hart * 29u + off), vl);
        vuint32m1_t res = __riscv_vadd_vv_u32m1(rot, delta, vl);
        /* Misaligned store (+3) -> misaligned reload -> coherent shared publish */
        __riscv_vse32_v_u32m1((uint32_t *)(unaligned_dst + off * 4), res, vl);
        vuint32m1_t reload = __riscv_vle32_v_u32m1((const uint32_t *)(unaligned_dst + off * 4), vl);
#ifdef DITDAH_NEG_CORRUPT_RVA23
        if (hart == 1) reload = __riscv_vxor_vx_u32m1(reload, 1u, vl);
#endif
        __riscv_vse32_v_u32m1(&shared_sigs[hart][off], reload, vl);
        off += vl;
    }

    /* 3. Per-hart FP32 + Zvfhmin FP16 + FP64 roundtrip */
    for (uint32_t i = 0; i < 16; ++i) priv_fx[hart][i] = (float)(i + hart + 1u) * 0.5f;
    off = 0;
    while (off < 16) {
        size_t vl = __riscv_vsetvl_e16m1(16 - off);
        vfloat32m2_t vx = __riscv_vle32_v_f32m2(&priv_fx[hart][off], vl);
        vfloat16m1_t h16 = __riscv_vfncvt_f_f_w_f16m1(vx, vl);
        __riscv_vse16_v_f16m1(&priv_f16[hart][off], h16, vl);
        vfloat16m1_t h16_ld = __riscv_vle16_v_f16m1(&priv_f16[hart][off], vl);
        vfloat32m2_t f32 = __riscv_vfwcvt_f_f_v_f32m2(h16_ld, vl);
        vfloat64m4_t f64 = __riscv_vfwcvt_f_f_v_f64m4(f32, vl);
        __riscv_vse64_v_f64m4(&priv_f64[hart][off], f64, vl);
        off += vl;
    }
    for (uint32_t i = 0; i < 16; ++i) {
        if (priv_f64[hart][i] != (double)((float)(i + hart + 1u) * 0.5f)) return 5;
    }

    /* 4. Barrier & coherent WB D$ + L2 cross-hart verification */
    __asm__ volatile ("cbo.clean 0(%0)" :: "r"(shared_sigs[hart]) : "memory");
    __asm__ volatile ("fence rw, rw" ::: "memory");
    __atomic_fetch_add(&done_count, 1u, __ATOMIC_ACQ_REL);
    while (__atomic_load_n(&done_count, __ATOMIC_ACQUIRE) < (uint32_t)DITDAH_HART_COUNT) {}
    __asm__ volatile ("fence rw, rw" ::: "memory");

    if (hart == 0) {
        for (uint32_t h = 0; h < (uint32_t)DITDAH_HART_COUNT; ++h) {
            if (cbo_lines[h][0] != (0xcafe0000ULL | h)) return 6;
            uint32_t exp_xor = 0;
            for (uint32_t i = 0; i < 16; ++i) {
                if (shared_sigs[h][i] != expected_lane(h, i)) return 7;
                exp_xor ^= expected_lane(h, i);
            }
            vuint32m1_t acc = __riscv_vmv_v_x_u32m1(0u, 1);
            size_t o = 0;
            while (o < 16) {
                size_t vl = __riscv_vsetvl_e32m1(16 - o);
                vuint32m1_t v = __riscv_vle32_v_u32m1(&shared_sigs[h][o], vl);
                acc = __riscv_vredxor_vs_u32m1_u32m1(v, acc, vl);
                o += vl;
            }
            if (__riscv_vmv_x_s_u32m1_u32(acc) != exp_xor) return 8;
        }
    }

    /* Disable MPRV before console + __exit */
    __asm__ volatile ("csrc mstatus, %0" :: "r"(1UL << 17) : "memory");
    console_putc('H');
    console_putc((char)('0' + hart));
    put_text(" RVA23 OK\n");
    if (hart == 0) put_text("SMP RVA23S64 OK\n");
    return 0;
}
"""


def compile_smp_rva23_elf(work_dir: Path, harts: int = 2, extra_cflags: list[str] | None = None) -> tuple[Path, Path, dict[str, int]]:
    work_dir.mkdir(parents=True, exist_ok=True)
    c_path = work_dir / "smp_rva23.c"
    c_path.write_text(SMP_RVA23_C)
    elf = work_dir / "smp_rva23.elf"
    bin_p = work_dir / "smp_rva23.bin"
    runtime = Path("software/runtime")
    defs = {
        "__ram_base": RAM_BASE,
        "__ram_bytes": RAM_BYTES,
        "__hart_count": harts,
        "__stack_bytes": 4096,
        "__console_base": CONSOLE_BASE,
        "__local_interrupt_base": 0x02000000,
    }
    vd.run_cmd([
        "riscv64-unknown-elf-gcc",
        f"-march={GCC_MARCH_RVA23}",
        "-mabi=lp64d",
        "-mcmodel=medany",
        "-O2",
        "-ffreestanding",
        "-fno-builtin",
        "-fno-stack-protector",
        "-msmall-data-limit=0",
        "-nostdlib",
        "-nostartfiles",
        "-Wl,--no-relax",
        f"-DDITDAH_HART_COUNT={harts}",
        *(extra_cflags or []),
        "-T", str(runtime / "link.ld"),
        *(f"-Wl,--defsym={k}={v}" for k, v in defs.items()),
        str(runtime / "start.S"),
        str(runtime / "console.S"),
        str(c_path),
        "-o", str(elf),
    ])
    vd.elf_to_bin(elf, bin_p, ram_base=RAM_BASE, size=RAM_BYTES)
    out = subprocess.check_output(["riscv64-unknown-elf-nm", "-g", "--defined-only", str(elf)], text=True)
    symbols = {parts[2]: int(parts[0], 16) for line in out.splitlines() if len(parts := line.split()) == 3}
    return elf, bin_p, symbols


def elf_symbol(elf_path: Path, name: str) -> int:
    out = subprocess.check_output(["riscv64-unknown-elf-nm", "-g", "--defined-only", str(elf_path)], text=True)
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[2] == name:
            return int(parts[0], 16)
    raise KeyError(f"Symbol {name!r} not found in {elf_path}")


def run_negative_controls(
    mis_dut: list[dict[str, Any]],
    mis_ref: list[dict[str, Any]],
    xpage_vse32_pc: int,
    hyp_dut: list[dict[str, Any]],
    hyp_ref: list[dict[str, Any]],
    vlen: int,
    sim_2h: Path,
    work_dir: Path,
    timing,
    neg_smp_result: tuple[subprocess.CompletedProcess[str], float] | None = None,
) -> list[str]:
    passed: list[str] = []

    # Neg 1: Inject duplicate store byte into resumed cross-page misaligned vse32.v
    m1 = copy.deepcopy(mis_dut)
    resumed_idx = next(
        i for i, e in enumerate(m1)
        if e["pc"] == xpage_vse32_pc and not e["trap"] and any(t["w"] for t in e["mem"])
    )
    first_w = next(t for t in m1[resumed_idx]["mem"] if t["w"])
    m1[resumed_idx]["mem"].append(dict(first_w))
    try:
        with measure(timing, "check"):
            compare_rva23_traces(m1, mis_ref, vlen, check_zero_dup_store_pcs={xpage_vse32_pc})
    except AssertionError:
        passed.append("neg_duplicate_misaligned_store")
    else:
        raise AssertionError("Negative control failed: duplicate misaligned store was not rejected!")

    # Neg 2: Corrupt hstateen0 virtual-instruction trap (cause=22 -> cause=2)
    m2 = copy.deepcopy(hyp_dut)
    vi_idx = next(i for i, e in enumerate(m2) if e["trap"] and e["cause"] == 22)
    m2[vi_idx]["cause"] = 2
    try:
        with measure(timing, "check"):
            compare_rva23_traces(m2, hyp_ref, vlen)
    except AssertionError:
        passed.append("neg_hstateen0_cause22_mismatch")
    else:
        raise AssertionError("Negative control failed: hstateen0 cause=22->2 mutation was not rejected!")

    # Neg 3: Drop vsstatus.VS / mstatus.VS illegal-instruction trap (trap=True -> trap=False)
    m3 = copy.deepcopy(hyp_dut)
    vs_trap_idx = next(i for i, e in enumerate(m3) if e["trap"] and e["cause"] == 2)
    m3[vs_trap_idx]["trap"] = False
    try:
        with measure(timing, "check"):
            compare_rva23_traces(m3, hyp_ref, vlen)
    except AssertionError:
        passed.append("neg_missing_vs_gating_trap")
    else:
        raise AssertionError("Negative control failed: dropped VS gating trap was not rejected!")

    # Neg 4: Real 2-hart full-on RVA23S64 RTL execution with corrupted Hart-1 shared vector output
    if neg_smp_result is not None:
        neg_res, neg_sim_dt = neg_smp_result
        timing["sim"] = timing.get("sim", 0.0) + neg_sim_dt
    else:
        _, neg_bin, neg_syms = compile_smp_rva23_elf(work_dir / "smp_neg", harts=2, extra_cflags=["-DDITDAH_NEG_CORRUPT_RVA23"])
        with measure(timing, "sim"):
            neg_res = subprocess.run(
                [str(sim_2h), str(neg_bin), f"{neg_syms['__test_results']:x}", "300000"],
                capture_output=True, text=True, timeout=180,
            )
    if neg_res.returncode == 0 or "FAIL=1" not in neg_res.stdout:
        raise AssertionError(f"Negative control failed: corrupted 2-hart SMP did not fail! rc={neg_res.returncode}\n{neg_res.stdout}")
    passed.append("neg_2h_smp_corrupt_shared_vector")
    return passed


def main() -> None:
    t_total = monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/rva23-profile"))
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--rtl-1h", type=Path, default=None)
    parser.add_argument("--rtl-2h", type=Path, default=None)
    parser.add_argument("--only-timer-irq", action="store_true", help="run only the one-hart vector timer sweep")
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()

    workers = _resolve_jobs(args.jobs)
    build_jobs = min(4, workers)
    budget = _SlotBudget(workers)

    out = args.output
    out.mkdir(parents=True, exist_ok=True)

    rtl_1h = args.rtl_1h or (out / "rtl_1h_trace")
    rtl_2h = args.rtl_2h or (out / "rtl_2h_notrace")

    if args.only_timer_irq:
        build_rva23_rtl(args.base_config, rtl_1h, harts=1, trace=True)
        check_rva23_manifest(rtl_1h, expected_harts=1)
        sim_1h, _ = compile_1h_diff_sim(rtl_1h, out / "sim_1h", build_jobs=build_jobs)
        verify_vector_timer(sim_1h, out, rtl_1h, jobs=workers)
        return

    # Build 1-hart and 2-hart RTL in parallel.
    def _build_rtl(spec: tuple[Path, int, bool]) -> float:
        t0 = monotonic()
        build_rva23_rtl(args.base_config, spec[0], harts=spec[1], trace=spec[2])
        return round(monotonic() - t0, 3)

    with ThreadPoolExecutor(max_workers=min(workers, 2)) as pool:
        f_rtl1 = pool.submit(_build_rtl, (rtl_1h, 1, True))
        f_rtl2 = pool.submit(_build_rtl, (rtl_2h, 2, False))
        rtl_timing = {"1h": f_rtl1.result(), "2h": f_rtl2.result()}

    m1 = check_rva23_manifest(rtl_1h, expected_harts=1)
    check_rva23_manifest(rtl_2h, expected_harts=2)
    print(f"[MANIFEST PASS] 1h & 2h full RVA23S64 configs verified ({len(m1['implementation']['extensions'])} declared extensions)")

    t0 = monotonic()
    with budget.acquire(build_jobs):
        sim_1h, meta_1h = compile_1h_diff_sim(rtl_1h, out / "sim_1h", build_jobs=build_jobs)
    compile_timing: dict[str, float] = {"1h": round(monotonic() - t0, 3)}
    vlen = meta_1h["vlen"]

    # Suite A: V + Misaligned (Zicclsm) + C-ext 2B-aligned PCs
    def _run_suite_a() -> dict[str, Any]:
        t_s = monotonic()
        lt: dict[str, float] = {"sim": 0.0, "check": 0.0}
        mis_dir = out / "suite_a_misaligned"
        t_a = monotonic()
        mis_elf, mis_bin = assemble_rva23_elf(MISALIGNED_VECTOR_ASM, mis_dir, "misaligned_vec")
        asm_dt = round(monotonic() - t_a, 3)
        xpage_vse32_pc = elf_symbol(mis_elf, "xpage_vse32_pc")
        xpage_vle32_pc = elf_symbol(mis_elf, "xpage_vle32_pc")
        assert (xpage_vle32_pc & 3) == 2 and (xpage_vse32_pc & 3) == 2, (
            f"Expected 2-byte aligned vector PCs, got vle32=0x{xpage_vle32_pc:x} vse32=0x{xpage_vse32_pc:x}"
        )
        with budget.acquire(1):
            mis_dut = run_dut_rva23(sim_1h, mis_bin, mis_dir / "dut.jsonl", timing=lt)
            t_sp = monotonic()
            mis_ref = run_spike_rva23(mis_elf, vlen, mis_dir / "spike.log")
            spike_dt = round(monotonic() - t_sp, 3)
            with measure(lt, "check"):
                mis_stats = compare_rva23_traces(mis_dut, mis_ref, vlen, check_zero_dup_store_pcs={xpage_vse32_pc})
        sec = round(monotonic() - t_s, 3)
        print(
            f"[SUITE A PASS] V+Misaligned(Zicclsm)+C(2B-PC): commits={mis_stats['commits']} "
            f"vreg_updates={mis_stats['vreg_updates']} vec_mem_txns={mis_stats['vec_mem_txns']} "
            f"zero_dup_store_bytes={len(mis_stats['store_bytes_by_pc'][xpage_vse32_pc])} ({sec:.2f}s)"
        )
        return {
            "stats": mis_stats, "dut": mis_dut, "ref": mis_ref, "xpage_vse32_pc": xpage_vse32_pc,
            "lt": lt, "seconds": sec,
            "phase_timing": {"assemble": asm_dt, "sim": round(lt["sim"], 3), "spike": spike_dt, "check": round(lt["check"], 3)},
        }

    # Suite B: V + H(Sv48x4) + Ssstateen + Ssnpm/Supm + Svpbmt + Svnapot + Svinval + full RVA23 scalar/FP/CBO/Counters
    def _run_suite_b() -> dict[str, Any]:
        t_s = monotonic()
        lt: dict[str, float] = {"sim": 0.0, "check": 0.0}
        hyp_dir = out / "suite_b_hypervisor"
        t_a = monotonic()
        hyp_elf, hyp_bin = assemble_rva23_elf(HYPERVISOR_FULL_RVA23_ASM, hyp_dir, "hypervisor_rva23")
        asm_dt = round(monotonic() - t_a, 3)
        with budget.acquire(1):
            hyp_dut = run_dut_rva23(sim_1h, hyp_bin, hyp_dir / "dut.jsonl", timing=lt)
            t_sp = monotonic()
            hyp_ref = run_spike_rva23(hyp_elf, vlen, hyp_dir / "spike.log")
            spike_dt = round(monotonic() - t_sp, 3)
            with measure(lt, "check"):
                hyp_stats = compare_rva23_traces(hyp_dut, hyp_ref, vlen)
        sec = round(monotonic() - t_s, 3)
        print(
            f"[SUITE B PASS] V+H(Sv48x4)+Ssstateen+Ssnpm/Supm+Svpbmt+Svnapot+Svinval+RVA23: "
            f"commits={hyp_stats['commits']} vreg_updates={hyp_stats['vreg_updates']} "
            f"vec_mem_txns={hyp_stats['vec_mem_txns']} ({sec:.2f}s)"
        )
        return {
            "stats": hyp_stats, "dut": hyp_dut, "ref": hyp_ref, "lt": lt, "seconds": sec,
            "phase_timing": {"assemble": asm_dt, "sim": round(lt["sim"], 3), "spike": spike_dt, "check": round(lt["check"], 3)},
        }

    # Suite B2: Live Sstc STIP + VSTIP timer interrupt self-check on 1-hart full-on RTL
    def _run_suite_b2() -> dict[str, Any]:
        t_s = monotonic()
        lt: dict[str, float] = {"sim": 0.0, "check": 0.0}
        sstc_dir = out / "suite_b2_sstc"
        t_a = monotonic()
        _, sstc_bin = assemble_rva23_elf(SSTC_LIVE_ASM, sstc_dir, "sstc_live")
        asm_dt = round(monotonic() - t_a, 3)
        with budget.acquire(1):
            sstc_events = run_dut_rva23(sim_1h, sstc_bin, sstc_dir / "dut.jsonl", max_cycles=100000, tick_period=8, timing=lt)
        sec = round(monotonic() - t_s, 3)
        print(f"[SUITE B2 PASS] Live Sstc STIP+VSTIP timer interrupts: commits={len(sstc_events)} ({sec:.2f}s)")
        return {
            "commits": len(sstc_events), "lt": lt, "seconds": sec,
            "phase_timing": {"assemble": asm_dt, "sim": round(lt["sim"], 3), "check": round(lt["check"], 3)},
        }

    def _run_split_store() -> dict[str, Any]:
        t_s = monotonic()
        lt: dict[str, float] = {"sim": 0.0, "check": 0.0}
        case_secs = check_split_store_restart(sim_1h, out / "split_store", lt, jobs=workers, budget=budget)
        sec = round(monotonic() - t_s, 3)
        print(f"Split store passed after retry and after return to a fresh store ({sec:.2f}s)")
        return {"cases": case_secs, "lt": lt, "seconds": sec}

    def _run_suite_b3() -> dict[str, Any]:
        return verify_vector_timer(sim_1h, out, rtl_1h, jobs=workers, budget=budget)

    # Compile 2-hart SMP simulator + ELFs, then run positive and negative 2-hart SMP sims in parallel.
    def _run_2h_stage(sim_pool: ThreadPoolExecutor) -> dict[str, Any]:
        with budget.acquire(build_jobs):
            t_c = monotonic()
            sim_2h = compile_2h_smp_sim(rtl_2h, out / "sim_2h", harts=2, build_jobs=build_jobs)
            c2_sec = round(monotonic() - t_c, 3)

        smp_dir = out / "suite_c_smp_2h"
        neg_dir = out / "suite_d_neg" / "smp_neg"
        t_sw = monotonic()
        _, smp_bin, smp_syms = compile_smp_rva23_elf(smp_dir, harts=2)
        _, neg_bin, neg_syms = compile_smp_rva23_elf(neg_dir, harts=2, extra_cflags=["-DDITDAH_NEG_CORRUPT_RVA23"])
        sw_dt = round(monotonic() - t_sw, 3)

        def _pos_sim() -> tuple[subprocess.CompletedProcess[str], float]:
            with budget.acquire(1):
                t_p = perf_counter()
                res = vd.run_cmd([str(sim_2h), str(smp_bin), f"{smp_syms['__test_results']:x}", "400000"], timeout=180)
                return res, perf_counter() - t_p

        def _neg_sim() -> tuple[subprocess.CompletedProcess[str], float]:
            with budget.acquire(1):
                t_n = perf_counter()
                res = subprocess.run(
                    [str(sim_2h), str(neg_bin), f"{neg_syms['__test_results']:x}", "300000"],
                    capture_output=True, text=True, timeout=180,
                )
                return res, perf_counter() - t_n

        if workers > 1:
            f_neg = sim_pool.submit(_neg_sim)
            smp_res, pos_dt = _pos_sim()
            neg_res, neg_dt = f_neg.result()
        else:
            smp_res, pos_dt = _pos_sim()
            neg_res, neg_dt = _neg_sim()

        assert "SMP_DONE=1 FAIL=0" in smp_res.stdout, smp_res.stdout
        assert "H0 RVA23 OK" in smp_res.stdout and "H1 RVA23 OK" in smp_res.stdout and "SMP RVA23S64 OK" in smp_res.stdout, smp_res.stdout
        print(f"[SUITE C PASS] 2-Hart Full-On RVA23S64 SMP ({pos_dt:.2f}s):\n{smp_res.stdout.strip()}")
        return {
            "sim_2h": sim_2h, "compile_2h": c2_sec, "sw_compile": sw_dt,
            "smp_res": smp_res, "pos_dt": pos_dt, "neg_res": neg_res, "neg_dt": neg_dt,
        }

    with ThreadPoolExecutor(max_workers=max(1, min(workers, 6))) as suite_pool, ThreadPoolExecutor(max_workers=max(1, workers)) as aux_pool:
        f_2h = suite_pool.submit(_run_2h_stage, aux_pool)
        f_a = suite_pool.submit(_run_suite_a)
        f_b = suite_pool.submit(_run_suite_b)
        f_b2 = suite_pool.submit(_run_suite_b2)
        f_split = suite_pool.submit(_run_split_store)
        f_b3 = suite_pool.submit(_run_suite_b3)

        res_a = f_a.result()
        res_b = f_b.result()
        res_b2 = f_b2.result()
        res_split = f_split.result()
        timer_summary = f_b3.result()
        res_2h = f_2h.result()

    compile_timing["2h"] = res_2h["compile_2h"]
    timing: dict[str, float] = {
        "sim": res_a["lt"]["sim"] + res_b["lt"]["sim"] + res_b2["lt"]["sim"] + res_split["lt"]["sim"] + res_2h["pos_dt"],
        "check": res_a["lt"]["check"] + res_b["lt"]["check"] + res_b2["lt"]["check"] + res_split["lt"]["check"],
    }

    # Suite D: Negative controls (trace mutations + pre-run corrupted 2-hart SMP result)
    t_neg = monotonic()
    neg_passed = run_negative_controls(
        res_a["dut"], res_a["ref"], res_a["xpage_vse32_pc"],
        res_b["dut"], res_b["ref"], vlen,
        res_2h["sim_2h"], out / "suite_d_neg", timing,
        neg_smp_result=(res_2h["neg_res"], res_2h["neg_dt"]),
    )
    neg_trace_dt = round(monotonic() - t_neg, 3)
    print(f"[SUITE D PASS] Negative controls rejected: {neg_passed}")

    mis_stats = res_a["stats"]
    hyp_stats = res_b["stats"]
    summary = {
        "total_seconds": round(monotonic() - t_total, 3),
        "rtl_timing": rtl_timing,
        "compile_timing": compile_timing,
        "timing": {k: seconds + timer_summary["timing"][k] for k, seconds in timing.items()},
        "buildTiming": [build_timing(rtl_1h, out / "sim_1h"), build_timing(rtl_2h, out / "sim_2h")],
        "manifest_extensions": sorted(m1["implementation"]["extensions"]),
        "suite_a": {
            "commits": mis_stats["commits"],
            "vreg_updates": mis_stats["vreg_updates"],
            "vec_mem_txns": mis_stats["vec_mem_txns"],
            "seconds": res_a["seconds"],
            "timing": res_a["phase_timing"],
        },
        "suite_b": {
            "commits": hyp_stats["commits"],
            "vreg_updates": hyp_stats["vreg_updates"],
            "vec_mem_txns": hyp_stats["vec_mem_txns"],
            "seconds": res_b["seconds"],
            "timing": res_b["phase_timing"],
        },
        "suite_b2": {
            "commits": res_b2["commits"],
            "seconds": res_b2["seconds"],
            "timing": res_b2["phase_timing"],
        },
        "split_store": {
            "seconds": res_split["seconds"],
            "cases": res_split["cases"],
        },
        "suite_b3": timer_summary,
        "suite_c": {
            "harts": 2,
            "stdout": res_2h["smp_res"].stdout.strip(),
            "seconds": round(res_2h["pos_dt"], 3),
            "timing": {"sw_compile": res_2h["sw_compile"], "sim": round(res_2h["pos_dt"], 3)},
        },
        "suite_d_negatives": neg_passed,
        "suite_d_timing": {
            "trace_mutations": neg_trace_dt,
            "neg_smp_sim": round(res_2h["neg_dt"], 3),
        },
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ALL_RVA23S64_FULL_PROFILE_PASS")


if __name__ == "__main__":
    main()
