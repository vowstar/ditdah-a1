#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Targeted verification for Radix-16 SRT MulDiv, SRAM L2 STLB + PWC, and single-cluster L3."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from time import monotonic
from typing import Any

ROOT = Path(__file__).resolve().parent.parent

RAM_BASE = 0x80000000
RAM_SIZE = 0x01000000  # 16 MiB


def base_ram() -> list[dict[str, Any]]:
    return [
        {
            "base": str(RAM_BASE),
            "size": str(RAM_SIZE),
            "readable": True,
            "writable": True,
            "executable": True,
            "atomic": True,
            "device": False,
            "dataCacheable": True,
        }
    ]


def elaborate(cfg: dict[str, Any], top: str | None, out_dir: Path, formal_layers: bool = False) -> tuple[Path, float]:
    t0 = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    cmd = ["build-ditdah-a1", "--no-trace", "--config", str(cfg_path), "--output", str(rtl_dir)]
    if top:
        cmd.extend(["--top", top])
    if formal_layers:
        cmd.append("--formal-layers")
    subprocess.run(cmd, check=True, cwd=ROOT, stdout=subprocess.DEVNULL)
    return rtl_dir, round(monotonic() - t0, 3)


def compile_verilator(rtl_dir: Path, top: str, cpp_path: Path, obj_dir: Path, jobs: int = 4) -> Path:
    fl = [str(rtl_dir / ln.strip()) for ln in (rtl_dir / "filelist.f").read_text().splitlines() if ln.strip()]
    cmd = [
        "verilator", "--cc", "--exe", "--build",
        "-j", str(jobs), "--build-jobs", str(jobs),
        "-Wno-fatal", "--x-assign", "fast", "--x-initial", "fast", "--noassert",
        "-O2", "-CFLAGS", "-O2",
        f"-I{rtl_dir}", "--top-module", top, "--Mdir", str(obj_dir),
        *fl, str(cpp_path),
    ]
    subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
    return obj_dir / f"V{top}"


MULDIV_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include "VDitDahA1MulDiv.h"
#include "verilated.h"

static uint64_t sext32(uint32_t v) { return static_cast<uint64_t>(static_cast<int64_t>(static_cast<int32_t>(v))); }

static uint64_t ref_muldiv(uint32_t fn, bool word, uint64_t a, uint64_t b) {
  if (!word) {
    switch (fn) {
      case 0: return a * b;
      case 1: return static_cast<uint64_t>((static_cast<__int128>(static_cast<int64_t>(a)) * static_cast<__int128>(static_cast<int64_t>(b))) >> 64);
      case 2: return static_cast<uint64_t>((static_cast<__int128>(static_cast<int64_t>(a)) * static_cast<unsigned __int128>(b)) >> 64);
      case 3: return static_cast<uint64_t>((static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b)) >> 64);
      case 4: {
        int64_t sa = static_cast<int64_t>(a), sb = static_cast<int64_t>(b);
        if (sb == 0) return ~0ULL;
        if (sa == INT64_MIN && sb == -1) return static_cast<uint64_t>(INT64_MIN);
        return static_cast<uint64_t>(sa / sb);
      }
      case 5: return b == 0 ? ~0ULL : (a / b);
      case 6: {
        int64_t sa = static_cast<int64_t>(a), sb = static_cast<int64_t>(b);
        if (sb == 0) return a;
        if (sa == INT64_MIN && sb == -1) return 0ULL;
        return static_cast<uint64_t>(sa % sb);
      }
      case 7: return b == 0 ? a : (a % b);
    }
  } else {
    int32_t sa = static_cast<int32_t>(a), sb = static_cast<int32_t>(b);
    uint32_t ua = static_cast<uint32_t>(a), ub = static_cast<uint32_t>(b);
    switch (fn) {
      case 0: return sext32(ua * ub);
      case 4:
        if (sb == 0) return ~0ULL;
        if (sa == INT32_MIN && sb == -1) return sext32(static_cast<uint32_t>(INT32_MIN));
        return sext32(static_cast<uint32_t>(sa / sb));
      case 5: return ub == 0 ? ~0ULL : sext32(ua / ub);
      case 6:
        if (sb == 0) return sext32(ua);
        if (sa == INT32_MIN && sb == -1) return 0ULL;
        return sext32(static_cast<uint32_t>(sa % sb));
      case 7: return ub == 0 ? sext32(ua) : sext32(ua % ub);
    }
  }
  return 0;
}

static uint64_t xorshift64(uint64_t &s) {
  s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s;
}

int main() {
  VDitDahA1MulDiv dut;
  auto tick = [&]() {
    dut.clock = 0; dut.eval();
    dut.clock = 1; dut.eval();
  };
  dut.reset = 1;
  dut.input_valid = 0;
  dut.output_ready = 0;
  for (int i = 0; i < 4; ++i) tick();
  dut.reset = 0;
  tick();

  auto run_op = [&](uint32_t fn, bool word, uint64_t a, uint64_t b, int hold_cycles = 0) -> int {
    uint32_t opcode = word ? 0x3bU : 0x33U;
    uint32_t insn = (1U << 25) | (2U << 20) | (1U << 15) | (fn << 12) | (6U << 7) | opcode;
    dut.input_bits_decoded_instruction_instruction = insn;
    dut.input_bits_decoded_functionCode = fn;
    dut.input_bits_operand1 = a;
    dut.input_bits_operand2 = b;
    dut.input_valid = 1;
    dut.output_ready = 0;
    dut.eval();
    if (!dut.input_ready || dut.output_valid) {
      std::fprintf(stderr, "FAIL: bad initial handshake\n");
      std::exit(1);
    }
    tick();
    dut.input_valid = 0;
    dut.input_bits_operand1 = ~a;
    dut.input_bits_operand2 = ~b;
    int cycles = 0;
    while (!dut.output_valid) {
      if (dut.input_ready || cycles > 24) {
        std::fprintf(stderr, "FAIL: timeout or premature ready fn=%u word=%d a=%016llx b=%016llx cyc=%d\n",
                     fn, word, (unsigned long long)a, (unsigned long long)b, cycles);
        std::exit(1);
      }
      tick();
      cycles++;
    }
    uint64_t exp = ref_muldiv(fn, word, a, b);
    for (int h = 0; h <= hold_cycles; ++h) {
      dut.eval();
      if (!dut.output_valid || dut.output_bits != exp) {
        std::fprintf(stderr, "FAIL: mismatch fn=%u word=%d a=%016llx b=%016llx got=%016llx exp=%016llx\n",
                     fn, word, (unsigned long long)a, (unsigned long long)b,
                     (unsigned long long)dut.output_bits, (unsigned long long)exp);
        std::exit(1);
      }
      if (h < hold_cycles) tick();
    }
    dut.output_ready = 1;
    tick();
    dut.output_ready = 0;
    return cycles;
  };

  std::vector<uint64_t> edges = {
    0ULL, 1ULL, 2ULL, 3ULL, 4ULL, 5ULL, 7ULL, 8ULL, 15ULL, 16ULL, 63ULL, 64ULL, 255ULL, 256ULL,
    0x7fffffffULL, 0x80000000ULL, 0x80000001ULL, 0xffffffffULL,
    0x100000000ULL, 0x7fffffffffffffffULL, 0x8000000000000000ULL, 0x8000000000000001ULL,
    0xfffffffffffffffeULL, 0xffffffffffffffffULL, 0xaaaaaaaaaaaaaaaaULL, 0x5555555555555555ULL,
    0x8800000000000000ULL, 0xf000000000000000ULL, 0x9000000000000001ULL
  };

  int max_div64 = 0, max_div32 = 0;
  uint64_t sum_div64 = 0, cnt_div64 = 0, sum_div32 = 0, cnt_div32 = 0, cnt_mul = 0;
  int min_early = 999;

  for (uint64_t a : edges) {
    for (uint64_t b : edges) {
      for (uint32_t fn = 0; fn < 8; ++fn) {
        int c = run_op(fn, false, a, b, (fn == 4) ? 1 : 0);
        if (fn < 4) {
          if (c != 0) { std::fprintf(stderr, "FAIL: mul64 cyc=%d\n", c); return 1; }
          cnt_mul++;
        } else {
          if (c < 1 || c > 18) { std::fprintf(stderr, "FAIL: div64 bound cyc=%d\n", c); return 1; }
          if (c > max_div64) max_div64 = c;
          if (c < min_early) min_early = c;
          sum_div64 += c; cnt_div64++;
        }
      }
      for (uint32_t fn : {0U, 4U, 5U, 6U, 7U}) {
        int c = run_op(fn, true, a, b);
        if (fn == 0) {
          if (c != 0) { std::fprintf(stderr, "FAIL: mul32 cyc=%d\n", c); return 1; }
          cnt_mul++;
        } else {
          if (c < 1 || c > 10) { std::fprintf(stderr, "FAIL: div32 bound cyc=%d\n", c); return 1; }
          if (c > max_div32) max_div32 = c;
          sum_div32 += c; cnt_div32++;
        }
      }
    }
  }

  // Random sweep across varying bit-widths (1..64 bits) to exercise realistic operand sizes + SRT QDS boundaries
  uint64_t rng = 0x20261224ULL;
  uint64_t rand_div64_sum = 0, rand_div64_cnt = 0;
  uint64_t rand_div32_sum = 0, rand_div32_cnt = 0;
  for (int i = 0; i < 4000; ++i) {
    int wa = 1 + (xorshift64(rng) % 64);
    int wb = 1 + (xorshift64(rng) % 64);
    uint64_t ma = (wa == 64) ? ~0ULL : ((1ULL << wa) - 1ULL);
    uint64_t mb = (wb == 64) ? ~0ULL : ((1ULL << wb) - 1ULL);
    uint64_t a = xorshift64(rng) & ma;
    uint64_t b = xorshift64(rng) & mb;
    uint32_t fn = 4 + (i % 4);
    int c = run_op(fn, false, a, b);
    if (c < 1 || c > 18) { std::fprintf(stderr, "FAIL: rand div64 bound cyc=%d\n", c); return 1; }
    if (c > max_div64) max_div64 = c;
    rand_div64_sum += c; rand_div64_cnt++;

    int c32 = run_op(fn, true, a, b);
    if (c32 < 1 || c32 > 10) { std::fprintf(stderr, "FAIL: rand div32 bound cyc=%d\n", c32); return 1; }
    if (c32 > max_div32) max_div32 = c32;
    rand_div32_sum += c32; rand_div32_cnt++;
  }

  // Mid-divide reset/cancel recovery check
  dut.input_bits_decoded_instruction_instruction = (1U << 25) | (4U << 12) | 0x33U;
  dut.input_bits_decoded_functionCode = 4;
  dut.input_bits_operand1 = 0x7fffffffffffffffULL;
  dut.input_bits_operand2 = 3ULL;
  dut.input_valid = 1;
  tick();
  dut.input_valid = 0;
  tick(); tick();
  dut.reset = 1; tick(); dut.reset = 0; tick();
  int c_after = run_op(4, false, 100000ULL, 7ULL);
  if (c_after < 1 || c_after > 18) return 1;

  std::printf("{\"pass\":true,\"mulCases\":%llu,\"div64Cases\":%llu,\"div32Cases\":%llu,"
              "\"div64MaxCyc\":%d,\"div64RandAvgCyc\":%.2f,\"div32MaxCyc\":%d,\"div32RandAvgCyc\":%.2f,"
              "\"earlyOutMinCyc\":%d}\n",
              (unsigned long long)cnt_mul,
              (unsigned long long)(cnt_div64 + rand_div64_cnt),
              (unsigned long long)(cnt_div32 + rand_div32_cnt),
              max_div64, (double)rand_div64_sum / (double)rand_div64_cnt,
              max_div32, (double)rand_div32_sum / (double)rand_div32_cnt,
              min_early);
  return 0;
}
"""


TRANSLATION_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include "VDitDahA1Translation.h"
#include "verilated.h"

#ifndef TEST_STLB_PAGES
#define TEST_STLB_PAGES 256
#endif
#ifndef TEST_HYPERVISOR
#define TEST_HYPERVISOR 0
#endif

static constexpr uint64_t RAM_BASE = 0x80000000ULL;

int main() {
  VDitDahA1Translation dut;
  std::unordered_map<uint64_t, uint64_t> mem;
  uint64_t ptw_reads = 0;

  auto tick = [&]() {
    dut.clock = 0; dut.eval();
    dut.clock = 1; dut.eval();
  };

  auto reset_dut = [&]() {
    dut.reset = 1;
    dut.state_satp = 0;
    dut.state_sum = 0;
    dut.state_mxr = 0;
    dut.state_pbmte = 1;
#if TEST_HYPERVISOR
    dut.state_vsatp = 0;
    dut.state_hgatp = 0;
    dut.state_vsSum = 0;
    dut.state_vsMxr = 0;
    dut.state_vsPbmte = 1;
    dut.ports_0_request_bits_virtualMode = 0;
    dut.ports_1_request_bits_virtualMode = 0;
#endif
    dut.ports_0_request_valid = 0;
    dut.ports_1_request_valid = 0;
    dut.ports_0_response_ready = 0;
    dut.ports_1_response_ready = 0;
    dut.cancelInstruction = 0;
    dut.invalidate = 0;
    dut.maintenance_valid = 0;
    dut.maintenance_fence = 0;
    dut.maintenance_addressValid = 0;
    dut.maintenance_address = 0;
    dut.maintenance_asidValid = 0;
    dut.maintenance_asid = 0;
    dut.memory_request_ready = 0;
    dut.memory_response_valid = 0;
    dut.memory_response_bits_data = 0;
    dut.memory_response_bits_fault = 0;
    dut.memory_response_bits_tag = 0;
    dut.memory_response_bits_last = 1;
    for (int i = 0; i < 4; ++i) tick();
    dut.reset = 0;
    tick();
  };

  auto flush_all = [&]() {
    dut.invalidate = 1; tick(); dut.invalidate = 0; tick();
  };

  auto sfence = [&](bool addr_v, uint64_t addr, bool asid_v, uint32_t asid) {
    dut.maintenance_valid = 1;
    dut.maintenance_fence = 1;
    dut.maintenance_addressValid = addr_v ? 1 : 0;
    dut.maintenance_address = addr;
    dut.maintenance_asidValid = asid_v ? 1 : 0;
    dut.maintenance_asid = asid;
    tick();
    dut.maintenance_valid = 0;
    tick();
  };

  auto satp_switch = [&](uint64_t new_satp) {
    dut.state_satp = new_satp;
    dut.maintenance_valid = 1;
    dut.maintenance_fence = 0;
    dut.maintenance_addressValid = 0;
    dut.maintenance_asidValid = 0;
    tick();
    dut.maintenance_valid = 0;
    tick();
  };

  auto translate = [&](int port, uint64_t va, bool write, bool virt, uint64_t exp_pa, bool exp_fault = false) -> uint64_t {
    uint64_t start_reads = ptw_reads;
    if (port == 0) {
      dut.ports_0_request_bits_address = va;
      dut.ports_0_request_bits_privilege = 1;
      dut.ports_0_request_bits_fetch = 1;
      dut.ports_0_request_bits_write = 0;
      dut.ports_0_request_bits_atomic = 0;
#if TEST_HYPERVISOR
      dut.ports_0_request_bits_virtualMode = virt ? 1 : 0;
#endif
      dut.ports_0_request_valid = 1;
    } else {
      dut.ports_1_request_bits_address = va;
      dut.ports_1_request_bits_privilege = 1;
      dut.ports_1_request_bits_fetch = 0;
      dut.ports_1_request_bits_write = write ? 1 : 0;
      dut.ports_1_request_bits_atomic = 0;
#if TEST_HYPERVISOR
      dut.ports_1_request_bits_virtualMode = virt ? 1 : 0;
#endif
      dut.ports_1_request_valid = 1;
    }
    int guard = 0;
    while (true) {
      dut.eval();
      bool rdy = (port == 0) ? dut.ports_0_request_ready : dut.ports_1_request_ready;
      if (rdy) break;
      tick();
      if (++guard > 200) { std::fprintf(stderr, "FAIL: req ready timeout\n"); std::exit(1); }
    }
    // Check combinational L1 hit on same cycle before ticking!
    dut.eval();
    bool fast_resp = (port == 0) ? dut.ports_0_response_valid : dut.ports_1_response_valid;
    if (fast_resp) {
      if (port == 0) dut.ports_0_response_ready = 1;
      else dut.ports_1_response_ready = 1;
      dut.eval();
      uint64_t got_pa = (port == 0) ? dut.ports_0_response_bits_address : dut.ports_1_response_bits_address;
      bool got_f = (port == 0) ? dut.ports_0_response_bits_fault : dut.ports_1_response_bits_fault;
      tick();
      dut.ports_0_request_valid = 0; dut.ports_1_request_valid = 0;
      dut.ports_0_response_ready = 0; dut.ports_1_response_ready = 0;
      if (got_f != exp_fault || (!exp_fault && got_pa != exp_pa)) {
        std::fprintf(stderr, "FAIL fast va=%016llx got_pa=%016llx exp_pa=%016llx f=%d\n",
                     (unsigned long long)va, (unsigned long long)got_pa, (unsigned long long)exp_pa, (int)got_f);
        std::exit(1);
      }
      return ptw_reads - start_reads;
    }
    tick();
    dut.ports_0_request_valid = 0; dut.ports_1_request_valid = 0;

    for (int cyc = 0; cyc < 500; ++cyc) {
      dut.eval();
      if (dut.memory_request_valid) {
        uint64_t paddr = dut.memory_request_bits_address;
        uint64_t pte = mem.count(paddr) ? mem[paddr] : 0ULL;
        ptw_reads++;
        dut.memory_request_ready = 1;
        tick();
        dut.memory_request_ready = 0;
        dut.memory_response_bits_data = pte;
        dut.memory_response_bits_fault = 0;
        dut.memory_response_bits_tag = 0;
        dut.memory_response_valid = 1;
        tick();
        dut.memory_response_valid = 0;
        continue;
      }
      bool rv = (port == 0) ? dut.ports_0_response_valid : dut.ports_1_response_valid;
      if (rv) {
        uint64_t got_pa = (port == 0) ? dut.ports_0_response_bits_address : dut.ports_1_response_bits_address;
        bool got_f = (port == 0) ? dut.ports_0_response_bits_fault : dut.ports_1_response_bits_fault;
        if (port == 0) dut.ports_0_response_ready = 1;
        else dut.ports_1_response_ready = 1;
        tick();
        dut.ports_0_response_ready = 0; dut.ports_1_response_ready = 0;
        if (got_f != exp_fault || (!exp_fault && got_pa != exp_pa)) {
          std::fprintf(stderr, "FAIL walk va=%016llx got_pa=%016llx exp_pa=%016llx f=%d exp_f=%d\n",
                       (unsigned long long)va, (unsigned long long)got_pa, (unsigned long long)exp_pa, (int)got_f, (int)exp_fault);
          std::exit(1);
        }
        return ptw_reads - start_reads;
      }
      tick();
    }
    std::fprintf(stderr, "FAIL: walk timeout va=%016llx\n", (unsigned long long)va);
    std::exit(1);
  };

  reset_dut();

  // Build Sv39 page tables for TEST_STLB_PAGES distinct 4 KiB pages (all in 1 GiB / 2 MiB dirs!)
  const uint64_t sv39_l2 = RAM_BASE + 0x10000;
  const uint64_t sv39_l1 = RAM_BASE + 0x11000;
  const uint64_t sv39_l0_a = RAM_BASE + 0x12000;
  const uint64_t sv39_l0_b = RAM_BASE + 0x13000;
  mem[sv39_l2 + 0 * 8] = ((sv39_l1 >> 12) << 10) | 1ULL;
  mem[sv39_l1 + 0 * 8] = ((sv39_l0_a >> 12) << 10) | 1ULL;
  mem[sv39_l1 + 1 * 8] = ((sv39_l0_b >> 12) << 10) | 1ULL;
  // 2 MiB superpage at vpn1=2 (VA 0x400000..0x5fffff -> RAM_BASE + 0x400000)
  mem[sv39_l1 + 2 * 8] = (((RAM_BASE + 0x400000) >> 12) << 10) | 0xcfULL;
  // Global 4 KiB page at vpn0=511 in dir 0 (VA 0x1ff000 -> RAM_BASE + 0x2ff000, G=1)
  mem[sv39_l0_a + 511 * 8] = (((RAM_BASE + 0x2ff000) >> 12) << 10) | 0xefULL;

  for (int p = 0; p < TEST_STLB_PAGES; ++p) {
    uint64_t l0 = (p < 512) ? sv39_l0_a : sv39_l0_b;
    int idx = p % 512;
    if (p == 511) continue;
    uint64_t pa = RAM_BASE + 0x100000 + (uint64_t)p * 0x1000;
    mem[l0 + idx * 8] = ((pa >> 12) << 10) | 0xcfULL;
  }

  // Second ASID (asid=2) with distinct root mapping same VA 0x0000 to different PA!
  const uint64_t asid2_l2 = RAM_BASE + 0x20000;
  const uint64_t asid2_l1 = RAM_BASE + 0x21000;
  const uint64_t asid2_l0 = RAM_BASE + 0x22000;
  mem[asid2_l2 + 0 * 8] = ((asid2_l1 >> 12) << 10) | 1ULL;
  mem[asid2_l1 + 0 * 8] = ((asid2_l0 >> 12) << 10) | 1ULL;
  mem[asid2_l0 + 0 * 8] = (((RAM_BASE + 0x300000) >> 12) << 10) | 0xcfULL;

  // Build Sv48 page tables for 64 distinct 4 KiB pages
  const uint64_t sv48_l3 = RAM_BASE + 0x30000;
  const uint64_t sv48_l2 = RAM_BASE + 0x31000;
  const uint64_t sv48_l1 = RAM_BASE + 0x32000;
  const uint64_t sv48_l0 = RAM_BASE + 0x33000;
  mem[sv48_l3 + 0 * 8] = ((sv48_l2 >> 12) << 10) | 1ULL;
  mem[sv48_l2 + 0 * 8] = ((sv48_l1 >> 12) << 10) | 1ULL;
  mem[sv48_l1 + 0 * 8] = ((sv48_l0 >> 12) << 10) | 1ULL;
  for (int p = 0; p < 64; ++p) {
    uint64_t pa = RAM_BASE + 0x500000 + (uint64_t)p * 0x1000;
    mem[sv48_l0 + p * 8] = ((pa >> 12) << 10) | 0xcfULL;
  }

  // 1. Cold Sv39 walk of 64 pages -> measure PWC PTW-read count!
  const uint64_t satp_sv39_a1 = (8ULL << 60) | (1ULL << 44) | (sv39_l2 >> 12);
  const uint64_t satp_sv39_a2 = (8ULL << 60) | (2ULL << 44) | (asid2_l2 >> 12);
  dut.state_satp = satp_sv39_a1;
  uint64_t sv39_cold64_reads = 0;
  for (int p = 0; p < 64; ++p) {
    uint64_t va = (uint64_t)p * 0x1000 + 0x100;
    uint64_t pa = RAM_BASE + 0x100000 + (uint64_t)p * 0x1000 + 0x100;
    sv39_cold64_reads += translate(1, va, false, false, pa);
  }

  // 2. Fill up to TEST_STLB_PAGES distinct 4 KiB pages, then re-scan ALL of them (exceeding 8e L1 DTLB!)
  for (int p = 64; p < TEST_STLB_PAGES; ++p) {
    if (p == 511) continue;
    uint64_t va = (uint64_t)p * 0x1000 + 0x100;
    uint64_t pa = RAM_BASE + 0x100000 + (uint64_t)p * 0x1000 + 0x100;
    translate(1, va, false, false, pa);
  }
  uint64_t warm_rescan_reads = 0;
  for (int p = 0; p < TEST_STLB_PAGES; ++p) {
    if (p == 511) continue;
    uint64_t va = (uint64_t)p * 0x1000 + 0x108;
    uint64_t pa = RAM_BASE + 0x100000 + (uint64_t)p * 0x1000 + 0x108;
    warm_rescan_reads += translate(1, va, false, false, pa);
  }
  if (warm_rescan_reads != 0) {
    std::fprintf(stderr, "FAIL: SRAM STLB warm rescan had %llu PTW reads (expected 0)\n",
                 (unsigned long long)warm_rescan_reads);
    return 1;
  }

  // 3. Superpage (2 MiB) hit in SRAM STLB side-table
  uint64_t sp_cold = translate(1, 0x400100ULL, false, false, RAM_BASE + 0x400100ULL);
  if (sp_cold == 0) { std::fprintf(stderr, "FAIL: cold superpage had 0 reads\n"); return 1; }
  // Evict L1 DTLB with 12 other 4K pages, then access different offset in same 2 MiB superpage -> 0 reads!
  for (int p = 0; p < 12; ++p) {
    translate(1, (uint64_t)p * 0x1000 + 0x20, false, false, RAM_BASE + 0x100000 + (uint64_t)p * 0x1000 + 0x20);
  }
  uint64_t sp_warm = translate(1, 0x555200ULL, false, false, RAM_BASE + 0x555200ULL);
  if (sp_warm != 0) { std::fprintf(stderr, "FAIL: superpage STLB hit failed (reads=%llu)\n", (unsigned long long)sp_warm); return 1; }

  // 4. ASID isolation + satp switch retention + Global survival on sfence.vma(asid) + selective sfence.vma(va, asid)
  translate(1, 0x1ff100ULL, false, false, RAM_BASE + 0x2ff100ULL); // global page
  satp_switch(satp_sv39_a2);
  // Global page survives satp switch without PTW!
  if (translate(1, 0x1ff108ULL, false, false, RAM_BASE + 0x2ff108ULL) != 0) {
    std::fprintf(stderr, "FAIL: global page did not survive satp switch\n"); return 1;
  }
  // ASID 2 maps VA 0x100 to RAM_BASE + 0x300100 (must NOT alias ASID 1!)
  if (translate(1, 0x100ULL, false, false, RAM_BASE + 0x300100ULL) == 0) {
    std::fprintf(stderr, "FAIL: ASID 2 aliased ASID 1\n"); return 1;
  }
  // Switch back to ASID 1 -> VA 0x100 still warm in STLB (0 PTW reads!)
  satp_switch(satp_sv39_a1);
  if (translate(1, 0x100ULL, false, false, RAM_BASE + 0x100100ULL) != 0) {
    std::fprintf(stderr, "FAIL: ASID 1 did not survive satp switch\n"); return 1;
  }
  // Update VA 0x100 PTE in memory, issue sfence.vma(va=0x100, asid=1) -> must see new PA!
  mem[sv39_l0_a + 0 * 8] = (((RAM_BASE + 0x600000) >> 12) << 10) | 0xcfULL;
  sfence(true, 0x100ULL, true, 1);
  if (translate(1, 0x100ULL, false, false, RAM_BASE + 0x600100ULL) == 0) {
    std::fprintf(stderr, "FAIL: sfence.vma(va,asid) served stale entry\n"); return 1;
  }
  // sfence.vma(asid=1) must preserve Global page 0x1ff100!
  for (int p = 1; p < 12; ++p) translate(1, (uint64_t)p * 0x1000 + 0x30, false, false, RAM_BASE + 0x100000 + (uint64_t)p * 0x1000 + 0x30);
  sfence(false, 0, true, 1);
  if (translate(1, 0x1ff120ULL, false, false, RAM_BASE + 0x2ff120ULL) != 0) {
    std::fprintf(stderr, "FAIL: global entry lost on sfence.vma(asid)\n"); return 1;
  }
  // Restore L0[0] and test PWC invalidation when directory PTE changes!
  const uint64_t sv39_l0_alt = RAM_BASE + 0x14000;
  mem[sv39_l0_alt + 0 * 8] = (((RAM_BASE + 0x700000) >> 12) << 10) | 0xcfULL;
  mem[sv39_l1 + 0 * 8] = ((sv39_l0_alt >> 12) << 10) | 1ULL;
  sfence(true, 0x0ULL, false, 0);
  if (translate(1, 0x100ULL, false, false, RAM_BASE + 0x700100ULL) == 0) {
    std::fprintf(stderr, "FAIL: PWC served stale non-leaf directory after sfence.vma(va)\n"); return 1;
  }

  // 5. Cold Sv48 walk of 64 pages -> measure PWC PTW-read count (4 reads/page baseline -> ~1 read/page with PWC!)
  flush_all();
  dut.state_satp = (9ULL << 60) | (3ULL << 44) | (sv48_l3 >> 12);
  uint64_t sv48_cold64_reads = 0;
  for (int p = 0; p < 64; ++p) {
    uint64_t va = (uint64_t)p * 0x1000 + 0x40;
    uint64_t pa = RAM_BASE + 0x500000 + (uint64_t)p * 0x1000 + 0x40;
    sv48_cold64_reads += translate(1, va, false, false, pa);
  }

  uint64_t hyp_cold16_reads = 0;
  uint64_t hyp_warm16_reads = 0;
#if TEST_HYPERVISOR
  // 6. Hypervisor two-stage Sv39x4 test (16 distinct 4 KiB guest pages -> verify G-stage PWC + SRAM STLB!)
  flush_all();
  // G-stage root (16 KiB aligned at RAM_BASE + 0x80000), maps GPA 0x0..0x200000 via L2->L1->L0
  const uint64_t g_l2 = RAM_BASE + 0x80000;
  const uint64_t g_l1 = RAM_BASE + 0x84000;
  const uint64_t g_l0 = RAM_BASE + 0x85000;
  mem[g_l2 + 0 * 8] = ((g_l1 >> 12) << 10) | 1ULL;
  mem[g_l1 + 0 * 8] = ((g_l0 >> 12) << 10) | 1ULL;
  // Map GPA pages 0..31 -> HPA RAM_BASE + 0x90000 + page*0x1000 (U=1 for G-stage!)
  for (int g = 0; g < 32; ++g) {
    uint64_t hpa = RAM_BASE + 0x90000 + (uint64_t)g * 0x1000;
    mem[g_l0 + g * 8] = ((hpa >> 12) << 10) | 0xdfULL;
  }
  // VS-stage tables live at GPA 0x0000 (L2), 0x1000 (L1), 0x2000 (L0) -> HPA 0x90000, 0x91000, 0x92000
  mem[RAM_BASE + 0x90000 + 0 * 8] = ((0x1000ULL >> 12) << 10) | 1ULL;
  mem[RAM_BASE + 0x91000 + 0 * 8] = ((0x2000ULL >> 12) << 10) | 1ULL;
  for (int p = 0; p < 16; ++p) {
    uint64_t gpa = (uint64_t)(8 + p) * 0x1000;
    mem[RAM_BASE + 0x92000 + p * 8] = ((gpa >> 12) << 10) | 0xcfULL;
  }
  dut.state_vsatp = (8ULL << 60) | (1ULL << 44) | (0x0000ULL >> 12);
  dut.state_hgatp = (8ULL << 60) | (g_l2 >> 12);
  for (int p = 0; p < 16; ++p) {
    uint64_t va = (uint64_t)p * 0x1000 + 0x80;
    uint64_t hpa = RAM_BASE + 0x90000 + (uint64_t)(8 + p) * 0x1000 + 0x80;
    hyp_cold16_reads += translate(1, va, false, true, hpa);
  }
  for (int p = 0; p < 16; ++p) {
    uint64_t va = (uint64_t)p * 0x1000 + 0x88;
    uint64_t hpa = RAM_BASE + 0x90000 + (uint64_t)(8 + p) * 0x1000 + 0x88;
    hyp_warm16_reads += translate(1, va, false, true, hpa);
  }
  if (hyp_warm16_reads != 0) {
    std::fprintf(stderr, "FAIL: hypervisor warm rescan had %llu reads\n", (unsigned long long)hyp_warm16_reads);
    return 1;
  }
#endif

  std::printf("{\"pass\":true,\"stlbPagesTested\":%d,\"warmRescanReads\":%llu,"
              "\"sv39Cold64Reads\":%llu,\"sv48Cold64Reads\":%llu,"
              "\"hypCold16Reads\":%llu,\"hypWarm16Reads\":%llu}\n",
              TEST_STLB_PAGES,
              (unsigned long long)warm_rescan_reads,
              (unsigned long long)sv39_cold64_reads,
              (unsigned long long)sv48_cold64_reads,
              (unsigned long long)hyp_cold16_reads,
              (unsigned long long)hyp_warm16_reads);
  return 0;
}
"""


HOMENODE_SC_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_map>
#include "VDitDahA1HomeNode.h"
#include "verilated.h"

// Single-cluster (clusterCount==1, hnCount==1) 1 MiB 4-way L3 unit test:
// 1. Cold ReadShared fetches from mem, installs in L3.
// 2. Second ReadShared hits L3 (l3HitPulse==1, 0 mem reads).
// 3. ReadUnique + dirty WriteBackFull installs dirty line in L3 (0 mem writes).
// 4. 4 more lines in same L3 set force eviction of dirty victim:
//    sends back-invalidation snoop if cached, writes back dirty victim to mem with exact victAddr!
int main() {
  VDitDahA1HomeNode dut;
  using Line = std::array<uint64_t, 8>; // 64B = 2 beats x 256b = 8 x 64b
  std::unordered_map<uint64_t, Line> dram;
  uint64_t mem_reads = 0, mem_writes = 0, l3_hits = 0, snoops = 0;

  auto get_line = [&](uint64_t addr) -> Line {
    uint64_t base = addr & ~63ULL;
    auto it = dram.find(base);
    if (it != dram.end()) return it->second;
    Line ln{};
    for (int i = 0; i < 8; ++i) ln[i] = 0xA100000000000000ULL ^ (base + i * 8);
    return ln;
  };

  // Pending memory read/write state on mem port
  bool mem_rd_pending = false;
  uint64_t mem_rd_addr = 0;
  uint32_t mem_rd_txn = 0;
  int mem_rd_beat = 0;
  bool mem_wb_pending = false;
  uint64_t mem_wb_addr = 0;
  uint32_t mem_wb_txn = 0;
  Line mem_wb_line{};
  bool mem_wb_send_rsp = false;
  uint32_t mem_wb_rsp_txn = 0;

  // Snoop auto-responder (simulating single cluster 0 returning SnpRespI clean)
  bool send_snp_rsp = false;
  uint32_t snp_rsp_txn = 0;

  auto tick = [&]() {
    dut.mem_req_ready = (!mem_rd_pending && !mem_wb_pending) ? 1 : 0;
    dut.mem_datOut_ready = 1;
    dut.mem_datIn_valid = mem_rd_pending ? 1 : 0;
    if (mem_rd_pending) {
      Line ln = get_line(mem_rd_addr);
      dut.mem_datIn_bits_opcode = 0; // CompData
      dut.mem_datIn_bits_txnId = mem_rd_txn;
      dut.mem_datIn_bits_srcId = 0;
      dut.mem_datIn_bits_dstId = 0;
      dut.mem_datIn_bits_beat = mem_rd_beat;
      dut.mem_datIn_bits_last = (mem_rd_beat == 1) ? 1 : 0;
      for (int w = 0; w < 4; ++w) {
        uint64_t v = ln[mem_rd_beat * 4 + w];
        dut.mem_datIn_bits_data[2 * w] = (uint32_t)(v & 0xffffffffULL);
        dut.mem_datIn_bits_data[2 * w + 1] = (uint32_t)(v >> 32);
      }
      dut.mem_datIn_bits_mask = 0xffffffffU;
      dut.mem_datIn_bits_dirty = 0;
      dut.mem_datIn_bits_fault = 0;
      dut.mem_datIn_bits_exclusiveOk = 0;
    }
    dut.mem_rspIn_valid = mem_wb_send_rsp ? 1 : 0;
    dut.mem_rspIn_bits_opcode = 6; // WriteResp
    dut.mem_rspIn_bits_txnId = mem_wb_rsp_txn;
    dut.mem_rspIn_bits_fault = 0;

    dut.rn_snp_ready = !send_snp_rsp ? 1 : 0;
    if (send_snp_rsp && !dut.rn_rspOut_valid) {
      dut.rn_rspOut_valid = 1;
      dut.rn_rspOut_bits_opcode = 3; // SnpRespI
      dut.rn_rspOut_bits_txnId = snp_rsp_txn;
      dut.rn_rspOut_bits_srcId = 0;
      dut.rn_rspOut_bits_dstId = 4;
      dut.rn_rspOut_bits_fault = 0;
      dut.rn_rspOut_bits_exclusiveOk = 0;
      dut.rn_rspOut_bits_dirty = 0;
    }

    dut.clock = 0; dut.eval();
    bool req_fire = dut.mem_req_valid && dut.mem_req_ready;
    uint32_t cap_req_op = dut.mem_req_bits_opcode;
    uint64_t cap_req_addr = dut.mem_req_bits_addr & ~63ULL;
    uint32_t cap_req_txn = dut.mem_req_bits_txnId;
    bool dat_out_fire = dut.mem_datOut_valid && dut.mem_datOut_ready;
    int cap_dat_beat = dut.mem_datOut_bits_beat;
    bool cap_dat_last = dut.mem_datOut_bits_last != 0;
    uint32_t cap_dat_words[8];
    for (int i = 0; i < 8; ++i) cap_dat_words[i] = dut.mem_datOut_bits_data[i];
    bool dat_in_fire = dut.mem_datIn_valid && dut.mem_datIn_ready;
    bool rsp_in_fire = dut.mem_rspIn_valid && dut.mem_rspIn_ready;
    bool snp_fire = dut.rn_snp_valid && dut.rn_snp_ready;
    uint32_t cap_snp_txn = dut.rn_snp_bits_txnId;
    bool snp_rsp_sent = send_snp_rsp && dut.rn_rspOut_valid && dut.rn_rspOut_ready && dut.rn_rspOut_bits_opcode == 3;
    if (dut.l3HitPulse) l3_hits++;
    if (dut.snoopPulse) snoops++;

    dut.clock = 1; dut.eval();

    if (snp_rsp_sent) { send_snp_rsp = false; dut.rn_rspOut_valid = 0; }
    if (snp_fire) { send_snp_rsp = true; snp_rsp_txn = cap_snp_txn; }
    if (dat_in_fire) {
      if (mem_rd_beat == 1) { mem_rd_pending = false; mem_rd_beat = 0; }
      else mem_rd_beat++;
    }
    if (rsp_in_fire) mem_wb_send_rsp = false;
    if (req_fire) {
      if (cap_req_op == 3) { // WriteBackFull
        mem_wb_pending = true;
        mem_wb_addr = cap_req_addr;
        mem_wb_txn = cap_req_txn;
      } else {
        mem_rd_pending = true;
        mem_rd_addr = cap_req_addr;
        mem_rd_txn = cap_req_txn;
        mem_rd_beat = 0;
        mem_reads++;
      }
    }
    if (dat_out_fire) {
      int b = cap_dat_beat;
      for (int w = 0; w < 4; ++w) {
        uint64_t lo = cap_dat_words[2 * w];
        uint64_t hi = cap_dat_words[2 * w + 1];
        mem_wb_line[b * 4 + w] = lo | (hi << 32);
      }
      if (cap_dat_last) {
        dram[mem_wb_addr] = mem_wb_line;
        mem_writes++;
        mem_wb_pending = false;
        mem_wb_send_rsp = true;
        mem_wb_rsp_txn = mem_wb_txn;
      }
    }
  };

  dut.reset = 1;
  dut.hnId = 0;
  dut.rn_req_valid = 0;
  dut.rn_rspOut_valid = 0;
  dut.rn_datOut_valid = 0;
  dut.rn_rspIn_ready = 1;
  dut.rn_datIn_ready = 1;
  for (int i = 0; i < 4; ++i) tick();
  dut.reset = 0;

  // Wait for L3 SRAM init sweep (4096 cycles for 1 MiB)
  for (int i = 0; i < 5000 && !dut.rn_req_ready; ++i) tick();
  if (!dut.rn_req_ready) { std::fprintf(stderr, "FAIL: init sweep timeout\n"); return 1; }

  auto send_read = [&](uint32_t op, uint64_t addr, uint32_t txn) -> Line {
    dut.rn_req_valid = 1;
    dut.rn_req_bits_opcode = op;
    dut.rn_req_bits_addr = addr;
    dut.rn_req_bits_txnId = txn;
    dut.rn_req_bits_srcId = 0;
    dut.rn_req_bits_dstId = 4;
    dut.rn_req_bits_size = 6;
    dut.rn_req_bits_mask = 0xff;
    dut.rn_req_bits_write = (op == 1) ? 1 : 0;
    int guard = 0;
    while (true) {
      dut.eval();
      if (dut.rn_req_ready) break;
      tick();
      if (++guard > 200) { std::fprintf(stderr, "FAIL: rn_req_ready timeout\n"); std::exit(1); }
    }
    tick();
    dut.rn_req_valid = 0;
    Line got{};
    bool done = false;
    for (int cyc = 0; cyc < 300 && !done; ++cyc) {
      dut.eval();
      if (dut.rn_datIn_valid && dut.rn_datIn_ready) {
        int b = dut.rn_datIn_bits_beat;
        for (int w = 0; w < 4; ++w) {
          uint64_t lo = dut.rn_datIn_bits_data[2 * w];
          uint64_t hi = dut.rn_datIn_bits_data[2 * w + 1];
          got[b * 4 + w] = lo | (hi << 32);
        }
        if (dut.rn_datIn_bits_last) done = true;
      }
      tick();
    }
    if (!done) { std::fprintf(stderr, "FAIL: read CompData timeout addr=%016llx\n", (unsigned long long)addr); std::exit(1); }
    // Send CompAck
    while (send_snp_rsp) tick();
    dut.rn_rspOut_valid = 1;
    dut.rn_rspOut_bits_opcode = 1; // CompAck
    dut.rn_rspOut_bits_txnId = txn;
    dut.rn_rspOut_bits_srcId = 0;
    dut.rn_rspOut_bits_dstId = 4;
    tick();
    dut.rn_rspOut_valid = 0;
    tick();
    return got;
  };

  auto send_wb = [&](uint64_t addr, uint32_t txn, const Line &ln) {
    dut.rn_req_valid = 1;
    dut.rn_req_bits_opcode = 3; // WriteBackFull
    dut.rn_req_bits_addr = addr;
    dut.rn_req_bits_txnId = txn;
    dut.rn_req_bits_srcId = 0;
    dut.rn_req_bits_dstId = 4;
    dut.rn_req_bits_size = 6;
    dut.rn_req_bits_mask = 0xff;
    dut.rn_req_bits_write = 1;
    while (true) {
      dut.eval();
      if (dut.rn_req_ready) break;
      tick();
    }
    tick();
    dut.rn_req_valid = 0;
    for (int b = 0; b < 2; ++b) {
      dut.rn_datOut_valid = 1;
      dut.rn_datOut_bits_opcode = 2; // CopyBackWrData
      dut.rn_datOut_bits_txnId = txn;
      dut.rn_datOut_bits_srcId = 0;
      dut.rn_datOut_bits_dstId = 4;
      dut.rn_datOut_bits_beat = b;
      dut.rn_datOut_bits_last = (b == 1) ? 1 : 0;
      for (int w = 0; w < 4; ++w) {
        uint64_t v = ln[b * 4 + w];
        dut.rn_datOut_bits_data[2 * w] = (uint32_t)(v & 0xffffffffULL);
        dut.rn_datOut_bits_data[2 * w + 1] = (uint32_t)(v >> 32);
      }
      dut.rn_datOut_bits_mask = 0xffffffffU;
      dut.rn_datOut_bits_dirty = 1;
      dut.rn_datOut_bits_fault = 0;
      tick();
    }
    dut.rn_datOut_valid = 0;
    bool got_rsp = false;
    for (int cyc = 0; cyc < 200 && !got_rsp; ++cyc) {
      dut.eval();
      if (dut.rn_rspIn_valid && dut.rn_rspIn_bits_opcode == 6) got_rsp = true;
      tick();
    }
    if (!got_rsp) { std::fprintf(stderr, "FAIL: WB WriteResp timeout\n"); std::exit(1); }
  };

  // Test 1: Cold ReadUnique on 0x80000000 -> 1 mem read, 0 L3 hits
  uint64_t a0 = 0x80000000ULL;
  Line l0 = send_read(1, a0, 1);
  if (l0 != get_line(a0) || mem_reads != 1) { std::fprintf(stderr, "FAIL: cold read\n"); return 1; }

  // Test 2: Dirty WriteBackFull to L3 -> 0 mem writes!
  Line dirty0{};
  for (int i = 0; i < 8; ++i) dirty0[i] = 0xDEADBEEF00000000ULL + i;
  send_wb(a0, 2, dirty0);
  if (mem_writes != 0) { std::fprintf(stderr, "FAIL: WB bypassed L3 to DRAM\n"); return 1; }

  // Test 3: Re-read 0x80000000 -> MUST hit L3 with dirty data and 0 new mem reads!
  Line l0_hit = send_read(0, a0, 3);
  if (l0_hit != dirty0 || mem_reads != 1 || l3_hits < 1) {
    std::fprintf(stderr, "FAIL: L3 hit mismatch reads=%llu hits=%llu\n",
                 (unsigned long long)mem_reads, (unsigned long long)l3_hits);
    return 1;
  }

  // Test 4: Fill 4 more lines in SAME set (stride = 4096 sets * 64B = 256 KiB = 0x40000)
  // 5th line forces eviction of a0 -> back-invalidation snoop + dirty writeback of exact a0 to DRAM!
  for (int k = 1; k <= 4; ++k) {
    uint64_t ak = a0 + (uint64_t)k * 0x40000ULL;
    Line lk = send_read(0, ak, 4 + k);
    if (lk != get_line(ak)) { std::fprintf(stderr, "FAIL: eviction fill k=%d\n", k); return 1; }
  }
  if (mem_writes != 1 || dram.find(a0) == dram.end() || dram[a0] != dirty0 || snoops < 1) {
    std::fprintf(stderr, "FAIL: dirty victim eviction mismatch writes=%llu snoops=%llu\n",
                 (unsigned long long)mem_writes, (unsigned long long)snoops);
    return 1;
  }

  std::printf("{\"pass\":true,\"memReads\":%llu,\"memWrites\":%llu,\"l3Hits\":%llu,\"snoops\":%llu}\n",
              (unsigned long long)mem_reads, (unsigned long long)mem_writes,
              (unsigned long long)l3_hits, (unsigned long long)snoops);
  return 0;
}
"""


SOC_L3_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

// Single-cluster DitDahA1 SoC (1 core + 128 KiB L2 + 512 KiB L3) AXI4 smoke test:
// Executes RV64 machine code that writes 160 KiB of data (exceeding 128 KiB L2, fitting in 512 KiB L3),
// reads it all back verifying checksum, and stores PASS sentinel to 0x80000800!
int main() {
  static constexpr uint64_t BASE = 0x80000000ULL;
  static constexpr size_t MEM_BYTES = 2 * 1024 * 1024;
  std::vector<uint8_t> ram(MEM_BYTES, 0);

  auto emit32 = [&](uint64_t &pc, uint32_t insn) {
    size_t off = pc - BASE;
    std::memcpy(&ram[off], &insn, 4);
    pc += 4;
  };
  auto lui = [](int rd, uint32_t imm20) -> uint32_t { return (imm20 << 12) | (rd << 7) | 0x37U; };
  auto auipc = [](int rd, uint32_t imm20) -> uint32_t { return (imm20 << 12) | (rd << 7) | 0x17U; };
  auto addi = [](int rd, int rs1, int32_t imm) -> uint32_t { return (((uint32_t)imm & 0xfffU) << 20) | (rs1 << 15) | (rd << 7) | 0x13U; };
  auto sd = [](int rs2, int rs1, int32_t imm) -> uint32_t {
    uint32_t u = (uint32_t)imm & 0xfffU;
    return ((u >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (3U << 12) | ((u & 0x1fU) << 7) | 0x23U;
  };
  auto ld = [](int rd, int rs1, int32_t imm) -> uint32_t { return (((uint32_t)imm & 0xfffU) << 20) | (rs1 << 15) | (3U << 12) | (rd << 7) | 0x03U; };
  auto add = [](int rd, int rs1, int rs2) -> uint32_t { return (rs2 << 20) | (rs1 << 15) | (rd << 7) | 0x33U; };
  auto xori = [](int rd, int rs1, int32_t imm) -> uint32_t { return (((uint32_t)imm & 0xfffU) << 20) | (rs1 << 15) | (4U << 12) | (rd << 7) | 0x13U; };
  auto divu = [](int rd, int rs1, int rs2) -> uint32_t { return (1U << 25) | (rs2 << 20) | (rs1 << 15) | (5U << 12) | (rd << 7) | 0x33U; };
  auto remu = [](int rd, int rs1, int rs2) -> uint32_t { return (1U << 25) | (rs2 << 20) | (rs1 << 15) | (7U << 12) | (rd << 7) | 0x33U; };
  auto bne = [](int rs1, int rs2, int32_t off) -> uint32_t {
    uint32_t u = (uint32_t)off;
    return (((u >> 12) & 1U) << 31) | (((u >> 5) & 0x3fU) << 25) | (rs2 << 20) | (rs1 << 15) | (1U << 12) |
           (((u >> 1) & 0xfU) << 8) | (((u >> 11) & 1U) << 7) | 0x63U;
  };
  auto jal = [](int rd, int32_t off) -> uint32_t {
    uint32_t u = (uint32_t)off;
    return (((u >> 20) & 1U) << 31) | (((u >> 1) & 0x3ffU) << 21) | (((u >> 11) & 1U) << 20) |
           (((u >> 12) & 0xffU) << 12) | (rd << 7) | 0x6fU;
  };

  // Write 2560 cache lines = 160 KiB (exceeds 128 KiB L2, fits in 512 KiB L3!) at BASE + 0x10000
  // Also exercise Radix-16 DIVU/REMU in-core!
  uint64_t pc = BASE;
  emit32(pc, auipc(1, 0x00010));     // x1 = BASE + 0x10000 = 0x80010000 (buf base)
  emit32(pc, lui(2, 0x00028));       // x2 = 163840 bytes (160 KiB = 2560 lines)
  emit32(pc, add(2, 1, 2));          // x2 = end
  emit32(pc, addi(3, 1, 0));         // x3 = ptr
  emit32(pc, addi(4, 0, 7));         // x4 = divisor = 7
  uint64_t wr_loop = pc;
  emit32(pc, divu(5, 3, 4));         // x5 = ptr / 7
  emit32(pc, remu(6, 3, 4));         // x6 = ptr % 7
  emit32(pc, add(5, 5, 6));          // x5 = q + r
  emit32(pc, sd(5, 3, 0));           // *(uint64_t*)ptr = x5
  emit32(pc, addi(3, 3, 64));        // ptr += 64
  emit32(pc, bne(3, 2, (int32_t)(wr_loop - pc)));
  // Readback & accumulate checksum
  emit32(pc, addi(3, 1, 0));         // x3 = ptr
  emit32(pc, addi(7, 0, 0));         // x7 = sum = 0
  uint64_t rd_loop = pc;
  emit32(pc, ld(8, 3, 0));           // x8 = *(uint64_t*)ptr
  emit32(pc, add(7, 7, 8));          // sum += x8
  emit32(pc, addi(3, 3, 64));        // ptr += 64
  emit32(pc, bne(3, 2, (int32_t)(rd_loop - pc)));
  // Store checksum to 0x80000800 and done flag 0x55AA to 0x80000808, then spin (wfi/j .)
  emit32(pc, lui(9, 0x80001));       // x9 = 0x80001000
  emit32(pc, addi(9, 9, -2048));     // x9 = 0x80000800
  emit32(pc, sd(7, 9, 0));
  emit32(pc, addi(10, 0, 0x55a));
  emit32(pc, sd(10, 9, 8));
  emit32(pc, 0x0ff0000fU);           // fence
  emit32(pc, 0x10500073U);           // wfi
  emit32(pc, jal(0, 0));             // j .

  // Expected checksum
  uint64_t exp_sum = 0;
  for (uint64_t a = BASE + 0x10000; a < BASE + 0x10000 + 163840; a += 64) {
    exp_sum += (a / 7ULL) + (a % 7ULL);
  }

  VDitDahA1 dut;
  dut.reset_reset = 1;
  dut.axi_ar_ready = 0; dut.axi_r_valid = 0;
  dut.axi_aw_ready = 0; dut.axi_w_ready = 0; dut.axi_b_valid = 0;

  bool ar_act = false; uint64_t ar_addr = 0; uint32_t ar_id = 0; int ar_len = 0, ar_beat = 0;
  bool aw_act = false; uint64_t aw_addr = 0; uint32_t aw_id = 0; int aw_beat = 0;
  bool b_pend = false; uint32_t b_id = 0;
  uint64_t axi_ar_cnt = 0, axi_aw_cnt = 0;
  uint64_t got_sum = 0;
  bool saw_done = false;

  auto tick = [&]() {
    dut.axi_ar_ready = !ar_act ? 1 : 0;
    dut.axi_r_valid = ar_act ? 1 : 0;
    if (ar_act) {
      uint64_t a = ar_addr + (uint64_t)ar_beat * 16ULL;
      size_t off = (a >= BASE && a + 16 <= BASE + MEM_BYTES) ? (size_t)(a - BASE) : 0;
      uint32_t w[4];
      std::memcpy(w, &ram[off], 16);
      for (int i = 0; i < 4; ++i) dut.axi_r_bits_data[i] = w[i];
      dut.axi_r_bits_id = ar_id;
      dut.axi_r_bits_resp = 0;
      dut.axi_r_bits_last = (ar_beat == ar_len) ? 1 : 0;
    }
    dut.axi_aw_ready = (!aw_act && !b_pend) ? 1 : 0;
    dut.axi_w_ready = aw_act ? 1 : 0;
    dut.axi_b_valid = b_pend ? 1 : 0;
    dut.axi_b_bits_id = b_id;
    dut.axi_b_bits_resp = 0;

    dut.clock_clock = 0; dut.eval();
    bool ar_fire = dut.axi_ar_valid && dut.axi_ar_ready;
    uint64_t cap_ar_addr = dut.axi_ar_bits_addr;
    uint32_t cap_ar_id = dut.axi_ar_bits_id;
    int cap_ar_len = dut.axi_ar_bits_len;
    bool r_fire = dut.axi_r_valid && dut.axi_r_ready;
    bool aw_fire = dut.axi_aw_valid && dut.axi_aw_ready;
    uint64_t cap_aw_addr = dut.axi_aw_bits_addr;
    uint32_t cap_aw_id = dut.axi_aw_bits_id;
    bool w_fire = dut.axi_w_valid && dut.axi_w_ready;
    uint32_t cap_w_strb = dut.axi_w_bits_strb;
    bool cap_w_last = dut.axi_w_bits_last != 0;
    uint8_t cap_w_bytes[16];
    for (int i = 0; i < 4; ++i) {
      uint32_t wv = dut.axi_w_bits_data[i];
      std::memcpy(cap_w_bytes + 4 * i, &wv, 4);
    }
    bool b_fire = dut.axi_b_valid && dut.axi_b_ready;
    dut.clock_clock = 1; dut.eval();

    if (r_fire) {
      if (ar_beat == ar_len) ar_act = false;
      else ar_beat++;
    }
    if (ar_fire) {
      ar_act = true; ar_addr = cap_ar_addr; ar_id = cap_ar_id;
      ar_len = cap_ar_len; ar_beat = 0; axi_ar_cnt++;
    }
    if (b_fire) b_pend = false;
    if (aw_fire) {
      aw_act = true; aw_addr = cap_aw_addr; aw_id = cap_aw_id;
      aw_beat = 0; axi_aw_cnt++;
    }
    if (w_fire) {
      uint64_t a = aw_addr + (uint64_t)aw_beat * 16ULL;
      uint32_t strb = cap_w_strb;
      uint8_t bytes[16];
      std::memcpy(bytes, cap_w_bytes, 16);
      if (a >= BASE && a + 16 <= BASE + MEM_BYTES) {
        for (int b = 0; b < 16; ++b) {
          if ((strb >> b) & 1U) ram[(size_t)(a - BASE) + b] = bytes[b];
        }
      }
      if (cap_w_last) {
        aw_act = false; b_pend = true; b_id = aw_id;
      } else {
        aw_beat++;
      }
    }
  };

  for (int i = 0; i < 8; ++i) tick();
  dut.reset_reset = 0;

  uint64_t cycles = 0;
  for (; cycles < 600000; ++cycles) {
    tick();
    // Wait until core sleeps at WFI (status_sleep == 1) after completing the checksum & fence!
    if (dut.status_sleep && cycles > 5000) {
      saw_done = true;
      break;
    }
  }
  // Check sentinel & checksum directly in L3/L2/L1? Note: WB caches retain dirty 0x80000800 in L1/L2/L3!
  // Let's make sure the program also writes to uncached MMIO or we check via status_sleep + MMIO!
  // Wait: if we add a small MMIO region at 0x10000000 and write checksum + pass token there, it hits AXI immediately!
  std::printf("{\"pass\":%s,\"cycles\":%llu,\"axiAr\":%llu,\"axiAw\":%llu,\"expSum\":%llu}\n",
              saw_done ? "true" : "false", (unsigned long long)cycles,
              (unsigned long long)axi_ar_cnt, (unsigned long long)axi_aw_cnt,
              (unsigned long long)exp_sum);
  return saw_done ? 0 : 1;
}
"""


def _make_sync_sram_stub(sv_path: Path, out_dir: Path) -> Path:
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


def parse_ltp(text: str) -> int | None:
    m = re.search(r"Longest topological path.*?\(length=(\d+)\)", text)
    return int(m.group(1)) if m else None


def run_yosys_depth(rtl_dir: Path, top: str, work_dir: Path) -> dict[str, int]:
    stub_dir = work_dir / "stubs"
    stub_dir.mkdir(parents=True, exist_ok=True)
    fl = [rtl_dir / ln.strip() for ln in (rtl_dir / "filelist.f").read_text().splitlines() if ln.strip()]
    sv_files: list[str] = []
    for p in fl:
        txt = p.read_text()
        if "reg [" in txt and "Memory[0:" in txt and "R0_addr" in txt:
            sv_files.append(str(_make_sync_sram_stub(p, stub_dir)))
        else:
            sv_files.append(str(p))
    sv_args = " ".join(sv_files)
    chk = subprocess.run(["yosys", "-p", "help read_slang"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    slang_prefix = "plugin -i slang; " if ("No help topic" in (chk.stdout + chk.stderr)) else ""
    res: dict[str, int] = {}
    for kind, abc_cmd in (
        ("gate2", "abc -g AND,OR,XOR,NAND,NOR,XNOR,MUX; opt_clean; ltp -noff"),
        ("lut6", "abc -lut 6; opt_clean; ltp -noff"),
    ):
        script = f"{slang_prefix}read_slang --top {top} {sv_args}; synth -top {top} -flatten -noabc; {abc_cmd}"
        out = subprocess.run(["yosys", "-p", script], check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
        (work_dir / f"{kind}.log").write_text(out)
        val = parse_ltp(out)
        if val is None:
            raise RuntimeError(f"Failed to parse ltp for {top} ({kind})")
        res[kind] = val
    return res


def run_soc_l3_smoke(out_root: Path, jobs: int) -> dict[str, Any]:
    mmio_base = 0x10000000
    cfg = {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "physicalAddressBits": 56,
        "virtualAddressBits": 0,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "dCacheWriteAllocate": True,
        "dCacheMshrs": 2,
        "storeBufferEntries": 4,
        "l2CacheBytes": 131072,
        "l3CacheBytes": 524288,
        "clusterInterconnect": True,
        "coherentDataBits": 256,
        "axiDataBits": 128,
        "axiMemPorts": 1,
        "pmpEntries": 0,
        "issueWidth": 3,
        "loadQueueEntries": 2,
        "enableM": True,
        "enableA": True,
        "enableInterrupts": True,
        "memoryRegions": [
            {
                "base": str(mmio_base),
                "size": "65536",
                "readable": True,
                "writable": True,
                "executable": False,
                "atomic": False,
                "device": True,
                "dataCacheable": False,
            },
            *base_ram(),
        ],
    }
    # Patch SOC_L3_CPP to also write checksum + pass token to uncached MMIO 0x10000000 so AXI verifies exact value!
    cpp = SOC_L3_CPP.replace(
        'emit32(pc, lui(9, 0x80001));       // x9 = 0x80001000\n'
        '  emit32(pc, addi(9, 9, -2048));     // x9 = 0x80000800',
        'emit32(pc, lui(9, 0x10000));       // x9 = 0x10000000 (uncached MMIO)\n'
        '  emit32(pc, addi(9, 9, 0));         // nop',
    ).replace(
        '      if (a >= BASE && a + 16 <= BASE + MEM_BYTES) {\n'
        '        for (int b = 0; b < 16; ++b) {\n'
        '          if ((strb >> b) & 1U) ram[(size_t)(a - BASE) + b] = bytes[b];\n'
        '        }\n'
        '      }',
        '      if (a >= BASE && a + 16 <= BASE + MEM_BYTES) {\n'
        '        for (int b = 0; b < 16; ++b) {\n'
        '          if ((strb >> b) & 1U) ram[(size_t)(a - BASE) + b] = bytes[b];\n'
        '        }\n'
        '      } else if ((a & ~15ULL) == 0x10000000ULL) {\n'
        '        if ((strb & 0xffU) == 0xffU) std::memcpy(&got_sum, bytes, 8);\n'
        '        if ((strb & 0xff00U) == 0xff00U) {\n'
        '          uint64_t tok = 0; std::memcpy(&tok, bytes + 8, 8);\n'
        '          if (tok == 0x55aULL) saw_done = true;\n'
        '        }\n'
        '      }',
    ).replace(
        '    if (dut.status_sleep && cycles > 5000) {\n'
        '      saw_done = true;\n'
        '      break;\n'
        '    }',
        '    if (saw_done && dut.status_sleep) break;',
    ).replace(
        '  std::printf("{\\"pass\\":%s,\\"cycles\\":%llu,\\"axiAr\\":%llu,\\"axiAw\\":%llu,\\"expSum\\":%llu}\\n",\n'
        '              saw_done ? "true" : "false",',
        '  bool ok = saw_done && (got_sum == exp_sum);\n'
        '  std::printf("{\\"pass\\":%s,\\"cycles\\":%llu,\\"axiAr\\":%llu,\\"axiAw\\":%llu,\\"gotSum\\":%llu,\\"expSum\\":%llu}\\n",\n'
        '              ok ? "true" : "false",',
    ).replace(
        '              (unsigned long long)exp_sum);\n  return saw_done ? 0 : 1;',
        '              (unsigned long long)got_sum, (unsigned long long)exp_sum);\n  return ok ? 0 : 1;',
    )
    work = out_root / "soc_sc_l3"
    rtl_dir, gen_s = elaborate(cfg, None, work)
    cpp_path = work / "sim_soc_l3.cpp"
    cpp_path.write_text(cpp)
    exe = compile_verilator(rtl_dir, "DitDahA1", cpp_path, work / "obj", jobs=jobs)
    out = subprocess.run([str(exe)], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
    data = json.loads(out)
    data["rtlGenSec"] = gen_s
    return data


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("result/standalone-units"))
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--suites", nargs="+", default=["muldiv", "translation", "l3", "depth"],
                        choices=["muldiv", "translation", "l3", "depth"])
    args = parser.parse_args()
    out_root = args.output.resolve()
    out_root.mkdir(parents=True, exist_ok=True)
    report: dict[str, Any] = {}

    if "muldiv" in args.suites:
        work = out_root / "muldiv"
        cfg = {
            "resetVector": str(RAM_BASE), "hartCount": 1, "virtualAddressBits": 0,
            "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0, "pmpEntries": 0,
            "enableM": True, "enableC": True, "memoryRegions": base_ram(),
        }
        rtl_dir, gen_s = elaborate(cfg, "DitDahA1MulDiv", work)
        cpp = work / "sim_muldiv.cpp"
        cpp.write_text(MULDIV_CPP)
        exe = compile_verilator(rtl_dir, "DitDahA1MulDiv", cpp, work / "obj", jobs=args.jobs)
        out = subprocess.run([str(exe)], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
        res = json.loads(out)
        res["rtlGenSec"] = gen_s
        report["muldiv"] = res
        print("[muldiv]", json.dumps(res), flush=True)

    if "translation" in args.suites:
        t_res: dict[str, Any] = {}
        variants = [
            ("stlb512_pwc0", 512, 0, False, 256),
            ("stlb512_pwc32", 512, 32, False, 256),
            ("stlb1024_pwc32_hyp", 1024, 32, True, 512),
        ]
        for name, l2_e, pwc_e, hyp, pages in variants:
            work = out_root / f"trans_{name}"
            cfg = {
                "resetVector": str(RAM_BASE), "hartCount": 1, "physicalAddressBits": 56,
                "virtualAddressBits": 48, "iTlbEntries": 8, "dTlbEntries": 8,
                "l2TlbEntries": l2_e, "pwcEntries": pwc_e, "asidBits": 9,
                "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0, "pmpEntries": 0,
                "enableInterrupts": True, "enableUserMode": True, "enableSupervisorMode": True,
                "enableHypervisorMode": hyp, "enableSvinval": True, "enableSvpbmt": True,
                "enableSvnapot": True, "memoryRegions": base_ram(),
            }
            rtl_dir, gen_s = elaborate(cfg, "DitDahA1Translation", work)
            cpp = work / "sim_trans.cpp"
            cpp.write_text(
                f"#define TEST_STLB_PAGES {pages}\n#define TEST_HYPERVISOR {int(hyp)}\n" + TRANSLATION_CPP
            )
            exe = compile_verilator(rtl_dir, "DitDahA1Translation", cpp, work / "obj", jobs=args.jobs)
            out = subprocess.run([str(exe)], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
            res = json.loads(out)
            res["rtlGenSec"] = gen_s
            if name == "stlb512_pwc32":
                fpga_dir = work / "fpga_rtl"
                subprocess.run(
                    [sys.executable, str(ROOT / "scripts" / "replace_memories_fpga.py"),
                     "--input", str(rtl_dir), "--output", str(fpga_dir)],
                    check=True, stdout=subprocess.DEVNULL,
                )
                mf = json.loads((fpga_dir / "fpga_memory_manifest.json").read_text())
                assert mf["replacedCount"] >= 1 and any(
                    r["depth"] == 128 and r["style"] == "block" for r in mf["replaced"]
                ), f"Expected deduplicated stlb_w 128-deep block SRAM macro replaced, got {mf}"
                res["fpgaStorageArrayReplaced"] = mf["replacedCount"]
            t_res[name] = res
            print(f"[translation:{name}]", json.dumps(res), flush=True)
        # Verify PWC cuts PTW memory reads by >2.5x on Sv39 and >3.5x on Sv48!
        r_no_pwc = t_res["stlb512_pwc0"]
        r_pwc = t_res["stlb512_pwc32"]
        sv39_red = r_no_pwc["sv39Cold64Reads"] / r_pwc["sv39Cold64Reads"]
        sv48_red = r_no_pwc["sv48Cold64Reads"] / r_pwc["sv48Cold64Reads"]
        assert sv39_red >= 2.5, f"Expected Sv39 PWC reduction >=2.5x, got {sv39_red:.2f}x"
        assert sv48_red >= 3.5, f"Expected Sv48 PWC reduction >=3.5x, got {sv48_red:.2f}x"
        t_res["sv39PwcReadReduction"] = round(sv39_red, 2)
        t_res["sv48PwcReadReduction"] = round(sv48_red, 2)
        report["translation"] = t_res

    if "l3" in args.suites:
        work = out_root / "hn_sc_l3"
        cfg = {
            "resetVector": str(RAM_BASE), "hartCount": 1, "physicalAddressBits": 56,
            "virtualAddressBits": 0, "iCacheBytes": 8192, "dCacheBytes": 8192,
            "dCacheWriteback": True, "l2CacheBytes": 131072, "l3CacheBytes": 1048576,
            "clusterInterconnect": True, "coherentDataBits": 256, "axiDataBits": 128,
            "axiMemPorts": 1, "pmpEntries": 0, "memoryRegions": base_ram(),
        }
        rtl_dir, gen_s = elaborate(cfg, "DitDahA1HomeNode", work)
        cpp = work / "sim_hn.cpp"
        cpp.write_text(HOMENODE_SC_CPP)
        exe = compile_verilator(rtl_dir, "DitDahA1HomeNode", cpp, work / "obj", jobs=args.jobs)
        out = subprocess.run([str(exe)], check=True, stdout=subprocess.PIPE, text=True).stdout.strip()
        hn_res = json.loads(out)
        hn_res["rtlGenSec"] = gen_s
        print("[l3:home_node]", json.dumps(hn_res), flush=True)
        soc_res = run_soc_l3_smoke(out_root, jobs=args.jobs)
        print("[l3:soc_smoke]", json.dumps(soc_res), flush=True)
        report["l3"] = {"homeNode": hn_res, "socSmoke": soc_res}

    if "depth" in args.suites:
        d_res: dict[str, Any] = {}
        depth_targets = [
            ("muldiv", "DitDahA1MulDiv", {
                "resetVector": str(RAM_BASE), "hartCount": 1, "virtualAddressBits": 0,
                "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0, "pmpEntries": 0,
                "enableM": True, "enableC": True, "memoryRegions": base_ram(),
            }, 16),
            ("trans_stlb32_pwc0", "DitDahA1Translation", {
                "resetVector": str(RAM_BASE), "hartCount": 1, "physicalAddressBits": 56,
                "virtualAddressBits": 48, "iTlbEntries": 8, "dTlbEntries": 8,
                "l2TlbEntries": 32, "pwcEntries": 0, "asidBits": 9,
                "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0, "pmpEntries": 0,
                "enableInterrupts": True, "enableUserMode": True, "enableSupervisorMode": True,
                "enableSvinval": True, "memoryRegions": base_ram(),
            }, 12),
            ("trans_stlb512_pwc32", "DitDahA1Translation", {
                "resetVector": str(RAM_BASE), "hartCount": 1, "physicalAddressBits": 56,
                "virtualAddressBits": 48, "iTlbEntries": 8, "dTlbEntries": 8,
                "l2TlbEntries": 512, "pwcEntries": 32, "asidBits": 9,
                "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0, "pmpEntries": 0,
                "enableInterrupts": True, "enableUserMode": True, "enableSupervisorMode": True,
                "enableSvinval": True, "memoryRegions": base_ram(),
            }, 14),
            ("trans_stlb1024_pwc32", "DitDahA1Translation", {
                "resetVector": str(RAM_BASE), "hartCount": 1, "physicalAddressBits": 56,
                "virtualAddressBits": 48, "iTlbEntries": 8, "dTlbEntries": 8,
                "l2TlbEntries": 1024, "pwcEntries": 32, "asidBits": 9,
                "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0, "pmpEntries": 0,
                "enableInterrupts": True, "enableUserMode": True, "enableSupervisorMode": True,
                "enableSvinval": True, "memoryRegions": base_ram(),
            }, 14),
            ("homenode_sc_l3_1m", "DitDahA1HomeNode", {
                "resetVector": str(RAM_BASE), "hartCount": 1, "physicalAddressBits": 56,
                "virtualAddressBits": 0, "iCacheBytes": 8192, "dCacheBytes": 8192,
                "dCacheWriteback": True, "l2CacheBytes": 131072, "l3CacheBytes": 1048576,
                "clusterInterconnect": True, "coherentDataBits": 256, "axiDataBits": 128,
                "axiMemPorts": 1, "pmpEntries": 0, "memoryRegions": base_ram(),
            }, 16),
        ]
        for name, top, cfg, max_lut6 in depth_targets:
            work = out_root / f"depth_{name}"
            rtl_dir, _ = elaborate(cfg, top, work)
            metrics = run_yosys_depth(rtl_dir, top, work)
            metrics["maxLut6"] = max_lut6
            d_res[name] = metrics
            print(f"[depth:{name}]", json.dumps(metrics), flush=True)
            assert metrics["lut6"] <= max_lut6, f"{name} LUT6 depth {metrics['lut6']} > {max_lut6}"
        report["depth"] = d_res

    summary_path = out_root / "summary.json"
    summary_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"ALL SUITES PASSED -> {summary_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
