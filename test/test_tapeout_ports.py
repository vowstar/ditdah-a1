#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end Verilator verification for low-power always-on wakeup, DFT hooks,
runtime bring-up straps, AxPROT propagation, and CHI SYSCOREQ/SYSCOACK L2 flush.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
from simulator_cache import compile_sim  # noqa: E402


# ---------------------------------------------------------------------------
# Minimal RV64I / Zicsr / Privileged instruction encoders
# ---------------------------------------------------------------------------

def _u(op: int, rd: int, imm20: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 31) << 7) | op

def _i(op: int, rd: int, f3: int, rs1: int, imm12: int) -> int:
    return ((imm12 & 0xFFF) << 20) | ((rs1 & 31) << 15) | ((f3 & 7) << 12) | ((rd & 31) << 7) | op

def _s(op: int, f3: int, rs1: int, rs2: int, imm12: int) -> int:
    im = imm12 & 0xFFF
    return ((im >> 5) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | ((f3 & 7) << 12) | ((im & 31) << 7) | op

def _r(op: int, rd: int, f3: int, rs1: int, rs2: int, f7: int = 0) -> int:
    return ((f7 & 0x7F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | ((f3 & 7) << 12) | ((rd & 31) << 7) | op

def _b(f3: int, rs1: int, rs2: int, off: int) -> int:
    b12 = (off >> 12) & 1
    b11 = (off >> 11) & 1
    b10_5 = (off >> 5) & 0x3F
    b4_1 = (off >> 1) & 0xF
    return (b12 << 31) | (b10_5 << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | (f3 << 12) | (b4_1 << 8) | (b11 << 7) | 0x63

def _j(rd: int, off: int) -> int:
    b20 = (off >> 20) & 1
    b19_12 = (off >> 12) & 0xFF
    b11 = (off >> 11) & 1
    b10_1 = (off >> 1) & 0x3FF
    return (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 31) << 7) | 0x6F

def lui(rd: int, imm20: int) -> int: return _u(0x37, rd, imm20)
def addi(rd: int, rs1: int, imm: int) -> int: return _i(0x13, rd, 0, rs1, imm)
def slli(rd: int, rs1: int, sh: int) -> int: return _i(0x13, rd, 1, rs1, sh & 0x3F)
def ori(rd: int, rs1: int, imm: int) -> int: return _i(0x13, rd, 6, rs1, imm)
def add(rd: int, rs1: int, rs2: int) -> int: return _r(0x33, rd, 0, rs1, rs2, 0)
def ld(rd: int, rs1: int, off: int = 0) -> int: return _i(0x03, rd, 3, rs1, off)
def lw(rd: int, rs1: int, off: int = 0) -> int: return _i(0x03, rd, 2, rs1, off)
def sd(rs2: int, rs1: int, off: int = 0) -> int: return _s(0x23, 3, rs1, rs2, off)
def sw(rs2: int, rs1: int, off: int = 0) -> int: return _s(0x23, 2, rs1, rs2, off)
def bne(rs1: int, rs2: int, off: int) -> int: return _b(1, rs1, rs2, off)
def beq(rs1: int, rs2: int, off: int) -> int: return _b(0, rs1, rs2, off)
def jal(rd: int, off: int) -> int: return _j(rd, off)
def csrrw(rd: int, csr: int, rs1: int) -> int: return _i(0x73, rd, 1, rs1, csr)
def csrrs(rd: int, csr: int, rs1: int) -> int: return _i(0x73, rd, 2, rs1, csr)
def csrrc(rd: int, csr: int, rs1: int) -> int: return _i(0x73, rd, 3, rs1, csr)
def csrrwi(rd: int, csr: int, uimm: int) -> int: return _i(0x73, rd, 5, uimm, csr)
def csrrsi(rd: int, csr: int, uimm: int) -> int: return _i(0x73, rd, 6, uimm, csr)

WFI = 0x10500073
MRET = 0x30200073
MNRET = 0x70200073
ECALL = 0x00000073
NOP = 0x00000013


def build_rtl(cfg: dict, out_dir: Path) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    subprocess.run(
        [
            "python3", str(ROOT / "scripts/build_rtl.py"),
            "--config", str(cfg_path),
            "--top", "DitDahA1",
            "--no-trace",
            "--output", str(rtl_dir),
        ],
        check=True,
        cwd=ROOT,
        stdout=subprocess.DEVNULL,
    )
    return rtl_dir


def _build_legacy_program() -> dict[int, int]:
    """Assemble test ROM/RAM image for always-on ICG wakeup, straps, and reset tests."""
    words: dict[int, int] = {}

    def emit(base: int, insns: list[int]) -> None:
        for idx, insn in enumerate(insns):
            words[base + 4 * idx] = insn

    # Scratch mailbox at 0x0000_0000..0x0000_0078:
    #   0x00: mhartid
    #   0x08: mimpid
    #   0x10: sstc wakeup count
    #   0x18: mtime wakeup count
    #   0x20: rnmi wakeup mncause
    #   0x28: boot_1400 flag
    #   0x30: jtag_resume flag

    # Main entry at 0x1000
    main_1000 = [
        # Store mhartid and mimpid
        csrrs(1, 0xF14, 0),            # x1 = mhartid
        sd(1, 0, 0x00),
        csrrs(2, 0xF13, 0),            # x2 = mimpid
        sd(2, 0, 0x08),
        # Set mtvec = 0x1800
        lui(3, 0x2),                   # 0x2000
        addi(3, 3, -0x800),            # 0x1800
        csrrw(0, 0x305, 3),            # mtvec = 0x1800
        # Enable menvcfg.STCE (bit 63) and mcounteren.TM (bit 1)
        addi(4, 0, 1),
        slli(4, 4, 63),
        csrrs(0, 0x30A, 4),            # menvcfg.STCE = 1
        csrrsi(0, 0x306, 2),           # mcounteren.TM = 1
        # Disable CLINT mtimecmp initially (set mtimecmp = -1 at 0x02004000)
        lui(5, 0x02004),               # x5 = 0x02004000
        addi(6, 0, -1),                # x6 = 0xFFFF_FFFF_FFFF_FFFF
        sd(6, 5, 0),
        # Arm Sstc: stimecmp = time + 24, enable mie.STIE (bit 5)
        csrrs(7, 0xC01, 0),            # x7 = time
        addi(7, 7, 24),
        csrrw(0, 0x14D, 7),            # stimecmp = x7
        addi(8, 0, 1 << 5),            # STIE
        csrrw(0, 0x304, 8),            # mie = STIE
        # Enter WFI for Sstc wakeup under ICG clock gate
        WFI,
        # Clear stimecmp = -1, record sstc wake at [0x10]
        sd(6, 5, 0),
        csrrw(0, 0x14D, 6),
        addi(9, 0, 1),
        sd(9, 0, 0x10),
        # Arm CLINT mtimecmp = time + 24, enable mie.MTIE (bit 7)
        csrrs(7, 0xC01, 0),
        addi(7, 7, 24),
        sd(7, 5, 0),
        addi(8, 0, 1 << 7),            # MTIE
        csrrw(0, 0x304, 8),            # mie = MTIE
        # Enter WFI for mtime wakeup under ICG clock gate
        WFI,
        # Clear mtimecmp = -1, record mtime wake at [0x18]
        sd(6, 5, 0),
        addi(9, 0, 2),
        sd(9, 0, 0x18),
        # Clear mie, enable mnstatus.NMIE (bit 3) for RNMI wakeup
        csrrw(0, 0x304, 0),
        csrrsi(0, 0x744, 8),           # mnstatus.NMIE = 1
        # Enter WFI for RNMI wakeup under ICG clock gate (jumps to runtime rnmiVector=0x2000)
        WFI,
        # After mnret, enter WFI for JTAG wakeup under ICG clock gate
        WFI,
        # After JTAG resume, write [0x30] = 4 and wait in WFI for ndmreset while Q_STOPPED
        addi(9, 0, 4),
        sd(9, 0, 0x30),
        WFI,
        jal(0, -4),
    ]
    emit(0x1000, main_1000)

    # Second reset vector entry at 0x1400 (used after ndmreset with updated resetVector)
    # 1) Early-boot normal synchronous trap (ECALL) while mnstatus.NMIE==0 must NOT assert criticalErr.
    # 2) After host sets [0x40]=1, enable mnstatus.NMIE=1 and trigger vector-loop fault -> criticalErr latches!
    boot_1400 = [
        addi(10, 0, 0x55),             # 0x1400
        sd(10, 0, 0x28),               # 0x1404
        lui(11, 0x1),                  # 0x1408: x11 = 0x1000
        addi(11, 11, 0x500),           # 0x140c: x11 = 0x1500
        csrrw(0, 0x305, 11),           # 0x1410: mtvec = 0x1500
        ECALL,                         # 0x1414: early-boot sync trap while NMIE=0 (must NOT trip criticalErr)
        ld(10, 0, 0x40),               # 0x1418: wait for host handshake [0x40] != 0
        beq(10, 0, -4),                # 0x141c: spin on [0x40]
        csrrsi(0, 0x744, 8),           # 0x1420: mnstatus.NMIE = 1
        lui(11, 0x1),                  # 0x1424: x11 = 0x1000
        addi(11, 11, 0x430),           # 0x1428: x11 = 0x1430
        csrrw(0, 0x305, 11),           # 0x142c: mtvec = 0x1430
        0x00000000,                    # 0x1430: illegal instruction at trapVector -> criticalErr latches!
        jal(0, 0),                     # 0x1434
    ]
    emit(0x1400, boot_1400)

    # Normal machine trap handler at 0x1500 for early-boot ECALL verification
    trap_1500 = [
        addi(10, 0, 0xAA),             # 0x1500
        sd(10, 0, 0x38),               # 0x1504: record normal early-boot trap completed
        csrrs(13, 0x341, 0),           # 0x1508: x13 = mepc
        addi(13, 13, 4),               # 0x150c: mepc += 4
        csrrw(0, 0x341, 13),           # 0x1510
        MRET,                          # 0x1514
    ]
    emit(0x1500, trap_1500)

    # RNMI handler at runtime rnmiVector = 0x2000
    rnmi_2000 = [
        csrrs(12, 0x742, 0),           # x12 = mncause
        sd(12, 0, 0x20),               # store mncause at [0x20]
        # Advance mnepc past WFI (mnepc + 4) if it stopped on WFI, or return directly
        csrrs(13, 0x741, 0),           # x13 = mnepc
        lw(14, 13, 0),                 # load instruction at mnepc
        lui(15, 0x10500),
        addi(15, 15, 0x073),
        bne(14, 15, 12),               # if insn != WFI, skip +4
        addi(13, 13, 4),
        csrrw(0, 0x741, 13),
        MNRET,
    ]
    emit(0x2000, rnmi_2000)

    return words


LEGACY_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>

#include "VDitDahA1.h"
#include "verilated.h"

namespace {

class LegacyHarness {
 public:
  VDitDahA1 dut;
  std::unordered_map<uint64_t, uint64_t> mem;
  bool icg_latch = true;
  uint64_t aon_cycles = 0;
  uint64_t gated_cycles = 0;
  bool tick_enable = false;
  uint64_t tick_div = 0;

  // AXI slave state (64-bit, single-beat / burst)
  bool ar_active = false;
  uint64_t ar_addr = 0;
  uint8_t ar_id = 0, ar_len = 0, ar_beat = 0, ar_size = 0;
  bool aw_active = false, b_valid = false;
  uint64_t aw_addr = 0;
  uint8_t aw_id = 0, aw_size = 0;
  bool saw_nonsecure_ar = false;
  bool saw_nonsecure_aw = false;

  void load_hex(const std::string& path) {
    std::ifstream in(path);
    assert(in.good());
    std::string line;
    while (std::getline(in, line)) {
      if (line.empty()) continue;
      uint64_t addr = 0;
      uint32_t word = 0;
      std::istringstream iss(line);
      iss >> std::hex >> addr >> word;
      uint64_t aligned = addr & ~7ULL;
      uint64_t cur = mem[aligned];
      if ((addr & 4ULL) == 0) {
        cur = (cur & 0xFFFFFFFF00000000ULL) | uint64_t(word);
      } else {
        cur = (cur & 0x00000000FFFFFFFFULL) | (uint64_t(word) << 32);
      }
      mem[aligned] = cur;
    }
  }

  void init_pins() {
    dut.clkAlwaysOn = 0;
    dut.clock_clock = 0;
    dut.reset_reset = 1;
    dut.jtag_tck = 0;
    dut.jtag_trstN = 0;
    dut.jtag_tms = 1;
    dut.jtag_tdi = 0;
    dut.systemReset_req = 0;
    dut.timeTick_tick = 0;
    dut.meip_lines = 0;
    dut.seip_lines = 0;
    dut.resetVector_0 = 0x1000ULL;
    dut.rnmi_0_pending = 0;
    dut.rnmi_0_cause = 0;
    dut.power_qreqn = 1;
    dut.power_l2FlushDone = 1;
    dut.dft_testMode = 0;
    dut.dft_scanEnable = 0;
    dut.dft_clockBypass = 0;
    dut.resethaltreq = 1;
    dut.rnmiVector = 0x2000ULL;
    dut.clusterId = 0x5A;
    dut.hartIdBase = 0x123;
    dut.mimpid = 0x20260415U;
    dut.jtagIdcode = 0xCAFEBAB0U;  // LSB=0 on pin -> hardware forces bit 0 to 1
    dut.axi_ar_ready = 0;
    dut.axi_r_valid = 0;
    dut.axi_r_bits_id = 0;
    dut.axi_r_bits_data = 0;
    dut.axi_r_bits_resp = 0;
    dut.axi_r_bits_last = 0;
    dut.axi_aw_ready = 0;
    dut.axi_w_ready = 0;
    dut.axi_b_valid = 0;
    dut.axi_b_bits_id = 0;
    dut.axi_b_bits_resp = 0;
    dut.eval();
  }

  void tick_aon() {
    // 1. Low half of always-on clock: evaluate real latch-style ICG enable
    dut.clkAlwaysOn = 0;
    dut.clock_clock = 0;
    dut.timeTick_tick = (tick_enable && ((tick_div & 1ULL) == 0)) ? 1 : 0;
    if (tick_enable) tick_div++;

    // Present AXI slave outputs before rising edge
    dut.axi_ar_ready = ar_active ? 0 : 1;
    dut.axi_r_valid = ar_active ? 1 : 0;
    if (ar_active) {
      uint64_t beat_addr = (ar_addr + (uint64_t(ar_beat) << ar_size)) & ~7ULL;
      dut.axi_r_bits_id = ar_id;
      dut.axi_r_bits_data = mem.count(beat_addr) ? mem[beat_addr] : 0ULL;
      dut.axi_r_bits_resp = 0;
      dut.axi_r_bits_last = (ar_beat == ar_len) ? 1 : 0;
    }
    dut.axi_aw_ready = (!aw_active && !b_valid) ? 1 : 0;
    dut.axi_w_ready = (aw_active && !b_valid) ? 1 : 0;
    dut.axi_b_valid = b_valid ? 1 : 0;
    dut.axi_b_bits_id = aw_id;
    dut.axi_b_bits_resp = 0;
    dut.eval();

    bool en = (!dut.power_clockGateEn) || dut.dft_testMode || dut.dft_scanEnable;
    icg_latch = en;

    // Sample AXI handshakes only when gated clock will actually rise
    bool will_clk = icg_latch;
    bool ar_fire = will_clk && dut.axi_ar_valid && dut.axi_ar_ready;
    bool r_fire = will_clk && dut.axi_r_valid && dut.axi_r_ready;
    bool aw_fire = will_clk && dut.axi_aw_valid && dut.axi_aw_ready;
    bool w_fire = will_clk && dut.axi_w_valid && dut.axi_w_ready;
    bool b_fire = will_clk && dut.axi_b_valid && dut.axi_b_ready;

    uint64_t cap_ar_addr = dut.axi_ar_bits_addr;
    uint8_t cap_ar_id = dut.axi_ar_bits_id;
    uint8_t cap_ar_len = dut.axi_ar_bits_len;
    uint8_t cap_ar_size = dut.axi_ar_bits_size;
    uint8_t cap_ar_prot = dut.axi_ar_bits_prot;

    uint64_t cap_aw_addr = dut.axi_aw_bits_addr;
    uint8_t cap_aw_id = dut.axi_aw_bits_id;
    uint8_t cap_aw_size = dut.axi_aw_bits_size;
    uint8_t cap_aw_prot = dut.axi_aw_bits_prot;

    uint64_t cap_w_data = dut.axi_w_bits_data;
    uint8_t cap_w_strb = dut.axi_w_bits_strb;
    bool cap_w_last = dut.axi_w_bits_last;

    // 2. High half of always-on clock (gated clock rises ONLY if icg_latch == 1)
    dut.clkAlwaysOn = 1;
    dut.clock_clock = icg_latch ? 1 : 0;
    dut.eval();
    aon_cycles++;
    if (!icg_latch) {
      assert(dut.clock_clock == 0);
      gated_cycles++;
    }

    // Update AXI slave model on gated clock posedge
    if (will_clk) {
      if (r_fire) {
        if (ar_beat == ar_len) ar_active = false;
        else ar_beat++;
      }
      if (ar_fire) {
        if ((cap_ar_prot & 2) != 0) saw_nonsecure_ar = true;
        ar_active = true;
        ar_addr = cap_ar_addr;
        ar_id = cap_ar_id;
        ar_len = cap_ar_len;
        ar_size = cap_ar_size;
        ar_beat = 0;
      }
      if (b_fire) {
        b_valid = false;
      }
      if (aw_fire) {
        if ((cap_aw_prot & 2) != 0) saw_nonsecure_aw = true;
        aw_active = true;
        aw_addr = cap_aw_addr;
        aw_id = cap_aw_id;
        aw_size = cap_aw_size;
      }
      if (w_fire) {
        uint64_t aligned = aw_addr & ~7ULL;
        uint64_t oldv = mem.count(aligned) ? mem[aligned] : 0ULL;
        uint64_t mask = 0;
        for (int b = 0; b < 8; b++) {
          if (cap_w_strb & (1 << b)) mask |= (0xFFULL << (8 * b));
        }
        mem[aligned] = (oldv & ~mask) | (cap_w_data & mask);
        aw_addr += (1ULL << aw_size);
        if (cap_w_last) {
          aw_active = false;
          b_valid = true;
        }
      }
    }
  }

  void run_aon(int n) {
    for (int i = 0; i < n; i++) tick_aon();
  }

  // Real JTAG TAP driver with 2 AON cycles per TCK half-period
  uint8_t jtag_tick(uint8_t tms, uint8_t tdi) {
    dut.jtag_tms = tms & 1;
    dut.jtag_tdi = tdi & 1;
    dut.jtag_tck = 0;
    dut.eval();
    run_aon(2);
    dut.jtag_tck = 1;
    dut.eval();
    uint8_t sample = dut.jtag_tdo & 1;
    run_aon(2);
    dut.jtag_tck = 0;
    dut.eval();
    return sample;
  }

  void jtag_reset_to_idle() {
    for (int i = 0; i < 6; i++) jtag_tick(1, 0);
    jtag_tick(0, 0);  // Run-Test/Idle
  }

  void jtag_write_ir(uint8_t ir) {
    jtag_tick(1, 0);  // Select-DR
    jtag_tick(1, 0);  // Select-IR
    jtag_tick(0, 0);  // Capture-IR
    jtag_tick(0, 0);  // Shift-IR
    for (int i = 0; i < 5; i++) {
      jtag_tick((i == 4) ? 1 : 0, (ir >> i) & 1);
    }
    jtag_tick(1, 0);  // Update-IR
    jtag_tick(0, 0);  // Run-Test/Idle
  }

  uint64_t jtag_shift_dr(uint64_t data, int bits) {
    jtag_tick(1, 0);  // Select-DR
    jtag_tick(0, 0);  // Capture-DR
    jtag_tick(0, 0);  // Shift-DR
    uint64_t out = 0;
    for (int i = 0; i < bits; i++) {
      uint8_t bit = jtag_tick((i == bits - 1) ? 1 : 0, (data >> i) & 1);
      out |= (uint64_t(bit) << i);
    }
    jtag_tick(1, 0);  // Update-DR
    jtag_tick(0, 0);  // Run-Test/Idle
    return out;
  }

  uint32_t dmi_op(uint8_t addr, uint32_t data, uint8_t op) {
    jtag_write_ir(0x11);
    uint64_t req = (uint64_t(addr & 0x7F) << 34) | (uint64_t(data) << 2) | (op & 3);
    jtag_shift_dr(req, 41);
    run_aon(20);
    uint64_t resp = jtag_shift_dr(0, 41);
    uint8_t st = resp & 3;
    assert(st == 0);
    return uint32_t((resp >> 2) & 0xFFFFFFFFULL);
  }

  uint32_t dmi_read(uint8_t addr) { return dmi_op(addr, 0, 1); }
  void dmi_write(uint8_t addr, uint32_t data) { dmi_op(addr, data, 2); }

  uint64_t dm_read_csr(uint16_t csr) {
    uint32_t cmd = (0U << 24) | (3U << 20) | (1U << 17) | (0U << 16) | csr;
    dmi_write(0x17, cmd);
    for (int i = 0; i < 60; i++) {
      uint32_t acs = dmi_read(0x16);
      if (((acs >> 12) & 1) == 0) {
        assert(((acs >> 8) & 7) == 0);
        uint32_t lo = dmi_read(0x04);
        uint32_t hi = dmi_read(0x05);
        return (uint64_t(hi) << 32) | lo;
      }
      run_aon(10);
    }
    assert(false && "Abstract CSR read timed out");
    return 0;
  }

  void enter_q_stopped() {
    for (int i = 0; i < 4000; i++) {
      if (dut.status_sleep && !dut.power_qactive) break;
      tick_aon();
    }
    assert(dut.status_sleep && "Hart did not reach sleep");
    assert(!dut.power_qactive && "qactive did not clear");
    dut.power_qreqn = 0;
    for (int i = 0; i < 200; i++) {
      tick_aon();
      if (!dut.power_qacceptn && dut.power_clockGateEn) break;
    }
    assert(!dut.power_qacceptn && "Failed to enter Q_STOPPED");
    assert(dut.power_clockGateEn && "clockGateEn did not assert");
    assert(!dut.power_qdeny && "Unexpected qdeny");
  }

  void wake_from_q_stopped() {
    dut.power_qreqn = 1;
    for (int i = 0; i < 50; i++) {
      tick_aon();
      if (dut.power_qacceptn && !dut.power_clockGateEn) break;
    }
    assert(dut.power_qacceptn && "Failed to exit Q_STOPPED");
    assert(!dut.power_clockGateEn && "clockGateEn stayed high after wakeup");
  }
};

}  // namespace

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  assert(argc >= 2);
  LegacyHarness h;
  h.load_hex(argv[1]);
  h.init_pins();

  // Hold cold POR for 8 cycles with resethaltreq=1
  h.run_aon(8);
  h.dut.reset_reset = 0;
  h.dut.jtag_trstN = 1;
  h.run_aon(40);

  // 1. resethaltreq=1 halted hart 0 BEFORE insn 0 even while dmactive == 0!
  assert(h.dut.hartHalted_0 == 1 && "resethaltreq did not halt hart 0 out of POR");
  assert(h.mem[0x00] == 0 && "Instruction 0 executed despite resethaltreq=1");
  assert(h.dut.criticalErr == 0);

  // 2. Verify JTAG IDCODE has LSB forced to 1 (also exercises DitDahA1ClockMux pos/negedge under enableDft=1)
  h.jtag_reset_to_idle();
  h.jtag_write_ir(0x01);
  uint32_t idcode = uint32_t(h.jtag_shift_dr(0, 32));
  assert(idcode == 0xCAFEBAB1U && "jtagIdcode mismatch or LSB not forced to 1");

  // 3. Activate DM, verify dpc == resetVector (0x1000) and dcsr.cause == 5 (halt after reset)
  h.dmi_write(0x10, 0x00000001U);  // dmactive=1
  uint32_t dmst = h.dmi_read(0x11);
  assert(((dmst >> 8) & 1) == 1 && "dmstatus.anyhalted not set");
  uint64_t dpc0 = h.dm_read_csr(0x7B1);
  uint64_t dcsr0 = h.dm_read_csr(0x7B0);
  uint32_t cause0 = uint32_t((dcsr0 >> 6) & 7);
  assert(dpc0 == 0x1000ULL && "dpc was not initialized from external resetVector");
  assert(cause0 == 5U && "dcsr.cause != 5 for resethaltreq");

  // 4. Release resethaltreq, resume hart 0, drop dmactive=0 so core can sleep
  h.dut.resethaltreq = 0;
  h.dmi_write(0x10, 0x40000001U);  // resumereq=1, dmactive=1
  h.run_aon(40);
  assert(h.dut.hartHalted_0 == 0 && "hartHalted_0 did not clear after resume");
  h.dmi_write(0x10, 0x00000000U);  // dmactive=0

  // Enable timeTick so CLINT and sharedTime tick on clkAlwaysOn
  h.tick_enable = true;

  // 5. Sstc WFI sleep -> Q_STOPPED -> real ICG stops clock_clock -> Sstc expiry wakes clock!
  h.enter_q_stopped();
  uint64_t g0 = h.gated_cycles;
  bool sstc_qactive = false;
  for (int i = 0; i < 400; i++) {
    h.tick_aon();
    if (h.dut.power_qactive) { sstc_qactive = true; break; }
  }
  assert(sstc_qactive && "Sstc stimecmp expiry did not assert qactive while clock_clock was ICG-gated");
  assert((h.gated_cycles - g0) >= 8 && "clock_clock was not genuinely ICG-gated before Sstc wake");
  h.wake_from_q_stopped();
  for (int i = 0; i < 1000; i++) {
    if (h.mem[0x10] == 1ULL) break;
    h.tick_aon();
  }
  assert(h.mem[0x00] == ((0x5AULL << 10) | 0x123ULL) && "mhartid strap mismatch");
  assert(h.mem[0x08] == 0x20260415ULL && "mimpid strap mismatch");
  assert(h.mem[0x10] == 1ULL && "Sstc wakeup did not resume hart 0");
  assert(h.saw_nonsecure_ar && h.saw_nonsecure_aw && "axiNonSecure did not set AxPROT[1]=1");

  // 6. CLINT mtime IRQ wakeup under real ICG with dmactive=0
  h.enter_q_stopped();
  uint64_t g1 = h.gated_cycles;
  bool mti_qactive = false;
  for (int i = 0; i < 400; i++) {
    h.tick_aon();
    if (h.dut.power_qactive) { mti_qactive = true; break; }
  }
  assert(mti_qactive && "mtime IRQ did not assert qactive while clock_clock was ICG-gated");
  assert((h.gated_cycles - g1) >= 8 && "clock_clock was not genuinely ICG-gated before mtime wake");
  h.wake_from_q_stopped();
  for (int i = 0; i < 1000; i++) {
    if (h.mem[0x18] == 2ULL) break;
    h.tick_aon();
  }
  assert(h.mem[0x18] == 2ULL && "mtime wakeup did not resume hart 0");

  // 7. RNMI wakeup + runtime rnmiVector under real ICG with dmactive=0
  h.enter_q_stopped();
  uint64_t g2 = h.gated_cycles;
  h.run_aon(12);
  assert((h.gated_cycles - g2) >= 10 && "clock_clock was not ICG-gated before RNMI");
  h.dut.rnmi_0_pending = 1;
  h.dut.rnmi_0_cause = 7;
  h.tick_aon();
  assert(h.dut.power_qactive && "RNMI did not assert qactive while clock_clock was ICG-gated");
  h.wake_from_q_stopped();
  for (int i = 0; i < 1000; i++) {
    if (h.mem[0x20] == ((1ULL << 63) | 7ULL)) break;
    h.tick_aon();
  }
  h.dut.rnmi_0_pending = 0;
  assert(h.mem[0x20] == ((1ULL << 63) | 7ULL) && "RNMI runtime rnmiVector handler did not run");

  // 8. JTAG dmactive=1 / haltreq=1 wakeup under real ICG while dmactive == 0!
  h.enter_q_stopped();
  uint64_t g3 = h.gated_cycles;
  h.run_aon(12);
  assert((h.gated_cycles - g3) >= 10 && "clock_clock was not ICG-gated before JTAG wake");
  // Drive real JTAG DMI writes while io.clock is completely stopped!
  h.dmi_write(0x10, 0x00000001U);  // dmactive=1
  h.dmi_write(0x10, 0x80000001U);  // dmactive=1 | haltreq=1
  assert(h.dut.power_qactive && "JTAG dmactive/haltreq did not assert qactive while clock_clock was ICG-gated");
  h.wake_from_q_stopped();
  for (int i = 0; i < 400; i++) {
    if (h.dut.hartHalted_0) break;
    h.tick_aon();
  }
  assert(h.dut.hartHalted_0 == 1 && "Hart 0 did not halt after JTAG wakeup from ICG-gated Q_STOPPED");

  // Resume and let hart reach final WFI, then drop dmactive=0 and re-enter Q_STOPPED
  h.dmi_write(0x10, 0x40000001U);  // resumereq=1
  for (int i = 0; i < 400; i++) {
    if (h.mem[0x30] == 4ULL) break;
    h.tick_aon();
  }
  assert(h.mem[0x30] == 4ULL);
  h.dmi_write(0x10, 0x00000000U);  // dmactive=0
  h.enter_q_stopped();

  // 9. ndmreset during Q_STOPPED holds Q-Channel state cleanly + DFT testMode bypasses clockGateEn
  h.dut.resetVector_0 = 0x1400ULL;
  h.dmi_write(0x10, 0x00000001U);  // dmactive=1
  h.dmi_write(0x10, 0x00000003U);  // ndmreset=1 while power_qreqn stays 0!
  for (int i = 0; i < 16; i++) {
    h.tick_aon();
    assert(h.dut.power_qacceptn == 0 && "ndmreset corrupted Q_STOPPED qacceptn");
    assert(h.dut.power_clockGateEn == 1 && "ndmreset corrupted Q_STOPPED clockGateEn");
  }
  // Check dft_testMode suppresses clockGateEn while keeping Q_STOPPED intact
  h.dut.dft_testMode = 1;
  h.tick_aon();
  assert(h.dut.power_qacceptn == 0 && h.dut.power_clockGateEn == 0 && "dft_testMode did not bypass clockGateEn");
  h.dut.dft_testMode = 0;
  h.tick_aon();
  assert(h.dut.power_qacceptn == 0 && h.dut.power_clockGateEn == 1);

  // Wake clock while ndmreset is asserted so core latches resetVector=0x1400, then release with resethaltreq
  h.wake_from_q_stopped();
  h.run_aon(8);
  h.dut.resethaltreq = 1;
  h.dmi_write(0x10, 0x00000001U);  // ndmreset=0
  for (int i = 0; i < 200; i++) {
    if (h.dut.hartHalted_0) break;
    h.tick_aon();
  }
  assert(h.dut.hartHalted_0 == 1);
  uint64_t dpc1 = h.dm_read_csr(0x7B1);
  assert(dpc1 == 0x1400ULL && "dpc was not re-initialized from updated resetVector across ndmreset");

  // 10. Resume at 0x1400:
  //     (a) Early-boot ECALL while mnstatus.NMIE == 0 must take normal trap at 0x1500 WITHOUT asserting criticalErr.
  //     (b) After handshake [0x40]=1, set NMIE=1 and trigger vector-loop fault -> criticalErr latches 1!
  h.dut.resethaltreq = 0;
  h.dmi_write(0x10, 0x40000001U);  // resumereq=1
  for (int i = 0; i < 600; i++) {
    if (h.mem[0x38] == 0xAAULL) break;
    h.tick_aon();
  }
  assert(h.mem[0x28] == 0x55ULL && "Hart 0 did not boot at updated resetVector 0x1400");
  assert(h.mem[0x38] == 0xAAULL && "Early-boot ECALL trap handler at 0x1500 did not execute");
  h.run_aon(20);
  assert(h.dut.criticalErr == 0 && "Normal early-boot trap while NMIE==0 falsely asserted criticalErr");

  // Release hart to enable NMIE=1 and execute vector-loop fault at 0x1430
  h.mem[0x40] = 1ULL;
  for (int i = 0; i < 600; i++) {
    if (h.dut.criticalErr) break;
    h.tick_aon();
  }
  assert(h.dut.criticalErr == 1 && "criticalErr did not latch on trap-vector fault");

  std::printf("LEGACY_TAPEOUT_PORTS_PASS aon_cycles=%llu gated_cycles=%llu\n",
              static_cast<unsigned long long>(h.aon_cycles),
              static_cast<unsigned long long>(h.gated_cycles));
  return 0;
}
"""


def _build_chi_program() -> dict[int, int]:
    """Assemble program exercising privileged/unprivileged MMIO, dirty L2 lines, and WFI wakeup."""
    words: dict[int, int] = {}

    def emit(base: int, insns: list[int]) -> None:
        for idx, insn in enumerate(insns):
            words[base + 4 * idx] = insn

    # DRAM region: 0x0000_0000..0x00FF_FFFF; MMIO region: 0x1000_0000..0x1000_FFFF
    # Dirty test lines across all 4 L2 banks: 0x2000, 0x2040, 0x2080, 0x20C0
    main_0 = [
        # Set mtvec = 0x400
        addi(1, 0, 0x400),
        csrrw(0, 0x305, 1),
        # 1. Privileged (M-mode) MMIO store + load at 0x1000_0000
        lui(2, 0x10000),
        addi(3, 0, 0x111),
        sw(3, 2, 0),
        lw(4, 2, 0),
        # 2. Write 4 distinct dirty cache lines across all 4 L2 banks (stride 64B)
        lui(5, 0x2),                   # 0x2000
        lui(6, 0x12345),
        addi(6, 6, 0x100),
        sd(6, 5, 0x00),                # bank 0
        addi(6, 6, 1),
        sd(6, 5, 0x40),                # bank 1
        addi(6, 6, 1),
        sd(6, 5, 0x80),                # bank 2
        addi(6, 6, 1),
        sd(6, 5, 0xC0),                # bank 3
        # 3. Drop to U-mode (mstatus.MPP = 0) at 0x200 to issue unprivileged MMIO access
        addi(7, 0, 0x200),
        csrrw(0, 0x341, 7),            # mepc = 0x200
        lui(8, 0x2),                   # clear MPP bits [12:11] via 0x1800
        addi(8, 8, -0x800),
        csrrc(0, 0x300, 8),
        MRET,
    ]
    emit(0x0000, main_0)

    # U-mode code at 0x200: unprivileged MMIO store + load, then ECALL back to M-mode
    umode_200 = [
        lui(2, 0x10000),
        addi(3, 0, 0x222),
        sw(3, 2, 8),
        lw(4, 2, 8),
        ECALL,
    ]
    emit(0x0200, umode_200)

    # M-mode trap handler at 0x400: enable MEIE, sleep in WFI for L2 flush + SYSCOREQ disconnect,
    # then after wakeup read back all 4 lines, verify sum, and store completion flag at MMIO 0x1000_0010!
    handler_400 = [
        # Enable mie.MEIE (bit 11) so external interrupt wakes WFI after power-down/wakeup
        addi(1, 0, 1),
        slli(1, 1, 11),
        csrrw(0, 0x304, 1),
        WFI,
        # Woken after Q_STOPPED + SYSCOREQ/SYSCOACK reconnect! Read back the 4 lines from DRAM.
        lui(5, 0x2),
        ld(10, 5, 0x00),
        ld(11, 5, 0x40),
        ld(12, 5, 0x80),
        ld(13, 5, 0xC0),
        add(10, 10, 11),
        add(10, 10, 12),
        add(10, 10, 13),
        lui(2, 0x10000),
        sd(10, 2, 0x10),               # completion checksum to MMIO 0x1000_0010
        WFI,
        jal(0, -4),
    ]
    emit(0x0400, handler_400)

    return words


CHI_CPP = r"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <unordered_map>

#include "VDitDahA1.h"
#include "verilated.h"

namespace {

class AxiSlave {
 public:
  std::unordered_map<uint64_t, uint64_t>& mem;
  bool ar_active = false;
  uint64_t ar_addr = 0;
  uint8_t ar_id = 0, ar_len = 0, ar_beat = 0, ar_size = 0;
  bool aw_active = false, b_valid = false;
  uint64_t aw_addr = 0;
  uint8_t aw_id = 0, aw_size = 0;

  bool saw_inst_ar = false;
  bool saw_priv_ar = false;
  bool saw_unpriv_ar = false;
  bool saw_priv_aw = false;
  bool saw_unpriv_aw = false;
  bool saw_ns_ar = false;
  bool saw_ns_aw = false;
  uint64_t last_wr_addr = 0;
  uint64_t last_wr_data = 0;
  bool saw_done_write = false;

  explicit AxiSlave(std::unordered_map<uint64_t, uint64_t>& m) : mem(m) {}
};

}  // namespace

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  assert(argc >= 2);

  VDitDahA1 dut;
  std::unordered_map<uint64_t, uint64_t> dram;
  std::unordered_map<uint64_t, uint64_t> mmio;
  {
    std::ifstream in(argv[1]);
    assert(in.good());
    std::string line;
    while (std::getline(in, line)) {
      if (line.empty()) continue;
      uint64_t addr = 0;
      uint32_t word = 0;
      std::istringstream iss(line);
      iss >> std::hex >> addr >> word;
      uint64_t aligned = addr & ~7ULL;
      uint64_t cur = dram[aligned];
      if ((addr & 4ULL) == 0) cur = (cur & 0xFFFFFFFF00000000ULL) | uint64_t(word);
      else cur = (cur & 0x00000000FFFFFFFFULL) | (uint64_t(word) << 32);
      dram[aligned] = cur;
    }
  }

  AxiSlave main_s(dram), mmio_s(mmio);

  dut.clock_clock = 0;
  dut.reset_reset = 1;
  dut.meip_lines = 0;
  dut.msip_lines = 0;
  dut.mtip_lines = 0;
  dut.seip_lines = 0;
  dut.power_qreqn = 1;
  dut.power_l2FlushDone = 0;  // Must flush autonomously via internal L2 banks!
  dut.eval();

  auto step = [&]() {
    dut.clock_clock = 0;
    // Main AXI outputs
    dut.axi_ar_ready = main_s.ar_active ? 0 : 1;
    dut.axi_r_valid = main_s.ar_active ? 1 : 0;
    if (main_s.ar_active) {
      uint64_t ba = (main_s.ar_addr + (uint64_t(main_s.ar_beat) << main_s.ar_size)) & ~7ULL;
      dut.axi_r_bits_id = main_s.ar_id;
      dut.axi_r_bits_data = dram.count(ba) ? dram[ba] : 0ULL;
      dut.axi_r_bits_resp = 0;
      dut.axi_r_bits_last = (main_s.ar_beat == main_s.ar_len) ? 1 : 0;
    }
    dut.axi_aw_ready = (!main_s.aw_active && !main_s.b_valid) ? 1 : 0;
    dut.axi_w_ready = (main_s.aw_active && !main_s.b_valid) ? 1 : 0;
    dut.axi_b_valid = main_s.b_valid ? 1 : 0;
    dut.axi_b_bits_id = main_s.aw_id;
    dut.axi_b_bits_resp = 0;

    // MMIO AXI outputs
    dut.mmioAxi_ar_ready = mmio_s.ar_active ? 0 : 1;
    dut.mmioAxi_r_valid = mmio_s.ar_active ? 1 : 0;
    if (mmio_s.ar_active) {
      uint64_t ba = (mmio_s.ar_addr + (uint64_t(mmio_s.ar_beat) << mmio_s.ar_size)) & ~7ULL;
      dut.mmioAxi_r_bits_id = mmio_s.ar_id;
      dut.mmioAxi_r_bits_data = mmio.count(ba) ? mmio[ba] : 0ULL;
      dut.mmioAxi_r_bits_resp = 0;
      dut.mmioAxi_r_bits_last = (mmio_s.ar_beat == mmio_s.ar_len) ? 1 : 0;
    }
    dut.mmioAxi_aw_ready = (!mmio_s.aw_active && !mmio_s.b_valid) ? 1 : 0;
    dut.mmioAxi_w_ready = (mmio_s.aw_active && !mmio_s.b_valid) ? 1 : 0;
    dut.mmioAxi_b_valid = mmio_s.b_valid ? 1 : 0;
    dut.mmioAxi_b_bits_id = mmio_s.aw_id;
    dut.mmioAxi_b_bits_resp = 0;
    dut.eval();

    bool m_ar = dut.axi_ar_valid && dut.axi_ar_ready;
    bool m_r = dut.axi_r_valid && dut.axi_r_ready;
    bool m_aw = dut.axi_aw_valid && dut.axi_aw_ready;
    bool m_w = dut.axi_w_valid && dut.axi_w_ready;
    bool m_b = dut.axi_b_valid && dut.axi_b_ready;
    uint64_t m_ar_addr = dut.axi_ar_bits_addr;
    uint8_t m_ar_id = dut.axi_ar_bits_id, m_ar_len = dut.axi_ar_bits_len, m_ar_size = dut.axi_ar_bits_size, m_ar_prot = dut.axi_ar_bits_prot;
    uint64_t m_aw_addr = dut.axi_aw_bits_addr;
    uint8_t m_aw_id = dut.axi_aw_bits_id, m_aw_size = dut.axi_aw_bits_size, m_aw_prot = dut.axi_aw_bits_prot;
    uint64_t m_w_data = dut.axi_w_bits_data;
    uint8_t m_w_strb = dut.axi_w_bits_strb;
    bool m_w_last = dut.axi_w_bits_last;

    bool d_ar = dut.mmioAxi_ar_valid && dut.mmioAxi_ar_ready;
    bool d_r = dut.mmioAxi_r_valid && dut.mmioAxi_r_ready;
    bool d_aw = dut.mmioAxi_aw_valid && dut.mmioAxi_aw_ready;
    bool d_w = dut.mmioAxi_w_valid && dut.mmioAxi_w_ready;
    bool d_b = dut.mmioAxi_b_valid && dut.mmioAxi_b_ready;
    uint64_t d_ar_addr = dut.mmioAxi_ar_bits_addr;
    uint8_t d_ar_id = dut.mmioAxi_ar_bits_id, d_ar_len = dut.mmioAxi_ar_bits_len, d_ar_size = dut.mmioAxi_ar_bits_size, d_ar_prot = dut.mmioAxi_ar_bits_prot;
    uint64_t d_aw_addr = dut.mmioAxi_aw_bits_addr;
    uint8_t d_aw_id = dut.mmioAxi_aw_bits_id, d_aw_size = dut.mmioAxi_aw_bits_size, d_aw_prot = dut.mmioAxi_aw_bits_prot;
    uint64_t d_w_data = dut.mmioAxi_w_bits_data;
    uint8_t d_w_strb = dut.mmioAxi_w_bits_strb;
    bool d_w_last = dut.mmioAxi_w_bits_last;

    dut.clock_clock = 1;
    dut.eval();

    if (m_r) { if (main_s.ar_beat == main_s.ar_len) main_s.ar_active = false; else main_s.ar_beat++; }
    if (m_ar) {
      if ((m_ar_prot & 4) != 0) main_s.saw_inst_ar = true;
      if ((m_ar_prot & 2) != 0) main_s.saw_ns_ar = true;
      main_s.ar_active = true; main_s.ar_addr = m_ar_addr; main_s.ar_id = m_ar_id; main_s.ar_len = m_ar_len; main_s.ar_size = m_ar_size; main_s.ar_beat = 0;
    }
    if (m_b) main_s.b_valid = false;
    if (m_aw) {
      if ((m_aw_prot & 2) != 0) main_s.saw_ns_aw = true;
      main_s.aw_active = true; main_s.aw_addr = m_aw_addr; main_s.aw_id = m_aw_id; main_s.aw_size = m_aw_size;
    }
    if (m_w) {
      uint64_t al = main_s.aw_addr & ~7ULL;
      uint64_t oldv = dram.count(al) ? dram[al] : 0ULL;
      uint64_t mask = 0;
      for (int b = 0; b < 8; b++) if (m_w_strb & (1 << b)) mask |= (0xFFULL << (8 * b));
      dram[al] = (oldv & ~mask) | (m_w_data & mask);
      main_s.aw_addr += (1ULL << main_s.aw_size);
      if (m_w_last) { main_s.aw_active = false; main_s.b_valid = true; }
    }

    if (d_r) { if (mmio_s.ar_beat == mmio_s.ar_len) mmio_s.ar_active = false; else mmio_s.ar_beat++; }
    if (d_ar) {
      if ((d_ar_prot & 1) != 0) mmio_s.saw_priv_ar = true; else mmio_s.saw_unpriv_ar = true;
      if ((d_ar_prot & 2) != 0) mmio_s.saw_ns_ar = true;
      mmio_s.ar_active = true; mmio_s.ar_addr = d_ar_addr; mmio_s.ar_id = d_ar_id; mmio_s.ar_len = d_ar_len; mmio_s.ar_size = d_ar_size; mmio_s.ar_beat = 0;
    }
    if (d_b) mmio_s.b_valid = false;
    if (d_aw) {
      if ((d_aw_prot & 1) != 0) mmio_s.saw_priv_aw = true; else mmio_s.saw_unpriv_aw = true;
      if ((d_aw_prot & 2) != 0) mmio_s.saw_ns_aw = true;
      mmio_s.aw_active = true; mmio_s.aw_addr = d_aw_addr; mmio_s.aw_id = d_aw_id; mmio_s.aw_size = d_aw_size;
    }
    if (d_w) {
      uint64_t al = mmio_s.aw_addr & ~7ULL;
      uint64_t oldv = mmio.count(al) ? mmio[al] : 0ULL;
      uint64_t mask = 0;
      for (int b = 0; b < 8; b++) if (d_w_strb & (1 << b)) mask |= (0xFFULL << (8 * b));
      mmio[al] = (oldv & ~mask) | (d_w_data & mask);
      if (al == 0x10000010ULL) { mmio_s.saw_done_write = true; mmio_s.last_wr_data = mmio[al]; }
      mmio_s.aw_addr += (1ULL << mmio_s.aw_size);
      if (d_w_last) { mmio_s.aw_active = false; mmio_s.b_valid = true; }
    }
  };

  for (int i = 0; i < 8; i++) step();
  dut.reset_reset = 0;

  // Wait until hart enters WFI with dirty lines still in L1D/L2
  for (int i = 0; i < 8000; i++) {
    step();
    if (dut.status_sleep && !dut.power_qactive) break;
  }
  if (!dut.status_sleep || dut.power_qactive) {
    std::fprintf(stderr, "PRE_SLEEP: sleep=%d busy=%d trap=%d qactive=%d qacceptn=%d qdeny=%d l2FlushReq=%d\n",
                 int(dut.status_sleep), int(dut.status_busy), int(dut.status_trap),
                 int(dut.power_qactive), int(dut.power_qacceptn), int(dut.power_qdeny), int(dut.power_l2FlushReq));
  }
  assert(dut.status_sleep && !dut.power_qactive && "CHI hart did not reach idle WFI");
  assert(main_s.saw_inst_ar && "Main AXI did not propagate AxPROT[2]=1 for instruction fetch");
  assert(main_s.saw_ns_ar && "Main AXI did not propagate AxPROT[1]=1 for axiNonSecure=true");
  assert(mmio_s.saw_priv_ar && mmio_s.saw_priv_aw && "MMIO AXI did not propagate AxPROT[0]=1 for M-mode");
  assert(mmio_s.saw_unpriv_ar && mmio_s.saw_unpriv_aw && "MMIO AXI did not propagate AxPROT[0]=0 for U-mode");
  assert(mmio_s.saw_ns_ar && mmio_s.saw_ns_aw && "MMIO AXI did not propagate AxPROT[1]=1 for axiNonSecure=true");

  // Confirm dirty lines are NOT in DRAM yet (still cached in writeback L1D/L2)
  assert(dram[0x2000ULL] == 0ULL && "Dirty line 0x2000 unexpectedly bypassed cache");

  // Initiate Q-Channel power-down -> real L2 clean-invalidate flush -> SYSCOREQ/SYSCOACK disconnect -> Q_STOPPED
  dut.power_qreqn = 0;
  bool saw_flush_req = false;
  for (int i = 0; i < 4000; i++) {
    step();
    if (dut.power_l2FlushReq) saw_flush_req = true;
    if (!dut.power_qacceptn && dut.power_clockGateEn) break;
  }
  assert(saw_flush_req && "PowerCtrl did not assert l2FlushReq");
  assert(!dut.power_qacceptn && dut.power_clockGateEn && !dut.power_qdeny && "CHI Q-Channel did not reach Q_STOPPED");

  // Verify ALL 4 dirty lines across all 4 L2 banks were written back to DRAM before Q_STOPPED!
  assert(dram[0x2000ULL] == 0x12345100ULL && "Bank 0 dirty line missing in DRAM after L2 flush");
  assert(dram[0x2040ULL] == 0x12345101ULL && "Bank 1 dirty line missing in DRAM after L2 flush");
  assert(dram[0x2080ULL] == 0x12345102ULL && "Bank 2 dirty line missing in DRAM after L2 flush");
  assert(dram[0x20C0ULL] == 0x12345103ULL && "Bank 3 dirty line missing in DRAM after L2 flush");

  // Wake up via Q-Channel (re-asserts SYSCOREQ -> waits SYSCOACK -> Q_RUN) and assert MEIP
  dut.power_qreqn = 1;
  for (int i = 0; i < 200; i++) {
    step();
    if (dut.power_qacceptn && !dut.power_clockGateEn) break;
  }
  assert(dut.power_qacceptn && !dut.power_clockGateEn && "CHI Q-Channel failed to reconnect on wakeup");

  dut.meip_lines = 1;
  for (int i = 0; i < 4000; i++) {
    step();
    if (mmio_s.saw_done_write) break;
  }
  dut.meip_lines = 0;
  uint64_t expected_sum = 0x12345100ULL + 0x12345101ULL + 0x12345102ULL + 0x12345103ULL;
  assert(mmio_s.saw_done_write && "CHI hart did not complete post-wakeup readback");
  assert(mmio_s.last_wr_data == expected_sum && "Post-wakeup checksum mismatch");

  std::printf("CHI_SYSCO_L2_FLUSH_AXPROT_PASS checksum=0x%llx\n",
              static_cast<unsigned long long>(mmio_s.last_wr_data));
  return 0;
}
"""


def _write_hex(words: dict[int, int], path: Path) -> None:
    lines = [f"{addr:016x} {word:08x}" for addr, word in sorted(words.items())]
    path.write_text("\n".join(lines) + "\n")


def test_default_port_compatibility(tmp_path: Path) -> None:
    cfg = {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "axiDataBits": 64,
        "pmpEntries": 0,
    }
    rtl_dir = build_rtl(cfg, tmp_path / "default")
    top_sv = (rtl_dir / "DitDahA1.sv").read_text()
    for forbidden in (
        "clkAlwaysOn",
        "resethaltreq",
        "rnmiVector",
        "clusterId",
        "hartIdBase",
        "mimpid",
        "jtagIdcode",
        "hartHalted",
        "criticalErr",
        "syscoReq",
        "syscoAck",
        "ramBypass",
    ):
        assert forbidden not in top_sv, f"Optional port {forbidden} leaked into default DitDahA1.sv"


def test_legacy_aon_icg_wakeup_and_straps(tmp_path: Path) -> None:
    cfg = {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "axiDataBits": 64,
        "pmpEntries": 0,
        "enableInterrupts": True,
        "enableCounters": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableSupervisorExternalInterrupt": True,
        "enableSstc": True,
        "enableSmrnmi": True,
        "enableExternalResetVector": True,
        "enableJtag": True,
        "jtagIdcode": 0xA126AFFF,
        "debugBase": "67108864",
        "localInterruptBase": "33554432",
        "enablePowerControl": True,
        "enableDft": True,
        "enableAlwaysOnClock": True,
        "enableBootStraps": True,
        "enableCoreStatus": True,
        "axiNonSecure": True,
        "memoryRegions": [
            {
                "base": "0",
                "size": "16777216",
                "readable": True,
                "writable": True,
                "executable": True,
                "atomic": True,
                "device": False,
                "dataCacheable": True,
            },
            {
                "base": "33554432",
                "size": "65536",
                "readable": True,
                "writable": True,
                "executable": False,
                "atomic": False,
                "device": True,
                "dataCacheable": False,
            },
        ],
    }
    rtl_dir = build_rtl(cfg, tmp_path / "legacy_aon")
    assert (rtl_dir / "DitDahA1ClockMux.sv").is_file(), "DitDahA1ClockMux.sv must be staged when enableDft=true"
    top_sv = (rtl_dir / "DitDahA1.sv").read_text()
    assert "ramBypass" not in top_sv, "Dead ramBypass port must not exist"
    assert "dft_testMode" in top_sv

    sim_dir = tmp_path / "legacy_sim"
    (sim_dir / "obj").mkdir(parents=True, exist_ok=True)
    hex_path = sim_dir / "prog.hex"
    _write_hex(_build_legacy_program(), hex_path)
    cpp_path = sim_dir / "main.cpp"
    cpp_path.write_text(LEGACY_CPP)
    sv_files = [str(rtl_dir / name) for name in (rtl_dir / "filelist.f").read_text().splitlines() if name.strip()]
    binary = compile_sim(
        [
            "verilator", "--cc", "--exe", "--build", "-O2",
            "--Mdir", str(sim_dir / "obj"),
            "--top-module", "DitDahA1",
            "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-UNSIGNED", "-Wno-CMPCONST",
            *sv_files, str(cpp_path),
        ],
        rtl_dir,
        sim_dir,
        sim_dir / "obj",
    )
    res = subprocess.run([str(binary), str(hex_path)], check=True, capture_output=True, text=True)
    assert "LEGACY_TAPEOUT_PORTS_PASS" in res.stdout, res.stdout + res.stderr


def test_chi_sysco_l2_flush_and_axprot(tmp_path: Path) -> None:
    cfg = {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWriteback": True,
        "l2CacheBytes": 131072,
        "clusterInterconnect": True,
        "chiInterconnect": True,
        "coherentDataBits": 256,
        "axiDataBits": 64,
        "axiMemPorts": 1,
        "pmpEntries": 0,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableSupervisorExternalInterrupt": True,
        "enableSplitMmioAxi": True,
        "enablePowerControl": True,
        "enableChiSysco": True,
        "axiNonSecure": True,
        "memoryRegions": [
            {
                "base": "0",
                "size": "16777216",
                "readable": True,
                "writable": True,
                "executable": True,
                "atomic": True,
                "device": False,
                "dataCacheable": True,
            },
            {
                "base": "268435456",
                "size": "65536",
                "readable": True,
                "writable": True,
                "executable": False,
                "atomic": False,
                "device": True,
                "dataCacheable": False,
            },
        ],
    }
    rtl_dir = build_rtl(cfg, tmp_path / "chi_sysco")
    sim_dir = tmp_path / "chi_sim"
    (sim_dir / "obj").mkdir(parents=True, exist_ok=True)
    hex_path = sim_dir / "prog.hex"
    _write_hex(_build_chi_program(), hex_path)
    cpp_path = sim_dir / "main.cpp"
    cpp_path.write_text(CHI_CPP)
    sv_files = [str(rtl_dir / name) for name in (rtl_dir / "filelist.f").read_text().splitlines() if name.strip()]
    binary = compile_sim(
        [
            "verilator", "--cc", "--exe", "--build", "-O2",
            "--Mdir", str(sim_dir / "obj"),
            "--top-module", "DitDahA1",
            "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-UNSIGNED", "-Wno-CMPCONST",
            *sv_files, str(cpp_path),
        ],
        rtl_dir,
        sim_dir,
        sim_dir / "obj",
    )
    res = subprocess.run([str(binary), str(hex_path)], check=True, capture_output=True, text=True)
    assert "CHI_SYSCO_L2_FLUSH_AXPROT_PASS" in res.stdout, res.stdout + res.stderr


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-v"]))
