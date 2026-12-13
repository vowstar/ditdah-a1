#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end verification suite for DitDah-A1 Syntheke FPGA + NS16550A UART SoC."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
from build_syntheke_fpga import build_syntheke_fpga  # noqa: E402

RAW_MEMORY_ARRAY_RE = re.compile(r"(?m)^\s*reg\s+(?:\[[0-9]+:0\]\s+)?Memory\s*\[0:[0-9]+\]\s*;")
UNPATCHED_X_RE = re.compile(r"Memory\s*\[_(?:R0_addr|RW0_raddr)_d0\]\s*:\s*(?:[0-9]*'bx|'x)\s*;")


class Rv64Assembler:
    """Minimal deterministic RV64I/Zicsr assembler for bare-metal UART+PLIC test firmware."""

    def __init__(self, base_addr: int = 0x8000_0000) -> None:
        self.base_addr = base_addr
        self.words: list[int] = []
        self.labels: dict[str, int] = {}
        self.fixups: list[tuple[int, str, str, tuple]] = []

    @property
    def pc(self) -> int:
        return self.base_addr + 4 * len(self.words)

    def label(self, name: str) -> None:
        assert name not in self.labels, f"Duplicate label {name}"
        self.labels[name] = self.pc

    def emit(self, word: int) -> None:
        self.words.append(word & 0xFFFF_FFFF)

    def lui(self, rd: int, imm20: int) -> None:
        self.emit(((imm20 & 0xF_FFFF) << 12) | (rd << 7) | 0x37)

    def addi(self, rd: int, rs1: int, imm12: int) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (0 << 12) | (rd << 7) | 0x13)

    def ori(self, rd: int, rs1: int, imm12: int) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (6 << 12) | (rd << 7) | 0x13)

    def andi(self, rd: int, rs1: int, imm12: int) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (7 << 12) | (rd << 7) | 0x13)

    def slli(self, rd: int, rs1: int, shamt: int) -> None:
        self.emit(((shamt & 0x3F) << 20) | (rs1 << 15) | (1 << 12) | (rd << 7) | 0x13)

    def li32(self, rd: int, value: int) -> None:
        val = value & 0xFFFF_FFFF
        lo = val & 0xFFF
        hi = (val >> 12) & 0xF_FFFF
        if lo >= 0x800:
            hi = (hi + 1) & 0xF_FFFF
            lo -= 0x1000
        if hi != 0:
            self.lui(rd, hi)
            if lo != 0:
                self.addi(rd, rd, lo)
        else:
            self.addi(rd, 0, lo)

    def lbu(self, rd: int, rs1: int, imm12: int = 0) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (4 << 12) | (rd << 7) | 0x03)

    def lwu(self, rd: int, rs1: int, imm12: int = 0) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (6 << 12) | (rd << 7) | 0x03)

    def sb(self, rs2: int, rs1: int, imm12: int = 0) -> None:
        imm = imm12 & 0xFFF
        self.emit(((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (0 << 12) | ((imm & 0x1F) << 7) | 0x23)

    def sw(self, rs2: int, rs1: int, imm12: int = 0) -> None:
        imm = imm12 & 0xFFF
        self.emit(((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | ((imm & 0x1F) << 7) | 0x23)

    def _branch(self, funct3: int, rs1: int, rs2: int, target: str) -> None:
        self.fixups.append((len(self.words), "B", target, (funct3, rs1, rs2)))
        self.emit(0)

    def beq(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(0, rs1, rs2, target)

    def bne(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(1, rs1, rs2, target)

    def blt(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(4, rs1, rs2, target)

    def jal(self, rd: int, target: str) -> None:
        self.fixups.append((len(self.words), "J", target, (rd,)))
        self.emit(0)

    def csrrw(self, rd: int, csr: int, rs1: int) -> None:
        self.emit(((csr & 0xFFF) << 20) | (rs1 << 15) | (1 << 12) | (rd << 7) | 0x73)

    def csrrs(self, rd: int, csr: int, rs1: int) -> None:
        self.emit(((csr & 0xFFF) << 20) | (rs1 << 15) | (2 << 12) | (rd << 7) | 0x73)

    def csrrsi(self, rd: int, csr: int, zimm: int) -> None:
        self.emit(((csr & 0xFFF) << 20) | ((zimm & 0x1F) << 15) | (6 << 12) | (rd << 7) | 0x73)

    def mret(self) -> None:
        self.emit(0x3020_0073)

    def fence(self) -> None:
        self.emit(0x0FF0_000F)

    def wfi(self) -> None:
        self.emit(0x1050_0073)

    def la_low12(self, rd: int, target: str) -> None:
        self.fixups.append((len(self.words), "LA", target, (rd,)))
        self.emit(0)
        self.emit(0)

    def link(self) -> bytes:
        for idx, kind, target, args in self.fixups:
            here = self.base_addr + 4 * idx
            dest = self.labels[target]
            if kind == "B":
                funct3, rs1, rs2 = args
                off = dest - here
                assert -4096 <= off < 4096 and (off & 1) == 0
                imm = off & 0x1FFF
                b12 = (imm >> 12) & 1
                b11 = (imm >> 11) & 1
                b10_5 = (imm >> 5) & 0x3F
                b4_1 = (imm >> 1) & 0xF
                self.words[idx] = (
                    (b12 << 31) | (b10_5 << 25) | (rs2 << 20) | (rs1 << 15)
                    | (funct3 << 12) | (b4_1 << 8) | (b11 << 7) | 0x63
                )
            elif kind == "J":
                (rd,) = args
                off = dest - here
                assert -(1 << 20) <= off < (1 << 20) and (off & 1) == 0
                imm = off & 0x1F_FFFF
                j20 = (imm >> 20) & 1
                j10_1 = (imm >> 1) & 0x3FF
                j11 = (imm >> 11) & 1
                j19_12 = (imm >> 12) & 0xFF
                self.words[idx] = (j20 << 31) | (j10_1 << 21) | (j11 << 20) | (j19_12 << 12) | (rd << 7) | 0x6F
            elif kind == "LA":
                (rd,) = args
                off = dest - here
                assert -2048 <= off < 2048
                # PC-relative AUIPC + ADDI avoids RV64I LUI sign-extension on 0x8000_0000+
                self.words[idx] = (rd << 7) | 0x17
                self.words[idx + 1] = ((off & 0xFFF) << 20) | (rd << 15) | (0 << 12) | (rd << 7) | 0x13
        return b"".join(struct.pack("<I", w) for w in self.words)


def build_uart_irq_firmware() -> bytes:
    """Build bare-metal RV64I firmware that configures NS16550A + PLIC, sends banner, echoes 4 RX bytes via IRQ, prints PASS."""
    a = Rv64Assembler(0x8000_0000)
    # Registers: x0=0, t0=5, t1=6, t2=7, s0=8 (UART), s1=9 (PLIC), a0=10, s3=19 (rx_count), s4=20 (irq_count), s5=21 (PLIC ctx0), t3=28, t4=29, t5=30, t6=31
    X0, T0, T1, T2, S0, S1, A0, S3, S4, S5, T3, T4, T5, T6 = 0, 5, 6, 7, 8, 9, 10, 19, 20, 21, 28, 29, 30, 31
    CSR_MSTATUS, CSR_MIE, CSR_MTVEC, CSR_MCAUSE = 0x300, 0x304, 0x305, 0x342

    def emit_putc_reg(reg: int, lbl: str) -> None:
        a.label(lbl)
        a.lbu(T1, S0, 0x14)          # LSR
        a.andi(T1, T1, 0x20)         # THRE
        a.beq(T1, X0, lbl)
        a.sb(reg, S0, 0x00)          # THR

    def emit_puts_const(text: bytes, prefix: str) -> None:
        for i, ch in enumerate(text):
            a.addi(A0, X0, ch)
            emit_putc_reg(A0, f"{prefix}_{i}")

    # Install M-mode trap handler
    a.la_low12(T0, "isr_entry")
    a.csrrw(X0, CSR_MTVEC, T0)

    a.li32(S0, 0x1000_0000)          # NS16550A UART base
    a.li32(S1, 0x0C00_0000)          # PLIC base
    a.li32(S5, 0x0C20_0000)          # PLIC context 0 base
    a.addi(S3, X0, 0)                # rx_echo_count = 0
    a.addi(S4, X0, 0)                # irq_count = 0

    # Configure NS16550A (reg-shift = 2 -> word offsets 0x00..0x1C)
    a.addi(T0, X0, 0x83)             # LCR: DLAB=1, 8N1
    a.sw(T0, S0, 0x0C)
    a.addi(T0, X0, 0x01)             # DLL = 1 (16 cycles per serial bit)
    a.sw(T0, S0, 0x00)
    a.addi(T0, X0, 0x00)             # DLM = 0
    a.sw(T0, S0, 0x04)
    a.addi(T0, X0, 0x03)             # LCR: DLAB=0, 8N1
    a.sw(T0, S0, 0x0C)
    a.addi(T0, X0, 0x07)             # FCR: FIFO enable, reset RX/TX, trigger=1 byte
    a.sw(T0, S0, 0x08)

    # Verify scratchpad register R/W (SCR @ 0x1C)
    a.addi(T0, X0, 0xA5)
    a.sw(T0, S0, 0x1C)
    a.lbu(T1, S0, 0x1C)
    a.bne(T1, T0, "fail_scr")

    # Enable UART RX Data Available interrupt (IER.ERBFI = 1)
    a.addi(T0, X0, 0x01)
    a.sw(T0, S0, 0x04)

    # Configure PLIC source 1 (UART) -> Context 0 (Hart 0 M-mode)
    a.addi(T0, X0, 1)
    a.sw(T0, S1, 0x0004)             # source 1 priority = 1
    a.addi(T0, X0, 2)
    a.li32(T1, 0x0C00_2000)
    a.sw(T0, T1, 0x0000)             # context 0 enable bit 1 (source 1)
    a.sw(X0, S5, 0x0000)             # context 0 priority threshold = 0
    a.fence()

    # Transmit banner over physical uart_tx pin
    emit_puts_const(b"A1-SYNTHEKE:", "banner")

    # Enable M-mode external interrupts (mie.MEIE = bit 11, mstatus.MIE = bit 3)
    a.li32(T0, 1 << 11)
    a.csrrs(X0, CSR_MIE, T0)
    a.csrrsi(X0, CSR_MSTATUS, 8)

    # Wait until 4 RX bytes have been received and echoed by ISR
    a.label("wait_rx")
    a.addi(T0, X0, 4)
    a.blt(S3, T0, "wait_rx")

    # Verify at least 1 real PLIC/UART IRQ occurred
    a.beq(S4, X0, "fail_noirq")

    # Transmit final PASS marker
    emit_puts_const(b"PASS\n", "pass")

    # Wait for transmitter completely empty (LSR.TEMT = 0x40)
    a.label("wait_temt")
    a.lbu(T1, S0, 0x14)
    a.andi(T1, T1, 0x40)
    a.beq(T1, X0, "wait_temt")

    a.label("done_spin")
    a.wfi()
    a.jal(X0, "done_spin")

    # Failure handlers emit distinct diagnostic codes on uart_tx
    a.label("fail_scr")
    emit_puts_const(b"FAIL:SCR\n", "fscr")
    a.jal(X0, "done_spin")

    a.label("fail_noirq")
    emit_puts_const(b"FAIL:NOIRQ\n", "fnoirq")
    a.jal(X0, "done_spin")

    a.label("fail_mcause")
    emit_puts_const(b"FAIL:MCAUSE\n", "fmc")
    a.jal(X0, "done_spin")

    a.label("fail_claim")
    emit_puts_const(b"FAIL:CLAIM\n", "fcl")
    a.jal(X0, "done_spin")

    a.label("fail_iir")
    emit_puts_const(b"FAIL:IIR\n", "fiir")
    a.jal(X0, "done_spin")

    # M-mode external interrupt handler
    a.label("isr_entry")
    a.csrrs(T0, CSR_MCAUSE, X0)
    a.addi(T1, X0, 1)
    a.slli(T1, T1, 63)
    a.ori(T1, T1, 11)                # 0x8000_0000_0000_000B (Machine External Interrupt)
    a.bne(T0, T1, "fail_mcause")

    a.lwu(T2, S5, 0x04)              # PLIC claim
    a.addi(T3, X0, 1)
    a.bne(T2, T3, "fail_claim")

    a.lbu(T3, S0, 0x08)              # UART IIR
    a.andi(T3, T3, 0x0F)
    a.addi(T4, X0, 0x04)             # RDA interrupt ID = 0x4
    a.bne(T3, T4, "fail_iir")

    a.addi(S4, S4, 1)                # irq_count++

    a.label("isr_drain")
    a.lbu(T4, S0, 0x14)              # LSR
    a.andi(T4, T4, 0x01)             # DR
    a.beq(T4, X0, "isr_done")
    a.lbu(T5, S0, 0x00)              # RBR
    a.label("isr_tx_wait")
    a.lbu(T6, S0, 0x14)              # LSR
    a.andi(T6, T6, 0x20)             # THRE
    a.beq(T6, X0, "isr_tx_wait")
    a.sb(T5, S0, 0x00)               # Echo byte to THR
    a.addi(S3, S3, 1)                # rx_echo_count++
    a.jal(X0, "isr_drain")

    a.label("isr_done")
    a.sw(T2, S5, 0x04)               # PLIC complete
    a.fence()
    a.mret()

    return a.link()


VERILATOR_TB_CPP = r"""// Generated runtime testbench for DitDah-A1 Syntheke FPGA + UART verification.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#include "VDitDahA1SynthekeFpga.h"
#include "verilated.h"

namespace {

constexpr uint64_t RAM_BASE = 0x80000000ULL;
constexpr size_t   RAM_SIZE = 1024 * 1024;
constexpr int      BIT_TICKS = 16;  // Matches firmware DLL=1, DLM=0 (16 cycles/bit)

struct AxiRamSlave {
  std::vector<uint8_t> mem;
  // Write channel
  bool     aw_active = false;
  uint64_t aw_addr   = 0;
  uint8_t  aw_id     = 0;
  uint8_t  aw_size   = 0;
  uint8_t  aw_burst  = 1;
  uint8_t  aw_beats  = 0;
  bool     b_valid   = false;
  uint8_t  b_id      = 0;
  // Read channel
  bool     ar_active = false;
  uint64_t ar_addr   = 0;
  uint8_t  ar_id     = 0;
  uint8_t  ar_len    = 0;
  uint8_t  ar_size   = 0;
  uint8_t  ar_burst  = 1;
  uint8_t  ar_beat   = 0;

  AxiRamSlave() : mem(RAM_SIZE, 0) {}

  void load(const std::string& path) {
    std::ifstream ifs(path, std::ios::binary);
    if (!ifs) {
      std::cerr << "Failed to open firmware image: " << path << "\n";
      std::exit(2);
    }
    ifs.read(reinterpret_cast<char*>(mem.data()), static_cast<std::streamsize>(mem.size()));
  }

  uint64_t read64(uint64_t addr) const {
    if (addr < RAM_BASE || addr + 8 > RAM_BASE + RAM_SIZE) return 0;
    uint64_t off = (addr - RAM_BASE) & ~7ULL;
    uint64_t val = 0;
    std::memcpy(&val, mem.data() + off, 8);
    return val;
  }

  void write64(uint64_t addr, uint64_t data, uint8_t strb) {
    if (addr < RAM_BASE || addr + 8 > RAM_BASE + RAM_SIZE) return;
    uint64_t off = (addr - RAM_BASE) & ~7ULL;
    for (int i = 0; i < 8; ++i) {
      if ((strb >> i) & 1) {
        mem[off + i] = static_cast<uint8_t>((data >> (8 * i)) & 0xFF);
      }
    }
  }

  void drive_outputs(VDitDahA1SynthekeFpga* dut) {
    dut->mem_aw_ready = (!aw_active && !b_valid) ? 1 : 0;
    dut->mem_w_ready  = (aw_active && !b_valid) ? 1 : 0;
    dut->mem_b_valid  = b_valid ? 1 : 0;
    dut->mem_b_bits_id   = b_id;
    dut->mem_b_bits_resp = 0;

    dut->mem_ar_ready = (!ar_active) ? 1 : 0;
    dut->mem_r_valid  = ar_active ? 1 : 0;
    if (ar_active) {
      uint64_t beat_addr = ar_addr + (static_cast<uint64_t>(ar_beat) << ar_size);
      dut->mem_r_bits_data = read64(beat_addr);
      dut->mem_r_bits_id   = ar_id;
      dut->mem_r_bits_resp = 0;
      dut->mem_r_bits_last = (ar_beat == ar_len) ? 1 : 0;
    } else {
      dut->mem_r_bits_data = 0;
      dut->mem_r_bits_id   = 0;
      dut->mem_r_bits_resp = 0;
      dut->mem_r_bits_last = 0;
    }
  }

  struct Sample {
    uint8_t  aw_valid, aw_id, aw_size, aw_burst;
    uint64_t aw_addr;
    uint8_t  w_valid, w_strb, w_last;
    uint64_t w_data;
    uint8_t  b_ready;
    uint8_t  ar_valid, ar_id, ar_len, ar_size, ar_burst;
    uint64_t ar_addr;
    uint8_t  r_ready;
  };

  Sample capture(const VDitDahA1SynthekeFpga* dut) const {
    return Sample{
      dut->mem_aw_valid,
      static_cast<uint8_t>(dut->mem_aw_bits_id),
      static_cast<uint8_t>(dut->mem_aw_bits_size),
      static_cast<uint8_t>(dut->mem_aw_bits_burst),
      dut->mem_aw_bits_addr,
      dut->mem_w_valid,
      static_cast<uint8_t>(dut->mem_w_bits_strb),
      dut->mem_w_bits_last,
      dut->mem_w_bits_data,
      dut->mem_b_ready,
      dut->mem_ar_valid,
      static_cast<uint8_t>(dut->mem_ar_bits_id),
      static_cast<uint8_t>(dut->mem_ar_bits_len),
      static_cast<uint8_t>(dut->mem_ar_bits_size),
      static_cast<uint8_t>(dut->mem_ar_bits_burst),
      dut->mem_ar_bits_addr,
      dut->mem_r_ready
    };
  }

  void on_posedge(const Sample& s) {
    if (b_valid && s.b_ready) {
      b_valid = false;
    }
    if (aw_active && !b_valid && s.w_valid) {
      uint64_t beat_addr = aw_addr + (static_cast<uint64_t>(aw_beats) << aw_size);
      write64(beat_addr, s.w_data, s.w_strb);
      aw_beats++;
      if (s.w_last) {
        aw_active = false;
        b_valid = true;
        b_id = aw_id;
      }
    }
    if (!aw_active && !b_valid && s.aw_valid) {
      aw_active = true;
      aw_addr   = s.aw_addr;
      aw_id     = s.aw_id;
      aw_size   = s.aw_size;
      aw_burst  = s.aw_burst;
      aw_beats  = 0;
    }
    if (ar_active && s.r_ready) {
      if (ar_beat == ar_len) {
        ar_active = false;
      } else {
        ar_beat++;
      }
    }
    if (!ar_active && s.ar_valid) {
      ar_active = true;
      ar_addr   = s.ar_addr;
      ar_id     = s.ar_id;
      ar_len    = s.ar_len;
      ar_size   = s.ar_size;
      ar_burst  = s.ar_burst;
      ar_beat   = 0;
    }
  }
};

struct UartTxMonitor {
  enum State { IDLE, START, DATA, STOP } state = IDLE;
  int     timer = 0;
  int     bit_idx = 0;
  uint8_t shift = 0;
  int     framing_errors = 0;
  std::string decoded;

  void step(int tx_pin) {
    if (timer > 0) {
      timer--;
      return;
    }
    switch (state) {
      case IDLE:
        if (tx_pin == 0) {
          state = START;
          timer = (BIT_TICKS / 2) - 1;
        }
        break;
      case START:
        if (tx_pin != 0) {
          state = IDLE;
        } else {
          state = DATA;
          bit_idx = 0;
          shift = 0;
          timer = BIT_TICKS - 1;
        }
        break;
      case DATA:
        shift |= static_cast<uint8_t>((tx_pin & 1) << bit_idx);
        bit_idx++;
        timer = BIT_TICKS - 1;
        if (bit_idx == 8) state = STOP;
        break;
      case STOP:
        if (tx_pin != 1) framing_errors++;
        decoded.push_back(static_cast<char>(shift));
        state = IDLE;
        break;
    }
  }
};

struct UartRxDriver {
  std::vector<uint8_t> queue;
  size_t   q_idx = 0;
  int      phase = 0;  // 0=idle, 1=start, 2..9=data0..7, 10=stop, 11=inter-byte gap
  int      timer = 0;
  uint8_t  cur = 0;

  void enqueue(const std::string& bytes) {
    for (unsigned char c : bytes) queue.push_back(c);
  }

  int pin() const {
    if (phase == 0 || phase >= 10) return 1;
    if (phase == 1) return 0;
    return (cur >> (phase - 2)) & 1;
  }

  void step() {
    if (phase == 0) {
      if (q_idx < queue.size()) {
        cur = queue[q_idx++];
        phase = 1;
        timer = BIT_TICKS - 1;
      }
      return;
    }
    if (timer > 0) {
      timer--;
      return;
    }
    phase++;
    if (phase > 11) {
      phase = 0;
    } else {
      timer = BIT_TICKS - 1;
    }
  }
};

}  // namespace

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  if (argc < 2) {
    std::cerr << "Usage: sim <firmware.bin>\n";
    return 2;
  }

  auto* dut = new VDitDahA1SynthekeFpga;
  AxiRamSlave ram;
  ram.load(argv[1]);
  UartTxMonitor tx_mon;
  UartRxDriver  rx_drv;

  const std::string expected_banner = "A1-SYNTHEKE:";
  const std::string rx_payload      = "OK!\n";
  const std::string expected_full   = expected_banner + rx_payload + "PASS\n";

  bool rx_injected = false;
  uint64_t cycle = 0;
  const uint64_t max_cycles = 250000;

  dut->clock_clock = 0;
  dut->reset_reset = 1;
  dut->uart_rx     = 1;
  ram.drive_outputs(dut);
  dut->eval();

  for (cycle = 0; cycle < max_cycles; ++cycle) {
    dut->reset_reset = (cycle < 10) ? 1 : 0;
    dut->uart_rx     = rx_drv.pin();
    ram.drive_outputs(dut);
    dut->eval();

    const auto sample = ram.capture(dut);
    const int  tx_pin = dut->uart_tx;

    // Rising edge
    dut->clock_clock = 1;
    dut->eval();
    if (cycle >= 10) {
      ram.on_posedge(sample);
      tx_mon.step(tx_pin);
      rx_drv.step();
    }

    // Falling edge
    dut->clock_clock = 0;
    dut->eval();

    if (!rx_injected && tx_mon.decoded.find(expected_banner) != std::string::npos) {
      rx_drv.enqueue(rx_payload);
      rx_injected = true;
    }
    if (tx_mon.decoded.find("FAIL:") != std::string::npos) {
      std::cerr << "Firmware reported failure at cycle " << cycle << ": " << tx_mon.decoded << "\n";
      delete dut;
      return 1;
    }
    if (tx_mon.decoded == expected_full) {
      break;
    }
  }

  std::cout << "SIM_CYCLES=" << cycle << "\n";
  std::cout << "FRAMING_ERRORS=" << tx_mon.framing_errors << "\n";
  std::cout << "RX_INJECTED=" << (rx_injected ? 1 : 0) << "\n";
  std::cout << "DECODED_TX=" << tx_mon.decoded;

  int rc = 0;
  if (tx_mon.decoded != expected_full || tx_mon.framing_errors != 0 || !rx_injected) {
    std::cerr << "Mismatch! Expected '" << expected_full << "', got '" << tx_mon.decoded
              << "' after " << cycle << " cycles\n";
    rc = 1;
  }
  delete dut;
  return rc;
}
"""


def run_test_1_negotiation(work_dir: Path) -> dict:
    print("[Test 1] Syntheke negotiation & negative controls...")
    results: dict = {"positive": {}, "negative": {}}

    expected_profiles = [
        ("1h-sim", 40_000_000, 22, False, 1),
        ("4h-rvv-vu13p", 40_000_000, 22, True, 2),
        ("16h-vu13p", 50_000_000, 27, False, 4),
    ]
    for profile, exp_clk, exp_div, exp_dma, exp_id_bits in expected_profiles:
        out = work_dir / f"neg-{profile}"
        subprocess.run(
            ["syntheke-ditdah-a1-fpga", "--profile", profile, "--mode", "negotiate", "--output", str(out)],
            check=True,
        )
        spec = json.loads((out / "syntheke_spec.json").read_text())
        assert spec["topModule"] == "DitDahA1SynthekeFpga"
        assert spec["clockHz"] == exp_clk, f"Expected clockHz={exp_clk} for {profile}, got {spec['clockHz']}"
        assert spec["baudRate"] == 115_200
        assert spec["defaultDivisor"] == exp_div, f"Expected divisor={exp_div} for {profile}, got {spec['defaultDivisor']}"
        assert spec["axi"]["idBits"] == exp_id_bits, f"Expected idBits={exp_id_bits} for {profile}, got {spec['axi']}"
        assert spec["domains"]["pendingConnections"] == []
        mm = {r["name"]: r["base"] for r in spec["memoryMap"]}
        for name, base in (
            ("bootrom", "0x10000"),
            ("clint", "0x2000000"),
            ("plic", "0xc000000"),
            ("uart", "0x10000000"),
            ("ram", "0x80000000"),
        ):
            assert mm.get(name) == base, f"Expected {name} at {base}, got {mm}"
        results["positive"][profile] = {
            "clockHz": spec["clockHz"],
            "axi": spec["axi"],
            "defaultDivisor": spec["defaultDivisor"],
            "hasCoherentDma": spec["hasCoherentDma"],
            "edges": len(spec["edges"]),
            "generators": len(spec["generators"]),
        }
        assert spec["hasCoherentDma"] == exp_dma, f"Unexpected DMA boundary flag for {profile}"

    negative_cases = [
        ("axi-width-mismatch", "AXI4 data width mismatch"),
        ("address-overlap", "overlapping AXI4 address regions"),
        ("clock-domain-mismatch", "clock domain mismatch"),
        ("baud-clock-mismatch", "UART clock frequency"),
        ("axi-burst-mismatch", "AXI4 burst length mismatch"),
        ("irq-trigger-mismatch", "IRQ trigger mismatch"),
    ]
    for kind, expected_substr in negative_cases:
        out = work_dir / f"neg-fail-{kind}"
        proc = subprocess.run(
            [
                "syntheke-ditdah-a1-fpga",
                "--profile", "1h-sim",
                "--mode", "negotiate",
                "--negative-test", kind,
                "--output", str(out),
            ],
            capture_output=True,
            text=True,
        )
        combined = proc.stdout + "\n" + proc.stderr
        assert proc.returncode != 0, f"Negative test {kind} unexpectedly succeeded!"
        assert "NegotiationException" in combined, f"Expected NegotiationException for {kind}, got:\n{combined}"
        assert expected_substr in combined, f"Expected '{expected_substr}' for {kind}, got:\n{combined}"
        first_err = next((line.strip() for line in combined.splitlines() if expected_substr in line), expected_substr)
        results["negative"][kind] = first_err
        print(f"  PASS negative control {kind}: {first_err}")

    return results


def run_test_2_elaborate_and_fpga_mem(work_dir: Path) -> dict:
    print("[Test 2] Syntheke elaboration (1h-sim, 4h-rvv-vu13p, 16h-vu13p) + FPGA memory replacement + Verilator lint...")
    results: dict = {}

    for profile in ("1h-sim", "4h-rvv-vu13p", "16h-vu13p"):
        out = work_dir / f"elab-{profile}"
        sv_dir = build_syntheke_fpga(output=out, profile=profile)
        meta_path = out / "mlirbc" / "metadata.json"
        assert meta_path.is_file(), f"Missing {meta_path}"
        units = json.loads(meta_path.read_text())
        assert len(units) >= 1 and units[-1]["circuit"] == "DitDahA1SynthekeFpga"

        fpga_sv = out / "fpga_sv"
        if fpga_sv.exists():
            shutil.rmtree(fpga_sv)
        subprocess.run(
            [
                sys.executable,
                str(REPO_ROOT / "scripts" / "replace_memories_fpga.py"),
                "--input", str(sv_dir),
                "--output", str(fpga_sv),
                "--shallow-limit", "32",
                "--l2-l3-style", "block",
            ],
            check=True,
        )
        manifest = json.loads((fpga_sv / "fpga_memory_manifest.json").read_text())
        assert manifest["replacedCount"] > 0, f"Expected StorageArray replacements for {profile}"

        # Confirm zero raw behavioral StorageArray modules remain
        sv_files = sorted(fpga_sv.glob("*.sv"))
        for sv_file in sv_files:
            txt = sv_file.read_text()
            assert not UNPATCHED_X_RE.search(txt), f"Residual behavioral X read in {sv_file}"
            assert not RAW_MEMORY_ARRAY_RE.search(txt), f"Residual unannotated Memory array in {sv_file}"

        # Confirm top-level port boundaries and direct DitDahA1 instantiation
        top_sv = (fpga_sv / "DitDahA1SynthekeFpga.sv").read_text()
        filelist_txt = (fpga_sv / "filelist.f").read_text()
        assert "clock_clock" in top_sv and "reset_reset" in top_sv, f"Missing standard clock/reset ports in {profile}"
        assert "mem_aw_bits_region" in top_sv and "mem_ar_bits_region" in top_sv, f"Missing AMBA AXI4 region signals in {profile}"
        assert "DitDahA1.sv" in filelist_txt, f"Missing DitDahA1.sv in filelist for {profile}"
        assert re.search(r"\bDitDahA1\s+cpu\b", top_sv), f"Expected direct DitDahA1 instance in {profile}"
        if profile == "4h-rvv-vu13p":
            assert "dma_aw_valid" in top_sv and "dma_ar_valid" in top_sv, "Missing exposed coherent DMA AXI4 port on 4h-rvv-vu13p"
            assert "dma_aw_bits_region" in top_sv and "dma_ar_bits_region" in top_sv, "Missing DMA AXI4 region signals on 4h-rvv-vu13p"
        else:
            assert "dma_aw_valid" not in top_sv, f"Unexpected DMA port on {profile}"

        # Copy Syntheke spec & metadata into fpga_sv for downstream FPGA builds
        shutil.copy2(sv_dir / "syntheke_spec.json", fpga_sv / "syntheke_spec.json")
        shutil.copy2(sv_dir / "metadata.json", fpga_sv / "metadata.json")

        # Verilator lint on FPGA-memory-replaced RTL
        subprocess.run(
            [
                "verilator",
                "--lint-only",
                "-Wall",
                "-Wno-DECLFILENAME",
                "-Wno-UNUSED",
                "-Wno-UNDRIVEN",
                "-Wno-PINCONNECTEMPTY",
                "-Wno-SYNCASYNCNET",
                "-Wno-UNUSEDSIGNAL",
                "-Wno-UNUSEDPARAM",
                "-Wno-UNOPTFLAT",
                "-Wno-WIDTHTRUNC",
                "-Wno-WIDTHEXPAND",
                "-Wno-GENUNNAMED",
                "-Wno-PINNOCONNECT",
                "-Wno-VARHIDDEN",
                "--top-module", "DitDahA1SynthekeFpga",
                "-f", "filelist.f",
            ],
            cwd=fpga_sv,
            check=True,
        )
        results[profile] = {
            "mlirbcFiles": sum(len(u["files"]) for u in units),
            "svFiles": len(sv_files),
            "replacedStorageArrays": manifest["replacedCount"],
            "fpgaSvDir": str(fpga_sv),
        }
        print(
            f"  PASS {profile}: {results[profile]['mlirbcFiles']} mlirbc -> "
            f"{results[profile]['svFiles']} SV files, "
            f"{results[profile]['replacedStorageArrays']} StorageArrays replaced, Verilator lint clean"
        )

    return results


def run_test_3_verilator_uart_irq_sim(work_dir: Path, fpga_sv_1h: Path) -> dict:
    print("[Test 3] Verilator CPU + NS16550A UART TX/RX + PLIC IRQ end-to-end simulation...")
    sim_dir = work_dir / "sim-1h"
    if sim_dir.exists():
        shutil.rmtree(sim_dir)
    sim_dir.mkdir(parents=True)

    fw_bin = sim_dir / "uart_irq_test.bin"
    fw_bin.write_bytes(build_uart_irq_firmware())

    tb_cpp = sim_dir / "tb_main.cpp"
    tb_cpp.write_text(VERILATOR_TB_CPP)

    obj_dir = sim_dir / "obj_dir"
    sv_files = [str(fpga_sv_1h / line.strip()) for line in (fpga_sv_1h / "filelist.f").read_text().splitlines() if line.strip()]
    jobs = str(min(4, os.cpu_count() or 2))

    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "-j", jobs,
            "-Wno-DECLFILENAME",
            "-Wno-UNUSED",
            "-Wno-UNDRIVEN",
            "-Wno-PINCONNECTEMPTY",
            "-Wno-SYNCASYNCNET",
            "-Wno-UNUSEDSIGNAL",
            "-Wno-UNUSEDPARAM",
            "-Wno-UNOPTFLAT",
            "-Wno-WIDTHTRUNC",
            "-Wno-WIDTHEXPAND",
            "-CFLAGS", "-O2",
            "--top-module", "DitDahA1SynthekeFpga",
            "--Mdir", str(obj_dir),
            *sv_files,
            str(tb_cpp),
        ],
        check=True,
    )

    sim_bin = obj_dir / "VDitDahA1SynthekeFpga"
    proc = subprocess.run([str(sim_bin), str(fw_bin)], capture_output=True, text=True, check=True)
    print(proc.stdout.strip())
    cycles = None
    decoded_lines = []
    in_decoded = False
    for line in proc.stdout.splitlines():
        if line.startswith("SIM_CYCLES="):
            cycles = int(line.split("=", 1)[1])
        elif line.startswith("DECODED_TX="):
            decoded_lines.append(line.split("=", 1)[1])
            in_decoded = True
        elif in_decoded:
            decoded_lines.append(line)
    decoded = "\n".join(decoded_lines)
    return {
        "cycles": cycles,
        "decodedTx": decoded,
        "firmwareBytes": fw_bin.stat().st_size,
    }


def run_test_4_reuse_and_audit(skip_reuse: bool) -> dict:
    print("[Test 4] REUSE 3.3 compliance & public-release audit...")
    if not skip_reuse:
        subprocess.run(["nix", "run", "nixpkgs#reuse", "--", "lint"], cwd=REPO_ROOT, check=True)

    check_files = [
        "flake.nix",
        "ditdah_a1/src/protocols/StandardProtocols.scala",
        "ditdah_a1/src/DitDahA1Uart16550.scala",
        "ditdah_a1/src/DitDahA1SynthekeRouter.scala",
        "ditdah_a1/src/DitDahA1SynthekePlic.scala",
        "ditdah_a1/src/DitDahA1SynthekeInfra.scala",
        "ditdah_a1/src/DitDahA1SynthekeFpga.scala",
        "scripts/build_syntheke_fpga.py",
        "test/syntheke_fpga_uart_verify.py",
    ]
    spdx_copy = "SPDX-FileCopyright" + "Text:"
    spdx_lic = "SPDX-License-" + "Identifier: MIT"
    for rel in check_files:
        p = REPO_ROOT / rel
        assert p.is_file(), f"Missing expected file {rel}"
        txt = p.read_text()
        assert spdx_copy in txt, f"Missing SPDX copyright in {rel}"
        assert spdx_lic in txt, f"Missing SPDX license in {rel}"

    print(f"  PASS REUSE + public-release audit across {len(check_files)} files")
    return {"checkedFiles": len(check_files), "reuseChecked": not skip_reuse}


def main() -> int:
    default_work = Path(tempfile.gettempdir()) / "ditdah-syntheke-verify"
    parser = argparse.ArgumentParser(description="Verify DitDah-A1 Syntheke FPGA+UART SoC integration.")
    parser.add_argument("--work-dir", type=Path, default=default_work)
    parser.add_argument("--skip-reuse", action="store_true")
    args = parser.parse_args()

    work_dir = args.work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    summary = {}
    summary["test1_negotiation"] = run_test_1_negotiation(work_dir)
    summary["test2_elaboration_fpga_mem"] = run_test_2_elaborate_and_fpga_mem(work_dir)
    fpga_sv_1h = Path(summary["test2_elaboration_fpga_mem"]["1h-sim"]["fpgaSvDir"])
    summary["test3_verilator_uart_irq"] = run_test_3_verilator_uart_irq_sim(work_dir, fpga_sv_1h)
    summary["test4_reuse_audit"] = run_test_4_reuse_and_audit(args.skip_reuse)

    summary_path = work_dir / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"\nALL 4 VERIFICATION TESTS PASSED -> {summary_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
