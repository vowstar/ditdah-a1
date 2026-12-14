#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end verification suite for DitDah-A1 Syntheke Coherent DMA + IRQ StressGen."""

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


class Rv64IaAssembler:
    """Minimal RV64IA/Zicsr assembler for coherent DMA + PLIC stress firmware."""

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

    def srli(self, rd: int, rs1: int, shamt: int) -> None:
        self.emit(((shamt & 0x3F) << 20) | (rs1 << 15) | (5 << 12) | (rd << 7) | 0x13)

    def add(self, rd: int, rs1: int, rs2: int) -> None:
        self.emit((0 << 25) | (rs2 << 20) | (rs1 << 15) | (0 << 12) | (rd << 7) | 0x33)

    def sll(self, rd: int, rs1: int, rs2: int) -> None:
        self.emit((0 << 25) | (rs2 << 20) | (rs1 << 15) | (1 << 12) | (rd << 7) | 0x33)

    def or_(self, rd: int, rs1: int, rs2: int) -> None:
        self.emit((0 << 25) | (rs2 << 20) | (rs1 << 15) | (6 << 12) | (rd << 7) | 0x33)

    def _li32_signed(self, rd: int, value: int) -> None:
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

    def li_u32(self, rd: int, value: int) -> None:
        val = value & 0xFFFF_FFFF
        self._li32_signed(rd, val)
        if val & 0x8000_0000:
            self.slli(rd, rd, 32)
            self.srli(rd, rd, 32)

    def li64(self, rd: int, value: int, tmp: int) -> None:
        val = value & 0xFFFF_FFFF_FFFF_FFFF
        hi = (val >> 32) & 0xFFFF_FFFF
        lo = val & 0xFFFF_FFFF
        if hi == 0:
            self.li_u32(rd, lo)
            return
        self.li_u32(rd, hi)
        self.slli(rd, rd, 32)
        if lo != 0:
            self.li_u32(tmp, lo)
            self.or_(rd, rd, tmp)

    def lbu(self, rd: int, rs1: int, imm12: int = 0) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (4 << 12) | (rd << 7) | 0x03)

    def lwu(self, rd: int, rs1: int, imm12: int = 0) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (6 << 12) | (rd << 7) | 0x03)

    def ld(self, rd: int, rs1: int, imm12: int = 0) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (3 << 12) | (rd << 7) | 0x03)

    def sb(self, rs2: int, rs1: int, imm12: int = 0) -> None:
        imm = imm12 & 0xFFF
        self.emit(((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (0 << 12) | ((imm & 0x1F) << 7) | 0x23)

    def sw(self, rs2: int, rs1: int, imm12: int = 0) -> None:
        imm = imm12 & 0xFFF
        self.emit(((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (2 << 12) | ((imm & 0x1F) << 7) | 0x23)

    def sd(self, rs2: int, rs1: int, imm12: int = 0) -> None:
        imm = imm12 & 0xFFF
        self.emit(((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (3 << 12) | ((imm & 0x1F) << 7) | 0x23)

    def amoadd_d(self, rd: int, rs2: int, rs1: int, aq: int = 1, rl: int = 1) -> None:
        self.emit((0x00 << 27) | (aq << 26) | (rl << 25) | (rs2 << 20) | (rs1 << 15) | (3 << 12) | (rd << 7) | 0x2F)

    def lr_d(self, rd: int, rs1: int, aq: int = 1, rl: int = 0) -> None:
        self.emit((0x02 << 27) | (aq << 26) | (rl << 25) | (0 << 20) | (rs1 << 15) | (3 << 12) | (rd << 7) | 0x2F)

    def sc_d(self, rd: int, rs2: int, rs1: int, aq: int = 0, rl: int = 1) -> None:
        self.emit((0x03 << 27) | (aq << 26) | (rl << 25) | (rs2 << 20) | (rs1 << 15) | (3 << 12) | (rd << 7) | 0x2F)

    def _branch(self, funct3: int, rs1: int, rs2: int, target: str) -> None:
        self.fixups.append((len(self.words), "B", target, (funct3, rs1, rs2)))
        self.emit(0)

    def beq(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(0, rs1, rs2, target)

    def bne(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(1, rs1, rs2, target)

    def blt(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(4, rs1, rs2, target)

    def bge(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(5, rs1, rs2, target)

    def bltu(self, rs1: int, rs2: int, target: str) -> None:
        self._branch(6, rs1, rs2, target)

    def jal(self, rd: int, target: str) -> None:
        self.fixups.append((len(self.words), "J", target, (rd,)))
        self.emit(0)

    def csrrw(self, rd: int, csr: int, rs1: int) -> None:
        self.emit(((csr & 0xFFF) << 20) | (rs1 << 15) | (1 << 12) | (rd << 7) | 0x73)

    def csrrs(self, rd: int, csr: int, rs1: int) -> None:
        self.emit(((csr & 0xFFF) << 20) | (rs1 << 15) | (2 << 12) | (rd << 7) | 0x73)

    def csrrsi(self, rd: int, csr: int, zimm: int) -> None:
        self.emit(((csr & 0xFFF) << 20) | ((zimm & 0x1F) << 15) | (6 << 12) | (rd << 7) | 0x73)

    def csrrci(self, rd: int, csr: int, zimm: int) -> None:
        self.emit(((csr & 0xFFF) << 20) | ((zimm & 0x1F) << 15) | (7 << 12) | (rd << 7) | 0x73)

    def mret(self) -> None:
        self.emit(0x3020_0073)

    def fence(self) -> None:
        self.emit(0x0FF0_000F)

    def wfi(self) -> None:
        self.emit(0x1050_0073)

    def jalr(self, rd: int, rs1: int, imm12: int = 0) -> None:
        self.emit(((imm12 & 0xFFF) << 20) | (rs1 << 15) | (0 << 12) | (rd << 7) | 0x67)

    def la_rel(self, rd: int, target: str) -> None:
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
                assert -4096 <= off < 4096 and (off & 1) == 0, f"Branch out of range to {target}: {off}"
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
                hi = ((off + 0x800) >> 12) & 0xF_FFFF
                lo = off & 0xFFF
                self.words[idx] = (hi << 12) | (rd << 7) | 0x17
                self.words[idx + 1] = (lo << 20) | (rd << 15) | (0 << 12) | (rd << 7) | 0x13
        return b"".join(struct.pack("<I", w) for w in self.words)


SENTINEL_VAL = 0xCAFE_BABE_1234_5678
PASS_MAGIC = 0x5712_E550_5041_5353
HOTLINE_ITERS = 64


def build_stress_firmware(hart_count: int) -> bytes:
    """Build bare-metal RV64IA firmware testing StressGen DMA + PLIC IRQs + shared-line atomics."""
    a = Rv64IaAssembler(0x8000_0000)

    X0, SP = 0, 2
    T0, T1, T2, T3, T4, T5, T6 = 5, 6, 7, 28, 29, 30, 31
    S0, S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11 = 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27
    A0, A1 = 10, 11

    CSR_MSTATUS, CSR_MIE, CSR_MTVEC, CSR_MCAUSE, CSR_MHARTID = 0x300, 0x304, 0x305, 0x342, 0xF14

    def emit_puts_const(text: bytes, prefix: str) -> None:
        for i, ch in enumerate(text):
            a.addi(A0, X0, ch)
            a.jal(1, "uart_putc")

    def emit_print_kv_hex(key: bytes, mem_off: int, tag: str) -> None:
        emit_puts_const(key + b"=", f"kv_{tag}")
        a.ld(A1, S6, mem_off)
        a.jal(1, "uart_puthex64")

    def emit_fail(code: int, tag: bytes, lbl: str) -> None:
        a.label(lbl)
        a.addi(T0, X0, code)
        a.sd(T0, S6, 0xD0)
        a.fence()
        emit_puts_const(b"FAIL:" + tag + b"\n", f"f_{code}")
        a.jal(X0, "done_spin")

    # Separate Hart 0 vs Hart 1 immediately at reset vector
    a.csrrs(T0, CSR_MHARTID, X0)
    a.beq(T0, X0, "hart0_entry")
    a.jal(X0, "hart1_entry")

    # Reusable UART helpers (x1=ra, A0=byte, A1=val64)
    a.label("uart_putc")
    a.lbu(T1, S0, 0x14)
    a.andi(T1, T1, 0x20)
    a.beq(T1, X0, "uart_putc")
    a.sb(A0, S0, 0x00)
    a.jalr(X0, 1, 0)

    a.label("uart_puthex64")
    a.addi(SP, SP, -16)
    a.sd(1, SP, 0)
    a.addi(T4, X0, 60)
    a.label("hex_loop")
    a.emit((0 << 25) | (T4 << 20) | (A1 << 15) | (5 << 12) | (A0 << 7) | 0x33)
    a.andi(A0, A0, 0x0F)
    a.addi(T5, X0, 10)
    a.blt(A0, T5, "hex_dig")
    a.addi(A0, A0, ord("a") - 10)
    a.jal(X0, "hex_emit")
    a.label("hex_dig")
    a.addi(A0, A0, ord("0"))
    a.label("hex_emit")
    a.jal(1, "uart_putc")
    a.addi(T4, T4, -4)
    a.bge(T4, X0, "hex_loop")
    a.addi(A0, X0, ord("\n"))
    a.jal(1, "uart_putc")
    a.ld(1, SP, 0)
    a.addi(SP, SP, 16)
    a.jalr(X0, 1, 0)

    # ---- Hart 0 initialization ----
    a.label("hart0_entry")
    a.li_u32(SP, 0x8005_0000)         # Hart 0 stack
    a.li_u32(S0, 0x1000_0000)         # UART base
    a.li_u32(S1, 0x0C00_0000)         # PLIC base
    a.li_u32(S2, 0x1001_0000)         # StressGen MMIO base
    a.li_u32(S5, 0x0C20_0000)         # PLIC context 0 base
    a.li_u32(S6, 0x8004_0000)         # Telemetry/mailbox page (CPU-only)
    a.li_u32(S7, 0x8008_0000)         # Sweep DMA shared window (4 KiB)
    a.li_u32(S8, 0x8008_1000)         # HotLine shared 64B cache line (DMA low 32B, CPU high 32B)
    a.li_u32(S9, 0x8008_2000)         # Sweep CPU atomic contention word

    # Install M-mode trap handler
    a.la_rel(T0, "isr_entry")
    a.csrrw(X0, CSR_MTVEC, T0)

    # Zero telemetry/mailbox fields
    for off in range(0, 0xE0, 8):
        a.sd(X0, S6, off)
    a.sd(X0, S9, 0)
    a.fence()

    # Configure NS16550A UART (DLL=1 -> 16 cycles/bit)
    a.addi(T0, X0, 0x83)
    a.sw(T0, S0, 0x0C)
    a.addi(T0, X0, 0x01)
    a.sw(T0, S0, 0x00)
    a.sw(X0, S0, 0x04)
    a.addi(T0, X0, 0x03)
    a.sw(T0, S0, 0x0C)
    a.addi(T0, X0, 0x07)
    a.sw(T0, S0, 0x08)

    emit_puts_const(b"BOOT\n", "boot")

    # Configure PLIC sources 2, 3, 4, 5 with distinct priorities 2..5 for Context 0
    for src, prio in ((2, 2), (3, 3), (4, 4), (5, 5)):
        a.addi(T0, X0, prio)
        a.sw(T0, S1, src * 4)
    a.li_u32(T1, 0x0C00_2000)
    a.addi(T0, X0, 0x3C)              # Enable sources 2..5
    a.sw(T0, T1, 0x00)
    a.sw(X0, S5, 0x00)                # Priority threshold = 0
    a.fence()

    # =========================================================================
    # SWEEP RUN: Full 32-entry corner sweep + LFSR random bursts (1..16 beats,
    # 1..8B, INCR+WRAP, BREADY/RREADY stalls) + interleaved collision/Poisson IRQs
    # =========================================================================
    a.sd(S7, S2, 0x10)                # ADDR_BASE = 0x8008_0000
    a.li_u32(T0, 0x0000_0FFF)
    a.sd(T0, S2, 0x18)                # ADDR_MASK = 0xFFF (4 KiB window)
    a.addi(T0, X0, 0x47)
    a.sd(T0, S2, 0x20)                # WEYL_STRIDE = 0x47 (odd coprime)
    a.li64(T0, 0x1234_5678_9ABC_DEF1, T1)
    a.sd(T0, S2, 0x28)                # LFSR_SEED
    a.sd(X0, S2, 0x30)                # MAX_TXNS = 0 (continuous until soft_stop)
    # IRQ_CFG: burst_period=0x60, sticky_mask=0xF, enable_mask=0xF, rate_mask=0x01FF
    a.li_u32(T0, (0x60 << 24) | (0xF << 20) | (0xF << 16) | 0x01FF)
    a.sd(T0, S2, 0x38)
    # CTRL: dma_coupled_irq=0 (handled in HotLine run), enable_wrap=1, max_len_log2=4, rready_stall=3,
    #       bready_stall=5, irq_mode=2, dma_mode=2, clear_stats=1, enable_irq=1, enable_dma=1
    ctrl_sweep = (
        (0 << 21) | (1 << 20) | (4 << 16) | (3 << 12) | (5 << 8)
        | (2 << 6) | (2 << 4) | (1 << 3) | (1 << 1) | (1 << 0)
    )
    a.li_u32(T0, ctrl_sweep)
    a.sd(T0, S2, 0x00)
    a.fence()

    # Release Hart 1 for Sweep run & enable M-mode external interrupts
    a.addi(T0, X0, 1)
    a.sd(T0, S6, 0x00)                # go_flag = 1
    a.fence()
    a.li_u32(T0, 1 << 11)
    a.csrrs(X0, CSR_MIE, T0)
    a.csrrsi(X0, CSR_MSTATUS, 8)      # mstatus.MIE = 1

    # Concurrently hammer shared DMA window reads + coherent AMOADD while waiting
    # for corner_sweep_done == 1, wr_txns >= 40, rd_txns >= 40, cpu_irqs >= 20, all 4 IRQ sources
    a.addi(S10, X0, 0)                # rolling offset inside 4 KiB DMA window
    a.label("phase_a_loop")
    a.add(T0, S7, S10)
    a.ld(T1, T0, 0)                   # Coherent read contending with DMA writes
    a.addi(T2, X0, 1)
    a.amoadd_d(T1, T2, S9)            # Coherent atomic contention
    a.addi(S10, S10, 64)
    a.andi(S10, S10, 0xFC0)

    a.ld(T0, S2, 0x08)                # STATUS
    a.andi(T1, T0, 0x04)              # corner_sweep_done
    a.beq(T1, X0, "phase_a_loop")
    a.ld(T0, S2, 0x48)                # STAT_WR_TXNS
    a.addi(T1, X0, 40)
    a.bltu(T0, T1, "phase_a_loop")
    a.ld(T0, S2, 0x50)                # STAT_RD_TXNS
    a.addi(T1, X0, 40)
    a.bltu(T0, T1, "phase_a_loop")
    a.ld(T0, S6, 0xA0)                # cpu_irqs_serviced
    a.addi(T1, X0, 20)
    a.bltu(T0, T1, "phase_a_loop")
    a.ld(T0, S6, 0xA8)                # irq_src_mask
    a.addi(T1, X0, 0x3C)              # all 4 PLIC sources 2..5 seen
    a.bne(T0, T1, "phase_a_loop")

    if hart_count > 1:
        a.label("wait_h1_a")
        a.ld(T0, S6, 0x08)
        a.beq(T0, X0, "wait_h1_a")

    # Cleanly stop Sweep run: set soft_stop=1, enable_irq=0, drain dma_busy -> 0
    a.li_u32(T0, (1 << 20) | (4 << 16) | (2 << 4) | (1 << 2))
    a.sd(T0, S2, 0x00)
    a.fence()
    a.label("drain_sweep")
    a.ld(T0, S2, 0x08)                # STATUS
    a.andi(T1, T0, 0x01)              # dma_busy
    a.bne(T1, X0, "drain_sweep")

    # Mask MIE briefly, clear residual sticky IRQ_PENDING, drain any pending PLIC claim
    a.csrrci(X0, CSR_MSTATUS, 8)
    a.addi(T0, X0, 0x0F)
    a.sd(T0, S2, 0x40)                # W1C all 4 IRQ lines
    a.fence()
    a.label("drain_plic_a")
    a.lwu(T0, S5, 0x04)
    a.beq(T0, X0, "drain_plic_a_done")
    a.sw(T0, S5, 0x04)
    a.fence()
    a.jal(X0, "drain_plic_a")
    a.label("drain_plic_a_done")

    # Snapshot Sweep telemetry into 0x8004_0020..0x8004_0060
    for src_off, dst_off in (
        (0x48, 0x20), (0x50, 0x28), (0x58, 0x30), (0x60, 0x38),
        (0x68, 0x40), (0x70, 0x48), (0x78, 0x50), (0x80, 0x58),
        (0x08, 0x60),
    ):
        a.ld(T0, S2, src_off)
        a.sd(T0, S6, dst_off)

    # Validate Sweep stats immediately
    a.ld(T0, S6, 0x40)                # err_count
    a.bne(T0, X0, "fail_err_a")
    a.ld(T0, S6, 0x58)                # irq_fired
    a.beq(T0, X0, "fail_irq_a")
    emit_puts_const(b"PA_OK\n", "paok")

    # =========================================================================
    # HOTLINE RUN: Same-64B-Cache-Line Disjoint Sub-Line Coherent Contention
    #   [0x8008_1000..0x8008_101F] = hammered by DMA hot-set contention (1-beat, <=8B)
    #   [0x8008_1020..0x8008_103F] = owned by CPU(s): AMOADD.D + LR.D/SC.D + sentinel
    # =========================================================================
    a.sd(X0, S8, 0x20)                # shared_amo = 0
    a.sd(X0, S8, 0x28)                # hart0_lrsc = 0
    a.sd(X0, S8, 0x30)                # hart1_lrsc = 0
    a.li64(S11, SENTINEL_VAL, T1)     # S11 holds expected sentinel
    a.sd(S11, S8, 0x38)               # untouched sentinel in SAME cache line
    a.fence()

    a.sd(S8, S2, 0x10)                # ADDR_BASE = 0x8008_1000
    a.addi(T0, X0, 0x1F)
    a.sd(T0, S2, 0x18)                # ADDR_MASK = 0x1F (strictly lower 32B!)
    a.addi(T0, X0, 0x07)
    a.sd(T0, S2, 0x20)                # WEYL_STRIDE = 7 (coprime)
    a.addi(T0, X0, 128)
    a.sd(T0, S2, 0x30)                # MAX_TXNS = 128 (exercises finite MAX_TXNS auto-stop + hot contention)
    a.li_u32(T0, (0x40 << 24) | (0xF << 20) | (0xF << 16) | 0x01FF)
    a.sd(T0, S2, 0x38)
    # CTRL: dma_coupled_irq=1, enable_wrap=0, max_len_log2=0 (1-beat!), rready=15, bready=15 (bursty stalls!),
    #       irq_mode=3 (dma_coupled), dma_mode=3 (hot_set_contention), clear_stats=1, enable_irq=1, enable_dma=1
    ctrl_hotline = (
        (1 << 21) | (0 << 20) | (0 << 16) | (15 << 12) | (15 << 8)
        | (3 << 6) | (3 << 4) | (1 << 3) | (1 << 1) | (1 << 0)
    )
    a.li_u32(T0, ctrl_hotline)
    a.sd(T0, S2, 0x00)
    a.fence()

    # Release Hart 1 for HotLine run & re-enable M-mode external interrupts
    a.addi(T0, X0, 2)
    a.sd(T0, S6, 0x00)                # go_flag = 2
    a.fence()
    a.csrrsi(X0, CSR_MSTATUS, 8)

    # Hart 0 runs HOTLINE_ITERS iterations of AMOADD.D + LR.D/SC.D + sentinel check on SAME cache line
    a.addi(S3, X0, HOTLINE_ITERS)
    a.addi(S4, S8, 0x20)              # &shared_amo
    a.addi(S10, S8, 0x28)             # &hart0_lrsc
    a.label("hotline_h0_loop")
    a.addi(T0, X0, 1)
    a.amoadd_d(T1, T0, S4)
    a.label("h0_lrsc_retry")
    a.lr_d(T1, S10)
    a.addi(T1, T1, 1)
    a.sc_d(T2, T1, S10)
    a.bne(T2, X0, "h0_lrsc_retry")
    a.ld(T3, S8, 0x38)                # Check sentinel mid-flight
    a.bne(T3, S11, "fail_sentinel")
    a.addi(S3, S3, -1)
    a.bne(S3, X0, "hotline_h0_loop")

    # Wait for Hart 1 HotLine run + ensure >= 32 wr & rd DMA txns hit the SAME cache line
    if hart_count > 1:
        a.label("wait_h1_b")
        a.ld(T0, S6, 0x10)
        a.beq(T0, X0, "wait_h1_b")

    a.label("wait_dma_b")
    a.ld(T0, S2, 0x48)
    a.addi(T1, X0, 32)
    a.bltu(T0, T1, "wait_dma_b")
    a.ld(T0, S2, 0x50)
    a.addi(T1, X0, 32)
    a.bltu(T0, T1, "wait_dma_b")

    # Cleanly stop HotLine run via soft_stop and drain dma_busy -> 0
    a.li_u32(T0, (3 << 4) | (1 << 2))
    a.sd(T0, S2, 0x00)
    a.fence()
    a.label("drain_hotline")
    a.ld(T0, S2, 0x08)
    a.andi(T1, T0, 0x01)
    a.bne(T1, X0, "drain_hotline")

    a.csrrci(X0, CSR_MSTATUS, 8)
    a.addi(T0, X0, 0x0F)
    a.sd(T0, S2, 0x40)
    a.fence()

    # Snapshot HotLine telemetry & shared-line verification words
    for src_off, dst_off in (
        (0x48, 0x68), (0x50, 0x70), (0x58, 0x78), (0x60, 0x80),
        (0x68, 0x88), (0x80, 0x90), (0x08, 0x98),
    ):
        a.ld(T0, S2, src_off)
        a.sd(T0, S6, dst_off)

    a.ld(T0, S8, 0x20)
    a.sd(T0, S6, 0xB0)
    a.ld(T1, S8, 0x28)
    a.sd(T1, S6, 0xB8)
    a.ld(T2, S8, 0x30)
    a.sd(T2, S6, 0xC0)
    a.ld(T3, S8, 0x38)
    a.sd(T3, S6, 0xC8)
    a.fence()

    # Final verification assertions
    a.ld(T4, S6, 0x88)                # HotLine err_count == 0
    a.bne(T4, X0, "fail_err_b")
    a.addi(T4, X0, HOTLINE_ITERS * hart_count)
    a.bne(T0, T4, "fail_amo")
    a.addi(T4, X0, HOTLINE_ITERS)
    a.bne(T1, T4, "fail_lrsc0")
    a.addi(T4, X0, HOTLINE_ITERS if hart_count > 1 else 0)
    a.bne(T2, T4, "fail_lrsc1")
    a.bne(T3, S11, "fail_sentinel")

    # Signal PASS magic in telemetry + print exact hex telemetry + STRESS-PASS\n over UART TX
    a.li64(T0, PASS_MAGIC, T1)
    a.sd(T0, S6, 0x18)
    a.addi(T0, X0, 3)
    a.sd(T0, S6, 0x00)
    a.fence()

    for k, off in (
        (b"PA_WR_TXNS", 0x20),
        (b"PA_RD_TXNS", 0x28),
        (b"PA_WR_BEATS", 0x30),
        (b"PA_RD_BEATS", 0x38),
        (b"PA_ERR", 0x40),
        (b"PA_MAX_LAT", 0x48),
        (b"PA_MISR", 0x50),
        (b"PA_IRQ_FIRED", 0x58),
        (b"PA_STATUS", 0x60),
        (b"PB_WR_TXNS", 0x68),
        (b"PB_RD_TXNS", 0x70),
        (b"PB_WR_BEATS", 0x78),
        (b"PB_RD_BEATS", 0x80),
        (b"PB_ERR", 0x88),
        (b"PB_IRQ_FIRED", 0x90),
        (b"PB_STATUS", 0x98),
        (b"CPU_IRQS", 0xA0),
        (b"IRQ_MASK", 0xA8),
        (b"AMO_VAL", 0xB0),
        (b"LRSC0_VAL", 0xB8),
        (b"LRSC1_VAL", 0xC0),
        (b"SENTINEL", 0xC8),
    ):
        emit_print_kv_hex(k, off, k.decode().lower())

    emit_puts_const(b"STRESS-PASS\n", "pass")
    a.label("wait_temt")
    a.lbu(T1, S0, 0x14)
    a.andi(T1, T1, 0x40)
    a.beq(T1, X0, "wait_temt")

    a.label("done_spin")
    a.wfi()
    a.jal(X0, "done_spin")

    emit_fail(1, b"ERR_A", "fail_err_a")
    emit_fail(2, b"IRQ_A", "fail_irq_a")
    emit_fail(3, b"ERR_B", "fail_err_b")
    emit_fail(4, b"AMO", "fail_amo")
    emit_fail(5, b"LRSC0", "fail_lrsc0")
    emit_fail(6, b"LRSC1", "fail_lrsc1")
    emit_fail(7, b"SENTINEL", "fail_sentinel")
    emit_fail(8, b"MCAUSE", "fail_mcause")
    emit_fail(9, b"CLAIM", "fail_claim")

    # =========================================================================
    # M-mode External Interrupt Handler (PLIC sources 2..5 -> W1C -> Complete)
    # =========================================================================
    a.label("isr_entry")
    a.addi(SP, SP, -64)
    for idx, reg in enumerate((T0, T1, T2, T3, T4, T5, T6, A0)):
        a.sd(reg, SP, idx * 8)

    a.csrrs(T0, CSR_MCAUSE, X0)
    a.addi(T1, X0, 1)
    a.slli(T1, T1, 63)
    a.ori(T1, T1, 11)
    a.bne(T0, T1, "fail_mcause")

    a.addi(T6, X0, 4)                 # Service up to 4 claims per trap entry
    a.label("isr_claim_loop")
    a.beq(T6, X0, "isr_exit")
    a.addi(T6, T6, -1)
    a.lwu(T0, S5, 0x04)               # PLIC claim
    a.beq(T0, X0, "isr_exit")         # Drain until no more pending claims
    a.addi(T1, X0, 2)
    a.blt(T0, T1, "fail_claim")
    a.addi(T1, X0, 6)
    a.bge(T0, T1, "fail_claim")

    # Clear sticky source bit (1 << (src - 2)) via StressGen IRQ_PENDING W1C
    a.addi(T1, T0, -2)
    a.addi(T2, X0, 1)
    a.sll(T2, T2, T1)
    a.sd(T2, S2, 0x40)
    a.fence()

    # Count serviced IRQ & record claimed source bitmask
    a.ld(T3, S6, 0xA0)
    a.addi(T3, T3, 1)
    a.sd(T3, S6, 0xA0)
    a.addi(T4, X0, 1)
    a.sll(T4, T4, T0)
    a.ld(T5, S6, 0xA8)
    a.or_(T5, T5, T4)
    a.sd(T5, S6, 0xA8)

    a.sw(T0, S5, 0x04)                # PLIC complete
    a.fence()
    a.jal(X0, "isr_claim_loop")

    a.label("isr_exit")
    for idx, reg in enumerate((T0, T1, T2, T3, T4, T5, T6, A0)):
        a.ld(reg, SP, idx * 8)
    a.addi(SP, SP, 64)
    a.mret()

    # =========================================================================
    # Hart 1 Concurrent Coherent Worker (active on 2h-stress-sim)
    # =========================================================================
    a.label("hart1_entry")
    a.li_u32(S6, 0x8004_0000)
    a.li_u32(S7, 0x8008_0000)
    a.li_u32(S8, 0x8008_1000)
    a.li_u32(S9, 0x8008_2000)
    a.li64(S11, SENTINEL_VAL, T1)

    # Wait for go_flag >= 1 (Sweep run)
    a.label("h1_wait_go1")
    a.ld(T0, S6, 0x00)
    a.beq(T0, X0, "h1_wait_go1")

    # Sweep worker: 64 coherent reads + AMOADD contention
    a.addi(S3, X0, 64)
    a.addi(S10, X0, 0)
    a.label("h1_sweep_loop")
    a.add(T0, S7, S10)
    a.ld(T1, T0, 0)
    a.addi(T2, X0, 1)
    a.amoadd_d(T1, T2, S9)
    a.addi(S10, S10, 64)
    a.andi(S10, S10, 0xFC0)
    a.addi(S3, S3, -1)
    a.bne(S3, X0, "h1_sweep_loop")

    a.addi(T0, X0, 1)
    a.sd(T0, S6, 0x08)                # hart1_sweep_done = 1
    a.fence()

    # Wait for go_flag >= 2 (HotLine run)
    a.label("h1_wait_go2")
    a.ld(T0, S6, 0x00)
    a.addi(T1, X0, 2)
    a.blt(T0, T1, "h1_wait_go2")

    # HotLine worker: HOTLINE_ITERS iterations of AMOADD.D + LR.D/SC.D on SAME 64B cache line
    a.addi(S3, X0, HOTLINE_ITERS)
    a.addi(S4, S8, 0x20)              # &shared_amo
    a.addi(S10, S8, 0x30)             # &hart1_lrsc
    a.label("h1_hotline_loop")
    a.addi(T0, X0, 1)
    a.amoadd_d(T1, T0, S4)
    a.label("h1_lrsc_retry")
    a.lr_d(T1, S10)
    a.addi(T1, T1, 1)
    a.sc_d(T2, T1, S10)
    a.bne(T2, X0, "h1_lrsc_retry")
    a.addi(S3, S3, -1)
    a.bne(S3, X0, "h1_hotline_loop")

    a.addi(T0, X0, 1)
    a.sd(T0, S6, 0x10)                # hart1_hotline_done = 1
    a.fence()

    a.label("h1_done")
    a.wfi()
    a.jal(X0, "h1_done")

    return a.link()


VERILATOR_TB_CPP = r"""// Generated runtime testbench for DitDah-A1 Syntheke Coherent DMA + IRQ StressGen.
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

constexpr uint64_t RAM_BASE   = 0x80000000ULL;
constexpr size_t   RAM_SIZE   = 1024 * 1024;
constexpr uint64_t TELEM_BASE = 0x80040000ULL;
constexpr int      BIT_TICKS  = 16;

struct AxiRamSlave {
  std::vector<uint8_t> mem;
  // Write channel
  bool     aw_active = false;
  uint64_t aw_addr   = 0;
  uint8_t  aw_id     = 0;
  uint8_t  aw_len    = 0;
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

  static uint64_t beat_address(uint64_t base, uint8_t beat, uint8_t len, uint8_t size, uint8_t burst) {
    const uint64_t step = 1ULL << size;
    if (burst == 0) return base;
    if (burst == 2) {
      const uint64_t wrap_bytes = static_cast<uint64_t>(len + 1) * step;
      const uint64_t wrap_base = base & ~(wrap_bytes - 1);
      const uint64_t off = ((base - wrap_base) + static_cast<uint64_t>(beat) * step) & (wrap_bytes - 1);
      return wrap_base + off;
    }
    return base + static_cast<uint64_t>(beat) * step;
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
      uint64_t baddr = beat_address(ar_addr, ar_beat, ar_len, ar_size, ar_burst);
      dut->mem_r_bits_data = read64(baddr);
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
    uint8_t  aw_valid, aw_id, aw_len, aw_size, aw_burst;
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
      static_cast<uint8_t>(dut->mem_aw_bits_len),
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
      uint64_t baddr = beat_address(aw_addr, aw_beats, aw_len, aw_size, aw_burst);
      write64(baddr, s.w_data, s.w_strb);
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
      aw_len    = s.aw_len;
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

}  // namespace

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  if (argc < 2) {
    std::cerr << "Usage: sim <firmware.bin> [max_cycles]\n";
    return 2;
  }
  const uint64_t max_cycles = (argc >= 3) ? std::strtoull(argv[2], nullptr, 10) : 1500000ULL;

  auto* dut = new VDitDahA1SynthekeFpga;
  AxiRamSlave ram;
  ram.load(argv[1]);
  UartTxMonitor tx_mon;

  dut->clock_clock = 0;
  dut->reset_reset = 1;
  dut->uart_rx     = 1;
  ram.drive_outputs(dut);
  dut->eval();

  uint64_t cycle = 0;
  for (cycle = 0; cycle < max_cycles; ++cycle) {
    dut->reset_reset = (cycle < 10) ? 1 : 0;
    dut->uart_rx     = 1;
    ram.drive_outputs(dut);
    dut->eval();

    const auto sample = ram.capture(dut);
    const int  tx_pin = dut->uart_tx;

    dut->clock_clock = 1;
    dut->eval();
    if (cycle >= 10) {
      ram.on_posedge(sample);
      tx_mon.step(tx_pin);
    }

    dut->clock_clock = 0;
    dut->eval();

    if (tx_mon.decoded.find("FAIL:") != std::string::npos) {
      std::cerr << "Firmware reported failure at cycle " << cycle << ": " << tx_mon.decoded << "\n";
      break;
    }
    if (tx_mon.decoded.find("STRESS-PASS\n") != std::string::npos) {
      break;
    }
  }

  std::cout << "SIM_CYCLES=" << cycle << "\n";
  std::cout << "FRAMING_ERRORS=" << tx_mon.framing_errors << "\n";
  std::cout << "UART_BEGIN\n" << tx_mon.decoded << "UART_END\n";

  int rc = (tx_mon.decoded.find("STRESS-PASS\n") != std::string::npos && tx_mon.framing_errors == 0) ? 0 : 1;
  if (rc != 0) {
    std::cerr << "Unexpected UART output after " << cycle << " cycles:\n" << tx_mon.decoded << "\n";
  }
  delete dut;
  return rc;
}
"""


def run_test_1_negotiation(work_dir: Path) -> dict:
    print("[Test 1] Syntheke StressGen negotiation & negative controls...")
    results: dict = {"positive": {}, "negative": {}}

    stress_profiles = [
        ("1h-stress-sim", 40_000_000, 2),
        ("2h-stress-sim", 40_000_000, 2),
        ("4h-rvv-stress-vu13p", 40_000_000, 2),
    ]
    for profile, exp_clk, exp_id_bits in stress_profiles:
        out = work_dir / f"neg-{profile}"
        subprocess.run(
            ["syntheke-ditdah-a1-fpga", "--profile", profile, "--mode", "negotiate", "--output", str(out)],
            check=True,
        )
        spec = json.loads((out / "syntheke_spec.json").read_text())
        assert spec["topModule"] == "DitDahA1SynthekeFpga"
        assert spec["clockHz"] == exp_clk
        assert spec["hasStressGen"] is True
        assert spec["hasCoherentDma"] is False, f"DMA should be wired internally on {profile}"
        assert spec["axi"]["idBits"] == exp_id_bits
        assert spec["domains"]["pendingConnections"] == []
        mm = {r["name"]: r["base"] for r in spec["memoryMap"]}
        assert mm.get("stress") == "0x10010000", f"Missing stress MMIO in memoryMap: {mm}"
        results["positive"][profile] = {
            "clockHz": spec["clockHz"],
            "axi": spec["axi"],
            "hasStressGen": spec["hasStressGen"],
            "edges": len(spec["edges"]),
            "generators": len(spec["generators"]),
        }

    negative_cases = [
        ("stress-address-overlap", "overlapping AXI4 address regions"),
        ("stress-dma-width-mismatch", "AXI4 data width mismatch"),
    ]
    for kind, expected_substr in negative_cases:
        out = work_dir / f"neg-fail-{kind}"
        proc = subprocess.run(
            [
                "syntheke-ditdah-a1-fpga",
                "--profile", "1h-stress-sim",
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
    print("[Test 2] Elaboration (1h-stress-sim, 2h-stress-sim, 4h-rvv-stress-vu13p) + FPGA memory replacement + lint...")
    results: dict = {}

    for profile in ("1h-stress-sim", "2h-stress-sim", "4h-rvv-stress-vu13p"):
        out = work_dir / f"elab-{profile}"
        sv_dir = build_syntheke_fpga(output=out, profile=profile)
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
        assert manifest["replacedCount"] > 0

        sv_files = sorted(fpga_sv.glob("*.sv"))
        for sv_file in sv_files:
            txt = sv_file.read_text()
            assert not UNPATCHED_X_RE.search(txt), f"Residual behavioral X read in {sv_file}"
            assert not RAW_MEMORY_ARRAY_RE.search(txt), f"Residual unannotated Memory array in {sv_file}"

        top_sv = (fpga_sv / "DitDahA1SynthekeFpga.sv").read_text()
        top_ports = top_sv.split(");", 1)[0]
        assert re.search(r"\bDitDahA1StressGen\b", top_sv), f"Missing DitDahA1StressGen instance in {profile}"
        assert "dma_aw_valid" not in top_ports, f"External DMA port should not be exposed when StressGen owns DMA ({profile})"
        assert ".dma_aw_valid" in top_sv and ".dmaAxi_aw_valid" in top_sv, f"Missing internal StressGen -> CPU DMA wiring in {profile}"
        assert (fpga_sv / "DitDahA1StressGen.sv").is_file()

        shutil.copy2(sv_dir / "syntheke_spec.json", fpga_sv / "syntheke_spec.json")
        shutil.copy2(sv_dir / "metadata.json", fpga_sv / "metadata.json")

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
            "svFiles": len(sv_files),
            "replacedStorageArrays": manifest["replacedCount"],
            "fpgaSvDir": str(fpga_sv),
        }
        print(
            f"  PASS {profile}: {len(sv_files)} SV files, "
            f"{manifest['replacedCount']} StorageArrays replaced, Verilator lint clean"
        )

    return results


def run_test_3_verilator_cosim(work_dir: Path, profile: str, fpga_sv: Path, hart_count: int) -> dict:
    print(f"[Test 3] Fast Verilator full-SoC StressGen co-simulation ({profile}, {hart_count}h)...")
    sim_dir = work_dir / f"sim-{profile}"
    if sim_dir.exists():
        shutil.rmtree(sim_dir)
    sim_dir.mkdir(parents=True)

    fw_bin = sim_dir / f"stress_{hart_count}h.bin"
    fw_bin.write_bytes(build_stress_firmware(hart_count))

    tb_cpp = sim_dir / "tb_main.cpp"
    tb_cpp.write_text(VERILATOR_TB_CPP)

    obj_dir = sim_dir / "obj_dir"
    sv_files = [str(fpga_sv / line.strip()) for line in (fpga_sv / "filelist.f").read_text().splitlines() if line.strip()]
    jobs = str(min(4, os.cpu_count() or 2))

    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "-j", jobs,
            "--build-jobs", jobs,
            "--x-assign", "fast",
            "--x-initial", "fast",
            "--noassert",
            "-O1",
            "-CFLAGS", "-O1",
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
            "--top-module", "DitDahA1SynthekeFpga",
            "--Mdir", str(obj_dir),
            *sv_files,
            str(tb_cpp),
        ],
        check=True,
    )

    sim_bin = obj_dir / "VDitDahA1SynthekeFpga"
    proc = subprocess.run([str(sim_bin), str(fw_bin), "2500000"], capture_output=True, text=True, check=True)
    cycles = 0
    framing_errors = -1
    telemetry: dict[str, int] = {}
    in_uart = False
    passed = False
    for line in proc.stdout.splitlines():
        if line.startswith("SIM_CYCLES="):
            cycles = int(line.split("=", 1)[1])
        elif line.startswith("FRAMING_ERRORS="):
            framing_errors = int(line.split("=", 1)[1])
        elif line == "UART_BEGIN":
            in_uart = True
        elif line == "UART_END":
            in_uart = False
        elif in_uart:
            if line == "STRESS-PASS":
                passed = True
            elif "=" in line:
                k, v = line.split("=", 1)
                telemetry[k] = int(v, 16)

    assert passed and framing_errors == 0
    assert (telemetry["PA_STATUS"] & 0x5) == 0x4, f"Expected dma_busy=0 & corner_sweep_done=1, got 0x{telemetry['PA_STATUS']:x}"
    assert (telemetry["PB_STATUS"] & 0x1) == 0x0, f"Expected HotLine dma_busy=0, got 0x{telemetry['PB_STATUS']:x}"
    assert telemetry["PA_ERR"] == 0 and telemetry["PB_ERR"] == 0
    assert telemetry["PA_WR_TXNS"] >= 40 and telemetry["PA_RD_TXNS"] >= 40
    assert telemetry["PB_WR_TXNS"] >= 32 and telemetry["PB_RD_TXNS"] >= 32
    assert telemetry["PA_IRQ_FIRED"] > 0 and telemetry["PB_IRQ_FIRED"] > 0
    assert telemetry["CPU_IRQS"] >= 20 and telemetry["IRQ_MASK"] == 0x3C
    assert telemetry["AMO_VAL"] == HOTLINE_ITERS * hart_count
    assert telemetry["LRSC0_VAL"] == HOTLINE_ITERS
    assert telemetry["LRSC1_VAL"] == (HOTLINE_ITERS if hart_count > 1 else 0)
    assert telemetry["SENTINEL"] == SENTINEL_VAL

    res = {
        "cycles": cycles,
        "framingErrors": framing_errors,
        "telemetry": {k: (f"0x{v:x}" if k in ("PA_MISR", "PA_STATUS", "PB_STATUS", "IRQ_MASK", "SENTINEL") else v) for k, v in telemetry.items()},
    }
    print(f"  PASS {profile}: {json.dumps(res)}")
    return res


def main() -> int:
    default_work = Path(tempfile.gettempdir()) / "ditdah-stress-verify"
    parser = argparse.ArgumentParser(description="Verify DitDah-A1 Syntheke Coherent DMA + IRQ StressGen.")
    parser.add_argument("--work-dir", type=Path, default=default_work)
    args = parser.parse_args()

    work_dir = args.work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    summary: dict = {}
    summary["test1_negotiation"] = run_test_1_negotiation(work_dir)
    summary["test2_elaboration_fpga_mem"] = run_test_2_elaborate_and_fpga_mem(work_dir)
    summary["test3_verilator_1h"] = run_test_3_verilator_cosim(
        work_dir, "1h-stress-sim", Path(summary["test2_elaboration_fpga_mem"]["1h-stress-sim"]["fpgaSvDir"]), 1
    )
    summary["test3_verilator_2h"] = run_test_3_verilator_cosim(
        work_dir, "2h-stress-sim", Path(summary["test2_elaboration_fpga_mem"]["2h-stress-sim"]["fpgaSvDir"]), 2
    )

    summary_path = work_dir / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"\nALL STRESSGEN VERIFICATION TESTS PASSED -> {summary_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
