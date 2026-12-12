#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""End-to-end verification for SECDED ECC, RERI 1.0, Smrnmi, Q-Channel power control, per-hart reset, and DFT."""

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
from typing import Dict, List, Optional

ROOT = Path(__file__).resolve().parent.parent


# ---------------------------------------------------------------------------
# Minimal RV64I + Zicsr + Privileged + Smrnmi instruction encoder
# ---------------------------------------------------------------------------

def _u(val: int, bits: int) -> int:
    return val & ((1 << bits) - 1)


def lui(rd: int, imm20: int) -> int:
    return (_u(imm20, 20) << 12) | (_u(rd, 5) << 7) | 0x37


def addi(rd: int, rs1: int, imm12: int) -> int:
    return (_u(imm12, 12) << 20) | (_u(rs1, 5) << 15) | (0 << 12) | (_u(rd, 5) << 7) | 0x13


def ori(rd: int, rs1: int, imm12: int) -> int:
    return (_u(imm12, 12) << 20) | (_u(rs1, 5) << 15) | (6 << 12) | (_u(rd, 5) << 7) | 0x13


def andi(rd: int, rs1: int, imm12: int) -> int:
    return (_u(imm12, 12) << 20) | (_u(rs1, 5) << 15) | (7 << 12) | (_u(rd, 5) << 7) | 0x13


def slli(rd: int, rs1: int, shamt: int) -> int:
    return (_u(shamt, 6) << 20) | (_u(rs1, 5) << 15) | (1 << 12) | (_u(rd, 5) << 7) | 0x13


def srli(rd: int, rs1: int, shamt: int) -> int:
    return (_u(shamt, 6) << 20) | (_u(rs1, 5) << 15) | (5 << 12) | (_u(rd, 5) << 7) | 0x13


def ld(rd: int, rs1: int, imm12: int = 0) -> int:
    return (_u(imm12, 12) << 20) | (_u(rs1, 5) << 15) | (3 << 12) | (_u(rd, 5) << 7) | 0x03


def sd(rs2: int, rs1: int, imm12: int = 0) -> int:
    imm = _u(imm12, 12)
    return ((imm >> 5) << 25) | (_u(rs2, 5) << 20) | (_u(rs1, 5) << 15) | (3 << 12) | ((imm & 0x1f) << 7) | 0x23


def sw(rs2: int, rs1: int, imm12: int = 0) -> int:
    imm = _u(imm12, 12)
    return ((imm >> 5) << 25) | (_u(rs2, 5) << 20) | (_u(rs1, 5) << 15) | (2 << 12) | ((imm & 0x1f) << 7) | 0x23


def beq(rs1: int, rs2: int, off: int) -> int:
    imm = _u(off, 13)
    return (
        (((imm >> 12) & 1) << 31)
        | (((imm >> 5) & 0x3f) << 25)
        | (_u(rs2, 5) << 20)
        | (_u(rs1, 5) << 15)
        | (0 << 12)
        | (((imm >> 1) & 0xf) << 8)
        | (((imm >> 11) & 1) << 7)
        | 0x63
    )


def bne(rs1: int, rs2: int, off: int) -> int:
    imm = _u(off, 13)
    return (
        (((imm >> 12) & 1) << 31)
        | (((imm >> 5) & 0x3f) << 25)
        | (_u(rs2, 5) << 20)
        | (_u(rs1, 5) << 15)
        | (1 << 12)
        | (((imm >> 1) & 0xf) << 8)
        | (((imm >> 11) & 1) << 7)
        | 0x63
    )


def blt(rs1: int, rs2: int, off: int) -> int:
    imm = _u(off, 13)
    return (
        (((imm >> 12) & 1) << 31)
        | (((imm >> 5) & 0x3f) << 25)
        | (_u(rs2, 5) << 20)
        | (_u(rs1, 5) << 15)
        | (4 << 12)
        | (((imm >> 1) & 0xf) << 8)
        | (((imm >> 11) & 1) << 7)
        | 0x63
    )


def jal(rd: int, off: int) -> int:
    imm = _u(off, 21)
    return (
        (((imm >> 20) & 1) << 31)
        | (((imm >> 1) & 0x3ff) << 21)
        | (((imm >> 11) & 1) << 20)
        | (((imm >> 12) & 0xff) << 12)
        | (_u(rd, 5) << 7)
        | 0x6f
    )


def csrrw(rd: int, csr: int, rs1: int) -> int:
    return (_u(csr, 12) << 20) | (_u(rs1, 5) << 15) | (1 << 12) | (_u(rd, 5) << 7) | 0x73


def csrrs(rd: int, csr: int, rs1: int) -> int:
    return (_u(csr, 12) << 20) | (_u(rs1, 5) << 15) | (2 << 12) | (_u(rd, 5) << 7) | 0x73


def csrrsi(rd: int, csr: int, uimm: int) -> int:
    return (_u(csr, 12) << 20) | (_u(uimm, 5) << 15) | (6 << 12) | (_u(rd, 5) << 7) | 0x73


def csrrci(rd: int, csr: int, uimm: int) -> int:
    return (_u(csr, 12) << 20) | (_u(uimm, 5) << 15) | (7 << 12) | (_u(rd, 5) << 7) | 0x73


def nop() -> int:
    return addi(0, 0, 0)


def ecall() -> int:
    return 0x00000073


def mret() -> int:
    return 0x30200073


def mnret() -> int:
    return 0x70200073


def wfi() -> int:
    return 0x10500073


def fence() -> int:
    return 0x0ff0000f


def li32(rd: int, val: int) -> List[int]:
    val32 = _u(val, 32)
    lo = val32 & 0xfff
    if lo >= 0x800:
        lo_s = lo - 0x1000
        hi = ((val32 + 0x1000) >> 12) & 0xfffff
    else:
        lo_s = lo
        hi = (val32 >> 12) & 0xfffff
    insns: List[int] = []
    if hi != 0:
        insns.append(lui(rd, hi))
        if lo_s != 0:
            insns.append(addi(rd, rd, lo_s))
    else:
        insns.append(addi(rd, 0, lo_s))
    return insns


def li64(rd: int, val: int) -> List[int]:
    v = _u(val, 64)
    if v < 0x80000000:
        return li32(rd, v)
    hi = (v >> 32) & 0xffffffff
    lo = v & 0xffffffff
    # Build upper 32, shift left 32, add/or lower chunks cleanly using 11-bit steps.
    insns = li32(rd, hi)
    insns.append(slli(rd, rd, 11))
    insns.append(ori(rd, rd, (lo >> 21) & 0x7ff))
    insns.append(slli(rd, rd, 11))
    insns.append(ori(rd, rd, (lo >> 10) & 0x7ff))
    insns.append(slli(rd, rd, 10))
    insns.append(ori(rd, rd, lo & 0x3ff))
    return insns


def build_soc_program() -> Dict[int, int]:
    """Assemble a 2-hart RV64 machine-code image exercising all RAS & power features.

    Memory map:
      0x0000: Hart 0 main program
      0x0600: RNMI trap handler (rnmiVector = 0x600)
      0x0800: M-mode trap handler (mtvec = 0x800, receives ecall from S-mode)
      0x0900: S-mode payload (entered via mret, interrupted by external RNMI, exits via ecall)
      0x0a00: Hart 1 independent reset entry (resetVector_1 = 0xa00)
      0x1000..0x1040: Shared RAM scratch & flags
      0x1000_0000: RERI 1.0 MMIO bank
      0x1000_1000: Testbench mailbox register
    """
    mem: Dict[int, int] = {}

    def emit_at(base: int, words: List[int]) -> None:
        for idx, word in enumerate(words):
            addr = base + idx * 4
            assert addr not in mem, f"Address overlap at 0x{addr:x}"
            mem[addr] = word & 0xffffffff

    CSR_MSTATUS = 0x300
    CSR_MTVEC = 0x305
    CSR_MSCRATCH = 0x340
    CSR_MEPC = 0x341
    CSR_MCAUSE = 0x342
    CSR_MNSCRATCH = 0x740
    CSR_MNEPC = 0x741
    CSR_MNCAUSE = 0x742
    CSR_MNSTATUS = 0x744

    RERI_BASE = 0x10000000
    MBOX_ADDR = 0x10001000
    SHARED_BASE = 0x1000

    # Register conventions for Hart 0:
    # x10 (a0) = SHARED_BASE (0x1000)
    # x11 (a1) = RERI_BASE   (0x10000000)
    # x12 (a2) = MBOX_ADDR   (0x10001000)
    # x1..x9   = temporaries (x20..x27 saved across RNMI check)

    # Helper to emit fail(code): writes 0xdead0000 | code to mailbox and spins.
    def emit_fail_branch_ne(insns: List[int], r1: int, r2: int, code: int) -> None:
        # beq r1, r2, +ok; li t6, 0xdead0000|code; sd t6, 0(a2); jal x0, 0
        fail_seq = li32(31, 0xdead0000 | code) + [sd(31, 12, 0), jal(0, 0)]
        insns.append(beq(r1, r2, (len(fail_seq) + 1) * 4))
        insns.extend(fail_seq)

    def emit_fail_branch_eq(insns: List[int], r1: int, r2: int, code: int) -> None:
        fail_seq = li32(31, 0xdead0000 | code) + [sd(31, 12, 0), jal(0, 0)]
        insns.append(bne(r1, r2, (len(fail_seq) + 1) * 4))
        insns.extend(fail_seq)

    # ------------------------------------------------------------------
    # Hart 0 main @ 0x0000
    # ------------------------------------------------------------------
    h0: List[int] = []
    h0 += li32(10, SHARED_BASE)
    h0 += li32(11, RERI_BASE)
    h0 += li32(12, MBOX_ADDR)

    # Set mtvec = 0x800
    h0 += li32(1, 0x800)
    h0.append(csrrw(0, CSR_MTVEC, 1))

    # --- Test 1: Per-Hart Independent Reset ---
    # Write magic 0x1122334455667788 to SHARED_BASE+0, verify SHARED_BASE+8 == 0 (hart 1 held in reset)
    h0 += li64(1, 0x1122334455667788)
    h0.append(sd(1, 10, 0))
    h0.append(fence())
    h0.append(ld(2, 10, 8))
    emit_fail_branch_ne(h0, 2, 0, 0x01)

    # Release Hart 1 (CMD = 1) and wait until SHARED_BASE+8 == 1 and Hart 1 is actively streaming (SHARED_BASE+0x28 >= 2)
    h0.append(addi(1, 0, 1))
    h0.append(sd(1, 12, 0))
    wait1_idx = len(h0)
    h0.append(ld(2, 10, 8))
    h0.append(addi(3, 0, 1))
    h0.append(bne(2, 3, -((len(h0) - wait1_idx) * 4)))

    # Mid-traffic independent Hart 1 reset stress (3 resets while Hart 1 actively streams cache-line loads/stores
    # and Hart 0 concurrently accesses coherent memory!)
    for target_boot in (2, 3, 4):
        # Wait until Hart 1 streaming counter (SHARED_BASE+0x28) advances past 2 so Hart 1 is mid-traffic!
        wait_stream = len(h0)
        h0.append(ld(2, 10, 0x28))
        h0.append(addi(3, 0, 2))
        h0.append(blt(2, 3, -((len(h0) - wait_stream) * 4)))
        # Reset streaming counter to 0, immediately fire Hart 1 warm reset (CMD = 2) mid-traffic!
        h0.append(sd(0, 10, 0x28))
        h0.append(addi(1, 0, 2))
        h0.append(sd(1, 12, 0))
        # Concurrently exercise Hart 0 coherent loads/stores across distinct cache lines during Hart 1 drain/reboot
        h0.append(addi(4, 0, target_boot))
        h0.append(sd(4, 10, 0x300))
        h0.append(sd(4, 10, 0x340))
        h0.append(ld(5, 10, 0x300))
        emit_fail_branch_ne(h0, 5, 4, 0x01)
        h0.append(ld(5, 10, 0x340))
        emit_fail_branch_ne(h0, 5, 4, 0x01)
        wait_boot = len(h0)
        h0.append(ld(2, 10, 8))
        h0.append(addi(3, 0, target_boot))
        h0.append(bne(2, 3, -((len(h0) - wait_boot) * 4)))

    # Allow Hart 1 to park in WFI for the later Q-Channel quiesce test
    h0.append(addi(1, 0, 1))
    h0.append(sd(1, 10, 0x20))
    h0.append(fence())

    # --- Test 2: SECDED 1-bit CE -> RERI 1.0 capture -> RDIP/SINV clear ---
    # Check bank_info[63:56] == 1 (RERI 1.0), bank_info[31:16] == 4, valid_summary == 0x1 (bit 0 = supported)
    h0.append(ld(1, 11, 0x008))
    h0.append(srli(2, 1, 56))
    h0.append(addi(3, 0, 1))
    emit_fail_branch_ne(h0, 2, 3, 0x02)
    h0.append(srli(1, 1, 16))
    h0.append(andi(1, 1, 0xff))
    h0.append(addi(2, 0, 4))
    emit_fail_branch_ne(h0, 1, 2, 0x02)
    h0.append(ld(1, 11, 0x010))
    h0.append(addi(2, 0, 1))
    emit_fail_branch_ne(h0, 1, 2, 0x03)

    # Trigger 1-bit ECC injection (CMD = 3)
    h0.append(addi(1, 0, 3))
    h0.append(sd(1, 12, 0))
    h0 += [nop()] * 4
    # Check valid_summary == 0x3 (bit 0 = supported, bit 1 = rec0 valid)
    h0.append(ld(1, 11, 0x010))
    h0.append(addi(2, 0, 3))
    emit_fail_branch_ne(h0, 1, 2, 0x04)
    # Check status_0 RERI 1.0 layout: v=0, ce=1, ue=3, mo=6, iv=11, av=12, rdip=23, cec=63:48
    h0.append(ld(1, 11, 0x048))
    h0.append(andi(2, 1, 0x4f))
    h0.append(addi(3, 0, 0x03))  # v=1, ce=1, ue=0, mo=0
    emit_fail_branch_ne(h0, 2, 3, 0x05)
    h0.append(srli(2, 1, 11))
    h0.append(andi(2, 2, 0x3))
    h0.append(addi(3, 0, 0x3))   # iv=1, av=1
    emit_fail_branch_ne(h0, 2, 3, 0x05)
    h0.append(srli(2, 1, 23))
    h0.append(andi(2, 2, 0x1))
    h0.append(addi(3, 0, 0x1))   # rdip=1
    emit_fail_branch_ne(h0, 2, 3, 0x05)
    # Check ceCount (status_0[63:48]) == 1
    h0.append(srli(2, 1, 48))
    h0.append(andi(2, 2, 0xff))
    h0.append(addi(3, 0, 1))
    emit_fail_branch_ne(h0, 2, 3, 0x06)
    # Check addr_0 == 0x80001234
    h0.append(ld(1, 11, 0x050))
    h0 += li32(2, 0x80001234)
    h0.append(slli(2, 2, 32))
    h0.append(srli(2, 2, 32))
    emit_fail_branch_ne(h0, 1, 2, 0x07)
    # Check info_0[7:0] (syndrome) != 0
    h0.append(ld(1, 11, 0x058))
    h0.append(andi(1, 1, 0xff))
    emit_fail_branch_eq(h0, 1, 0, 0x08)
    # RERI 1.0: direct writes to status_0 while valid MUST be ignored (valid_summary stays 0x3)
    h0.append(sd(0, 11, 0x048))
    h0.append(addi(1, 0, 0x3f))
    h0.append(sd(1, 11, 0x048))
    h0.append(ld(1, 11, 0x010))
    h0.append(addi(2, 0, 3))
    emit_fail_branch_ne(h0, 1, 2, 0x09)
    # RERI 1.0 RDIP/SINV invalidate via control_0 upper word (0x044, sinv = bit 16) -> valid_summary == 0x1
    h0 += li32(1, 0x10000)
    h0.append(sw(1, 11, 0x044))
    h0.append(ld(1, 11, 0x010))
    h0.append(addi(2, 0, 1))
    emit_fail_branch_ne(h0, 1, 2, 0x0a)

    # --- Test 3: SECDED 2-bit UE -> RERI -> Smrnmi defer while NMIE=0 -> trap -> mnret ---
    # Save sentinel values into mepc/mcause/mscratch to prove RNMI preserves them
    h0 += li32(1, 0x12340)
    h0.append(csrrw(0, CSR_MEPC, 1))
    h0.append(addi(1, 0, 0x55))
    h0.append(csrrw(0, CSR_MCAUSE, 1))
    h0 += li32(1, 0xaaaa)
    h0.append(csrrw(0, CSR_MSCRATCH, 1))
    # Verify reset mnstatus.NMIE (bit 3) == 0
    h0.append(csrrs(1, CSR_MNSTATUS, 0))
    h0.append(andi(1, 1, 0x8))
    emit_fail_branch_ne(h0, 1, 0, 0x0b)
    # Inject 2-bit UE while NMIE==0 (CMD = 4): must NOT trap yet!
    h0.append(addi(1, 0, 4))
    h0.append(sd(1, 12, 0))
    h0 += [nop()] * 8
    # Flag at SHARED_BASE+0x10 must still be 0 (RNMI deferred!)
    h0.append(ld(1, 10, 0x10))
    emit_fail_branch_ne(h0, 1, 0, 0x0c)
    # Enable NMIE (bit 3 of mnstatus) -> RNMI fires immediately into 0x600!
    h0.append(csrrsi(0, CSR_MNSTATUS, 8))
    h0 += [nop()] * 4
    # After mnret resumes here: check handler ran (SHARED_BASE+0x10 == 0x12345678)
    h0.append(ld(1, 10, 0x10))
    h0 += li32(2, 0x12345678)
    emit_fail_branch_ne(h0, 1, 2, 0x0d)
    # Verify NMIE == 1 and MNPP (mnstatus[12:11]) was reset to U-mode (0) by mnret per Smrnmi 1.0!
    h0.append(csrrs(1, CSR_MNSTATUS, 0))
    h0.append(andi(3, 1, 0x8))
    h0.append(addi(2, 0, 8))
    emit_fail_branch_ne(h0, 3, 2, 0x0e)
    h0.append(srli(3, 1, 11))
    h0.append(andi(3, 3, 3))
    emit_fail_branch_ne(h0, 3, 0, 0x13)
    # Verify RERI SINV invalidate (done in RNMI handler) cleared stUe/stCe too:
    # status_0 & 0x4f must be 0, and injecting a CE now must NOT trigger a spurious RNMI!
    h0.append(ld(1, 11, 0x048))
    h0.append(andi(1, 1, 0x4f))
    emit_fail_branch_ne(h0, 1, 0, 0x14)
    h0.append(addi(1, 0, 3))
    h0.append(sd(1, 12, 0))
    h0 += [nop()] * 4
    h0.append(ld(1, 11, 0x048))
    h0.append(andi(2, 1, 0x4f))
    h0.append(addi(3, 0, 0x03))  # v=1, ce=1, ue=0, mo=0
    emit_fail_branch_ne(h0, 2, 3, 0x15)
    h0.append(ld(1, 10, 0x30))  # RERI UE RNMI count must remain 1 (no spurious UE RNMI!)
    h0.append(addi(3, 0, 1))
    emit_fail_branch_ne(h0, 1, 3, 0x16)
    h0 += li32(1, 0x10000)
    h0.append(sw(1, 11, 0x044))
    # Attempt to clear NMIE via software csrrci: MUST remain 1!
    h0.append(csrrci(0, CSR_MNSTATUS, 8))
    h0.append(csrrs(1, CSR_MNSTATUS, 0))
    h0.append(andi(1, 1, 0x8))
    h0.append(addi(2, 0, 8))
    emit_fail_branch_ne(h0, 1, 2, 0x0f)
    # Verify mepc/mcause/mscratch were NOT clobbered by RNMI!
    h0.append(csrrs(1, CSR_MEPC, 0))
    h0 += li32(2, 0x12340)
    emit_fail_branch_ne(h0, 1, 2, 0x10)
    h0.append(csrrs(1, CSR_MCAUSE, 0))
    h0.append(addi(2, 0, 0x55))
    emit_fail_branch_ne(h0, 1, 2, 0x11)
    h0.append(csrrs(1, CSR_MSCRATCH, 0))
    h0 += li32(2, 0xaaaa)
    emit_fail_branch_ne(h0, 1, 2, 0x12)

    # --- Test 4: S-mode interrupted by external RNMI -> MNPP==1 -> mnret -> S-mode ecall ---
    # Drop to S-mode at 0x900 via mret (S-mode itself triggers CMD = 5 once running in S-mode)
    h0 += li32(1, 0x800)  # mstatus.MPP = 1 (Supervisor)
    h0.append(csrrw(0, CSR_MSTATUS, 1))
    h0 += li32(1, 0x900)
    h0.append(csrrw(0, CSR_MEPC, 1))
    h0.append(mret())

    # ------------------------------------------------------------------
    # RNMI Handler @ 0x0600 (rnmiVector = 0x600)
    # ------------------------------------------------------------------
    rnmi: List[int] = []
    # Uses x28 (t3), x29 (t4), x30 (t5) so main regs x1..x12 remain intact!
    # Verify NMIE == 0 inside handler
    rnmi.append(csrrs(28, CSR_MNSTATUS, 0))
    rnmi.append(andi(29, 28, 0x8))
    emit_fail_branch_ne(rnmi, 29, 0, 0x20)
    # Verify mnscratch RW works
    rnmi += li32(29, 0x5a5a)
    rnmi.append(csrrw(0, CSR_MNSCRATCH, 29))
    rnmi.append(csrrs(30, CSR_MNSCRATCH, 0))
    emit_fail_branch_ne(rnmi, 29, 30, 0x21)
    # Check mncause[63] == 1 (interrupt bit)
    rnmi.append(csrrs(29, CSR_MNCAUSE, 0))
    rnmi.append(srli(30, 29, 63))
    rnmi.append(addi(28, 0, 1))
    emit_fail_branch_ne(rnmi, 30, 28, 0x22)
    # Branch based on cause: 1 -> RERI UE, 0x2a -> external RNMI from S-mode
    rnmi.append(andi(29, 29, 0xff))
    rnmi.append(addi(30, 0, 1))
    # Build branch bodies first to know exact offsets
    ext_body: List[int] = []
    # External RNMI (cause == 0x2a): check MNPP (mnstatus[12:11]) == 1 (Supervisor)
    ext_body.append(addi(30, 0, 0x2a))
    emit_fail_branch_ne(ext_body, 29, 30, 0x23)
    ext_body.append(csrrs(28, CSR_MNSTATUS, 0))
    ext_body.append(srli(28, 28, 11))
    ext_body.append(andi(28, 28, 3))
    ext_body.append(addi(30, 0, 1))
    emit_fail_branch_ne(ext_body, 28, 30, 0x24)
    # Clear external RNMI via mailbox CMD = 6 and record flag at SHARED_BASE+0x18 = 1
    ext_body.append(addi(28, 0, 6))
    ext_body.append(sd(28, 12, 0))
    ext_body.append(addi(28, 0, 1))
    ext_body.append(sd(28, 10, 0x18))
    ext_body.append(mnret())

    reri_body: List[int] = []
    # RERI 1.0 UE (cause == 1): verify status_0.v (bit 0) == 1, ce (bit 1) == 0, ue (bit 3) == 1 and addr_0 == 0x90005678
    reri_body.append(ld(28, 11, 0x048))
    reri_body.append(andi(28, 28, 0xf))
    reri_body.append(addi(30, 0, 0x9))  # v=1, ce=0, ue=1
    emit_fail_branch_ne(reri_body, 28, 30, 0x25)
    reri_body.append(ld(28, 11, 0x050))
    reri_body += li32(30, 0x90005678)
    reri_body.append(slli(30, 30, 32))
    reri_body.append(srli(30, 30, 32))
    emit_fail_branch_ne(reri_body, 28, 30, 0x26)
    # Clear RERI status_0 via control_0 upper-word SINV=1 (0x044 <- 0x10000) -> clears v, ce, ue, mo, av, iv and drops ueRnmi!
    reri_body += li32(28, 0x10000)
    reri_body.append(sw(28, 11, 0x044))
    # Increment RERI UE RNMI counter at SHARED_BASE+0x30
    reri_body.append(ld(28, 10, 0x30))
    reri_body.append(addi(28, 28, 1))
    reri_body.append(sd(28, 10, 0x30))
    # Mark RNMI UE handled at SHARED_BASE+0x10 = 0x12345678
    reri_body += li32(28, 0x12345678)
    reri_body.append(sd(28, 10, 0x10))
    reri_body.append(mnret())

    rnmi.append(bne(29, 30, (len(reri_body) + 1) * 4))
    rnmi.extend(reri_body)
    rnmi.extend(ext_body)

    # ------------------------------------------------------------------
    # M-mode trap handler @ 0x0800 (receives S-mode ecall -> cause 9)
    # ------------------------------------------------------------------
    mtvec_h: List[int] = []
    mtvec_h.append(csrrs(1, CSR_MCAUSE, 0))
    mtvec_h.append(addi(2, 0, 9))  # Environment call from S-mode
    emit_fail_branch_ne(mtvec_h, 1, 2, 0x30)
    # Verify S-mode RNMI handler ran (SHARED_BASE+0x18 == 1)
    mtvec_h.append(ld(1, 10, 0x18))
    mtvec_h.append(addi(2, 0, 1))
    emit_fail_branch_ne(mtvec_h, 1, 2, 0x31)
    # --- Test 5: Q-Channel deny while active (CMD = 7), then PASS_AND_SLEEP (0x55aa) + WFI ---
    mtvec_h.append(addi(1, 0, 7))
    mtvec_h.append(sd(1, 12, 0))
    mtvec_h += [nop()] * 16
    mtvec_h += li32(1, 0x55aa)
    mtvec_h.append(sd(1, 12, 0))
    mtvec_h.append(wfi())
    mtvec_h.append(jal(0, -4))

    # ------------------------------------------------------------------
    # S-mode payload @ 0x0900: trigger external RNMI while in S-mode, spin until handled, then ecall!
    # ------------------------------------------------------------------
    smode: List[int] = []
    smode.append(addi(1, 0, 5))
    smode.append(sd(1, 12, 0))
    smode.append(ld(1, 10, 0x18))
    smode.append(beq(1, 0, -4))
    smode.append(ecall())
    smode.append(jal(0, 0))

    # ------------------------------------------------------------------
    # Hart 1 independent reset entry @ 0x0a00
    # ------------------------------------------------------------------
    h1: List[int] = []
    h1 += li32(10, SHARED_BASE)
    # Verify Hart 0's magic at SHARED_BASE+0 == 0x1122334455667788
    h1.append(ld(1, 10, 0))
    h1 += li64(2, 0x1122334455667788)
    # If mismatch, write 0x7ff to SHARED_BASE+8; else increment SHARED_BASE+8
    h1.append(beq(1, 2, 12))
    h1.append(addi(3, 0, 0x7ff))
    h1.append(sd(3, 10, 8))
    h1.append(ld(3, 10, 8))
    h1.append(addi(3, 3, 1))
    h1.append(sd(3, 10, 8))
    h1.append(fence())
    # Actively stream cache-line loads/stores across 8 distinct lines while SHARED_BASE+0x20 == 0!
    stream_loop = len(h1)
    for off in (0x100, 0x140, 0x180, 0x1c0, 0x200, 0x240, 0x280, 0x2c0):
        h1.append(ld(4, 10, off))
        h1.append(addi(4, 4, 1))
        h1.append(sd(4, 10, off))
    h1.append(ld(5, 10, 0x28))
    h1.append(addi(5, 5, 1))
    h1.append(sd(5, 10, 0x28))
    h1.append(ld(6, 10, 0x20))
    h1.append(beq(6, 0, -((len(h1) - stream_loop) * 4)))
    h1.append(wfi())
    h1.append(jal(0, -4))

    assert len(h0) * 4 <= 0x600, f"h0 too large: {len(h0) * 4:#x}"
    assert len(rnmi) * 4 <= 0x200, f"rnmi too large: {len(rnmi) * 4:#x}"
    assert len(mtvec_h) * 4 <= 0x100, f"mtvec_h too large: {len(mtvec_h) * 4:#x}"
    assert len(smode) * 4 <= 0x100, f"smode too large: {len(smode) * 4:#x}"

    emit_at(0x0000, h0)
    emit_at(0x0600, rnmi)
    emit_at(0x0800, mtvec_h)
    emit_at(0x0900, smode)
    emit_at(0x0a00, h1)
    return mem


# ---------------------------------------------------------------------------
# SystemVerilog & C++ Harnesses
# ---------------------------------------------------------------------------

SOC_TB_SV = """\
// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module ras_power_soc_tb(
  input  logic        clock,
  input  logic        reset,
  output logic        done,
  output logic        passed,
  output logic [31:0] fail_code,
  output logic [31:0] checks_passed
);
  // AXI4 128-bit memory + MMIO interconnect
  logic         axi_aw_ready, axi_aw_valid;
  logic [55:0]  axi_aw_bits_addr;
  logic         axi_aw_bits_id;
  logic [7:0]   axi_aw_bits_len;
  logic [2:0]   axi_aw_bits_size;
  logic [1:0]   axi_aw_bits_burst;
  logic         axi_aw_bits_lock;
  logic [3:0]   axi_aw_bits_cache;
  logic [2:0]   axi_aw_bits_prot;
  logic [3:0]   axi_aw_bits_qos;
  logic         axi_w_ready, axi_w_valid;
  logic [127:0] axi_w_bits_data;
  logic [15:0]  axi_w_bits_strb;
  logic         axi_w_bits_last;
  logic         axi_b_ready, axi_b_valid;
  logic [1:0]   axi_b_bits_resp;
  logic         axi_b_bits_id;
  logic         axi_ar_ready, axi_ar_valid;
  logic [55:0]  axi_ar_bits_addr;
  logic         axi_ar_bits_id;
  logic [7:0]   axi_ar_bits_len;
  logic [2:0]   axi_ar_bits_size;
  logic [1:0]   axi_ar_bits_burst;
  logic         axi_ar_bits_lock;
  logic [3:0]   axi_ar_bits_cache;
  logic [2:0]   axi_ar_bits_prot;
  logic [3:0]   axi_ar_bits_qos;
  logic         axi_r_ready, axi_r_valid;
  logic [127:0] axi_r_bits_data;
  logic [1:0]   axi_r_bits_resp;
  logic         axi_r_bits_id;
  logic         axi_r_bits_last;

  logic         status_trap, status_busy, status_sleep;
  logic         hartSleep_0, hartSleep_1;
  logic         rnmi_0_pending, rnmi_1_pending;
  logic [62:0]  rnmi_0_cause, rnmi_1_cause;
  logic         eccInject_valid;
  logic [63:0]  eccInject_data;
  logic [71:0]  eccInject_flipMask;
  logic [63:0]  eccInject_addr;
  logic [7:0]   eccInject_sourceId;
  logic         eccReport_valid, eccReport_uncorrected, eccReport_addrValid;
  logic [63:0]  eccReport_addr;
  logic [7:0]   eccReport_syndrome, eccReport_errorCode, eccReport_sourceId;
  logic         reri_req_ready, reri_req_valid;
  logic [63:0]  reri_req_addr, reri_req_data;
  logic [2:0]   reri_req_size;
  logic [7:0]   reri_req_mask, reri_req_tag;
  logic         reri_req_write;
  logic         reri_resp_ready, reri_resp_valid;
  logic [63:0]  reri_resp_data;
  logic         reri_resp_fault, reri_resp_last;
  logic [7:0]   reri_resp_tag;
  logic         reriCeIrq, reriUeRnmi;
  logic         power_qreqn, power_qacceptn, power_qdeny, power_qactive;
  logic         power_l2FlushReq, power_l2FlushDone, power_quiesceReq, power_clockGateEn;
  logic         hartReset_0, hartReset_1;
  logic         dft_scanEnable, dft_clockBypass, dft_ramBypass;

  DitDahA1 dut (
    .interrupts_0_software(1'b0),
    .interrupts_0_timer(1'b0),
    .interrupts_0_external(1'b0),
    .interrupts_1_software(1'b0),
    .interrupts_1_timer(1'b0),
    .interrupts_1_external(1'b0),
    .resetVector_0(64'h0000_0000_0000_0000),
    .resetVector_1(64'h0000_0000_0000_0a00),
    .clock(clock),
    .reset(reset),
    .axi_aw_ready(axi_aw_ready),
    .axi_aw_valid(axi_aw_valid),
    .axi_aw_bits_addr(axi_aw_bits_addr),
    .axi_aw_bits_id(axi_aw_bits_id),
    .axi_aw_bits_len(axi_aw_bits_len),
    .axi_aw_bits_size(axi_aw_bits_size),
    .axi_aw_bits_burst(axi_aw_bits_burst),
    .axi_aw_bits_lock(axi_aw_bits_lock),
    .axi_aw_bits_cache(axi_aw_bits_cache),
    .axi_aw_bits_prot(axi_aw_bits_prot),
    .axi_aw_bits_qos(axi_aw_bits_qos),
    .axi_w_ready(axi_w_ready),
    .axi_w_valid(axi_w_valid),
    .axi_w_bits_data(axi_w_bits_data),
    .axi_w_bits_strb(axi_w_bits_strb),
    .axi_w_bits_last(axi_w_bits_last),
    .axi_b_ready(axi_b_ready),
    .axi_b_valid(axi_b_valid),
    .axi_b_bits_resp(axi_b_bits_resp),
    .axi_b_bits_id(axi_b_bits_id),
    .axi_ar_ready(axi_ar_ready),
    .axi_ar_valid(axi_ar_valid),
    .axi_ar_bits_addr(axi_ar_bits_addr),
    .axi_ar_bits_id(axi_ar_bits_id),
    .axi_ar_bits_len(axi_ar_bits_len),
    .axi_ar_bits_size(axi_ar_bits_size),
    .axi_ar_bits_burst(axi_ar_bits_burst),
    .axi_ar_bits_lock(axi_ar_bits_lock),
    .axi_ar_bits_cache(axi_ar_bits_cache),
    .axi_ar_bits_prot(axi_ar_bits_prot),
    .axi_ar_bits_qos(axi_ar_bits_qos),
    .axi_r_ready(axi_r_ready),
    .axi_r_valid(axi_r_valid),
    .axi_r_bits_data(axi_r_bits_data),
    .axi_r_bits_resp(axi_r_bits_resp),
    .axi_r_bits_id(axi_r_bits_id),
    .axi_r_bits_last(axi_r_bits_last),
    .status_trap(status_trap),
    .status_busy(status_busy),
    .status_sleep(status_sleep),
    .hartSleep_0(hartSleep_0),
    .hartSleep_1(hartSleep_1),
    .rnmi_0_pending(rnmi_0_pending),
    .rnmi_0_cause(rnmi_0_cause),
    .rnmi_1_pending(rnmi_1_pending),
    .rnmi_1_cause(rnmi_1_cause),
    .eccInject_valid(eccInject_valid),
    .eccInject_data(eccInject_data),
    .eccInject_flipMask(eccInject_flipMask),
    .eccInject_addr(eccInject_addr),
    .eccInject_sourceId(eccInject_sourceId),
    .eccReport_valid(eccReport_valid),
    .eccReport_uncorrected(eccReport_uncorrected),
    .eccReport_addrValid(eccReport_addrValid),
    .eccReport_addr(eccReport_addr),
    .eccReport_syndrome(eccReport_syndrome),
    .eccReport_errorCode(eccReport_errorCode),
    .eccReport_sourceId(eccReport_sourceId),
    .reriMemory_request_ready(reri_req_ready),
    .reriMemory_request_valid(reri_req_valid),
    .reriMemory_request_bits_cacheOperation(2'b0),
    .reriMemory_request_bits_address(reri_req_addr),
    .reriMemory_request_bits_data(reri_req_data),
    .reriMemory_request_bits_size(reri_req_size),
    .reriMemory_request_bits_mask(reri_req_mask),
    .reriMemory_request_bits_tag(reri_req_tag),
    .reriMemory_request_bits_write(reri_req_write),
    .reriMemory_request_bits_fetch(1'b0),
    .reriMemory_request_bits_privileged(1'b1),
    .reriMemory_request_bits_atomic(1'b0),
    .reriMemory_request_bits_atomicOperation(5'b0),
    .reriMemory_request_bits_scEligible(1'b0),
    .reriMemory_request_bits_refillSize(3'b0),
    .reriMemory_response_ready(reri_resp_ready),
    .reriMemory_response_valid(reri_resp_valid),
    .reriMemory_response_bits_data(reri_resp_data),
    .reriMemory_response_bits_fault(reri_resp_fault),
    .reriMemory_response_bits_tag(reri_resp_tag),
    .reriMemory_response_bits_last(reri_resp_last),
    .reriCeIrq(reriCeIrq),
    .reriUeRnmi(reriUeRnmi),
    .power_qreqn(power_qreqn),
    .power_qacceptn(power_qacceptn),
    .power_qdeny(power_qdeny),
    .power_qactive(power_qactive),
    .power_l2FlushReq(power_l2FlushReq),
    .power_l2FlushDone(power_l2FlushDone),
    .power_quiesceReq(power_quiesceReq),
    .power_clockGateEn(power_clockGateEn),
    .hartReset_0(hartReset_0),
    .hartReset_1(hartReset_1),
    .dft_scanEnable(dft_scanEnable),
    .dft_clockBypass(dft_clockBypass),
    .dft_ramBypass(dft_ramBypass)
  );

  // 16 KiB byte-addressed RAM initialized from hex file
  logic [7:0] ram [0:16383];
  initial begin
    for (int i = 0; i < 16384; i++) ram[i] = 8'h0;
    $readmemh("soc_prog.hex", ram);
  end

  // Simple single-outstanding AXI read & write channels with RERI MMIO forwarding
  logic        rd_active, rd_is_reri, rd_reri_sent;
  logic [55:0] rd_addr;
  logic [7:0]  rd_rem;
  logic [2:0]  rd_size;
  logic        rd_id;

  logic        wr_active, wr_is_reri, wr_is_mbox, wr_reri_sent, wr_b_pending;
  logic [55:0] wr_addr;
  logic [2:0]  wr_size;
  logic        wr_id;
  logic [63:0] wr_reri_wdata;
  logic [7:0]  wr_reri_wmask;

  // Control state for asynchronous testbench actions
  logic [3:0]  hart1_rst_cnt;
  logic [5:0]  ext_rnmi_delay;
  logic [3:0]  qch_deny_state;
  logic [3:0]  qch_stop_state;
  logic        cpu_done_flag;
  logic        qch_deny_ok;
  logic        ce_seen_ok;
  logic        ue_seen_ok;

  assign axi_ar_ready = !rd_active && !wr_active;
  assign axi_aw_ready = !wr_active && !wr_b_pending && !rd_active;
  assign axi_w_ready  = wr_active && !wr_reri_sent;

  assign axi_b_valid     = wr_b_pending;
  assign axi_b_bits_resp = 2'b00;
  assign axi_b_bits_id   = wr_id;

  // Combinational RERI request/response mux (single transaction at a time)
  always_comb begin
    reri_req_valid = 1'b0;
    reri_req_addr  = 64'h0;
    reri_req_data  = 64'h0;
    reri_req_size  = 3'd3;
    reri_req_mask  = 8'hff;
    reri_req_tag   = 8'h0;
    reri_req_write = 1'b0;
    reri_resp_ready = 1'b0;

    if (rd_active && rd_is_reri) begin
      reri_req_valid = !rd_reri_sent;
      reri_req_addr  = {8'h0, rd_addr};
      reri_req_size  = rd_size;
      reri_req_write = 1'b0;
      reri_resp_ready = axi_r_ready;
    end else if (wr_active && wr_is_reri && wr_reri_sent) begin
      reri_req_valid = 1'b0;
      reri_resp_ready = 1'b1;
    end else if (wr_active && wr_is_reri && axi_w_valid) begin
      reri_req_valid = 1'b1;
      reri_req_addr  = {8'h0, wr_addr};
      reri_req_data  = (axi_w_bits_data >> (wr_addr[3:0] * 8));
      reri_req_size  = wr_size;
      reri_req_mask  = (wr_size == 3'd3) ? 8'hff : 8'h0f;
      reri_req_write = 1'b1;
    end
  end

  logic [127:0] ram_rdata;
  always_comb begin
    for (int b = 0; b < 16; b++) begin
      ram_rdata[b*8 +: 8] = ram[(rd_addr[13:4] << 4) + b];
    end
  end

  always_comb begin
    if (rd_active && rd_is_reri) begin
      axi_r_valid     = rd_reri_sent && reri_resp_valid;
      axi_r_bits_data = ({64'h0, reri_resp_data} << (rd_addr[3:0] * 8));
      axi_r_bits_resp = reri_resp_fault ? 2'b10 : 2'b00;
      axi_r_bits_id   = rd_id;
      axi_r_bits_last = 1'b1;
    end else begin
      axi_r_valid     = rd_active && !rd_is_reri;
      axi_r_bits_data = ram_rdata;
      axi_r_bits_resp = 2'b00;
      axi_r_bits_id   = rd_id;
      axi_r_bits_last = (rd_rem == 8'h0);
    end
  end

  always_ff @(posedge clock) begin
    if (reset) begin
      rd_active <= 1'b0; rd_is_reri <= 1'b0; rd_reri_sent <= 1'b0;
      rd_addr <= 56'h0; rd_rem <= 8'h0; rd_size <= 3'h0; rd_id <= 1'b0;
      wr_active <= 1'b0; wr_is_reri <= 1'b0; wr_is_mbox <= 1'b0; wr_reri_sent <= 1'b0; wr_b_pending <= 1'b0;
      wr_addr <= 56'h0; wr_size <= 3'h0; wr_id <= 1'b0;
      hartReset_0 <= 1'b0;
      hartReset_1 <= 1'b1;  // Hold Hart 1 in independent reset at boot!
      hart1_rst_cnt <= 4'd0;
      ext_rnmi_delay <= 6'd0;
      rnmi_0_pending <= 1'b0; rnmi_0_cause <= 63'h0;
      rnmi_1_pending <= 1'b0; rnmi_1_cause <= 63'h0;
      eccInject_valid <= 1'b0; eccInject_data <= 64'h0; eccInject_flipMask <= 72'h0;
      eccInject_addr <= 64'h0; eccInject_sourceId <= 8'h0;
      power_qreqn <= 1'b1; power_l2FlushDone <= 1'b0;
      dft_scanEnable <= 1'b0; dft_clockBypass <= 1'b0; dft_ramBypass <= 1'b0;
      qch_deny_state <= 4'd0;
      qch_stop_state <= 4'd0;
      cpu_done_flag <= 1'b0;
      qch_deny_ok <= 1'b0;
      ce_seen_ok <= 1'b0;
      ue_seen_ok <= 1'b0;
      done <= 1'b0;
      passed <= 1'b0;
      fail_code <= 32'h0;
      checks_passed <= 32'h0;
    end else begin
      // Single-cycle pulse default for ECC injection
      eccInject_valid <= 1'b0;

      // Observe ECC reports on injection cycle
      if (eccInject_valid) begin
        if (eccInject_sourceId == 8'd3) begin
          if (eccReport_valid && !eccReport_uncorrected && (eccReport_syndrome != 8'h0))
            ce_seen_ok <= 1'b1;
          else begin
            done <= 1'b1; passed <= 1'b0; fail_code <= 32'hdead0101;
          end
        end
        if (eccInject_sourceId == 8'd7) begin
          if (eccReport_valid && eccReport_uncorrected && (eccReport_syndrome != 8'h0))
            ue_seen_ok <= 1'b1;
          else begin
            done <= 1'b1; passed <= 1'b0; fail_code <= 32'hdead0102;
          end
        end
      end

      // Hart 1 warm reset pulse counter
      if (hart1_rst_cnt != 4'd0) begin
        hart1_rst_cnt <= hart1_rst_cnt - 4'd1;
        if (hart1_rst_cnt == 4'd1) hartReset_1 <= 1'b0;
      end

      // Delayed external RNMI trigger for S-mode test
      if (ext_rnmi_delay != 6'd0) begin
        ext_rnmi_delay <= ext_rnmi_delay - 6'd1;
        if (ext_rnmi_delay == 6'd1) begin
          rnmi_0_pending <= 1'b1;
          rnmi_0_cause   <= 63'h2a;
        end
      end

      // Q-Channel deny sequence while CPU is active
      if (qch_deny_state == 4'd1) begin
        power_qreqn <= 1'b0;
        qch_deny_state <= 4'd2;
      end else if (qch_deny_state == 4'd2) begin
        if (power_qdeny && power_qacceptn && !power_clockGateEn) begin
          power_qreqn <= 1'b1;
          qch_deny_state <= 4'd3;
        end else if (!power_qacceptn) begin
          done <= 1'b1; passed <= 1'b0; fail_code <= 32'hdead0201;
        end
      end else if (qch_deny_state == 4'd3) begin
        if (!power_qdeny && power_qacceptn) begin
          qch_deny_ok <= 1'b1;
          qch_deny_state <= 4'd0;
          checks_passed <= checks_passed + 32'd1;
        end
      end

      // Q-Channel full quiesce -> L2 flush -> Q_STOPPED -> DFT clock bypass -> Q_RUN exit
      if (cpu_done_flag && !done) begin
        if (qch_stop_state == 4'd0) begin
          if (status_sleep && hartSleep_0 && hartSleep_1 && !power_qactive) begin
            power_qreqn <= 1'b0;
            power_l2FlushDone <= 1'b0;
            qch_stop_state <= 4'd1;
          end
        end else if (qch_stop_state == 4'd1) begin
          if (power_l2FlushReq && power_quiesceReq && power_qacceptn && !power_qdeny) begin
            power_l2FlushDone <= 1'b1;
            qch_stop_state <= 4'd2;
            checks_passed <= checks_passed + 32'd1;
          end else if (power_qdeny) begin
            done <= 1'b1; passed <= 1'b0; fail_code <= 32'hdead0202;
          end
        end else if (qch_stop_state == 4'd2) begin
          if (!power_qacceptn && !power_qdeny && power_clockGateEn) begin
            dft_clockBypass <= 1'b1;
            qch_stop_state <= 4'd3;
            checks_passed <= checks_passed + 32'd1;
          end
        end else if (qch_stop_state == 4'd3) begin
          // DFT clock bypass must suppress clockGateEn while remaining in Q_STOPPED
          if (!power_qacceptn && !power_clockGateEn) begin
            dft_clockBypass <= 1'b0;
            power_qreqn <= 1'b1;
            power_l2FlushDone <= 1'b0;
            qch_stop_state <= 4'd4;
            checks_passed <= checks_passed + 32'd1;
          end else begin
            done <= 1'b1; passed <= 1'b0; fail_code <= 32'hdead0203;
          end
        end else if (qch_stop_state == 4'd4) begin
          if (power_qacceptn && !power_qdeny && !power_clockGateEn) begin
            if (qch_deny_ok && ce_seen_ok && ue_seen_ok) begin
              done <= 1'b1;
              passed <= 1'b1;
              checks_passed <= checks_passed + 32'd1;
            end else begin
              done <= 1'b1; passed <= 1'b0; fail_code <= 32'hdead0204;
            end
          end
        end
      end

      // AXI Read FSM
      if (axi_ar_valid && axi_ar_ready) begin
        rd_active    <= 1'b1;
        rd_addr      <= axi_ar_bits_addr;
        rd_rem       <= axi_ar_bits_len;
        rd_size      <= axi_ar_bits_size;
        rd_id        <= axi_ar_bits_id;
        rd_is_reri   <= (axi_ar_bits_addr >= 56'h1000_0000) && (axi_ar_bits_addr < 56'h1000_1000);
        rd_reri_sent <= 1'b0;
      end else if (rd_active) begin
        if (rd_is_reri) begin
          if (!rd_reri_sent && reri_req_valid && reri_req_ready) rd_reri_sent <= 1'b1;
          if (rd_reri_sent && reri_resp_valid && reri_resp_ready) begin
            rd_active <= 1'b0;
            rd_reri_sent <= 1'b0;
          end
        end else if (axi_r_valid && axi_r_ready) begin
          if (rd_rem == 8'h0) rd_active <= 1'b0;
          else begin
            rd_rem  <= rd_rem - 8'h1;
            rd_addr <= rd_addr + 56'd16;
          end
        end
      end

      // AXI Write FSM
      if (axi_b_valid && axi_b_ready) wr_b_pending <= 1'b0;
      if (axi_aw_valid && axi_aw_ready) begin
        wr_active    <= 1'b1;
        wr_addr      <= axi_aw_bits_addr;
        wr_size      <= axi_aw_bits_size;
        wr_id        <= axi_aw_bits_id;
        wr_is_reri   <= (axi_aw_bits_addr >= 56'h1000_0000) && (axi_aw_bits_addr < 56'h1000_1000);
        wr_is_mbox   <= (axi_aw_bits_addr == 56'h1000_1000);
        wr_reri_sent <= 1'b0;
      end else if (wr_active) begin
        if (wr_is_reri) begin
          if (!wr_reri_sent && axi_w_valid && reri_req_ready) wr_reri_sent <= 1'b1;
          if (wr_reri_sent && reri_resp_valid) begin
            wr_active    <= 1'b0;
            wr_reri_sent <= 1'b0;
            wr_b_pending <= 1'b1;
          end
        end else if (axi_w_valid && axi_w_ready) begin
          if (wr_is_mbox) begin
            logic [63:0] cmd;
            cmd = (axi_w_bits_data >> (wr_addr[3:0] * 8));
            if (cmd == 64'd1) begin
              hartReset_1 <= 1'b0;
              checks_passed <= checks_passed + 32'd1;
            end else if (cmd == 64'd2) begin
              hartReset_1   <= 1'b1;
              hart1_rst_cnt <= 4'd4;
              checks_passed <= checks_passed + 32'd1;
            end else if (cmd == 64'd3) begin
              eccInject_valid    <= 1'b1;
              eccInject_data     <= 64'hdeadbeefcafebabe;
              eccInject_flipMask <= (72'h1 << 17);
              eccInject_addr     <= 64'h0000_0000_8000_1234;
              eccInject_sourceId <= 8'd3;
            end else if (cmd == 64'd4) begin
              eccInject_valid    <= 1'b1;
              eccInject_data     <= 64'h0123456789abcdef;
              eccInject_flipMask <= (72'h1 << 5) | (72'h1 << 42);
              eccInject_addr     <= 64'h0000_0000_9000_5678;
              eccInject_sourceId <= 8'd7;
            end else if (cmd == 64'd5) begin
              ext_rnmi_delay <= 6'd8;
            end else if (cmd == 64'd6) begin
              rnmi_0_pending <= 1'b0;
              checks_passed <= checks_passed + 32'd1;
            end else if (cmd == 64'd7) begin
              qch_deny_state <= 4'd1;
            end else if (cmd == 64'h55aa) begin
              cpu_done_flag <= 1'b1;
              checks_passed <= checks_passed + 32'd1;
            end else if (cmd[31:16] == 16'hdead) begin
              done <= 1'b1; passed <= 1'b0; fail_code <= cmd[31:0];
            end
          end else begin
            for (int b = 0; b < 16; b++) begin
              if (axi_w_bits_strb[b]) ram[(wr_addr[13:4] << 4) + b] <= axi_w_bits_data[b*8 +: 8];
            end
          end
          if (axi_w_bits_last) begin
            wr_active    <= 1'b0;
            wr_b_pending <= 1'b1;
          end else begin
            wr_addr <= wr_addr + 56'd16;
          end
        end
      end
    end
  end
endmodule
"""

SOC_MAIN_CPP = """\
// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdio>
#include <cstdint>
#include "Vras_power_soc_tb.h"
#include "verilated.h"

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  Vras_power_soc_tb top;
  top.clock = 0;
  top.reset = 1;
  for (int i = 0; i < 6; i++) {
    top.clock = 0; top.eval();
    top.clock = 1; top.eval();
  }
  top.reset = 0;
  const int max_cycles = 200000;
  int cyc = 0;
  for (; cyc < max_cycles; cyc++) {
    top.clock = 0; top.eval();
    top.clock = 1; top.eval();
    if (top.done) break;
  }
  if (!top.done || !top.passed) {
    std::fprintf(stderr, "SOC_FAIL cycles=%d done=%d passed=%d fail_code=0x%08x checks=%u\\n",
                 cyc, (int)top.done, (int)top.passed, (unsigned)top.fail_code, (unsigned)top.checks_passed);
    return 1;
  }
  std::printf("SOC_PASS cycles=%d checks=%u\\n", cyc, (unsigned)top.checks_passed);
  return 0;
}
"""

ECC_UNIT_CPP = """\
// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <cstdio>
#include <cstdint>
#include "VDitDahA1Ecc64.h"
#include "verilated.h"

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  VDitDahA1Ecc64 top;
  top.clock = 0; top.reset = 0;
  const uint64_t patterns[] = {
    0x0000000000000000ULL, 0xffffffffffffffffULL, 0x5555555555555555ULL,
    0xaaaaaaaaaaaaaaaaULL, 0x0123456789abcdefULL, 0xdeadbeefcafebabeULL
  };
  int sec_cnt = 0, ded_cnt = 0;
  for (uint64_t pat : patterns) {
    top.encData = pat;
    top.decDataIn = pat;
    top.decCheckIn = 0;
    top.eval();
    uint8_t chk = top.encCheck;
    // 0-bit error
    top.decDataIn = pat;
    top.decCheckIn = chk;
    top.eval();
    if (top.sec || top.ded || top.syndrome != 0 || top.decDataOut != pat || top.decCheckOut != chk) {
      std::fprintf(stderr, "ECC64 0-bit fail pat=0x%016llx\\n", (unsigned long long)pat);
      return 1;
    }
    // All 72 single-bit flips
    for (int i = 0; i < 72; i++) {
      uint64_t d = pat ^ (i < 64 ? (1ULL << i) : 0ULL);
      uint8_t  c = chk ^ (i >= 64 ? (1U << (i - 64)) : 0U);
      top.decDataIn = d; top.decCheckIn = c; top.eval();
      if (!top.sec || top.ded || top.syndrome == 0 || top.decDataOut != pat || top.decCheckOut != chk) {
        std::fprintf(stderr, "ECC64 SEC fail pat=0x%016llx bit=%d\\n", (unsigned long long)pat, i);
        return 1;
      }
      sec_cnt++;
    }
    // All 2556 double-bit flips
    for (int i = 0; i < 72; i++) {
      for (int j = i + 1; j < 72; j++) {
        uint64_t d = pat ^ (i < 64 ? (1ULL << i) : 0ULL) ^ (j < 64 ? (1ULL << j) : 0ULL);
        uint8_t  c = chk ^ (i >= 64 ? (1U << (i - 64)) : 0U) ^ (j >= 64 ? (1U << (j - 64)) : 0U);
        top.decDataIn = d; top.decCheckIn = c; top.eval();
        if (top.sec || !top.ded || top.syndrome == 0) {
          std::fprintf(stderr, "ECC64 DED fail pat=0x%016llx bits=(%d,%d)\\n", (unsigned long long)pat, i, j);
          return 1;
        }
        ded_cnt++;
      }
    }
  }
  std::printf("ECC64_PASS sec_checked=%d ded_checked=%d\\n", sec_cnt, ded_cnt);
  return 0;
}
"""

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


# ---------------------------------------------------------------------------
# Elaborate RTL & Bundle Verification Collateral
# ---------------------------------------------------------------------------

def elaborate_stage(out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_units = {
        "hartCount": 2,
        "virtualAddressBits": 48,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": True,
        "enableSmrnmi": True,
        "rnmiVector": "1536",
        "enableCacheEcc": True,
        "reriRecords": 4,
        "enablePowerControl": True,
        "enablePerHartReset": True,
        "enableDft": True,
    }
    cfg_sys = {
        "hartCount": 2,
        "virtualAddressBits": 0,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWriteback": True,
        "l2CacheBytes": 131072,
        "clusterInterconnect": True,
        "pmpEntries": 0,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableExternalResetVector": True,
        "enableHartStatusPins": True,
        "enableSmrnmi": True,
        "rnmiVector": "1536",
        "enableCacheEcc": True,
        "reriRecords": 4,
        "enablePowerControl": True,
        "enablePerHartReset": True,
        "enableDft": True,
        "memoryRegions": [
            {"base": "0", "size": "16777216", "readable": True, "writable": True,
             "executable": True, "atomic": True, "device": False, "dataCacheable": True},
            {"base": "268435456", "size": "65536", "readable": True, "writable": True,
             "executable": False, "atomic": False, "device": True, "dataCacheable": False},
        ],
    }
    cfg_default = {
        "hartCount": 1,
        "virtualAddressBits": 0,
        "iCacheBytes": 0,
        "dCacheBytes": 0,
        "l2CacheBytes": 0,
        "pmpEntries": 0,
    }

    units_cfg_path = out_dir / "cfg_units.json"
    sys_cfg_path = out_dir / "cfg_sys.json"
    def_cfg_path = out_dir / "cfg_default.json"
    units_cfg_path.write_text(json.dumps(cfg_units, indent=2) + "\n")
    sys_cfg_path.write_text(json.dumps(cfg_sys, indent=2) + "\n")
    def_cfg_path.write_text(json.dumps(cfg_default, indent=2) + "\n")

    for top in ("DitDahA1Ecc64", "DitDahA1Ecc32", "DitDahA1Reri", "DitDahA1PowerCtrl", "DitDahA1HartResetFence", "DitDahA1Csr"):
        subprocess.run(
            ["python3", str(ROOT / "scripts/build_rtl.py"),
             "--config", str(units_cfg_path), "--top", top,
             "--no-trace", "--formal-layers", "--output", str(out_dir / top)],
            check=True, stdout=subprocess.DEVNULL,
        )

    subprocess.run(
        ["python3", str(ROOT / "scripts/build_rtl.py"),
         "--config", str(sys_cfg_path), "--top", "DitDahA1",
         "--no-trace", "--output", str(out_dir / "DitDahA1_sys")],
        check=True, stdout=subprocess.DEVNULL,
    )
    subprocess.run(
        ["python3", str(ROOT / "scripts/build_rtl.py"),
         "--config", str(def_cfg_path), "--top", "DitDahA1",
         "--no-trace", "--output", str(out_dir / "DitDahA1_default")],
        check=True, stdout=subprocess.DEVNULL,
    )

    # Verify default-off backward compatibility: zero new ports on default DitDahA1.sv
    default_sv = (out_dir / "DitDahA1_default" / "DitDahA1.sv").read_text()
    for forbidden in ("rnmi_", "eccInject_", "reriMemory_", "power_qreqn", "hartReset_", "dft_"):
        assert forbidden not in default_sv, f"Opt-in port {forbidden} leaked into default DitDahA1.sv"

    # Emit SoC testbench, hex program, and C++ drivers
    sim_dir = out_dir / "sim"
    sim_dir.mkdir(parents=True, exist_ok=True)
    prog = build_soc_program()
    ram = bytearray(16384)
    for addr, word in prog.items():
        ram[addr:addr + 4] = word.to_bytes(4, "little")
    (sim_dir / "soc_prog.hex").write_text("\n".join(f"{b:02x}" for b in ram) + "\n")
    (sim_dir / "ras_power_soc_tb.sv").write_text(SOC_TB_SV)
    (sim_dir / "soc_main.cpp").write_text(SOC_MAIN_CPP)
    (sim_dir / "ecc_unit.cpp").write_text(ECC_UNIT_CPP)


# ---------------------------------------------------------------------------
# Execute Yosys Depth, SBY Formal + Negative Controls, & Verilator
# ---------------------------------------------------------------------------

def _read_list(path: Path) -> List[str]:
    if not path.is_file():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip()]


def _mutate_first(sv_path: Path, pattern: str, replacement: str) -> str:
    text = sv_path.read_text()
    new_text, count = re.subn(pattern, replacement, text, count=1)
    assert count == 1, f"Mutation regex {pattern!r} matched {count} times in {sv_path.name}"
    return new_text


def run_yosys_depth(stage_dir: Path, jobs: int = 4) -> dict:
    targets = [
        ("DitDahA1Ecc64", 16, 11),
        ("DitDahA1Ecc32", 16, 11),
        ("DitDahA1PowerCtrl", 40, 11),
        ("DitDahA1HartResetFence", 40, 11),
        ("DitDahA1Reri", 40, 11),
        ("DitDahA1Csr", 40, 11),
    ]

    def measure_one(item):
        top, max_gates, max_lut6 = item
        sv = stage_dir / top / f"{top}.sv"
        t0 = monotonic()
        p_gates = subprocess.run(
            ["yosys", "-p",
             f"read_verilog -sv {sv}; hierarchy -check -top {top}; proc; opt; fsm; opt; memory; opt; techmap; opt; abc -g AND,OR,XOR; opt_clean; ltp -noff"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, check=True,
        )
        m_g = re.search(r"Longest topological path in .*?\(length=(\d+)\)", p_gates.stdout)
        assert m_g, f"Failed to parse gate depth for {top}:\n{p_gates.stdout[-1200:]}"
        gate_depth = int(m_g.group(1))

        p_lut = subprocess.run(
            ["yosys", "-p",
             f"read_verilog -sv {sv}; hierarchy -check -top {top}; proc; opt; fsm; opt; memory; opt; techmap; opt; abc -lut 6; opt_clean; ltp -noff"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, check=True,
        )
        m_l = re.search(r"Longest topological path in .*?\(length=(\d+)\)", p_lut.stdout)
        assert m_l, f"Failed to parse LUT6 depth for {top}:\n{p_lut.stdout[-1200:]}"
        lut6_depth = int(m_l.group(1))
        return top, {
            "gates_2in": gate_depth,
            "max_gates": max_gates,
            "lut6": lut6_depth,
            "max_lut6": max_lut6,
            "seconds": round(monotonic() - t0, 2),
        }

    with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(targets)))) as pool:
        results = dict(pool.map(measure_one, targets))
    print("YOSYS_DEPTH_TABLE:", json.dumps(results, indent=2), flush=True)
    for top, info in results.items():
        assert info["gates_2in"] <= info["max_gates"], f"{top} gate depth {info['gates_2in']} exceeds limit {info['max_gates']}"
        assert info["lut6"] <= info["max_lut6"], f"{top} LUT6 depth {info['lut6']} exceeds limit {info['max_lut6']}"
    return results


def run_sby_case(
    *,
    work_dir: Path,
    rtl_dir: Path,
    top: str,
    tag: str,
    mode: str,
    depth: int,
    engine: str,
    expect_pass: bool = True,
    include_cover: bool = False,
    mutated_files: Optional[Dict[str, str]] = None,
    load_slang_plugin: bool = False,
) -> dict:
    t0 = monotonic()
    task_root = work_dir / f"sby_{tag}"
    task_root.mkdir(parents=True, exist_ok=True)
    rtl_files = [rtl_dir / name for name in _read_list(rtl_dir / "filelist.f")]
    formal_dir = rtl_dir / "formal"
    selected: List[str] = [n for n in _read_list(formal_dir / "filelist.f") if n.endswith("_Formal.sv")]
    if mode in ("prove", "bmc"):
        selected.extend(_read_list(formal_dir / "safety.f"))
    if include_cover or mode == "cover":
        selected.extend(_read_list(formal_dir / "cover.f"))
    selected.extend(_read_list(formal_dir / "assume.f"))
    seen = set()
    formal_files: List[Path] = []
    for name in selected:
        if name not in seen:
            seen.add(name)
            formal_files.append(formal_dir / name)

    mutated_files = mutated_files or {}
    staged_rtl: List[Path] = []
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

    reset_sv = task_root / "ditdah_formal_sync_reset.sv"
    reset_sv.write_text(
        SYNC_RESET_SV
        + f"bind {top} ditdah_formal_sync_reset u_ditdah_formal_sync_reset (.clock(clock), .reset(reset));\n"
    )
    all_inputs = [*staged_rtl, *top_formal, reset_sv]
    parent_headers = sorted(formal_dir.glob("layers-*-Formal.sv")) if formal_dir.is_dir() else []
    sby_files = list(dict.fromkeys([*all_inputs, *extra_headers, *parent_headers]))

    script_lines = []
    if load_slang_plugin:
        script_lines.append("plugin -i slang")
    script_lines.extend([
        f"read_slang --single-unit --top {top} -I . " + " ".join(p.name for p in all_inputs),
        f"prep -top {top}",
    ])
    if mode in ("prove", "bmc") and not include_cover:
        script_lines.append("chformal -cover -remove")

    sby_path = task_root / f"{tag}.sby"
    sby_path.write_text(
        "[options]\n"
        f"mode {mode}\n"
        f"depth {depth}\n"
        "vcd off\n\n"
        "[engines]\n"
        f"{engine}\n\n"
        "[script]\n"
        + "\n".join(script_lines)
        + "\n\n[files]\n"
        + "\n".join(str(p.resolve()) for p in sby_files)
        + "\n"
    )
    proc = subprocess.run(["sby", "-f", str(sby_path)], cwd=str(task_root), stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    status_path = task_root / tag / "status"
    status_word = status_path.read_text().split()[0] if status_path.is_file() else "ERROR"
    elapsed = round(monotonic() - t0, 2)
    if expect_pass:
        if proc.returncode != 0 or status_word != "PASS":
            raise AssertionError(
                f"SBY {tag} ({mode} d={depth}) failed rc={proc.returncode} status={status_word}:\n"
                f"{proc.stdout[-2000:]}\n{proc.stderr[-800:]}"
            )
    else:
        traces = sorted((task_root / tag / "engine_0").glob("trace*.yw"))
        if proc.returncode != 2 or status_word != "FAIL" or not traces:
            raise AssertionError(
                f"Negative control {tag} did not produce counterexample (rc={proc.returncode}, status={status_word}, traces={len(traces)}):\n"
                f"{proc.stdout[-1500:]}"
            )
    return {
        "tag": tag,
        "top": top,
        "mode": mode,
        "depth": depth,
        "status": "PASS" if expect_pass else "CAUGHT",
        "solver_status": status_word,
        "seconds": elapsed,
    }


def run_formal_suite(stage_dir: Path, solver: str, jobs: int) -> List[dict]:
    formal_work = stage_dir / "formal_work"
    formal_work.mkdir(parents=True, exist_ok=True)
    engine = f"smtbmc {solver}"
    probe = subprocess.run(
        ["yosys", "-p", "help read_slang"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True,
    )
    load_slang_plugin = (probe.returncode != 0) or ("No such command" in probe.stdout) or ("No such command" in probe.stderr)

    ecc64_dir = stage_dir / "DitDahA1Ecc64"
    ecc32_dir = stage_dir / "DitDahA1Ecc32"
    pwr_dir = stage_dir / "DitDahA1PowerCtrl"
    fence_dir = stage_dir / "DitDahA1HartResetFence"
    reri_dir = stage_dir / "DitDahA1Reri"
    csr_dir = stage_dir / "DitDahA1Csr"

    # Negative-control mutations
    neg_ecc64_sec = {
        "DitDahA1Ecc64.sv": _mutate_first(
            ecc64_dir / "DitDahA1Ecc64.sv",
            r"decDataIn\[0\] \^ andTree_1 & andTree_4",
            "decDataIn[0]",
        )
    }
    neg_ecc64_ded = {
        "DitDahA1Ecc64.sv": _mutate_first(
            ecc64_dir / "DitDahA1Ecc64.sv",
            r"wire\s+ded_layerCapture\s*=\s*[^;]+;",
            "wire ded_layerCapture = 1'b0;",
        )
    }
    neg_qch_active = {
        "DitDahA1PowerCtrl.sv": _mutate_first(
            pwr_dir / "DitDahA1PowerCtrl.sv",
            r"canStop_layerCapture \? \(needL2Flush \? 3'h3 : 3'h0\) : 3'h4",
            "3'h0",
        )
    }
    neg_fence_release = {
        "DitDahA1HartResetFence.sv": _mutate_first(
            fence_dir / "DitDahA1HartResetFence.sv",
            r"if \(inDrain & ~hartResetReq & instInflight == 4'h0 & dataInflight == 4'h0\)",
            "if (inDrain & ~hartResetReq)",
        )
    }
    neg_reri_w1c = {
        "DitDahA1Reri.sv": _mutate_first(
            reri_dir / "DitDahA1Reri.sv",
            r"wire\s+vSurvive\s*=\s*stV & ~clrV_layerCapture;",
            "wire vSurvive = stV & clrV_layerCapture;",
        )
    }
    neg_reri_stale_ue = {
        "DitDahA1Reri.sv": _mutate_first(
            reri_dir / "DitDahA1Reri.sv",
            r"stUe <= vSurvive & stUe \| logUe;",
            "stUe <= stUe | logUe;",
        )
    }
    neg_smrnmi_nmie = {
        "DitDahA1Csr.sv": _mutate_first(
            csr_dir / "DitDahA1Csr.sv",
            r"nmieReg <= ~rnmiTrap & \(mnret \| (_GEN_\d+) & writeData\[3\] \| nmieReg\);",
            r"nmieReg <= ~rnmiTrap & (mnret | (\1 ? writeData[3] : nmieReg));",
        )
    }
    neg_smrnmi_mnpp = {
        "DitDahA1Csr.sv": _mutate_first(
            csr_dir / "DitDahA1Csr.sv",
            r"if \(mnret\) begin\n\s+mode <= mnppReg;\n\s+mnppReg <= 2'h0;",
            "if (mnret) begin\n          mode <= mnppReg;\n          mnppReg <= 2'h3;",
        )
    }

    specs = [
        # Exhaustive unbounded SAT proofs for SECDED 64+8 and 32+7
        dict(work_dir=formal_work, rtl_dir=ecc64_dir, top="DitDahA1Ecc64", tag="ecc64_prove", mode="prove", depth=2, engine=engine),
        dict(work_dir=formal_work, rtl_dir=ecc64_dir, top="DitDahA1Ecc64", tag="ecc64_cover", mode="cover", depth=4, engine=engine, include_cover=True),
        dict(work_dir=formal_work, rtl_dir=ecc32_dir, top="DitDahA1Ecc32", tag="ecc32_prove", mode="prove", depth=4, engine=engine),
        dict(work_dir=formal_work, rtl_dir=ecc32_dir, top="DitDahA1Ecc32", tag="ecc32_cover", mode="cover", depth=4, engine=engine, include_cover=True),
        # Unbounded Q-Channel 4-phase protocol proof + cover
        dict(work_dir=formal_work, rtl_dir=pwr_dir, top="DitDahA1PowerCtrl", tag="qch_prove", mode="prove", depth=10, engine=engine),
        dict(work_dir=formal_work, rtl_dir=pwr_dir, top="DitDahA1PowerCtrl", tag="qch_cover", mode="cover", depth=12, engine=engine, include_cover=True),
        # Unbounded per-hart reset drain/fence proof + cover
        dict(work_dir=formal_work, rtl_dir=fence_dir, top="DitDahA1HartResetFence", tag="reset_fence_prove", mode="prove", depth=10, engine=engine),
        dict(work_dir=formal_work, rtl_dir=fence_dir, top="DitDahA1HartResetFence", tag="reset_fence_cover", mode="cover", depth=12, engine=engine, include_cover=True),
        # Unbounded RERI sticky W1C + valid_summary parity + simultaneous HW/W1C + IRQ/RNMI proof + cover
        dict(work_dir=formal_work, rtl_dir=reri_dir, top="DitDahA1Reri", tag="reri_prove", mode="prove", depth=8, engine=engine),
        dict(work_dir=formal_work, rtl_dir=reri_dir, top="DitDahA1Reri", tag="reri_cover", mode="cover", depth=10, engine=engine, include_cover=True),
        # Unbounded Smrnmi NMIE + MNPP/MNPV mnret reset proof + cover
        dict(work_dir=formal_work, rtl_dir=csr_dir, top="DitDahA1Csr", tag="smrnmi_prove", mode="prove", depth=8, engine=engine),
        dict(work_dir=formal_work, rtl_dir=csr_dir, top="DitDahA1Csr", tag="smrnmi_cover", mode="cover", depth=10, engine=engine, include_cover=True),
        # Negative controls (must fail with counterexample!)
        dict(work_dir=formal_work, rtl_dir=ecc64_dir, top="DitDahA1Ecc64", tag="ecc64_neg_sec", mode="bmc", depth=4, engine=engine, expect_pass=False, mutated_files=neg_ecc64_sec),
        dict(work_dir=formal_work, rtl_dir=ecc64_dir, top="DitDahA1Ecc64", tag="ecc64_neg_ded", mode="bmc", depth=4, engine=engine, expect_pass=False, mutated_files=neg_ecc64_ded),
        dict(work_dir=formal_work, rtl_dir=pwr_dir, top="DitDahA1PowerCtrl", tag="qch_neg_accept_active", mode="bmc", depth=6, engine=engine, expect_pass=False, mutated_files=neg_qch_active),
        dict(work_dir=formal_work, rtl_dir=fence_dir, top="DitDahA1HartResetFence", tag="reset_fence_neg_premature_release", mode="bmc", depth=8, engine=engine, expect_pass=False, mutated_files=neg_fence_release),
        dict(work_dir=formal_work, rtl_dir=reri_dir, top="DitDahA1Reri", tag="reri_neg_sticky_w1c", mode="bmc", depth=6, engine=engine, expect_pass=False, mutated_files=neg_reri_w1c),
        dict(work_dir=formal_work, rtl_dir=reri_dir, top="DitDahA1Reri", tag="reri_neg_stale_ue", mode="bmc", depth=8, engine=engine, expect_pass=False, mutated_files=neg_reri_stale_ue),
        dict(work_dir=formal_work, rtl_dir=csr_dir, top="DitDahA1Csr", tag="smrnmi_neg_nmie_clear", mode="bmc", depth=6, engine=engine, expect_pass=False, mutated_files=neg_smrnmi_nmie),
        dict(work_dir=formal_work, rtl_dir=csr_dir, top="DitDahA1Csr", tag="smrnmi_neg_mnpp_reset", mode="bmc", depth=6, engine=engine, expect_pass=False, mutated_files=neg_smrnmi_mnpp),
    ]
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futs = [pool.submit(run_sby_case, load_slang_plugin=load_slang_plugin, **spec) for spec in specs]
        return [f.result() for f in futs]


def run_verilator_suite(
    stage_dir: Path,
    jobs: int,
    ldflags: Optional[str],
    makeflags: Optional[str],
) -> dict:
    sim_dir = stage_dir / "sim"
    out = {}

    def v_extra_args() -> List[str]:
        extra: List[str] = []
        if ldflags:
            extra.extend(["-LDFLAGS", ldflags])
        if makeflags:
            extra.extend(["-MAKEFLAGS", makeflags])
        return extra

    # 1. Exhaustive SECDED ECC64 Verilator simulation
    t0 = monotonic()
    ecc_obj = sim_dir / "obj_ecc64"
    subprocess.run(
        [
            "verilator", "--cc", "--exe", "--build",
            "--x-assign", "fast", "--x-initial", "fast", "--noassert",
            "-O1", "-CFLAGS", "-O1",
            "-j", str(jobs), "--build-jobs", str(jobs),
            "--Mdir", str(ecc_obj),
            "--top-module", "DitDahA1Ecc64",
            *v_extra_args(),
            str(stage_dir / "DitDahA1Ecc64" / "DitDahA1Ecc64.sv"),
            str(sim_dir / "ecc_unit.cpp"),
        ],
        cwd=str(sim_dir), check=True, stdout=subprocess.DEVNULL,
    )
    t_compile = round(monotonic() - t0, 2)
    t1 = monotonic()
    proc_ecc = subprocess.run([str(ecc_obj / "VDitDahA1Ecc64")], cwd=str(sim_dir), stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True, check=True)
    out["ecc64_exhaustive"] = {
        "compileSeconds": t_compile,
        "simSeconds": round(monotonic() - t1, 2),
        "output": proc_ecc.stdout.strip(),
    }

    # 2. Full 2-hart DitDahA1 SoC Verilator simulation
    t0 = monotonic()
    soc_obj = sim_dir / "obj_soc"
    rtl_sys = stage_dir / "DitDahA1_sys"
    sys_files = [str(rtl_sys / name) for name in _read_list(rtl_sys / "filelist.f")]
    subprocess.run(
        [
            "verilator", "--cc", "--exe", "--build",
            "--x-assign", "fast", "--x-initial", "fast", "--noassert",
            "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC", "-Wno-UNSIGNED", "-Wno-UNOPTFLAT",
            "-O1", "-CFLAGS", "-O1",
            "-j", str(jobs), "--build-jobs", str(jobs),
            "--Mdir", str(soc_obj),
            "--top-module", "ras_power_soc_tb",
            *v_extra_args(),
            *sys_files,
            str(sim_dir / "ras_power_soc_tb.sv"),
            str(sim_dir / "soc_main.cpp"),
        ],
        cwd=str(sim_dir), check=True, stdout=subprocess.DEVNULL,
    )
    t_compile = round(monotonic() - t0, 2)
    t1 = monotonic()
    proc_soc = subprocess.run([str(soc_obj / "Vras_power_soc_tb")], cwd=str(sim_dir), stdout=subprocess.PIPE, stderr=subprocess.PIPE, universal_newlines=True)
    if proc_soc.returncode != 0:
        raise AssertionError(f"SoC sim failed rc={proc_soc.returncode}:\nSTDOUT:\n{proc_soc.stdout}\nSTDERR:\n{proc_soc.stderr}")
    out["soc_e2e"] = {
        "compileSeconds": t_compile,
        "simSeconds": round(monotonic() - t1, 2),
        "output": proc_soc.stdout.strip(),
    }
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="RAS (SECDED ECC, RERI 1.0, Smrnmi) and low-power Q-Channel/reset/DFT verification")
    ap.add_argument("--mode", choices=("elaborate", "run", "all"), default="all")
    ap.add_argument("--only", choices=("all", "yosys", "formal", "verilator"), default="all")
    ap.add_argument("--stage-dir", type=Path, default=ROOT / "result" / "ras-power-verify")
    ap.add_argument("--solver", default="yices")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--verilator-ldflags", default=None)
    ap.add_argument("--verilator-makeflags", default=None)
    args = ap.parse_args()

    t_total = monotonic()
    summary: dict = {"mode": args.mode, "stageDir": str(args.stage_dir)}

    if args.mode in ("elaborate", "all"):
        t0 = monotonic()
        elaborate_stage(args.stage_dir)
        summary["elaborateSeconds"] = round(monotonic() - t0, 2)

    if args.mode in ("run", "all"):
        if args.only in ("all", "yosys"):
            summary["yosysDepth"] = run_yosys_depth(args.stage_dir, args.jobs)
        if args.only in ("all", "formal"):
            summary["formal"] = run_formal_suite(args.stage_dir, args.solver, args.jobs)
        if args.only in ("all", "verilator"):
            summary["verilator"] = run_verilator_suite(
                args.stage_dir, args.jobs, args.verilator_ldflags, args.verilator_makeflags
            )

    summary["totalSeconds"] = round(monotonic() - t_total, 2)
    summary_path = args.stage_dir / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
