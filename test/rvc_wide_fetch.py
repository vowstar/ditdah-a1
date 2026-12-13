#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Directed functional and IPC verification for compressed wide fetch and Fetch-BTB."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
MEM_BYTES = 131072
MMIO_BASE = 0x10000000
MMIO_SIZE = 4096


def addi(rd: int, rs1: int, imm: int) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((rd & 0x1F) << 7) | 0x13


def add(rd: int, rs1: int, rs2: int) -> int:
    return ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((rd & 0x1F) << 7) | 0x33


def xor(rd: int, rs1: int, rs2: int) -> int:
    return ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | (4 << 12) | ((rd & 0x1F) << 7) | 0x33


def slli(rd: int, rs1: int, shamt: int) -> int:
    return ((shamt & 0x3F) << 20) | ((rs1 & 0x1F) << 15) | (1 << 12) | ((rd & 0x1F) << 7) | 0x13


def lui(rd: int, imm20: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | 0x37


def ld(rd: int, rs1: int, imm: int = 0) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (3 << 12) | ((rd & 0x1F) << 7) | 0x03


def sd(rs2: int, rs1: int, imm: int = 0) -> int:
    return (
        (((imm >> 5) & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | (3 << 12)
        | ((imm & 0x1F) << 7)
        | 0x23
    )


def sh(rs2: int, rs1: int, imm: int = 0) -> int:
    return (
        (((imm >> 5) & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | (1 << 12)
        | ((imm & 0x1F) << 7)
        | 0x23
    )


def jal(rd: int, off: int) -> int:
    assert (off & 1) == 0 and -(1 << 20) <= off < (1 << 20)
    return (
        (((off >> 20) & 1) << 31)
        | (((off >> 1) & 0x3FF) << 21)
        | (((off >> 11) & 1) << 20)
        | (((off >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | 0x6F
    )


def bne(rs1: int, rs2: int, off: int) -> int:
    assert (off & 1) == 0 and -(1 << 12) <= off < (1 << 12)
    return (
        (((off >> 12) & 1) << 31)
        | (((off >> 5) & 0x3F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | (1 << 12)
        | (((off >> 1) & 0xF) << 8)
        | (((off >> 11) & 1) << 7)
        | 0x63
    )


def beq(rs1: int, rs2: int, off: int) -> int:
    assert (off & 1) == 0 and -(1 << 12) <= off < (1 << 12)
    return (
        (((off >> 12) & 1) << 31)
        | (((off >> 5) & 0x3F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | (0 << 12)
        | (((off >> 1) & 0xF) << 8)
        | (((off >> 11) & 1) << 7)
        | 0x63
    )


def csrrw(rd: int, csr: int, rs1: int) -> int:
    return ((csr & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (1 << 12) | ((rd & 0x1F) << 7) | 0x73


def csrrs(rd: int, csr: int, rs1: int) -> int:
    return ((csr & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | (2 << 12) | ((rd & 0x1F) << 7) | 0x73


def fence_i() -> int:
    return 0x0000100F


def sfence_vma() -> int:
    return 0x12000073


def mret() -> int:
    return 0x30200073


def ecall() -> int:
    return 0x00000073


def c_nop() -> int:
    return 0x0001


def c_addi(rd: int, imm: int) -> int:
    assert -32 <= imm <= 31 and imm != 0 and rd != 0
    return (((imm >> 5) & 1) << 12) | ((rd & 0x1F) << 7) | ((imm & 0x1F) << 2) | 1


def c_li(rd: int, imm: int) -> int:
    assert -32 <= imm <= 31 and rd != 0
    return (2 << 13) | (((imm >> 5) & 1) << 12) | ((rd & 0x1F) << 7) | ((imm & 0x1F) << 2) | 1


def c_slli(rd: int, shamt: int) -> int:
    assert 1 <= shamt <= 63 and rd != 0
    return (((shamt >> 5) & 1) << 12) | ((rd & 0x1F) << 7) | ((shamt & 0x1F) << 2) | 2


def c_mv(rd: int, rs2: int) -> int:
    assert rd != 0 and rs2 != 0
    return (4 << 13) | ((rd & 0x1F) << 7) | ((rs2 & 0x1F) << 2) | 2


def c_add(rd: int, rs2: int) -> int:
    assert rd != 0 and rs2 != 0
    return (4 << 13) | (1 << 12) | ((rd & 0x1F) << 7) | ((rs2 & 0x1F) << 2) | 2


def c_xor(rd: int, rs2: int) -> int:
    assert 8 <= rd <= 15 and 8 <= rs2 <= 15
    return (4 << 13) | (3 << 10) | ((rd - 8) << 7) | (1 << 5) | ((rs2 - 8) << 2) | 1


def c_j(off: int) -> int:
    assert (off & 1) == 0 and -2048 <= off <= 2046
    return (
        (5 << 13)
        | (((off >> 11) & 1) << 12)
        | (((off >> 4) & 1) << 11)
        | (((off >> 8) & 3) << 9)
        | (((off >> 10) & 1) << 8)
        | (((off >> 6) & 1) << 7)
        | (((off >> 7) & 1) << 6)
        | (((off >> 1) & 7) << 3)
        | (((off >> 5) & 1) << 2)
        | 1
    )


def c_bnez(rs1: int, off: int) -> int:
    assert 8 <= rs1 <= 15 and (off & 1) == 0 and -256 <= off <= 254
    return (
        (7 << 13)
        | (((off >> 8) & 1) << 12)
        | (((off >> 3) & 3) << 10)
        | ((rs1 - 8) << 7)
        | (((off >> 6) & 3) << 5)
        | (((off >> 1) & 3) << 3)
        | (((off >> 5) & 1) << 2)
        | 1
    )


def c_jr(rs1: int) -> int:
    assert rs1 != 0
    return (4 << 13) | ((rs1 & 0x1F) << 7) | 2


def c_jalr(rs1: int) -> int:
    assert rs1 != 0
    return (4 << 13) | (1 << 12) | ((rs1 & 0x1F) << 7) | 2


class Image:
    def __init__(self) -> None:
        self.mem = bytearray(MEM_BYTES)
        self.pc = 0

    def seek(self, addr: int) -> None:
        self.pc = addr

    def h16(self, *vals: int) -> None:
        for v in vals:
            self.mem[self.pc] = v & 0xFF
            self.mem[self.pc + 1] = (v >> 8) & 0xFF
            self.pc += 2

    def w32(self, *vals: int) -> None:
        for v in vals:
            for b in range(4):
                self.mem[self.pc + b] = (v >> (8 * b)) & 0xFF
            self.pc += 4

    def u64_at(self, addr: int, val: int) -> None:
        for b in range(8):
            self.mem[addr + b] = (val >> (8 * b)) & 0xFF

    def load_const(self, rd: int, val: int) -> None:
        val &= (1 << 64) - 1
        if -(1 << 11) <= (val if val < (1 << 63) else val - (1 << 64)) < (1 << 11):
            self.w32(addi(rd, 0, val))
            return
        hi = (val + 0x800) >> 12
        lo = val - (hi << 12)
        if -(1 << 31) <= (val if val < (1 << 63) else val - (1 << 64)) < (1 << 31):
            self.w32(lui(rd, hi), addi(rd, rd, lo))
            return
        raise ValueError(f"Constant out of 32-bit range: {hex(val)}")

    def emit_finish(self, mmio_reg: int, status_reg: int) -> None:
        self.w32(sd(status_reg, mmio_reg, 0x28))
        self.w32(jal(0, 0))

    def write_hex(self, path: Path) -> None:
        # 128-bit (16-byte) little-endian lines for AXI4 memory model.
        lines = []
        for off in range(0, MEM_BYTES, 16):
            chunk = self.mem[off : off + 16]
            val = int.from_bytes(chunk, "little")
            lines.append(f"{val:032x}")
        path.write_text("\n".join(lines) + "\n")


def build_mixed_ipc() -> tuple[Image, dict]:
    """Mixed 16-bit and 32-bit RVC stream + tight loop with +2-aligned branch."""
    img = Image()
    # x31 = MMIO_BASE (0x10000000)
    img.w32(lui(31, MMIO_BASE >> 12))
    # Initialize independent accumulators x8..x15 and loop counter x9 = 96.
    img.w32(addi(8, 0, 1), addi(9, 0, 96), addi(10, 0, 3), addi(11, 0, 5))
    img.w32(addi(12, 0, 7), addi(13, 0, 11), addi(14, 0, 13), addi(15, 0, 17))
    img.w32(addi(16, 0, 19), addi(17, 0, 23))
    # Read start mcycle (x20) and minstret (x21)
    img.w32(csrrs(20, 0xB00, 0), csrrs(21, 0xB02, 0))
    # Align loop entry to +2 so the body mixes all halfword offsets (+2, +4, +6, +0)
    # and straddles 8B/64B boundaries with 32-bit instructions.
    while (img.pc & 7) != 2:
        img.h16(c_nop())
    loop_pc = img.pc
    # Unrolled mixed 16b/32b independent arithmetic body (24 insns: 15 RVC + 9 RV32)
    img.h16(c_addi(8, 1), c_addi(10, 2))
    img.w32(addi(11, 11, 3))  # straddles +6 -> +8!
    img.h16(c_addi(12, 4), c_addi(13, 5))
    img.w32(addi(14, 14, 6))
    img.h16(c_addi(15, 7))
    img.w32(addi(16, 16, 1))
    img.h16(c_addi(17, 2), c_addi(8, 3))
    img.w32(addi(10, 10, 4))
    img.h16(c_addi(11, 5), c_addi(12, 6))
    img.w32(addi(13, 13, 7))
    img.h16(c_addi(14, 1), c_addi(15, 2))
    img.w32(addi(16, 16, 3))
    img.h16(c_addi(17, 4), c_addi(8, 5))
    img.w32(addi(10, 10, 6))
    img.h16(c_addi(11, 7))
    img.w32(addi(12, 12, 1))
    img.h16(c_addi(13, 2))
    # Decrement x9 and place c.bnez at a +2 halfword-aligned address!
    img.h16(c_addi(9, -1))
    while (img.pc & 7) != 2:
        img.h16(c_nop())
    br_off = loop_pc - img.pc
    img.h16(c_bnez(9, br_off))
    # Read end mcycle (x22) and minstret (x23)
    img.w32(csrrs(22, 0xB00, 0), csrrs(23, 0xB02, 0))
    # Compute delta cycles = x22 - x20, delta instret = x23 - x21
    img.w32(
        0x414B0B33,  # sub x22, x22, x20
        0x415B8BB3,  # sub x23, x23, x21
    )
    # Sum all accumulators into x24
    img.w32(
        add(24, 8, 10),
        add(24, 24, 11),
        add(24, 24, 12),
        add(24, 24, 13),
        add(24, 24, 14),
        add(24, 24, 15),
        add(24, 24, 16),
        add(24, 24, 17),
    )
    # Expected sum:
    # init = 1+3+5+7+11+13+17+19+23 = 99
    # per iter delta = (1+3+5)+(2+4+6)+(3+5+7)+(4+6+1)+(5+7+2)+(6+1)+(7+2)+(1+3)+(2+4)
    #   = 9 + 12 + 15 + 11 + 14 + 7 + 9 + 4 + 6 = 87
    # after 96 iters: 99 + 96 * 87 = 8451
    expected_sum = 99 + 96 * 87
    img.w32(sd(24, 31, 0x00), sd(22, 31, 0x10), sd(23, 31, 0x18))
    img.load_const(25, expected_sum)
    img.w32(addi(26, 0, 1))
    img.w32(beq(24, 25, 8))
    img.w32(addi(26, 0, 2))
    img.emit_finish(31, 26)
    return img, {"expected_sum": expected_sum}


def build_cross_line_32b() -> tuple[Image, dict]:
    """Exercise 32-bit instructions straddling 64-byte cache-line boundaries."""
    img = Image()
    img.w32(lui(31, MMIO_BASE >> 12))
    img.w32(addi(8, 0, 0), addi(9, 0, 0))
    # Jump to 0x3a so sequential flow hits 32b insn straddling 0x3e..0x41.
    img.w32(jal(0, 0x3A - img.pc))

    # Line 0 -> Line 1 boundary (0x3e..0x41) via sequential fall-through
    img.seek(0x3A)
    img.h16(c_addi(8, 1), c_addi(8, 2))  # 0x3a, 0x3c -> x8 = 3
    img.w32(addi(8, 8, 10))  # 0x3e..0x41 (crosses 64B line!) -> x8 = 13
    img.h16(c_addi(8, 3))  # 0x42 -> x8 = 16
    # Direct jump landing directly ON 0x7e (crosses 64B line 1 -> line 2!)
    img.w32(jal(0, 0x7E - img.pc))

    img.seek(0x7E)
    img.w32(addi(8, 8, 20))  # 0x7e..0x81 (direct target at +62!) -> x8 = 36
    img.h16(c_addi(9, 5))  # 0x82 -> x9 = 5
    # Sequential fall-through into 0xbe..0xc1 with a 32b branch straddling 64B line!
    img.w32(jal(0, 0xBC - img.pc))

    img.seek(0xBC)
    img.h16(c_addi(8, 4))  # 0xbc -> x8 = 40
    img.w32(bne(8, 0, 0xFE - 0xBE))  # 0xbe..0xc1 (straddling taken branch -> 0xfe!)
    img.h16(c_addi(9, 31))  # 0xc2: poison, must not execute!

    img.seek(0xFE)
    img.w32(addi(8, 8, 30))  # 0xfe..0x101 (target at +62, crosses line 3 -> 4!) -> x8 = 70
    img.h16(c_add(8, 9))  # 0x102 -> x8 = 75
    expected = 75
    img.w32(sd(8, 31, 0x00))
    img.load_const(25, expected)
    img.w32(addi(26, 0, 1))
    img.w32(beq(8, 25, 8))
    img.w32(addi(26, 0, 2))
    img.emit_finish(31, 26)
    return img, {"expected_sum": expected}


def build_cross_page_fault() -> tuple[Image, dict]:
    """Sv39 4 KiB cross-page 32-bit instruction: upper-half fault (mtval=pc+2) then mapped success."""
    img = Image()
    va = 0x40000000
    # Page tables at 0x1000 (root), 0x2000 (L1), 0x3000 (L0).
    # Root[1] (va 0x40000000..0x7fffffff) -> L1 at 0x2000
    img.u64_at(0x1008, (0x2000 >> 2) | 0x1)
    # L1[0] -> L0 at 0x3000
    img.u64_at(0x2000, (0x3000 >> 2) | 0x1)
    # L0[0] (va 0x40000000) -> PA 0x4000 (V|R|X|A|D = 0xcb)
    img.u64_at(0x3000, (0x4000 >> 2) | 0xCB)
    # L0[1] (va 0x40001000) -> initially UNMAPPED (0)
    img.u64_at(0x3008, 0)

    # Code at PA 0x4ffc (VA 0x40000ffc):
    #   0x4ffc: c.li x9, 1 (0x4485)
    #   0x4ffe..0x5001: addi x10, x9, 7 (0x00748513) -> low half 0x8513 at 0x4ffe, high half 0x0074 at 0x5000
    img.seek(0x4FFC)
    img.h16(c_li(9, 1))
    insn_cross = addi(10, 9, 7)
    img.h16(insn_cross & 0xFFFF)
    img.seek(0x5000)
    img.h16((insn_cross >> 16) & 0xFFFF)
    img.h16(c_addi(10, 1))  # 0x5002 -> x10 = 9
    img.w32(ecall())  # 0x5004 -> supervisor ecall (mcause = 9, mepc = 0x40001004)

    # M-mode setup at 0x0:
    img.seek(0)
    img.w32(lui(31, MMIO_BASE >> 12))
    # Set mtvec = 0x800, clear trap count x23 = 0, x9 = 0, x10 = 0
    img.load_const(2, 0x800)
    img.w32(csrrw(0, 0x305, 2))
    img.w32(addi(23, 0, 0), addi(9, 0, 0), addi(10, 0, 0))
    # Permit full physical space in PMP0 (NAPOT all-ones, R|W|X|A=NAPOT = 0x1f)
    img.w32(addi(2, 0, -1), csrrw(0, 0x3B0, 2), addi(2, 0, 0x1F), csrrw(0, 0x3A0, 2))
    # Store constants in memory at 0x600:
    #   0x600: satp = (8 << 60) | (0x1000 >> 12)
    #   0x608: va + 0xffc
    #   0x610: mstatus = (1 << 11) (MPP = S-mode)
    #   0x618: PTE for L0[1] -> PA 0x5000
    img.u64_at(0x600, (8 << 60) | (0x1000 >> 12))
    img.u64_at(0x608, va + 0xFFC)
    img.u64_at(0x610, 1 << 11)
    img.u64_at(0x618, (0x5000 >> 2) | 0xCB)
    img.w32(addi(5, 0, 0x600))
    img.w32(
        ld(2, 5, 0),
        csrrw(0, 0x180, 2),  # satp
        sfence_vma(),
        ld(2, 5, 16),
        csrrw(0, 0x300, 2),  # mstatus MPP=S
        ld(2, 5, 8),
        csrrw(0, 0x341, 2),  # mepc = 0x40000ffc
        mret(),
    )

    # Trap handler at 0x800:
    img.seek(0x800)
    # Read mcause (x20), mtval (x21), mepc (x22)
    img.w32(csrrs(20, 0x342, 0), csrrs(21, 0x343, 0), csrrs(22, 0x341, 0))
    img.w32(bne(23, 0, 0x880 - img.pc))  # Second trap -> check mapped success!

    # First trap (upper-half page fault):
    # Verify x9 == 1, mcause == 12, mepc == 0x40000ffe, mtval == 0x40001000
    img.w32(sd(20, 31, 0x08), sd(22, 31, 0x10), sd(21, 31, 0x18))
    fail_pc = 0x900
    img.w32(addi(2, 0, 1), bne(9, 2, fail_pc - img.pc))
    img.w32(addi(2, 0, 12), bne(20, 2, fail_pc - img.pc))
    img.load_const(2, va + 0xFFE)
    img.w32(bne(22, 2, fail_pc - img.pc))
    img.load_const(2, va + 0x1000)
    img.w32(bne(21, 2, fail_pc - img.pc))
    # Map L0[1] -> PA 0x5000, sfence.vma, set x23 = 1, return to va + 0xffc
    img.w32(addi(5, 0, 0x600), ld(2, 5, 24))
    img.load_const(6, 0x3008)
    img.w32(sd(2, 6, 0), sfence_vma())
    img.w32(addi(23, 0, 1), addi(9, 0, 0), addi(10, 0, 0))
    img.w32(ld(2, 5, 16), csrrw(0, 0x300, 2), ld(2, 5, 8), csrrw(0, 0x341, 2), mret())

    # Second trap (mapped cross-page success -> ecall at 0x40001004):
    img.seek(0x880)
    img.w32(addi(2, 0, 9), bne(20, 2, fail_pc - img.pc))  # mcause == 9 (S-ecall)
    img.w32(addi(2, 0, 9), bne(10, 2, fail_pc - img.pc))  # x10 == 9
    img.load_const(2, va + 0x1004)
    img.w32(bne(22, 2, fail_pc - img.pc))  # mepc == 0x40001004
    img.w32(sd(10, 31, 0x00), addi(26, 0, 1))
    img.emit_finish(31, 26)

    # Failure exit at 0x900
    img.seek(fail_pc)
    img.w32(addi(26, 0, 2))
    img.emit_finish(31, 26)
    return img, {"expected_sum": 9}


def build_fbtb_plus2_truncate() -> tuple[Image, dict]:
    """Fetch-BTB hits at +2 and +6 offsets with trailing poison instructions in same parcel."""
    img = Image()
    img.w32(lui(31, MMIO_BASE >> 12))
    img.w32(addi(8, 0, 0), addi(9, 0, 48), addi(28, 0, 0))

    # Align loop top to +2 (offset 1 in 8B block)
    while (img.pc & 7) != 2:
        img.h16(c_nop())
    loop_top = img.pc  # pc[2:0] == 2
    img.h16(c_addi(8, 1))  # +2
    img.h16(c_addi(9, -1))  # +4
    # Place c.j at +6 (offset 3 in 8B block) jumping over poison at +8 to cont_pc (+10)
    cont_pc = img.pc + 4
    img.h16(c_j(cont_pc - img.pc))  # +6
    img.h16(c_addi(28, 1))  # +8: poison!

    assert img.pc == cont_pc  # +10 (pc[2:0] == 2!)
    # Place c.bnez at +2 (offset 1 in 8B block), followed immediately by TWO poison insns
    # in the VERY SAME 8-byte fetch parcel (+4 and +6)!
    img.h16(c_bnez(9, loop_top - img.pc))  # +2
    # Wait: when loop ends (x9 == 0), control falls through to +4, so jump over poison when x9 == 0!
    # Instead, put unconditional c.j at +2 inside the loop and poison at +4/+6, and loop branch at +2!
    # Let's structure cleanly:
    #   On taken path of c.bnez at +2: trailing lanes +4 and +6 in SAME 8B parcel must be truncated
    #   on every taken iteration; only on the final fall-through (x9 == 0) does +4 execute!
    #   So put `c.j done` at +4 and poison `c.addi x28, 1` at +6!
    done_pc = img.pc + 8
    img.h16(c_j(done_pc - img.pc))  # +4: executed ONLY once when x9 == 0!
    img.h16(c_addi(28, 1))  # +6: poison! Never reached (truncated on both taken c.bnez AND taken c.j)!
    img.h16(c_addi(28, 1))  # +8: poison!
    img.h16(c_addi(28, 1))  # +10: poison!

    img.seek(done_pc)
    # Also test a +2 unconditional c.j inside the same loop (put a second small loop with c.j at +2
    # and two poison insns at +4 and +6 in the same parcel!).
    img.w32(addi(10, 0, 32))
    while (img.pc & 7) != 0:
        img.h16(c_nop())
    loop2 = img.pc  # +0
    img.h16(c_addi(10, -1))  # +0
    skip_pc = img.pc + 6
    img.h16(c_j(skip_pc - img.pc))  # +2: ALWAYS taken!
    img.h16(c_addi(28, 1))  # +4: poison in SAME 8B parcel!
    img.h16(c_addi(28, 1))  # +6: poison in SAME 8B parcel!
    assert img.pc == skip_pc
    img.h16(c_addi(8, 2))  # +0
    img.h16(c_bnez(10, loop2 - img.pc))  # +2: taken 31 times!

    # Expected: x8 = 48*1 + 32*2 = 112, x28 = 0
    expected = 112
    img.w32(sd(8, 31, 0x00), sd(28, 31, 0x08))
    img.load_const(25, expected)
    img.w32(addi(26, 0, 1))
    img.w32(bne(28, 0, 8))
    img.w32(beq(8, 25, 8))
    img.w32(addi(26, 0, 2))
    img.emit_finish(31, 26)
    return img, {"expected_sum": expected, "require_fbtb_plus2": True}


def build_fence_i_smc() -> tuple[Image, dict]:
    """Self-modifying code across mixed 16b/32b parcels and +2 branch + fence.i."""
    img = Image()
    img.w32(lui(31, MMIO_BASE >> 12))
    img.w32(addi(8, 0, 0))
    func_addr = 0x200

    # Call func_addr (returns x10 = 10 initially)
    img.w32(addi(5, 0, func_addr))
    img.h16(c_jalr(5))
    img.w32(add(8, 8, 10))  # x8 = 10

    # Patch func_addr + 2 (replacing 32b `addi x10, x10, 7` at 0x202..0x205 with
    # two 16b instructions: `c.addi x10, 15` (0x053d) and `c.addi x10, 10` (0x0529)!)
    # Also patch +6 `c.j +4` (skipping +8) to `c.addi x10, 5` (0x0515)!
    p0 = c_addi(10, 15)
    p1 = c_addi(10, 10)
    p2 = c_addi(10, 5)
    img.load_const(6, p0)
    img.w32(sh(6, 5, 2))
    img.load_const(6, p1)
    img.w32(sh(6, 5, 4))
    img.load_const(6, p2)
    img.w32(sh(6, 5, 6))
    img.w32(fence_i())

    # Call func_addr again (now computes 3 + 15 + 10 + 5 + 1 = 34!)
    img.h16(c_jalr(5))
    img.w32(add(8, 8, 10))  # x8 = 10 + 34 = 44
    expected = 44
    img.w32(sd(8, 31, 0x00))
    img.load_const(25, expected)
    img.w32(addi(26, 0, 1))
    img.w32(beq(8, 25, 8))
    img.w32(addi(26, 0, 2))
    img.emit_finish(31, 26)

    # Target function at 0x200:
    img.seek(func_addr)
    img.h16(c_li(10, 3))  # 0x200: x10 = 3
    img.w32(addi(10, 10, 7))  # 0x202..0x205: x10 = 10
    img.h16(c_j(4))  # 0x206: jump over 0x208 to 0x20a!
    img.h16(c_addi(10, 1))  # 0x208: skipped initially, executed after patch!
    img.h16(c_jr(1))  # 0x20a: return
    return img, {"expected_sum": expected}


def make_config(issue_width: int) -> dict:
    return {
        "hartCount": 1,
        "virtualAddressBits": 39,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 1,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": 0,
        "axiDataBits": 128,
        "pmpEntries": 16,
        "issueWidth": issue_width,
        "loadQueueEntries": 2,
        "enableM": True,
        "enableA": True,
        "enableC": True,
        "enableCounters": True,
        "enableInterrupts": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "tlbEntries": 4,
        "iTlbEntries": 4,
        "dTlbEntries": 4,
        "enableBurstRefill": True,
        "enableBranchPrediction": True,
        "branchPredictorEntries": 64,
        "memoryRegions": [
            {
                "base": "0",
                "size": str(MEM_BYTES),
                "readable": True,
                "writable": True,
                "executable": True,
                "atomic": True,
                "device": False,
                "dataCacheable": True,
            },
            {
                "base": str(MMIO_BASE),
                "size": str(MMIO_SIZE),
                "readable": True,
                "writable": True,
                "executable": False,
                "atomic": False,
                "device": True,
                "dataCacheable": False,
            },
        ],
    }


def detect_fbtb_observer(rtl_dir: Path) -> str:
    fe_path = rtl_dir / "DitDahA1Frontend.sv"
    top_path = rtl_dir / "DitDahA1.sv"
    if not fe_path.is_file():
        return "  wire fbtb_plus2_hit = 1'b0;"
    core_inst = "core_0"
    if top_path.is_file():
        m = re.search(r"\bDitDahA1Core\s+(\w+)\s*\(", top_path.read_text())
        if m:
            core_inst = m.group(1)
    src = fe_path.read_text()
    has_fbtb = re.search(r"\breg\s+\[63:0\]\s+valid\s*;", src) and re.search(
        r"\bwire\s+fbtbPredTaken\b", src
    )
    if not has_fbtb:
        return "  wire fbtb_plus2_hit = 1'b0;"
    has_acc = re.search(r"\bwire\s+accepted\b", src)
    fe_ref = f"dut.{core_inst}.frontend"
    acc_expr = (
        f"{fe_ref}.accepted"
        if has_acc
        else f"({fe_ref}.fetch_request_valid && {fe_ref}._fetch_request_ready)"
    )
    return f"  wire fbtb_plus2_hit = {acc_expr} && {fe_ref}.fbtbPredTaken && {fe_ref}.pc[1];"


def render_tb(observer_line: str) -> str:
    return f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
`timescale 1ns/1ps

module rvc_wide_fetch_tb;
  localparam [55:0] MEM_LIMIT = 56'd{MEM_BYTES};
  localparam integer MEM_LINES = {MEM_BYTES} / 16;
  localparam [55:0] MMIO_BASE = 56'h{MMIO_BASE:x};

  logic clock = 1'b0;
  logic reset = 1'b1;
  always #5 clock = ~clock;

  logic [63:0] time_val = 64'd0;
  logic        ar_valid, ar_ready;
  logic [55:0] ar_addr;
  logic [0:0]  ar_id;
  logic [7:0]  ar_len;
  logic [2:0]  ar_size;
  logic [1:0]  ar_burst;
  logic        ar_lock;
  logic [3:0]  ar_cache, ar_qos;
  logic [2:0]  ar_prot;

  logic         r_valid, r_ready, r_last;
  logic [127:0] r_data;
  logic [1:0]   r_resp;
  logic [0:0]   r_id;

  logic        aw_valid, aw_ready;
  logic [55:0] aw_addr;
  logic [0:0]  aw_id;
  logic [7:0]  aw_len;
  logic [2:0]  aw_size;
  logic [1:0]  aw_burst;
  logic        aw_lock;
  logic [3:0]  aw_cache, aw_qos;
  logic [2:0]  aw_prot;

  logic         w_valid, w_ready, w_last;
  logic [127:0] w_data;
  logic [15:0]  w_strb;

  logic       b_valid, b_ready;
  logic [1:0] b_resp;
  logic [0:0] b_id;

  logic status_trap, status_busy, status_sleep;

  DitDahA1 dut (
    .clock_clock(clock),
    .reset_reset(reset),
    .timeValue_value(time_val),
    .meip_lines(1'b0),
    .msip_lines(1'b0),
    .mtip_lines(1'b0),
    .axi_ar_valid(ar_valid),
    .axi_ar_ready(ar_ready),
    .axi_ar_bits_addr(ar_addr),
    .axi_ar_bits_id(ar_id),
    .axi_ar_bits_len(ar_len),
    .axi_ar_bits_size(ar_size),
    .axi_ar_bits_burst(ar_burst),
    .axi_ar_bits_lock(ar_lock),
    .axi_ar_bits_cache(ar_cache),
    .axi_ar_bits_prot(ar_prot),
    .axi_ar_bits_qos(ar_qos),
    .axi_ar_bits_region(),
    .axi_r_valid(r_valid),
    .axi_r_ready(r_ready),
    .axi_r_bits_data(r_data),
    .axi_r_bits_resp(r_resp),
    .axi_r_bits_id(r_id),
    .axi_r_bits_last(r_last),
    .axi_aw_valid(aw_valid),
    .axi_aw_ready(aw_ready),
    .axi_aw_bits_addr(aw_addr),
    .axi_aw_bits_id(aw_id),
    .axi_aw_bits_len(aw_len),
    .axi_aw_bits_size(aw_size),
    .axi_aw_bits_burst(aw_burst),
    .axi_aw_bits_lock(aw_lock),
    .axi_aw_bits_cache(aw_cache),
    .axi_aw_bits_prot(aw_prot),
    .axi_aw_bits_qos(aw_qos),
    .axi_aw_bits_region(),
    .axi_w_valid(w_valid),
    .axi_w_ready(w_ready),
    .axi_w_bits_data(w_data),
    .axi_w_bits_strb(w_strb),
    .axi_w_bits_last(w_last),
    .axi_b_valid(b_valid),
    .axi_b_ready(b_ready),
    .axi_b_bits_resp(b_resp),
    .axi_b_bits_id(b_id),
    .status_trap(status_trap),
    .status_busy(status_busy),
    .status_sleep(status_sleep)
  );

  logic [127:0] mem [0:MEM_LINES-1];
  logic [63:0]  mailbox [0:7];
  logic [63:0]  cycles = 64'd0;
  logic [63:0]  fbtb_plus2_hits = 64'd0;
  logic [63:0]  max_cycles = 64'd200000;
  string        hex_file;

{observer_line}

  // AXI4 Read Channel State
  logic        rd_active = 1'b0;
  logic [55:0] rd_addr = 56'd0;
  logic [7:0]  rd_rem = 8'd0;
  logic [2:0]  rd_size = 3'd0;
  logic [0:0]  rd_id_r = 1'b0;

  assign ar_ready = !rd_active;
  assign r_valid  = rd_active;
  assign r_id     = rd_id_r;
  assign r_last   = rd_active && (rd_rem == 8'd0);
  assign r_resp   = (rd_addr < MEM_LIMIT) ? 2'b00 :
                    ((rd_addr >= MMIO_BASE && rd_addr < MMIO_BASE + 56'h1000) ? 2'b00 : 2'b10);
  assign r_data   = (rd_addr < MEM_LIMIT) ? mem[rd_addr[16:4]] : 128'd0;

  // AXI4 Write Channel State
  logic        wr_addr_valid = 1'b0;
  logic [55:0] wr_addr = 56'd0;
  logic [0:0]  wr_id_r = 1'b0;
  logic [2:0]  wr_size = 3'd0;
  logic        b_pending = 1'b0;
  logic [0:0]  b_id_r = 1'b0;
  logic [1:0]  b_resp_r = 2'b00;

  assign aw_ready = !wr_addr_valid && !b_pending;
  assign w_ready  = wr_addr_valid && !b_pending;
  assign b_valid  = b_pending;
  assign b_id     = b_id_r;
  assign b_resp   = b_resp_r;

  wire [2:0]  mmio_slot = wr_addr[5:3];
  wire [63:0] mmio_wval = wr_addr[3] ? w_data[127:64] : w_data[63:0];

  initial begin
    for (integer i = 0; i < MEM_LINES; i = i + 1) mem[i] = 128'd0;
    for (integer i = 0; i < 8; i = i + 1) mailbox[i] = 64'd0;
    if (!$value$plusargs("HEX=%s", hex_file)) begin
      $display("ERROR: missing +HEX=<path>");
      $fatal(1);
    end
    void'($value$plusargs("MAX_CYCLES=%d", max_cycles));
    $readmemh(hex_file, mem);
    repeat (5) @(posedge clock);
    reset <= 1'b0;
  end

  always @(posedge clock) begin
    if (reset) begin
      cycles <= 64'd0;
      time_val <= 64'd0;
      fbtb_plus2_hits <= 64'd0;
      rd_active <= 1'b0;
      wr_addr_valid <= 1'b0;
      b_pending <= 1'b0;
    end else begin
      cycles <= cycles + 64'd1;
      time_val <= time_val + 64'd1;
      if (fbtb_plus2_hit) fbtb_plus2_hits <= fbtb_plus2_hits + 64'd1;

      if (rd_active && r_ready) begin
        if (rd_rem == 8'd0) begin
          rd_active <= 1'b0;
        end else begin
          rd_rem <= rd_rem - 8'd1;
          rd_addr <= rd_addr + (56'd1 << rd_size);
        end
      end else if (!rd_active && ar_valid) begin
        rd_active <= 1'b1;
        rd_addr <= ar_addr;
        rd_rem <= ar_len;
        rd_size <= ar_size;
        rd_id_r <= ar_id;
      end

      if (b_pending && b_ready) begin
        b_pending <= 1'b0;
      end

      if (!wr_addr_valid && !b_pending && aw_valid) begin
        wr_addr_valid <= 1'b1;
        wr_addr <= aw_addr;
        wr_id_r <= aw_id;
        wr_size <= aw_size;
      end

      if (wr_addr_valid && !b_pending && w_valid) begin
        if (wr_addr < MEM_LIMIT) begin
          for (integer b = 0; b < 16; b = b + 1) begin
            if (w_strb[b]) mem[wr_addr[16:4]][8*b +: 8] <= w_data[8*b +: 8];
          end
        end else if (wr_addr >= MMIO_BASE && wr_addr < MMIO_BASE + 56'h1000) begin
          mailbox[mmio_slot] <= mmio_wval;
          if (mmio_slot == 3'd5) begin
            $display("RESULT status=%0d m0=%0d m1=%0d m2=%0d m3=%0d cycles=%0d fbtb_plus2=%0d",
              mmio_wval, mailbox[0], mailbox[1], mailbox[2], mailbox[3], cycles, fbtb_plus2_hits);
            if (mmio_wval != 64'd1) begin
              $fatal(1, "Test failed with status=%0d", mmio_wval);
            end
            $finish;
          end
        end
        if (w_last) begin
          wr_addr_valid <= 1'b0;
          b_pending <= 1'b1;
          b_id_r <= wr_id_r;
          b_resp_r <= 2'b00;
        end else begin
          wr_addr <= wr_addr + (56'd1 << wr_size);
        end
      end

      if (cycles >= max_cycles) begin
        $display("TIMEOUT cycles=%0d m0=%0d m1=%0d m2=%0d m3=%0d",
          cycles, mailbox[0], mailbox[1], mailbox[2], mailbox[3]);
        $fatal(1, "Simulation timeout");
      end
    end
  end
endmodule
"""


def render_runner(cases_meta: dict) -> str:
    cases_json = json.dumps(cases_meta, indent=2)
    return f"""#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
set -euo pipefail
ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT_DIR"

VFLAGS="${{EXTRA_VERILATOR_FLAGS:-}}"
JOBS="${{BUILD_JOBS:-4}}"

build_sim() {{
  local name="$1"
  local rtl_dir="$ROOT_DIR/${{name}}_rtl"
  local tb="$ROOT_DIR/${{name}}_tb.sv"
  local obj="$ROOT_DIR/obj_${{name}}"
  local flist="$ROOT_DIR/${{name}}_abs.f"
  awk -v d="$rtl_dir" 'NF {{print d "/" $0}}' "$rtl_dir/filelist.f" > "$flist"
  rm -rf "$obj"
  # shellcheck disable=SC2086
  verilator --binary --timing --sv -Wno-fatal \\
    --x-assign fast --x-initial fast --noassert \\
    -O1 -CFLAGS -O1 -j "$JOBS" --build-jobs "$JOBS" \\
    --top-module rvc_wide_fetch_tb \\
    -Mdir "$obj" $VFLAGS \\
    -f "$flist" "$tb"
}}

build_sim wide
build_sim narrow

python3 - << "PYEOF"
import json, re, subprocess, sys
from pathlib import Path

root = Path(".")
cases = json.loads('''{cases_json}''')

def run_case(sim_name: str, case_name: str) -> dict:
    exe = root / f"obj_{{sim_name}}" / "Vrvc_wide_fetch_tb"
    hex_path = root / "hex" / f"{{case_name}}.hex"
    proc = subprocess.run(
        [str(exe), f"+HEX={{hex_path}}"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        universal_newlines=True, check=True, timeout=180,
    )
    m = re.search(
        r"RESULT status=(\\d+) m0=(\\d+) m1=(\\d+) m2=(\\d+) m3=(\\d+) cycles=(\\d+) fbtb_plus2=(\\d+)",
        proc.stdout,
    )
    if not m:
        raise RuntimeError(f"Missing RESULT line for {{sim_name}}/{{case_name}}:\\n{{proc.stdout}}\\n{{proc.stderr}}")
    status, m0, m1, m2, m3, cycles, fbtb_p2 = (int(x) for x in m.groups())
    if status != 1:
        raise RuntimeError(f"Case {{sim_name}}/{{case_name}} failed: status={{status}}")
    return dict(status=status, m0=m0, m1=m1, m2=m2, m3=m3, cycles=cycles, fbtb_plus2=fbtb_p2)

results = {{}}
for name, meta in cases.items():
    r = run_case("wide", name)
    assert r["m0"] == meta["expected_sum"], f"{{name}}: m0={{r['m0']}} != {{meta['expected_sum']}}"
    if meta.get("require_fbtb_plus2"):
        assert r["fbtb_plus2"] > 0, f"{{name}}: expected Fetch-BTB +2 hits > 0, got {{r['fbtb_plus2']}}"
    results[f"wide_{{name}}"] = r
    print(f"[PASS] wide/{{name}}: m0={{r['m0']}} cycles={{r['cycles']}} m2={{r['m2']}} m3={{r['m3']}} fbtb_plus2={{r['fbtb_plus2']}}")

narrow_ipc_res = run_case("narrow", "mixed_ipc")
assert narrow_ipc_res["m0"] == cases["mixed_ipc"]["expected_sum"]
results["narrow_mixed_ipc"] = narrow_ipc_res

wide_cyc = results["wide_mixed_ipc"]["m2"]
wide_ret = results["wide_mixed_ipc"]["m3"]
narrow_cyc = narrow_ipc_res["m2"]
narrow_ret = narrow_ipc_res["m3"]
wide_ipc = wide_ret / wide_cyc
narrow_ipc = narrow_ret / narrow_cyc
uplift = wide_ipc / narrow_ipc
summary = {{
    "results": results,
    "wide_ipc": round(wide_ipc, 4),
    "narrow_ipc": round(narrow_ipc, 4),
    "ipc_uplift": round(uplift, 4),
    "wide_cycles": wide_cyc,
    "wide_instret": wide_ret,
    "narrow_cycles": narrow_cyc,
    "narrow_instret": narrow_ret,
}}
(root / "summary.json").write_text(json.dumps(summary, indent=2) + "\\n")
print(
    f"IPC_SUMMARY wide={{wide_ipc:.4f}} ({{wide_ret}}/{{wide_cyc}}) "
    f"narrow={{narrow_ipc:.4f}} ({{narrow_ret}}/{{narrow_cyc}}) "
    f"uplift={{uplift:.4f}}x"
)
assert uplift >= 1.45, f"IPC uplift {{uplift:.4f}}x is below 1.45x target"
PYEOF
"""


def elaborate(cfg: dict, out_dir: Path, cfg_path: Path) -> None:
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    subprocess.run(
        [
            "build-ditdah-a1",
            "--no-trace",
            "--config",
            str(cfg_path),
            "--output",
            str(out_dir),
        ],
        check=True,
        cwd=ROOT,
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("result/rvc-wide-fetch"))
    parser.add_argument("--stage-only", action="store_true", help="Elaborate RTL and stage testbench without running Verilator")
    parser.add_argument("--verilator-flags", type=str, default="", help="Extra flags passed to Verilator")
    parser.add_argument("--jobs", type=int, default=4, help="Parallel build jobs for Verilator")
    args = parser.parse_args()

    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    hex_dir = out / "hex"
    hex_dir.mkdir(parents=True, exist_ok=True)

    builders = {
        "mixed_ipc": build_mixed_ipc,
        "cross_line_32b": build_cross_line_32b,
        "cross_page_fault": build_cross_page_fault,
        "fbtb_plus2_truncate": build_fbtb_plus2_truncate,
        "fence_i_smc": build_fence_i_smc,
    }
    cases_meta: dict = {}
    for name, fn in builders.items():
        img, meta = fn()
        img.write_hex(hex_dir / f"{name}.hex")
        cases_meta[name] = meta

    wide_rtl = out / "wide_rtl"
    narrow_rtl = out / "narrow_rtl"
    elaborate(make_config(3), wide_rtl, out / "wide_cfg.json")
    elaborate(make_config(1), narrow_rtl, out / "narrow_cfg.json")

    (out / "wide_tb.sv").write_text(render_tb(detect_fbtb_observer(wide_rtl)))
    (out / "narrow_tb.sv").write_text(render_tb("  wire fbtb_plus2_hit = 1'b0;"))

    runner = out / "run_verilator.sh"
    runner.write_text(render_runner(cases_meta))
    runner.chmod(0o755)

    if args.stage_only:
        print(f"Staged RVC wide-fetch RTL and testbench at {out}")
        return 0

    env = dict(
        EXTRA_VERILATOR_FLAGS=args.verilator_flags,
        BUILD_JOBS=str(args.jobs),
    )
    subprocess.run(["bash", str(runner)], check=True, env={**subprocess.os.environ, **env})
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
