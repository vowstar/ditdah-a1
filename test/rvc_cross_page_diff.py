#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Spike/RTL differential verification for RVC cross-page straddling, H-extension,
Sv39/Sv48 canonical boundaries, Svpbmt NC/IO, 16-bit RVC at 0xFFE, and FBTB false hits.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
from simulator_cache import compile_sim, rtl_dv_sources, rtl_probe_file  # noqa: E402
import vector_diff as vd  # noqa: E402


RAM_BASE = 0x80000000
RAM_BYTES = 0x80000  # 512 KiB: 0x8000_0000 .. 0x8007_FFFF
TOHOST_ADDR = 0x80001000

GCC_MARCH = "rv64imac_zicsr_zifencei_svinval"
SPIKE_ISA = "rv64imach_zicsr_zifencei_svpbmt_svinval"

LINKER_LD = """
ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .text.init : { *(.text.init) }
  . = 0x80001000;
  .tohost : {
    tohost = .;
    QUAD(0);
    fromhost = .;
    QUAD(0);
  }
  . = 0x80002000;
  .text : { *(.text*) }
  . = ALIGN(0x1000);
  .data : { *(.data*) *(.rodata*) }
  .bss : { *(.bss*) }
}
"""


def addi(rd: int, rs1: int, imm: int) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((rd & 0x1F) << 7) | 0x13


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


def jalr(rd: int, rs1: int, imm: int = 0) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((rd & 0x1F) << 7) | 0x67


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


def c_nop() -> int:
    return 0x0001


def c_li(rd: int, imm: int) -> int:
    assert rd != 0 and -32 <= imm <= 31
    return (2 << 13) | (((imm >> 5) & 1) << 12) | ((rd & 0x1F) << 7) | ((imm & 0x1F) << 2) | 1


def c_addi(rd: int, imm: int) -> int:
    assert rd != 0 and -32 <= imm <= 31 and imm != 0
    return (((imm >> 5) & 1) << 12) | ((rd & 0x1F) << 7) | ((imm & 0x1F) << 2) | 1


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


def c_beqz(rs1: int, off: int) -> int:
    assert 8 <= rs1 <= 15 and (off & 1) == 0 and -256 <= off <= 254
    return (
        (6 << 13)
        | (((off >> 8) & 1) << 12)
        | (((off >> 3) & 3) << 10)
        | ((rs1 - 8) << 7)
        | (((off >> 6) & 3) << 5)
        | (((off >> 1) & 3) << 3)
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


def c_ebreak() -> int:
    return 0x9002


def ecall() -> int:
    return 0x00000073


def emit_store_h16(addr: int, val: int) -> str:
    return f"    li t0, 0x{addr:x}\n    li t1, 0x{val & 0xFFFF:04x}\n    sh t1, 0(t0)"


def emit_store_w32(addr: int, val: int) -> str:
    if (addr & 3) == 0:
        return f"    li t0, 0x{addr:x}\n    li t1, 0x{val & 0xFFFFFFFF:08x}\n    sw t1, 0(t0)"
    lo = val & 0xFFFF
    hi = (val >> 16) & 0xFFFF
    return (
        f"    li t0, 0x{addr:x}\n"
        f"    li t1, 0x{lo:04x}\n"
        f"    sh t1, 0(t0)\n"
        f"    li t1, 0x{hi:04x}\n"
        f"    sh t1, 2(t0)"
    )


def build_h_ext_cross_page_asm() -> str:
    """Case 1: H-extension Sv39+Sv39x4 cross-page 0xFFE->0x1000 with non-contiguous HPAs."""
    insn_cross = addi(10, 9, 7)  # addi a0, s1, 7
    lo16 = insn_cross & 0xFFFF
    hi16 = (insn_cross >> 16) & 0xFFFF
    return f"""
.option norvc
.section .text.init
.globl _start
_start:
    j main

.section .text
main:
    la t0, m_trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1f
    csrw pmpcfg0, t0

    # Delegate VS ecall (10), IPF (12), IGPF (20) to HS-mode; keep HS ecall (9) in M-mode.
    li t0, (1 << 10) | (1 << 12) | (1 << 20)
    csrw medeleg, t0

    # Zero page table region 0x80020000..0x8003ffff
    li t0, 0x80020000
    li t1, 0x80040000
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 1b

    # G-stage Sv39x4 (16 KiB root at 0x8003c000):
    #   G_L2[2] -> G_L1 (0x80034000), G_L1[0] -> G_L0 (0x80035000)
    li t0, 0x8003c000 + 16
    li t1, ((0x80034000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80034000
    li t1, ((0x80035000 >> 12) << 10) | 1
    sd t1, 0(t0)

    # Identity-map G-stage pages 0x00..0x4f (code, tohost, VS tables) with U=1 RWXAD (0xDF)
    li t2, 0
    li t3, 0x50
    li t4, 0x80035000
2:
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    ori t5, t5, 0xdf
    sd t5, 0(t4)
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, 2b

    # Non-contiguous HPAs in G-stage:
    #   GPA(P0)=0x80050000 -> HPA(P0)=0x80060000
    #   GPA(P1)=0x80052000 -> initially UNMAPPED (0) for P1 G-stage fault check
    li t0, 0x80035000 + (0x50 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xdf
    sd t1, 0(t0)

    # VS-stage Sv39 (root at 0x80020000):
    #   VS_L2[2] -> VS_L1 (0x80021000)
    #   VS_L1[0] (0x80000000..0x801fffff) -> VS_L0_0 (0x80022000)
    #   VS_L1[1] (0x80200000..0x803fffff) -> VS_L0_1 (0x80023000)
    li t0, 0x80020000 + 16
    li t1, ((0x80021000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80021000
    li t1, ((0x80022000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t1, ((0x80023000 >> 12) << 10) | 1
    sd t1, 8(t0)

    # Identity-map VS pages 0x00..0x0f for VS trap handler (U=0 RWXAD = 0xCF)
    li t2, 0
    li t3, 0x10
    li t4, 0x80022000
3:
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    ori t5, t5, 0xcf
    sd t5, 0(t4)
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, 3b

    # VA(P0)=0x801ff000 (VS_L0_0[511]) -> GPA(P0)=0x80050000
    # VA(P1)=0x80200000 (VS_L0_1[0])   -> GPA(P1)=0x80052000
    li t0, 0x80022000 + (511 * 8)
    li t1, ((0x80050000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t0, 0x80023000
    li t1, ((0x80052000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)

    # Seed cross-page code at HPA(P0)+0xffc and HPA(P1)+0x000
{emit_store_h16(0x80060ffc, c_li(9, 5))}
{emit_store_h16(0x80060ffe, lo16)}
{emit_store_h16(0x80065000, hi16)}
{emit_store_h16(0x80065002, c_addi(10, 1))}
{emit_store_w32(0x80065004, ecall())}
    fence.i

    # Enter HS-mode via mret
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    la t0, hs_entry
    csrw mepc, t0
    mret

hs_entry:
    la t0, hs_trap
    csrw stvec, t0
    # Delegate IPF (12) to VS-mode; keep IGPF (20) and VS ecall (10) in HS-mode
    li t0, 1 << 12
    csrw hedeleg, t0
    la t0, vs_trap
    csrw vstvec, t0
    li t0, (8 << 60) | (0x8003c000 >> 12)
    csrw hgatp, t0
    li t0, (8 << 60) | (0x80020000 >> 12)
    csrw vsatp, t0
    .option push
    .option arch, +h
    hfence.vvma zero, zero
    hfence.gvma zero, zero
    .option pop

    li s10, 0
hs_launch:
    li s1, 0
    li a0, 0
    li s2, 0
    li t0, (1 << 7) | (1 << 8)
    csrs hstatus, t0
    li t0, 1 << 8
    csrs sstatus, t0
    li t0, 3
    beq s10, t0, 1f
    li t0, 0x801ffffc
    j 2f
1:
    li t0, 0x801ffffe
2:
    csrw sepc, t0
    sret

.balign 4
vs_trap:
    # P0 valid, P1 VS-stage PF (cause=12, vsepc=0x801ffffe, vstval=0x80200000)
    csrr s3, scause
    csrr s4, sepc
    csrr s5, stval
    li t0, 12
    bne s3, t0, vs_fail
    li t0, 0x801ffffe
    bne s4, t0, vs_fail
    li t0, 0x80200000
    bne s5, t0, vs_fail
    li t0, 5
    bne s1, t0, vs_fail
    li s2, 0x1234
    li a7, 1
    ecall
vs_fail:
    li a7, 98
    ecall

.balign 4
hs_trap:
    csrr s3, scause
    csrr s4, sepc
    csrr s5, stval
    csrr s6, htval
    csrr s7, htinst
    csrr t0, hstatus
    srli s8, t0, 6
    andi s8, s8, 1

    beqz s10, check_p1_gpf
    li t0, 1
    beq s10, t0, check_ptw_gpf
    li t0, 2
    beq s10, t0, check_vs_pf
    li t0, 3
    beq s10, t0, check_both_gpf
    li t0, 4
    beq s10, t0, check_mapped_ok
    j hs_fail

check_p1_gpf:
    # P0 valid, P1 G-stage fault: cause=20, sepc=0x801ffffe, stval=0x80200000,
    # htval=GPA(P1)>>2, htinst=0, GVA=1
    li t0, 20
    bne s3, t0, hs_fail
    li t0, 0x801ffffe
    bne s4, t0, hs_fail
    li t0, 0x80200000
    bne s5, t0, hs_fail
    li t0, 0x80052000 >> 2
    bne s6, t0, hs_fail
    bnez s7, hs_fail
    li t0, 1
    bne s8, t0, hs_fail
    li t0, 5
    bne s1, t0, hs_fail

    # Next: unmap VS_L0_1 (GPA 0x80023000) in G-stage for implicit VS-PTW G-stage fault
    li t0, 0x80035000 + (0x23 * 8)
    sd zero, 0(t0)
    .option push
    .option arch, +h
    hfence.vvma zero, zero
    hfence.gvma zero, zero
    .option pop
    li s10, 1
    j hs_launch

check_ptw_gpf:
    # P0 valid, P1 implicit VS-PTW G-stage fault:
    # cause=20, sepc=0x801ffffe, stval=0x80200000, htval=GPA(VS_L0_1)>>2, htinst=0x3000, GVA=1
    li t0, 20
    bne s3, t0, hs_fail
    li t0, 0x801ffffe
    bne s4, t0, hs_fail
    li t0, 0x80200000
    bne s5, t0, hs_fail
    li t0, 0x80023000 >> 2
    bne s6, t0, hs_fail
    li t0, 0x3000
    bne s7, t0, hs_fail
    li t0, 1
    bne s8, t0, hs_fail
    li t0, 5
    bne s1, t0, hs_fail

    # Next: restore G_L0[0x23], map G_L0[0x52]->HPA(P1), unmap VS_L0_1[0]
    li t0, 0x80035000 + (0x23 * 8)
    li t1, ((0x80023000 >> 12) << 10) | 0xdf
    sd t1, 0(t0)
    li t0, 0x80035000 + (0x52 * 8)
    li t1, ((0x80065000 >> 12) << 10) | 0xdf
    sd t1, 0(t0)
    li t0, 0x80023000
    sd zero, 0(t0)
    .option push
    .option arch, +h
    hfence.vvma zero, zero
    hfence.gvma zero, zero
    .option pop
    li s10, 2
    j hs_launch

check_vs_pf:
    # Returned via VS ecall after VS-stage PF verification
    li t0, 10
    bne s3, t0, hs_fail
    li t0, 1
    bne a7, t0, hs_fail
    li t0, 0x1234
    bne s2, t0, hs_fail

    # Next: restore VS_L0_1[0], unmap BOTH P0 and P1 in G-stage
    li t0, 0x80023000
    li t1, ((0x80052000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t0, 0x80035000 + (0x50 * 8)
    sd zero, 0(t0)
    li t0, 0x80035000 + (0x52 * 8)
    sd zero, 0(t0)
    .option push
    .option arch, +h
    hfence.vvma zero, zero
    hfence.gvma zero, zero
    .option pop
    li s10, 3
    j hs_launch

check_both_gpf:
    # P0 AND P1 both G-stage faulting -> P0 wins:
    # cause=20, sepc=stval=0x801ffffe, htval=(GPA(P0)+0xffe)>>2, htinst=0, GVA=1
    li t0, 20
    bne s3, t0, hs_fail
    li t0, 0x801ffffe
    bne s4, t0, hs_fail
    li t0, 0x801ffffe
    bne s5, t0, hs_fail
    li t0, 0x80050ffe >> 2
    bne s6, t0, hs_fail
    bnez s7, hs_fail
    li t0, 1
    bne s8, t0, hs_fail

    # Next: map both P0 and P1 to non-contiguous HPAs -> mapped cross-page success
    li t0, 0x80035000 + (0x50 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xdf
    sd t1, 0(t0)
    li t0, 0x80035000 + (0x52 * 8)
    li t1, ((0x80065000 >> 12) << 10) | 0xdf
    sd t1, 0(t0)
    .option push
    .option arch, +h
    hfence.vvma zero, zero
    hfence.gvma zero, zero
    .option pop
    li s10, 4
    j hs_launch

check_mapped_ok:
    li t0, 10
    bne s3, t0, hs_fail
    li t0, 0x80200004
    bne s4, t0, hs_fail
    li t0, 13
    bne a0, t0, hs_fail
    li a7, 99
    ecall

hs_fail:
    li a7, 98
    ecall

.balign 4
m_trap:
    csrr t0, mcause
    li t1, 9
    bne t0, t1, m_fail
    li t1, 99
    bne a7, t1, m_fail
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
    fence
1:  j 1b

m_fail:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
    fence
2:  j 2b
"""


def build_rvc_16b_at_ffe_asm() -> str:
    """Case 2: 16-bit c.j/c.jr/c.beqz/c.ebreak + fall-through at 0xFFE across
    P1 unmapped (Sv39), P1 PMP-denied (Sv39), and P1 G-stage unmapped (H-ext).
    """
    return f"""
.option norvc
.section .text.init
.globl _start
_start:
    j main

.section .text
main:
    la t0, m_trap
    csrw mtvec, t0

    # PMP0: 4 KiB NAPOT at 0x80066000..0x80066fff with R|W only (X=0 -> 0x1b)
    # PMP1: catch-all NAPOT all-ones with R|W|X (0x1f)
    li t0, (0x80066000 >> 2) | 0x1ff
    csrw pmpaddr0, t0
    li t0, -1
    csrw pmpaddr1, t0
    li t0, (0x1f << 8) | 0x1b
    csrw pmpcfg0, t0

    # Zero page tables 0x80020000..0x8003ffff
    li t0, 0x80020000
    li t1, 0x80040000
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 1b

    # Sv39 S-mode tables (0x80020000..0x80022fff):
    #   VA(P0)=0x80040000 -> HPA 0x80060000
    #   VA(P1)=0x80041000 -> initially UNMAPPED (mode 0), then HPA 0x80066000 (mode 1 PMP-denied)
    li t0, 0x80020000 + 16
    li t1, ((0x80021000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80021000
    li t1, ((0x80022000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80022000 + (0x40 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)

    # H-ext tables for mode 2:
    #   G-stage root 0x8003c000 -> G_L1 0x80034000 -> G_L0 0x80035000
    #   VS-stage root 0x80024000 -> VS_L1 0x80025000 -> VS_L0 0x80026000
    li t0, 0x8003c000 + 16
    li t1, ((0x80034000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80034000
    li t1, ((0x80035000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t2, 0
    li t3, 0x50
    li t4, 0x80035000
2:
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    ori t5, t5, 0xdf
    sd t5, 0(t4)
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, 2b
    # GPA(P0)=0x80050000 -> HPA 0x80060000; GPA(P1)=0x80052000 UNMAPPED in G-stage
    li t0, 0x80035000 + (0x50 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xdf
    sd t1, 0(t0)

    li t0, 0x80024000 + 16
    li t1, ((0x80025000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80025000
    li t1, ((0x80026000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80026000 + (0x40 * 8)
    li t1, ((0x80050000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t1, ((0x80052000 >> 12) << 10) | 0xcf
    sd t1, 8(t0)

    # Seed common code in HPA(P0)=0x80060000:
    #   0xfee: addi s3, s3, 1; 0xff2: ecall; 0xff6..0xffb: c.nop; 0xffc: c.addi s2, 1
{emit_store_w32(0x80060fee, addi(19, 19, 1))}
{emit_store_w32(0x80060ff2, ecall())}
{emit_store_h16(0x80060ff6, c_nop())}
{emit_store_h16(0x80060ff8, c_nop())}
{emit_store_h16(0x80060ffa, c_nop())}
{emit_store_h16(0x80060ffc, c_addi(18, 1))}

    # Enable satp = Sv39 at 0x80020000 (mode 0: P1 unmapped)
    li t0, (8 << 60) | (0x80020000 >> 12)
    csrw satp, t0
    sfence.vma

    # s10 = fault_mode (0=unmapped, 1=pmp, 2=gstage), s11 = op (0=c.j, 1=c.jr, 2=c.beqz taken, 3=c.ebreak, 4=c.beqz fall-through)
    li s10, 0
    li s11, 0

run_s_subtest:
    # Patch 0x80060ffe according to s11
    la t0, op_table
    slli t1, s11, 1
    add t0, t0, t1
    lhu t2, 0(t0)
    li t3, 0x80060ffe
    sh t2, 0(t3)
    fence.i

    li s2, 0
    li s3, 0
    li a0, 0x80040fee
    li t0, 4
    bne s11, t0, 1f
    li s0, 1
    j 2f
1:
    li s0, 0
2:
    # Enter S-mode via mret at 0x80040ffc
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    li t0, 0x80040ffc
    csrw mepc, t0
    mret

.balign 4
m_trap:
    csrr s4, mcause
    csrr s5, mepc
    csrr s6, mtval
    # If mode 2 finished via HS ecall (cause=9, a7=99), pass!
    li t0, 2
    beq s10, t0, m_from_hs

    li t0, 1
    bne s2, t0, m_fail
    li t0, 3
    blt s11, t0, chk_s_taken
    beq s11, t0, chk_s_ebreak
    # s11 == 4: fall-through must fault at 0x80041000
    bnez s3, m_fail
    li t0, 0x80041000
    bne s5, t0, m_fail
    bne s6, t0, m_fail
    beqz s10, 1f
    li t0, 1
    bne s4, t0, m_fail
    j next_s_step
1:
    li t0, 12
    bne s4, t0, m_fail
    j next_s_step

chk_s_taken:
    li t0, 9
    bne s4, t0, m_fail
    li t0, 0x80040ff2
    bne s5, t0, m_fail
    li t0, 1
    bne s3, t0, m_fail
    j next_s_step

chk_s_ebreak:
    li t0, 3
    bne s4, t0, m_fail
    li t0, 0x80040ffe
    bne s5, t0, m_fail
    bne s6, t0, m_fail
    bnez s3, m_fail

next_s_step:
    addi s11, s11, 1
    li t0, 5
    blt s11, t0, run_s_subtest
    li s11, 0
    addi s10, s10, 1
    li t0, 1
    beq s10, t0, setup_mode1_pmp
    j setup_mode2_hext

setup_mode1_pmp:
    # Map VA(P1)=0x80041000 -> HPA 0x80066000 (PMP0 X=0)
    li t0, 0x80022000 + (0x41 * 8)
    li t1, ((0x80066000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    sfence.vma
    j run_s_subtest

setup_mode2_hext:
    csrw satp, zero
    sfence.vma
    # Delegate breakpoint (3), VS ecall (10), IGPF (20) to HS-mode
    li t0, (1 << 3) | (1 << 10) | (1 << 20)
    csrw medeleg, t0
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    la t0, hs_mode2
    csrw mepc, t0
    mret

hs_mode2:
    la t0, hs_trap
    csrw stvec, t0
    csrw hedeleg, zero
    li t0, (8 << 60) | (0x8003c000 >> 12)
    csrw hgatp, t0
    li t0, (8 << 60) | (0x80024000 >> 12)
    csrw vsatp, t0
    .option push
    .option arch, +h
    hfence.vvma zero, zero
    hfence.gvma zero, zero
    .option pop
    li s11, 0

run_vs_subtest:
    la t0, op_table
    slli t1, s11, 1
    add t0, t0, t1
    lhu t2, 0(t0)
    li t3, 0x80060ffe
    sh t2, 0(t3)
    fence.i

    li s2, 0
    li s3, 0
    li a0, 0x80040fee
    li t0, 4
    bne s11, t0, 1f
    li s0, 1
    j 2f
1:
    li s0, 0
2:
    li t0, (1 << 7) | (1 << 8)
    csrs hstatus, t0
    li t0, 1 << 8
    csrs sstatus, t0
    li t0, 0x80040ffc
    csrw sepc, t0
    sret

.balign 4
hs_trap:
    csrr s4, scause
    csrr s5, sepc
    csrr s6, stval
    csrr s7, htval
    csrr s8, htinst
    csrr t0, hstatus
    srli s9, t0, 6
    andi s9, s9, 1

    li t0, 1
    bne s2, t0, hs_fail
    li t0, 3
    blt s11, t0, chk_vs_taken
    beq s11, t0, chk_vs_ebreak
    # s11 == 4: fall-through G-stage fault at 0x80041000
    bnez s3, hs_fail
    li t0, 20
    bne s4, t0, hs_fail
    li t0, 0x80041000
    bne s5, t0, hs_fail
    bne s6, t0, hs_fail
    li t0, 0x80052000 >> 2
    bne s7, t0, hs_fail
    bnez s8, hs_fail
    li t0, 1
    bne s9, t0, hs_fail
    j next_vs_step

chk_vs_taken:
    li t0, 10
    bne s4, t0, hs_fail
    li t0, 0x80040ff2
    bne s5, t0, hs_fail
    li t0, 1
    bne s3, t0, hs_fail
    j next_vs_step

chk_vs_ebreak:
    li t0, 3
    bne s4, t0, hs_fail
    li t0, 0x80040ffe
    bne s5, t0, hs_fail
    bne s6, t0, hs_fail
    li t0, 1
    bne s9, t0, hs_fail
    bnez s3, hs_fail

next_vs_step:
    addi s11, s11, 1
    li t0, 5
    blt s11, t0, run_vs_subtest
    li a7, 99
    ecall

hs_fail:
    li a7, 98
    ecall

m_from_hs:
    li t0, 9
    bne s4, t0, m_fail
    li t0, 99
    bne a7, t0, m_fail
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
    fence
1:  j 1b

m_fail:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
    fence
2:  j 2b

.section .rodata
.balign 2
op_table:
    .hword 0x{c_j(-16):04x}
    .hword 0x{c_jr(10):04x}
    .hword 0x{c_beqz(8, -16):04x}
    .hword 0x{c_ebreak():04x}
    .hword 0x{c_beqz(8, -16):04x}
"""


def build_non_canonical_va_straddle_asm() -> str:
    """Case 3: Sv39 (0x3F_FFFF_FFFE -> 0x40_0000_0000) & Sv48 (0x7FFF_FFFF_FFFE -> 0x8000_0000_0000)
    non-canonical VA straddle plus 16-bit RVC at canonical top.
    """
    insn_cross = addi(10, 9, 7)
    lo16 = insn_cross & 0xFFFF
    return f"""
.option norvc
.section .text.init
.globl _start
_start:
    j main

.section .text
main:
    la t0, m_trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1f
    csrw pmpcfg0, t0

    # Zero page tables 0x80020000..0x80028fff
    li t0, 0x80020000
    li t1, 0x80029000
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 1b

    # Sv39 tables: L2=0x80020000, L1=0x80021000, L0=0x80022000
    # VA 0x0000_003F_FFFF_F000: VPN[2]=255, VPN[1]=511, VPN[0]=511 -> HPA 0x80060000
    li t0, 0x80020000 + (255 * 8)
    li t1, ((0x80021000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80021000 + (511 * 8)
    li t1, ((0x80022000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80022000 + (511 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)

    # Sv48 tables: L3=0x80024000, L2=0x80025000, L1=0x80026000, L0=0x80027000
    # VA 0x0000_7FFF_FFFF_F000: VPN[3]=255, VPN[2]=511, VPN[1]=511, VPN[0]=511 -> HPA 0x80060000
    li t0, 0x80024000 + (255 * 8)
    li t1, ((0x80025000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80025000 + (511 * 8)
    li t1, ((0x80026000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80026000 + (511 * 8)
    li t1, ((0x80027000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80027000 + (511 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)

    # Seed HPA 0x80060000:
    #   0xfee: addi s3, s3, 1; 0xff2: ecall; 0xffc: c.li s1, 11; 0xffe: c.j -16 initially
{emit_store_w32(0x80060fee, addi(19, 19, 1))}
{emit_store_w32(0x80060ff2, ecall())}
{emit_store_h16(0x80060ffc, c_li(9, 11))}
{emit_store_h16(0x80060ffe, c_j(-16))}
    fence.i

    # Enable Sv39
    li t0, (8 << 60) | (0x80020000 >> 12)
    csrw satp, t0
    sfence.vma

    li s10, 0
    li s3, 0

launch:
    li s1, 0
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    li t0, 2
    bge s10, t0, 1f
    li t0, 0x0000003ffffffffc
    j 2f
1:
    li t0, 0x00007ffffffffffc
2:
    csrw mepc, t0
    mret

.balign 4
m_trap:
    csrr s4, mcause
    csrr s5, mepc
    csrr s6, mtval
    beqz s10, p0
    li t0, 1
    beq s10, t0, p1
    li t0, 2
    beq s10, t0, p2
    li t0, 3
    beq s10, t0, p3
    j m_fail

p0:
    # Sv39 16-bit c.j at 0x3F_FFFF_FFFE must NOT fault on non-canonical 0x40_0000_0000
    li t0, 9
    bne s4, t0, m_fail
    li t0, 0x0000003ffffffff2
    bne s5, t0, m_fail
    li t0, 11
    bne s1, t0, m_fail
    li t0, 1
    bne s3, t0, m_fail
    # Patch 0x80060ffe with low16 of 32-bit addi -> Sv39 non-canonical straddle
{emit_store_h16(0x80060ffe, lo16)}
    fence.i
    li s10, 1
    j launch

p1:
    # Sv39 32-bit straddle 0x3F_FFFF_FFFE -> 0x40_0000_0000: cause=12, epc=PC, tval=PC+2
    li t0, 12
    bne s4, t0, m_fail
    li t0, 0x0000003ffffffffe
    bne s5, t0, m_fail
    li t0, 0x0000004000000000
    bne s6, t0, m_fail
    li t0, 11
    bne s1, t0, m_fail
    # Switch to Sv48 and test 16-bit c.j at 0x7FFF_FFFF_FFFE first
{emit_store_h16(0x80060ffc, c_li(9, 13))}
{emit_store_h16(0x80060ffe, c_j(-16))}
    fence.i
    li t0, (9 << 60) | (0x80024000 >> 12)
    csrw satp, t0
    sfence.vma
    li s10, 2
    j launch

p2:
    # Sv48 16-bit c.j at 0x7FFF_FFFF_FFFE must NOT fault on non-canonical 0x8000_0000_0000
    li t0, 9
    bne s4, t0, m_fail
    li t0, 0x00007ffffffffff2
    bne s5, t0, m_fail
    li t0, 13
    bne s1, t0, m_fail
    li t0, 2
    bne s3, t0, m_fail
    # Patch 0x80060ffe with low16 of 32-bit addi -> Sv48 non-canonical straddle
{emit_store_h16(0x80060ffe, lo16)}
    fence.i
    li s10, 3
    j launch

p3:
    # Sv48 32-bit straddle 0x7FFF_FFFF_FFFE -> 0x8000_0000_0000: cause=12, epc=PC, tval=PC+2
    li t0, 12
    bne s4, t0, m_fail
    li t0, 0x00007ffffffffffe
    bne s5, t0, m_fail
    li t0, 0x0000800000000000
    bne s6, t0, m_fail
    li t0, 13
    bne s1, t0, m_fail
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
    fence
1:  j 1b

m_fail:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
    fence
2:  j 2b
"""


def build_svpbmt_cross_page_asm() -> str:
    """Case 4: P0 cacheable (PBMT=0) + P1 Svpbmt NC (1) and IO (2) straddle,
    plus 16-bit c.j at 0xFFE with P1=IO and reverse NC->PMA straddle.
    """
    insn_cross = addi(10, 9, 7)
    lo16 = insn_cross & 0xFFFF
    hi16 = (insn_cross >> 16) & 0xFFFF
    return f"""
.option norvc
.section .text.init
.globl _start
_start:
    j main

.section .text
main:
    la t0, m_trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1f
    csrw pmpcfg0, t0
    # Enable menvcfg.PBMTE (bit 62)
    li t0, 1 << 62
    csrs menvcfg, t0

    li t0, 0x80020000
    li t1, 0x80023000
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 1b

    # Sv39 tables: VA(P0)=0x80040000 -> HPA 0x80060000 (PBMT=0)
    #              VA(P1)=0x80041000 -> HPA 0x80065000 (PBMT=1 NC initially)
    li t0, 0x80020000 + 16
    li t1, ((0x80021000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80021000
    li t1, ((0x80022000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80022000 + (0x40 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t1, (1 << 61) | ((0x80065000 >> 12) << 10) | 0xcf
    sd t1, 8(t0)

    # Seed P0 (0x80060000) and P1 (0x80065000)
{emit_store_w32(0x80060fee, addi(19, 19, 1))}
{emit_store_w32(0x80060ff2, ecall())}
{emit_store_h16(0x80060ffc, c_li(9, 5))}
{emit_store_h16(0x80060ffe, lo16)}
{emit_store_h16(0x80065000, hi16)}
{emit_store_h16(0x80065002, c_addi(10, 3))}
{emit_store_w32(0x80065004, ecall())}
    fence.i

    li t0, (8 << 60) | (0x80020000 >> 12)
    csrw satp, t0
    sfence.vma
    li s10, 0
    li s3, 0

launch:
    li s1, 0
    li a0, 0
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    li t0, 0x80040ffc
    csrw mepc, t0
    mret

.balign 4
m_trap:
    csrr s4, mcause
    csrr s5, mepc
    beqz s10, p0_nc
    li t0, 1
    beq s10, t0, p1_io
    li t0, 2
    beq s10, t0, p2_io_cj
    li t0, 3
    beq s10, t0, p3_rev_nc
    j m_fail

p0_nc:
    # P0(PBMT=0) -> P1(PBMT=1 NC) straddle
    li t0, 9
    bne s4, t0, m_fail
    li t0, 0x80041004
    bne s5, t0, m_fail
    li t0, 5
    bne s1, t0, m_fail
    li t0, 15
    bne a0, t0, m_fail
    # Switch P1 to PBMT=2 (IO)
    li t0, 0x80022000 + (0x41 * 8)
    li t1, (2 << 61) | ((0x80065000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    sfence.vma
    li s10, 1
    j launch

p1_io:
    # P0(PBMT=0) -> P1(PBMT=2 IO) straddle
    li t0, 9
    bne s4, t0, m_fail
    li t0, 0x80041004
    bne s5, t0, m_fail
    li t0, 5
    bne s1, t0, m_fail
    li t0, 15
    bne a0, t0, m_fail
    # Place 16-bit c.j -16 at 0x80040ffe while P1 is PBMT=2 (IO)
{emit_store_h16(0x80060ffe, c_j(-16))}
    fence.i
    li s10, 2
    j launch

p2_io_cj:
    li t0, 9
    bne s4, t0, m_fail
    li t0, 0x80040ff2
    bne s5, t0, m_fail
    li t0, 5
    bne s1, t0, m_fail
    li t0, 1
    bne s3, t0, m_fail
    # Reverse straddle: P0(PBMT=1 NC) -> P1(PBMT=0 cacheable)
{emit_store_h16(0x80060ffe, lo16)}
    fence.i
    li t0, 0x80022000 + (0x40 * 8)
    li t1, (1 << 61) | ((0x80060000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t1, ((0x80065000 >> 12) << 10) | 0xcf
    sd t1, 8(t0)
    sfence.vma
    li s10, 3
    j launch

p3_rev_nc:
    li t0, 9
    bne s4, t0, m_fail
    li t0, 0x80041004
    bne s5, t0, m_fail
    li t0, 5
    bne s1, t0, m_fail
    li t0, 15
    bne a0, t0, m_fail
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
    fence
1:  j 1b

m_fail:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
    fence
2:  j 2b
"""


def build_fbtb_false_hit_and_redirect_asm() -> str:
    """Case 5: FBTB tag-alias false hit on 0xFFE straddle (mapped P1 and unmapped P1)
    plus branch/indirect redirect mid-straddle (mapped P1 and unmapped P1).
    """
    insn_cross = addi(10, 9, 7)
    lo16 = insn_cross & 0xFFFF
    hi16 = (insn_cross >> 16) & 0xFFFF
    return f"""
.option norvc
.section .text.init
.globl _start
_start:
    j main

.section .text
main:
    la t0, m_trap
    csrw mtvec, t0
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1f
    csrw pmpcfg0, t0

    li t0, 0x80020000
    li t1, 0x80025000
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 1b

    # Sv39 tables (all mapped up front so no sfence.vma clears FBTB between training and alias):
    #   L2[2] -> L1 (0x80021000)
    #   L1[0] (0x80000000..0x801fffff) -> L0_0 (0x80022000)
    #   L1[1] (0x80200000..0x803fffff) -> L0_1 (0x80023000)  (+2 MiB FBTB alias!)
    #   L1[2] (0x80400000..0x805fffff) -> L0_2 (0x80024000)  (+4 MiB FBTB alias!)
    li t0, 0x80020000 + 16
    li t1, ((0x80021000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80021000
    li t1, ((0x80022000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t1, ((0x80023000 >> 12) << 10) | 1
    sd t1, 8(t0)
    li t1, ((0x80024000 >> 12) << 10) | 1
    sd t1, 16(t0)

    # L0_0:
    #   0x80040000 (FBTB trainer)             -> HPA 0x80060000
    #   0x80042000 (redirect P0, mapped P1)   -> HPA 0x80068000
    #   0x80043000 (redirect P1, mapped)      -> HPA 0x80069000
    #   0x80044000 (redirect P0, unmapped P1) -> HPA 0x8006a000
    #   0x80045000 (redirect P1, UNMAPPED)    -> 0
    li t0, 0x80022000 + (0x40 * 8)
    li t1, ((0x80060000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t0, 0x80022000 + (0x42 * 8)
    li t1, ((0x80068000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t1, ((0x80069000 >> 12) << 10) | 0xcf
    sd t1, 8(t0)
    li t1, ((0x8006a000 >> 12) << 10) | 0xcf
    sd t1, 16(t0)

    # L0_1 (+2 MiB FBTB alias, mapped P1):
    #   0x80240000 -> HPA 0x80062000, 0x80241000 -> HPA 0x80063000
    li t0, 0x80023000 + (0x40 * 8)
    li t1, ((0x80062000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)
    li t1, ((0x80063000 >> 12) << 10) | 0xcf
    sd t1, 8(t0)

    # L0_2 (+4 MiB FBTB alias, UNMAPPED P1):
    #   0x80440000 -> HPA 0x80062000, 0x80441000 -> 0 (UNMAPPED)
    li t0, 0x80024000 + (0x40 * 8)
    li t1, ((0x80062000 >> 12) << 10) | 0xcf
    sd t1, 0(t0)

    # --- Page A: FBTB Trainer at HPA 0x80060000 (VA 0x80040000) ---
    # 0xfd0: addi s0, s0, -1
    # 0xfd4: bne  s0, zero, +8 (-> 0xfdc)
    # 0xfd8: jalr zero, a1, 0  (jump directly to +2 MiB / +4 MiB alias without fence!)
    # 0xfdc: jal  zero, +28    (-> 0xff8)
    # 0xff8: c.addi s4, 1      (off=0)
    # 0xffa: c.j -42           (-> 0xfd0, off=1, trains FBTB idx=63 tag=0x207 kind=0!)
    # 0xffc: c.nop; 0xffe: c.nop
{emit_store_w32(0x80060fd0, addi(8, 8, -1))}
{emit_store_w32(0x80060fd4, bne(8, 0, 8))}
{emit_store_w32(0x80060fd8, jalr(0, 11, 0))}
{emit_store_w32(0x80060fdc, jal(0, 0xff8 - 0xfdc))}
{emit_store_h16(0x80060ff8, c_addi(20, 1))}
{emit_store_h16(0x80060ffa, c_j(0xfd0 - 0xffa))}
{emit_store_h16(0x80060ffc, c_nop())}
{emit_store_h16(0x80060ffe, c_nop())}

    # --- Page B: FBTB Alias Straddler at HPA 0x80062000 / 0x80063000 ---
    # 0xff8: c.addi s1, 1
    # 0xffa: c.addi s1, 2  (NOT a branch -> FBTB false hit triggers restoreCarry!)
    # 0xffc: c.addi s1, 3
    # 0xffe..0x1001: addi a0, s1, 7 (straddles 0xffe -> 0x1000!)
    # 0x1002: c.addi a0, 5
    # 0x1004: ecall
{emit_store_h16(0x80062ff8, c_addi(9, 1))}
{emit_store_h16(0x80062ffa, c_addi(9, 2))}
{emit_store_h16(0x80062ffc, c_addi(9, 3))}
{emit_store_h16(0x80062ffe, lo16)}
{emit_store_h16(0x80063000, hi16)}
{emit_store_h16(0x80063002, c_addi(10, 5))}
{emit_store_w32(0x80063004, ecall())}

    # --- Page C: Mispredicted Branch Redirect Mid-Straddle (mapped P1) ---
    # HPA 0x80068000 (VA 0x80042000) / HPA 0x80069000 (VA 0x80043000):
    # 0xfc0: addi s5, s5, 1; 0xfc4: ecall
    # 0xff8: c.bnez s0, -56 (-> 0xfc0, trained NOT-TAKEN 6x, then TAKEN!)
    # 0xffa: c.addi s1, 1; 0xffc: c.addi s1, 2; 0xffe..0x1001: addi a0, s1, 7
    # 0x1002: c.addi s6, -1
    # 0x1004: bne s6, zero, -12 (-> 0xff8)
    # 0x1008: addi s0, zero, 1
    # 0x100c: jal zero, -20 (-> 0xff8)
{emit_store_w32(0x80068fc0, addi(21, 21, 1))}
{emit_store_w32(0x80068fc4, ecall())}
{emit_store_h16(0x80068ff8, c_bnez(8, 0xfc0 - 0xff8))}
{emit_store_h16(0x80068ffa, c_addi(9, 1))}
{emit_store_h16(0x80068ffc, c_addi(9, 2))}
{emit_store_h16(0x80068ffe, lo16)}
{emit_store_h16(0x80069000, hi16)}
{emit_store_h16(0x80069002, c_addi(22, -1))}
{emit_store_w32(0x80069004, bne(22, 0, 0xff8 - 0x1004))}
{emit_store_w32(0x80069008, addi(8, 0, 1))}
{emit_store_w32(0x8006900c, jal(0, 0xff8 - 0x100c))}

    # --- Page D: Indirect Redirect Mid-Straddle (UNMAPPED P1 = 0x80045000) ---
    # HPA 0x8006a000 (VA 0x80044000):
    # 0xfc0: addi s5, s5, 1; 0xfc4: ecall
    # 0xff8: c.addi s1, 1
    # 0xffa: c.jr a2        (a2=0x80044fc0, no BTB hit -> speculative fall-through into 0xffe->unmapped P1!)
    # 0xffc: c.addi s1, 31  (poison!)
    # 0xffe: lo16           (straddles into UNMAPPED 0x80045000, must be squashed!)
{emit_store_w32(0x8006afc0, addi(21, 21, 1))}
{emit_store_w32(0x8006afc4, ecall())}
{emit_store_h16(0x8006aff8, c_addi(9, 1))}
{emit_store_h16(0x8006affa, c_jr(12))}
{emit_store_h16(0x8006affc, c_addi(9, 31))}
{emit_store_h16(0x8006affe, lo16)}
    fence.i

    li t0, (8 << 60) | (0x80020000 >> 12)
    csrw satp, t0
    sfence.vma

    li s10, 0
    li s5, 0

    # Train FBTB at 0x80040ff8 (4 iterations), jump to +2 MiB alias 0x80240ff8 (mapped P1)
    li s0, 4
    li s1, 0
    li a0, 0
    li s4, 0
    li a1, 0x80240ff8
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    li t0, 0x80040ff8
    csrw mepc, t0
    mret

.balign 4
m_trap:
    csrr t5, mcause
    csrr t6, mepc
    csrr t4, mtval
    beqz s10, p0_fbtb_mapped
    li t0, 1
    beq s10, t0, p1_fbtb_unmapped
    li t0, 2
    beq s10, t0, p2_redir_mapped
    li t0, 3
    beq s10, t0, p3_redir_unmapped
    j m_fail

p0_fbtb_mapped:
    li t0, 9
    bne t5, t0, m_fail
    li t0, 0x80241004
    bne t6, t0, m_fail
    li t0, 4
    bne s4, t0, m_fail
    li t0, 6
    bne s1, t0, m_fail
    li t0, 18
    bne a0, t0, m_fail

    # Re-train FBTB at 0x80040ff8, jump to +4 MiB alias 0x80440ff8 (UNMAPPED P1)
    li s10, 1
    li s0, 4
    li s1, 0
    li a0, 0
    li s4, 0
    li a1, 0x80440ff8
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    li t0, 0x80040ff8
    csrw mepc, t0
    mret

p1_fbtb_unmapped:
    li t0, 12
    bne t5, t0, m_fail
    li t0, 0x80440ffe
    bne t6, t0, m_fail
    li t0, 0x80441000
    bne t4, t0, m_fail
    li t0, 4
    bne s4, t0, m_fail
    li t0, 6
    bne s1, t0, m_fail

    # Mispredicted branch redirect mid-straddle (mapped P1)
    li s10, 2
    li s0, 0
    li s1, 0
    li a0, 0
    li s6, 6
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    li t0, 0x80042ff8
    csrw mepc, t0
    mret

p2_redir_mapped:
    li t0, 9
    bne t5, t0, m_fail
    li t0, 0x80042fc4
    bne t6, t0, m_fail
    li t0, 1
    bne s5, t0, m_fail
    # 6 fall-through iterations: s1 = 6*3 = 18, a0 = 18 + 7 = 25; 7th iteration redirected at 0xff8
    li t0, 18
    bne s1, t0, m_fail
    li t0, 25
    bne a0, t0, m_fail

    # Indirect redirect mid-straddle (UNMAPPED P1 = 0x80045000)
    li s10, 3
    li s1, 0
    li a0, 0
    li a2, 0x80044fc0
    li t0, 3 << 11
    csrc mstatus, t0
    li t0, 1 << 11
    csrs mstatus, t0
    li t0, 0x80044ff8
    csrw mepc, t0
    mret

p3_redir_unmapped:
    li t0, 9
    bne t5, t0, m_fail
    li t0, 0x80044fc4
    bne t6, t0, m_fail
    li t0, 2
    bne s5, t0, m_fail
    li t0, 1
    bne s1, t0, m_fail
    bnez a0, m_fail
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
    fence
1:  j 1b

m_fail:
    li t0, 3
    la t1, tohost
    sd t0, 0(t1)
    fence
2:  j 2b
"""


CASES = {
    "h_ext_cross_page_straddle": build_h_ext_cross_page_asm,
    "rvc_16b_at_ffe_boundary": build_rvc_16b_at_ffe_asm,
    "non_canonical_va_straddle": build_non_canonical_va_straddle_asm,
    "svpbmt_cross_page_straddle": build_svpbmt_cross_page_asm,
    "fbtb_false_hit_and_redirect_straddle": build_fbtb_false_hit_and_redirect_asm,
}


def make_scalar_config(issue_width: int) -> dict[str, Any]:
    wide = issue_width > 1
    return {
        "resetVector": str(RAM_BASE),
        "hartCount": 1,
        "physicalAddressBits": 56,
        "virtualAddressBits": 48,
        "tlbEntries": 0,
        "iTlbEntries": 4,
        "dTlbEntries": 4,
        "iCacheBytes": 8192,
        "enableBurstRefill": True,
        "dCacheBytes": 8192,
        "dCacheWays": 1,
        "dCacheWriteback": False,
        "l2CacheBytes": 0,
        "axiDataBits": 64,
        "pmpEntries": 16,
        "issueWidth": issue_width,
        "loadQueueEntries": 2 if wide else 1,
        "enableM": True,
        "enableA": True,
        "enableC": True,
        "enableUserMode": True,
        "enableSupervisorMode": True,
        "enableHypervisorMode": True,
        "enableInterrupts": True,
        "enableSvpbmt": True,
        "enableSvinval": True,
        "enableBranchPrediction": wide,
        "branchPredictorEntries": 64 if wide else 0,
        "enableTrace": True,
        "memoryRegions": [
            {
                "base": str(RAM_BASE),
                "size": str(RAM_BYTES),
                "readable": True,
                "writable": True,
                "executable": True,
                "atomic": True,
                "device": False,
                "dataCacheable": True,
            }
        ],
    }


def generate_scalar_diff_wrapper(rtl_dir: Path, out_sv: Path) -> dict[str, Any]:
    manifest = json.loads((rtl_dir / "ditdah_a1_config.json").read_text())
    cfg = manifest["parameters"]
    width = cfg["issueWidth"]
    pa_bits = cfg["physicalAddressBits"]
    probes = dict(
        re.findall(r"`define ref_DitDahA1Backend_(\w+) (\S+)", rtl_probe_file(rtl_dir).read_text())
    )
    top_sv = (rtl_dir / "DitDahA1.sv").read_text()
    core_m = re.search(r"\bDitDahA1Core\s+(\w+)\s*\(", top_sv)
    core_inst = core_m.group(1) if core_m else "core_0"
    be = f"dut.{core_inst}.backend"

    ports = [
        "  input  wire clock",
        "  input  wire reset",
        "  output wire axi_ar_valid",
        "  input  wire axi_ar_ready",
        f"  output wire [{pa_bits - 1}:0] axi_ar_bits_addr",
        "  output wire [2:0] axi_ar_bits_size",
        "  output wire [7:0] axi_ar_bits_len",
        "  output wire [1:0] axi_ar_bits_burst",
        "  output wire [0:0] axi_ar_bits_id",
        "  output wire axi_ar_bits_lock",
        "  input  wire axi_r_valid",
        "  output wire axi_r_ready",
        "  input  wire [63:0] axi_r_bits_data",
        "  input  wire [1:0] axi_r_bits_resp",
        "  input  wire [0:0] axi_r_bits_id",
        "  input  wire axi_r_bits_last",
        "  output wire axi_aw_valid",
        "  input  wire axi_aw_ready",
        f"  output wire [{pa_bits - 1}:0] axi_aw_bits_addr",
        "  output wire [2:0] axi_aw_bits_size",
        "  output wire [7:0] axi_aw_bits_len",
        "  output wire [1:0] axi_aw_bits_burst",
        "  output wire [0:0] axi_aw_bits_id",
        "  output wire axi_aw_bits_lock",
        "  output wire axi_w_valid",
        "  input  wire axi_w_ready",
        "  output wire [63:0] axi_w_bits_data",
        "  output wire [7:0] axi_w_bits_strb",
        "  output wire axi_w_bits_last",
        "  input  wire axi_b_valid",
        "  output wire axi_b_ready",
        "  input  wire [1:0] axi_b_bits_resp",
        "  input  wire [0:0] axi_b_bits_id",
        "  output wire tr_valid",
        "  output wire [3:0] tr_count",
        "  output wire [63:0] tr_order",
    ]
    for s in range(width):
        ports += [
            f"  output wire [63:0] tr_pc_{s}",
            f"  output wire [31:0] tr_insn_{s}",
            f"  output wire [63:0] tr_next_pc_{s}",
            f"  output wire [4:0] tr_rd_{s}",
            f"  output wire tr_rd_write_{s}",
            f"  output wire [63:0] tr_val_{s}",
            f"  output wire tr_trap_{s}",
            f"  output wire [63:0] tr_cause_{s}",
            f"  output wire [63:0] tr_tval_{s}",
        ]

    def slot_sel(probe_name: str, slot: int, bits: int) -> str:
        ref = f"{be}.{probes[probe_name]}"
        if width == 1:
            return ref
        if bits == 1:
            return f"{ref}[{slot}]"
        return f"{ref}[{(slot + 1) * bits - 1}:{slot * bits}]"

    assigns = [
        f"  assign tr_valid = {be}.{probes['valid']};",
        f"  assign tr_count = {{3'b0, {be}.{probes['count']}}};"
        if width == 1
        else f"  assign tr_count = {{2'b0, {be}.{probes['count']}}};",
        f"  assign tr_order = {be}.{probes['order']};",
    ]
    for s in range(width):
        assigns += [
            f"  assign tr_pc_{s} = {slot_sel('pc', s, 64)};",
            f"  assign tr_insn_{s} = {slot_sel('instruction', s, 32)};",
            f"  assign tr_next_pc_{s} = {slot_sel('nextPc', s, 64)};",
            f"  assign tr_rd_{s} = {slot_sel('rd', s, 5)};",
            f"  assign tr_rd_write_{s} = {slot_sel('rdWrite', s, 1)};",
            f"  assign tr_val_{s} = {slot_sel('value', s, 64)};",
            f"  assign tr_trap_{s} = {slot_sel('trap', s, 1)};",
            f"  assign tr_cause_{s} = {slot_sel('cause', s, 64)};",
            f"  assign tr_tval_{s} = {slot_sel('tval', s, 64)};",
        ]

    sv = (
        "module DitDahA1RvcDiffTop (\n"
        + ",\n".join(ports)
        + "\n);\n"
        + "  DitDahA1 dut (\n"
        + "    .clock_clock(clock),\n"
        + "    .reset_reset(reset),\n"
        + "    .meip_lines(1'b0),\n"
        + "    .msip_lines(1'b0),\n"
        + "    .mtip_lines(1'b0),\n"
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
    return {"issue_width": width}


def generate_scalar_diff_cpp(meta: dict[str, Any], out_cpp: Path) -> None:
    width = meta["issue_width"]
    slot_lines = []
    for s in range(width):
        slot_lines.append(
            f"""        if (s == {s}) {{
                SlotRec r;
                r.order = dut.tr_order + {s};
                r.pc = dut.tr_pc_{s};
                r.insn = dut.tr_insn_{s};
                r.rd = dut.tr_rd_{s};
                r.rd_write = dut.tr_rd_write_{s};
                r.val = dut.tr_val_{s};
                r.trap = dut.tr_trap_{s};
                r.cause = dut.tr_cause_{s};
                r.tval = dut.tr_tval_{s};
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
#include "VDitDahA1RvcDiffTop.h"
#include "verilated.h"

static constexpr uint64_t RAM_BASE = 0x{RAM_BASE:x}ULL;
static constexpr uint64_t RAM_BYTES = 0x{RAM_BYTES:x}ULL;
static constexpr uint64_t TOHOST_ADDR = 0x{TOHOST_ADDR:x}ULL;

struct ReadBeat {{ uint64_t data; uint32_t id; uint8_t resp; bool last; }};
struct WriteResp {{ uint32_t id; uint8_t resp; }};
struct SlotRec {{
    uint64_t order, pc, val, cause, tval;
    uint32_t insn;
    uint8_t rd;
    bool rd_write, trap;
}};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    if (argc < 4) {{
        std::fprintf(stderr, "Usage: %s <bin> <max_cycles> <trace_jsonl>\\n", argv[0]);
        return 2;
    }}
    std::string bin_path = argv[1];
    uint64_t max_cycles = std::strtoull(argv[2], nullptr, 10);
    std::string trace_path = argv[3];

    std::vector<uint8_t> ram(RAM_BYTES, 0);
    {{
        std::ifstream ifs(bin_path, std::ios::binary);
        if (!ifs) {{ std::fprintf(stderr, "Cannot open %s\\n", bin_path.c_str()); return 2; }}
        ifs.read(reinterpret_cast<char*>(ram.data()), RAM_BYTES);
    }}
    FILE* tf = std::fopen(trace_path.c_str(), "w");
    if (!tf) {{ std::fprintf(stderr, "Cannot open %s\\n", trace_path.c_str()); return 2; }}

    VDitDahA1RvcDiffTop dut;
    dut.clock = 0; dut.reset = 1;
    dut.axi_ar_ready = 1; dut.axi_r_valid = 0; dut.axi_r_bits_data = 0;
    dut.axi_r_bits_resp = 0; dut.axi_r_bits_id = 0; dut.axi_r_bits_last = 0;
    dut.axi_aw_ready = 1; dut.axi_w_ready = 1;
    dut.axi_b_valid = 0; dut.axi_b_bits_resp = 0; dut.axi_b_bits_id = 0;
    for (int i = 0; i < 8; i++) {{
        dut.clock = 0; dut.eval();
        dut.clock = 1; dut.eval();
    }}
    dut.reset = 0;

    bool aw_active = false;
    uint64_t aw_addr = 0;
    uint32_t aw_size = 0, aw_id = 0;
    std::deque<ReadBeat> r_queue;
    std::deque<WriteResp> b_queue;
    bool tohost_written = false;
    uint64_t tohost_val = 0;
    bool done = false;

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
            for (int b = 0; b < 8; b++) {{
                if ((strb >> b) & 1) ram[off + b] = static_cast<uint8_t>((data >> (b * 8)) & 0xFF);
            }}
        }}
    }};

    uint64_t cyc = 0;
    for (; cyc < max_cycles && !done; cyc++) {{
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
            dut.axi_r_bits_data = 0; dut.axi_r_bits_resp = 0; dut.axi_r_bits_id = 0; dut.axi_r_bits_last = 0;
        }}

        dut.clock = 0; dut.eval();
        bool aw_fire = dut.axi_aw_valid && dut.axi_aw_ready;
        uint64_t cur_aw_addr = dut.axi_aw_bits_addr;
        uint32_t cur_aw_size = dut.axi_aw_bits_size;
        uint32_t cur_aw_id = dut.axi_aw_bits_id;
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
        bool r_fire = dut.axi_r_valid && dut.axi_r_ready;

        bool do_retire = dut.tr_valid && dut.tr_count > 0;
        std::vector<SlotRec> retired;
        if (do_retire) {{
            int cnt = dut.tr_count;
            for (int s = 0; s < cnt; s++) {{
{chr(10).join(slot_lines)}
            }}
        }}

        dut.clock = 1; dut.eval();

        if (b_fire) b_queue.pop_front();
        if (r_fire) r_queue.pop_front();
        if (aw_fire) {{
            aw_active = true; aw_addr = cur_aw_addr; aw_size = 1u << cur_aw_size; aw_id = cur_aw_id;
        }}
        if (w_fire) {{
            write_beat(aw_addr, cur_w_data, cur_w_strb);
            if ((aw_addr & ~7ULL) == TOHOST_ADDR && cur_w_strb != 0) {{
                tohost_written = true;
                tohost_val = cur_w_data;
            }}
            aw_addr += aw_size;
            if (cur_w_last) {{
                aw_active = false;
                b_queue.push_back(WriteResp{{aw_id, 0}});
            }}
        }}
        if (ar_fire) {{
            uint32_t step = 1u << cur_ar_size;
            uint64_t addr = cur_ar_addr;
            for (uint32_t b = 0; b <= cur_ar_len; b++) {{
                uint8_t resp = (addr >= RAM_BASE && addr < RAM_BASE + RAM_BYTES) ? 0 : 2;
                r_queue.push_back(ReadBeat{{read_u64(addr), cur_ar_id, resp, b == cur_ar_len}});
                addr += step;
            }}
        }}

        for (const auto& r : retired) {{
            std::fprintf(
                tf,
                "{{\\"order\\":%llu,\\"pc\\":%llu,\\"insn\\":%u,\\"rd\\":%u,\\"rd_write\\":%s,\\"rd_val\\":%llu,\\"trap\\":%s,\\"cause\\":%llu,\\"tval\\":%llu}}\\n",
                (unsigned long long)r.order,
                (unsigned long long)r.pc,
                (unsigned)r.insn,
                (unsigned)r.rd,
                r.rd_write ? "true" : "false",
                (unsigned long long)r.val,
                r.trap ? "true" : "false",
                (unsigned long long)r.cause,
                (unsigned long long)r.tval
            );
            if (tohost_written && !r.trap && ((r.insn & 0x7fu) == 0x23u)) {{
                done = true;
                break;
            }}
        }}
    }}
    std::fclose(tf);
    std::printf("TOHOST=%llu WRITTEN=%d CYCLES=%llu\\n",
                (unsigned long long)tohost_val, tohost_written ? 1 : 0, (unsigned long long)cyc);
    return (tohost_written && tohost_val == 1) ? 0 : 1;
}}
"""
    out_cpp.write_text(cpp)


def elaborate_rtl(cfg: dict[str, Any], out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    subprocess.run(
        ["build-ditdah-a1", "--config", str(cfg_path), "--output", str(rtl_dir)],
        check=True,
        cwd=ROOT,
    )


def compile_scalar_sim(rtl_dir: Path, build_dir: Path, build_jobs: int) -> Path:
    build_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        bench = Path(tmp)
        sv = bench / "rvc_diff_top.sv"
        cpp = bench / "rvc_diff_harness.cpp"
        meta = generate_scalar_diff_wrapper(rtl_dir, sv)
        generate_scalar_diff_cpp(meta, cpp)
        sources = [(rtl_dir / name).resolve() for name in (rtl_dir / "filelist.f").read_text().splitlines() if name.strip()]
        dv_files, dv_inc = rtl_dv_sources(rtl_dir)
        command = [
            "verilator", "--cc", "--exe", "--build", "--sv",
            "--x-assign", "fast", "--x-initial", "fast", "--noassert",
            "--output-split", "20000",
            "-Wno-fatal", "-j", str(build_jobs), "--build-jobs", str(build_jobs),
            "-MAKEFLAGS", "OPT_FAST=-O1 OPT_SLOW=-O0 OPT_GLOBAL=-O1",
            f"-I{rtl_dir.resolve()}", *dv_inc,
            "--top-module", "DitDahA1RvcDiffTop",
            "--Mdir", str((build_dir / "obj").resolve()),
            *sources, *dv_files, sv, cpp,
        ]
        return compile_sim(command, rtl_dir, bench, build_dir, [sv, cpp])


def assemble_case(name: str, asm_source: str, work_dir: Path) -> tuple[Path, Path]:
    work_dir.mkdir(parents=True, exist_ok=True)
    asm_path = work_dir / f"{name}.S"
    ld_path = work_dir / f"{name}.ld"
    elf_path = work_dir / f"{name}.elf"
    bin_path = work_dir / f"{name}.bin"
    asm_path.write_text(f'.file "{asm_path.name}"\n' + asm_source)
    ld_path.write_text(LINKER_LD)
    vd.run_cmd([
        "riscv64-unknown-elf-gcc",
        f"-march={GCC_MARCH}",
        "-mabi=lp64",
        "-nostdlib",
        "-nostartfiles",
        "-static",
        "-T", str(ld_path),
        str(asm_path),
        "-o", str(elf_path),
    ])
    vd.elf_to_bin(elf_path, bin_path, ram_base=RAM_BASE, size=RAM_BYTES)
    return elf_path, bin_path


def run_spike_scalar(elf_path: Path, log_path: Path) -> list[dict[str, Any]]:
    spike = vd.find_tool("spike", "SPIKE", "/nix/store/*-spike-*/bin/spike")
    vd.run_cmd(
        [
            spike,
            "--misaligned",
            f"--isa={SPIKE_ISA}",
            f"--pc=0x{RAM_BASE:x}",
            f"-m0x{RAM_BASE:x}:0x{RAM_BYTES:x}",
            "-l",
            "--log-commits",
            f"--log={log_path}",
            str(elf_path),
        ],
        timeout=120,
    )
    return vd.parse_spike_log(log_path, vlen=128)


def run_dut_scalar(sim_bin: Path, bin_path: Path, trace_path: Path, max_cycles: int = 1000000) -> list[dict[str, Any]]:
    res = vd.run_cmd([str(sim_bin), str(bin_path), str(max_cycles), str(trace_path)], timeout=180)
    assert "TOHOST=1 WRITTEN=1" in res.stdout, f"DUT did not pass tohost:\n{res.stdout}\n{res.stderr}"
    return [json.loads(line) for line in trace_path.read_text().splitlines() if line.strip()]


def compare_scalar_traces(dut_events: list[dict[str, Any]], ref_events: list[dict[str, Any]]) -> dict[str, int]:
    if len(dut_events) != len(ref_events):
        min_n = min(len(dut_events), len(ref_events))
        first_div = None
        for idx in range(min_n):
            d, r = dut_events[idx], ref_events[idx]
            if d["pc"] != r["pc"] or d["trap"] != r["trap"]:
                first_div = (idx, hex(d["pc"]), hex(r["pc"]), d["trap"], r["trap"])
                break
        raise AssertionError(
            f"Trace length mismatch: DUT={len(dut_events)} vs Spike={len(ref_events)} (first_div={first_div})"
        )
    traps = 0
    for idx, (d, r) in enumerate(zip(dut_events, ref_events)):
        ctx = f"step={idx} pc=0x{d['pc']:x} insn=0x{d['insn']:08x}"
        if d["pc"] != r["pc"]:
            raise AssertionError(f"[{ctx}] PC mismatch: DUT=0x{d['pc']:x} Spike=0x{r['pc']:x}")
        if d["trap"] != r["trap"]:
            raise AssertionError(
                f"[{ctx}] trap mismatch: DUT={d['trap']}(cause={d['cause']},tval=0x{d['tval']:x}) "
                f"Spike={r['trap']}(cause={r['cause']},tval=0x{r['tval']:x})"
            )
        if d["trap"]:
            traps += 1
            if d["cause"] != r["cause"]:
                raise AssertionError(f"[{ctx}] cause mismatch: DUT={d['cause']} Spike={r['cause']}")
            if d["tval"] != r["tval"]:
                raise AssertionError(f"[{ctx}] tval mismatch: DUT=0x{d['tval']:x} Spike=0x{r['tval']:x}")
        else:
            if d["rd_write"] and d["rd"] != 0:
                if not r["rd_write"] or d["rd"] != r["rd"] or d["rd_val"] != r["rd_val"]:
                    raise AssertionError(
                        f"[{ctx}] GPR mismatch: DUT=x{d['rd']}=0x{d['rd_val']:x} "
                        f"Spike=({r['rd_write']}, x{r['rd']}=0x{r['rd_val']:x})"
                    )
            elif r["rd_write"] and r["rd"] != 0:
                raise AssertionError(f"[{ctx}] Missing GPR write in DUT: Spike=x{r['rd']}=0x{r['rd_val']:x}")
    return {"commits": len(dut_events), "traps": traps}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("result/rvc-cross-page-diff"))
    parser.add_argument("--widths", type=int, nargs="+", default=[3, 1], help="Issue widths to verify (3=wideC, 1=fastC)")
    parser.add_argument("--cases", nargs="+", choices=list(CASES.keys()), default=list(CASES.keys()))
    parser.add_argument("--jobs", type=int, default=4, help="Verilator build jobs")
    parser.add_argument("--stage-only", action="store_true", help="Assemble ELFs and validate with Spike without building RTL")
    args = parser.parse_args()

    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    t_total = monotonic()

    built_cases: dict[str, tuple[Path, Path, list[dict[str, Any]]]] = {}
    for cname in args.cases:
        cdir = out / "cases" / cname
        elf_path, bin_path = assemble_case(cname, CASES[cname](), cdir)
        ref_events = run_spike_scalar(elf_path, cdir / "spike.log")
        built_cases[cname] = (elf_path, bin_path, ref_events)
        print(f"[SPIKE PASS] {cname}: events={len(ref_events)}")

    if args.stage_only:
        return 0

    summary: dict[str, Any] = {"widths": {}}
    for width in args.widths:
        wdir = out / f"w{width}"
        elaborate_rtl(make_scalar_config(width), wdir)
        sim_bin = compile_scalar_sim(wdir / "rtl", wdir / "sim", build_jobs=args.jobs)
        wres: dict[str, Any] = {}
        for cname in args.cases:
            _, bin_path, ref_events = built_cases[cname]
            t0 = monotonic()
            dut_events = run_dut_scalar(sim_bin, bin_path, wdir / f"{cname}_dut.jsonl")
            stats = compare_scalar_traces(dut_events, ref_events)
            sec = round(monotonic() - t0, 3)
            wres[cname] = {**stats, "seconds": sec}
            print(f"[DIFF PASS] w{width}/{cname}: commits={stats['commits']} traps={stats['traps']} ({sec:.2f}s)")
        summary["widths"][f"w{width}"] = wres

    summary["totalSeconds"] = round(monotonic() - t_total, 3)
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"All RVC cross-page Spike differential checks passed in {summary['totalSeconds']:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
