#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Verify Sdtrig hardware triggers, full Debug Module 0.13/1.0, SBA, and Trace Ingress."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "test"))
from programs import Program, addi, alu, beq, csr, ld, lw, sd, sw
from verify import configuration


def encode_jal(rd: int, offset: int) -> int:
    imm = offset & 0x1fffff
    return (((imm >> 20) & 1) << 31) | (((imm >> 1) & 0x3ff) << 21) | \
           (((imm >> 11) & 1) << 20) | (((imm >> 12) & 0xff) << 12) | (rd << 7) | 0x6f


def encode_jalr(rd: int, rs1: int, offset: int = 0) -> int:
    return ((offset & 0xfff) << 20) | (rs1 << 15) | (rd << 7) | 0x67


def build_firmware(output: Path) -> dict[str, int]:
    """Assemble deterministic multi-hart firmware exercising trace, triggers, and traps."""
    p = Program(0)
    p.offset = 0
    p.memory.clear()

    # 0x0000: Entry - branch hart 1 to secondary loop at 0x280
    p.emit(
        csr(31, 0xf14, 0, True),         # 0x00: csrr x31, mhartid
        beq(31, 0, 8),                   # 0x04: if hart 0, continue to 0x0c
    )
    p.emit(encode_jal(0, 0x280 - p.offset))  # 0x08: hart 1 -> 0x280

    # Hart 0 setup: mtvec = 0x400
    p.address(5, 0x400)
    p.emit(csr(0, 0x305, 5))             # csrw mtvec, x5

    # Mixed instruction sequence for Trace Ingress parity:
    # - 16-bit compressed ops (c.addi x6, 3; c.nop)
    # - not-taken branch immediately followed by ALU op (verifies branch never lost in multi-wide issue)
    # - taken branch to pc+4 (verifies branchTaken flag, not nextPc != seqPc)
    # - taken branch skipping next insn
    # - jal call (rd=x1) + jalr return (rd=x0, rs1=x1)
    # - synchronous ecall trap -> handler at 0x400 -> mret
    p.emit(addi(6, 0, 1))                # x6 = 1
    p.half(0x030d, 0x0001)               # c.addi x6, 3 (x6=4); c.nop
    p.emit(
        beq(6, 0, 12),                   # NOT taken (4 != 0) -> itype 4
        addi(6, 6, 1),                   # ALU right after NT branch (x6=5)
    )
    br_plus4_pc = p.offset
    p.emit(
        beq(6, 6, 4),                    # TAKEN branch to pc+4 -> MUST be itype 5!
        beq(6, 6, 8),                    # TAKEN -> itype 5 (skip next insn)
        addi(6, 0, 99),                  # skipped
        encode_jal(1, 0x180 - (p.offset + 12)),  # call subroutine at 0x180 -> itype 11
        0x00000073,                      # ecall -> itype 1 (cause 11), handler advances mepc+4 -> mret (itype 3)
    )

    # Read minstret at known PC for exact Trace Ingress parity, then mark ready at 0x500
    minstret_pc = p.offset
    p.emit(csr(22, 0xb02, 0, True))      # csrr x22, minstret
    p.address(10, 0x500)
    p.emit(sd(22, 10))
    p.emit(encode_jal(0, 0x200 - p.offset))

    # 0x180: Tiny subroutine for call/ret trace test
    p.offset = 0x180
    p.emit(addi(6, 6, 5), encode_jalr(0, 1, 0))  # x6 += 5; ret -> itype 15

    # 0x200: Hart 0 idle spin loop
    p.offset = 0x200
    loop0_pc = p.offset
    p.emit(addi(20, 20, 1), encode_jal(0, -4))

    # 0x280: Hart 1 ready marker at 0x508 and spin loop
    p.offset = 0x280
    loop1_pc = p.offset
    p.address(10, 0x508)
    p.emit(addi(11, 0, 1), sd(11, 10))
    p.emit(addi(21, 21, 1), encode_jal(0, -4))

    # 0x300: T1 - M-mode execute breakpoint test routine
    # Runs target_exec_pc (addi x12, x12, 1), then writes done flag at 0x510 and loops
    p.offset = 0x300
    t1_entry = p.offset
    p.emit(addi(12, 0, 0))
    t1_target = p.offset
    p.emit(addi(12, 12, 7))              # execute PC breakpoint target
    p.address(10, 0x510)
    p.emit(sd(12, 10), encode_jal(0, 0))

    # 0x340: T2 - M-mode dmode write-protection test routine
    # Tries to clear tdata1 and tdata2 from M-mode, then executes t2_target
    p.offset = 0x340
    t2_entry = p.offset
    p.emit(
        csr(0, 0x7a0, 0),                # tselect = 0
        csr(0, 0x7a1, 0),                # attempt to overwrite dmode=1 tdata1 (must be ignored!)
        csr(0, 0x7a2, 0),                # attempt to overwrite dmode=1 tdata2 (must be ignored!)
    )
    t2_target = p.offset
    p.emit(addi(13, 0, 0x55), encode_jal(0, 0))

    # 0x380: T3 - Watchpoint (store EQ at 0x600, load NAPOT at 0x610 then 0x608)
    p.offset = 0x380
    t3_store_entry = p.offset
    p.address(10, 0x600)
    p.address(11, 0xdeadbeef)
    t3_store_pc = p.offset
    p.emit(sd(11, 10), encode_jal(0, 0))

    p.offset = 0x3a0
    t3_load_entry = p.offset
    p.address(10, 0x600)
    p.emit(ld(14, 10, 0x10))             # load 0x610 (outside NAPOT 0x600..0x60f) -> no trigger
    t3_load_hit_pc = p.offset
    p.emit(ld(15, 10, 0x08))             # load 0x608 (inside NAPOT 0x600..0x60f) -> triggers!
    p.address(10, 0x518)
    p.emit(addi(11, 0, 1), sd(11, 10), encode_jal(0, 0))

    # 0x3d0: T4 - Chained range watchpoint (store 0x618, 0x630, 0x628)
    p.offset = 0x3d0
    t4_entry = p.offset
    p.address(10, 0x618)
    p.emit(addi(11, 0, 0x11), sd(11, 10))    # 0x618 < 0x620 -> no trigger
    p.address(10, 0x630)
    p.emit(addi(11, 0, 0x22), sd(11, 10))    # 0x630 >= 0x630 -> no trigger
    p.address(10, 0x628)
    p.emit(addi(11, 0, 0x33))
    t4_hit_pc = p.offset
    p.emit(sd(11, 10))                       # 0x620 <= 0x628 < 0x630 -> triggers!
    p.emit(encode_jal(0, 0))

    # 0x400: Unified M-mode Trap Handler
    # Logs: 0x700=mcause, 0x708=mepc, 0x710=mtval, 0x718=tcontrol, 0x720=trap_count
    p.offset = 0x400
    trap_handler = p.offset
    p.address(28, 0x700)
    p.emit(
        csr(29, 0x342, 0, True), sd(29, 28, 0),       # mcause -> 0x700
        csr(29, 0x341, 0, True), sd(29, 28, 8),       # mepc -> 0x708
        csr(29, 0x343, 0, True), sd(29, 28, 16),      # mtval -> 0x710
        csr(29, 0x7a5, 0, True), sd(29, 28, 24),      # tcontrol -> 0x718
        ld(29, 28, 32), addi(29, 29, 1), sd(29, 28, 32),  # trap_count++ -> 0x720
        # Advance mepc by 4 for synchronous exceptions (mcause >= 0), leave mepc for interrupts
        csr(29, 0x342, 0, True),
        alu(29, 29, 63, 5, immediate=True),           # sign bit >> 63
        beq(29, 0, 16) ^ 0x1000,                      # if interrupt (sign!=0), skip mepc+4 to mret
        csr(29, 0x341, 0, True), addi(29, 29, 4), csr(0, 0x341, 29),
        0x30200073,                                   # mret
    )

    # 0x480: T5 - icount sequence (5 distinct addis)
    p.offset = 0x480
    t5_entry = p.offset
    p.emit(
        addi(16, 0, 1),
        addi(16, 16, 2),
        addi(16, 16, 4),
        addi(16, 16, 8),
        addi(16, 16, 16),
        encode_jal(0, 0),
    )

    # 0x4a0: T6 - etrigger (ecall) and itrigger/stepie loop
    p.offset = 0x4a0
    t6_ecall = p.offset
    p.emit(0x00000073, encode_jal(0, 0))

    p.offset = 0x4b0
    t6_irq_loop = p.offset
    p.emit(addi(17, 17, 1), addi(17, 17, 1), addi(17, 17, 1), encode_jal(0, -12))

    # 0x4d0: T7 - mcontext trigger target
    p.offset = 0x4d0
    t7_entry = p.offset
    p.emit(addi(18, 0, 0))
    t7_target = p.offset
    p.emit(addi(18, 18, 0x42))
    p.address(10, 0x520)
    p.emit(sd(18, 10), encode_jal(0, 0))

    # 0x800: T8 - Non-debug chain=1 attempt into dmode=1 slot 1 must be ignored
    p.offset = 0x800
    t8_entry = p.offset
    p.address(10, (6 << 60) | (1 << 11) | 0x44)  # mcontrol6, dmode=0, chain=1, m=1, exec=1
    p.emit(
        csr(0, 0x7a0, 0),                # tselect = 0
        csr(0, 0x7a2, 0),                # tdata2 = 0 (never matches T8_TARGET)
        csr(0, 0x7a1, 10),               # attempt chain=1 on slot 0 while slot 1 has dmode=1
        csr(11, 0x7a1, 0, True),         # read back tdata1[0] into x11
    )
    t8_target = p.offset
    p.emit(addi(19, 0, 0x88), encode_jal(0, 0))

    # 0x840: T9 - 64-bit size=5 watchpoint (sw to 0x640 must NOT fire, sd to 0x640 MUST fire)
    p.offset = 0x840
    t9_entry = p.offset
    p.address(10, 0x640)
    p.emit(addi(11, 0, 0x33), sw(11, 10))
    t9_sd_pc = p.offset
    p.emit(sd(11, 10), encode_jal(0, 0))

    # 0x880: T10 - Execute trigger on ecall (highest synchronous priority)
    p.offset = 0x880
    t10_ecall = p.offset
    p.emit(0x00000073, encode_jal(0, 0))

    # 0x8a0: T11 - etrigger action=0 into M-mode (no infinite loop, no ghost tPending after mret)
    p.offset = 0x8a0
    t11_entry = p.offset
    p.emit(0x00000073)                   # ecall -> traps to M-mode handler -> mret
    p.emit(addi(12, 0, 0x11))            # executes after mret without ghost trigger!
    p.address(10, 0x528)
    p.emit(sd(12, 10), encode_jal(0, 0))

    # 0x8e0: T12 - S-mode ecall -> M-mode trap (verifies etrigger matches pre-trap S-mode priv)
    p.offset = 0x8e0
    t12_entry = p.offset
    t12_smode = 0x910
    p.address(10, t12_smode)
    p.emit(csr(0, 0x341, 10))            # mepc = t12_smode
    p.address(10, 0x0800)                # MPP = 01 (S-mode)
    p.emit(csr(0, 0x300, 10))            # csrw mstatus, 0x800
    p.emit(0x30200073)                   # mret -> enters S-mode at t12_smode!

    p.offset = t12_smode
    p.emit(0x00000073)                   # S-mode ecall (cause 9) -> traps S->M
    p.address(10, 0x530)
    p.emit(addi(11, 0, 1), sd(11, 10), encode_jal(0, 0))

    # 0x940: T13 - icount gating routine (4 addis + flag write at 0x538)
    p.offset = 0x940
    t13_entry = p.offset
    p.emit(addi(14, 0, 1), addi(14, 14, 1), addi(14, 14, 1), addi(14, 14, 1))
    p.address(10, 0x538)
    p.emit(sd(14, 10), encode_jal(0, 0))

    # Pre-seed watchpoint sentinel at 0x600 (0x11223344) and load data at 0x608 (0x55667788)
    for idx, val in [(0x600, 0x11223344), (0x608, 0x55667788), (0x610, 0x99aabbcc)]:
        for b in range(8):
            p.memory[idx + b] = (val >> (8 * b)) & 0xff

    (output / "image.hex").write_text(
        "@0\n" + "\n".join(f"{p.memory.get(n, 0):02x}" for n in range(65536)) + "\n"
    )
    return {
        "MINSTRET_PC": minstret_pc,
        "BR_PLUS4_PC": br_plus4_pc,
        "LOOP0_PC": loop0_pc,
        "LOOP1_PC": loop1_pc,
        "TRAP_HANDLER": trap_handler,
        "T1_ENTRY": t1_entry,
        "T1_TARGET": t1_target,
        "T2_ENTRY": t2_entry,
        "T2_TARGET": t2_target,
        "T3_STORE_ENTRY": t3_store_entry,
        "T3_STORE_PC": t3_store_pc,
        "T3_LOAD_ENTRY": t3_load_entry,
        "T3_LOAD_HIT_PC": t3_load_hit_pc,
        "T4_ENTRY": t4_entry,
        "T4_HIT_PC": t4_hit_pc,
        "T5_ENTRY": t5_entry,
        "T6_ECALL": t6_ecall,
        "T6_IRQ_LOOP": t6_irq_loop,
        "T7_ENTRY": t7_entry,
        "T7_TARGET": t7_target,
        "T8_ENTRY": t8_entry,
        "T8_TARGET": t8_target,
        "T9_ENTRY": t9_entry,
        "T9_SD_PC": t9_sd_pc,
        "T10_ECALL": t10_ecall,
        "T11_ENTRY": t11_entry,
        "T12_ENTRY": t12_entry,
        "T13_ENTRY": t13_entry,
    }


def write_testbench(output: Path, syms: dict[str, int]) -> Path:
    tb_path = output / "debug_triggers_tb.sv"
    defines = "\n".join(f"  localparam logic [63:0] {k} = 64'h{v:x};" for k, v in syms.items())
    tb_code = f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
`timescale 1ns/1ps
module debug_triggers_tb;
{defines}

  logic clock = 0, reset = 1;
  always #5 clock = !clock;

  logic jtag_tck = 0, jtag_trstN = 1, jtag_tms = 1, jtag_tdi = 0;
  wire jtag_tdo, jtag_tdoEnable;
  logic systemReset = 0;
  wire systemResetActive;
  logic [63:0] timeValue = 64'h100;
  logic interrupts_0_software = 0, interrupts_0_timer = 0, interrupts_0_external = 0;
  logic interrupts_1_software = 0, interrupts_1_timer = 0, interrupts_1_external = 0;

  // Main AXI4 (64-bit)
  wire axi_aw_valid, axi_w_valid, axi_b_ready, axi_ar_valid, axi_r_ready;
  wire [31:0] axi_aw_bits_addr, axi_ar_bits_addr;
  wire [0:0] axi_aw_bits_id, axi_ar_bits_id;
  wire [7:0] axi_aw_bits_len, axi_ar_bits_len;
  wire [2:0] axi_aw_bits_size, axi_ar_bits_size;
  wire [1:0] axi_aw_bits_burst, axi_ar_bits_burst;
  wire axi_aw_bits_lock, axi_ar_bits_lock;
  wire [3:0] axi_aw_bits_cache, axi_ar_bits_cache, axi_aw_bits_qos, axi_ar_bits_qos;
  wire [2:0] axi_aw_bits_prot, axi_ar_bits_prot;
  wire [63:0] axi_w_bits_data;
  wire [7:0] axi_w_bits_strb;
  wire axi_w_bits_last;
  logic axi_aw_ready, axi_w_ready, axi_ar_ready;
  logic axi_b_valid = 0, axi_r_valid = 0;
  logic [1:0] axi_b_bits_resp = 0, axi_r_bits_resp = 0;
  logic [0:0] axi_b_bits_id = 0, axi_r_bits_id = 0;
  logic [63:0] axi_r_bits_data = 0;
  logic axi_r_bits_last = 1;

  // SBA AXI4 (64-bit)
  wire sba_aw_valid, sba_w_valid, sba_b_ready, sba_ar_valid, sba_r_ready;
  wire [31:0] sba_aw_bits_addr, sba_ar_bits_addr;
  wire [0:0] sba_aw_bits_id, sba_ar_bits_id;
  wire [7:0] sba_aw_bits_len, sba_ar_bits_len;
  wire [2:0] sba_aw_bits_size, sba_ar_bits_size;
  wire [1:0] sba_aw_bits_burst, sba_ar_bits_burst;
  wire sba_aw_bits_lock, sba_ar_bits_lock;
  wire [3:0] sba_aw_bits_cache, sba_ar_bits_cache, sba_aw_bits_qos, sba_ar_bits_qos;
  wire [2:0] sba_aw_bits_prot, sba_ar_bits_prot;
  wire [63:0] sba_w_bits_data;
  wire [7:0] sba_w_bits_strb;
  wire sba_w_bits_last;
  logic sba_aw_ready, sba_w_ready, sba_ar_ready;
  logic sba_b_valid = 0, sba_r_valid = 0;
  logic [1:0] sba_b_bits_resp = 0, sba_r_bits_resp = 0;
  logic [0:0] sba_b_bits_id = 0, sba_r_bits_id = 0;
  logic [63:0] sba_r_bits_data = 0;
  logic sba_r_bits_last = 1;

  // Hardware Trace Ingress ports (hart 0 & hart 1)
  wire [3:0] tr0_itype, tr1_itype;
  wire [63:0] tr0_iaddr, tr1_iaddr, tr0_cause, tr1_cause, tr0_tval, tr1_tval;
  wire [3:0] tr0_iretire, tr1_iretire;
  wire tr0_ilastsize, tr1_ilastsize, tr0_trigger, tr1_trigger;
  wire [2:0] tr0_priv, tr1_priv;
  logic tr0_stall = 0, tr1_stall = 0;

  wire status_trap, status_busy, status_sleep;

  DitDahA1 dut(
    .timeValue_value(timeValue),
    .jtag_tck(jtag_tck), .jtag_trstN(jtag_trstN), .jtag_tms(jtag_tms), .jtag_tdi(jtag_tdi),
    .jtag_tdo(jtag_tdo), .jtag_tdoEnable(jtag_tdoEnable),
    .systemReset_req(systemReset), .systemResetActive_active(systemResetActive),
    .sbaAxi_aw_ready(sba_aw_ready), .sbaAxi_aw_valid(sba_aw_valid),
    .sbaAxi_aw_bits_addr(sba_aw_bits_addr), .sbaAxi_aw_bits_id(sba_aw_bits_id),
    .sbaAxi_aw_bits_len(sba_aw_bits_len), .sbaAxi_aw_bits_size(sba_aw_bits_size),
    .sbaAxi_aw_bits_burst(sba_aw_bits_burst), .sbaAxi_aw_bits_lock(sba_aw_bits_lock),
    .sbaAxi_aw_bits_cache(sba_aw_bits_cache), .sbaAxi_aw_bits_prot(sba_aw_bits_prot),
    .sbaAxi_aw_bits_qos(sba_aw_bits_qos), .sbaAxi_aw_bits_region(),
    .sbaAxi_w_ready(sba_w_ready), .sbaAxi_w_valid(sba_w_valid),
    .sbaAxi_w_bits_data(sba_w_bits_data), .sbaAxi_w_bits_strb(sba_w_bits_strb),
    .sbaAxi_w_bits_last(sba_w_bits_last),
    .sbaAxi_b_ready(sba_b_ready), .sbaAxi_b_valid(sba_b_valid),
    .sbaAxi_b_bits_resp(sba_b_bits_resp), .sbaAxi_b_bits_id(sba_b_bits_id),
    .sbaAxi_ar_ready(sba_ar_ready), .sbaAxi_ar_valid(sba_ar_valid),
    .sbaAxi_ar_bits_addr(sba_ar_bits_addr), .sbaAxi_ar_bits_id(sba_ar_bits_id),
    .sbaAxi_ar_bits_len(sba_ar_bits_len), .sbaAxi_ar_bits_size(sba_ar_bits_size),
    .sbaAxi_ar_bits_burst(sba_ar_bits_burst), .sbaAxi_ar_bits_lock(sba_ar_bits_lock),
    .sbaAxi_ar_bits_cache(sba_ar_bits_cache), .sbaAxi_ar_bits_prot(sba_ar_bits_prot),
    .sbaAxi_ar_bits_qos(sba_ar_bits_qos), .sbaAxi_ar_bits_region(),
    .sbaAxi_r_ready(sba_r_ready), .sbaAxi_r_valid(sba_r_valid),
    .sbaAxi_r_bits_data(sba_r_bits_data), .sbaAxi_r_bits_resp(sba_r_bits_resp),
    .sbaAxi_r_bits_id(sba_r_bits_id), .sbaAxi_r_bits_last(sba_r_bits_last),
    .hwTrace_0_itype(tr0_itype), .hwTrace_0_iaddr(tr0_iaddr), .hwTrace_0_iretire(tr0_iretire),
    .hwTrace_0_ilastsize(tr0_ilastsize), .hwTrace_0_cause(tr0_cause), .hwTrace_0_tval(tr0_tval),
    .hwTrace_0_priv(tr0_priv), .hwTrace_0_trigger(tr0_trigger), .hwTrace_0_stall(tr0_stall),
    .hwTrace_1_itype(tr1_itype), .hwTrace_1_iaddr(tr1_iaddr), .hwTrace_1_iretire(tr1_iretire),
    .hwTrace_1_ilastsize(tr1_ilastsize), .hwTrace_1_cause(tr1_cause), .hwTrace_1_tval(tr1_tval),
    .hwTrace_1_priv(tr1_priv), .hwTrace_1_trigger(tr1_trigger), .hwTrace_1_stall(tr1_stall),
    .meip_lines({interrupts_1_external, interrupts_0_external}),
    .msip_lines({interrupts_1_software, interrupts_0_software}),
    .mtip_lines({interrupts_1_timer, interrupts_0_timer}),
    .clock_clock(clock), .reset_reset(reset),
    .axi_aw_ready(axi_aw_ready), .axi_aw_valid(axi_aw_valid),
    .axi_aw_bits_addr(axi_aw_bits_addr), .axi_aw_bits_id(axi_aw_bits_id),
    .axi_aw_bits_len(axi_aw_bits_len), .axi_aw_bits_size(axi_aw_bits_size),
    .axi_aw_bits_burst(axi_aw_bits_burst), .axi_aw_bits_lock(axi_aw_bits_lock),
    .axi_aw_bits_cache(axi_aw_bits_cache), .axi_aw_bits_prot(axi_aw_bits_prot),
    .axi_aw_bits_qos(axi_aw_bits_qos), .axi_aw_bits_region(),
    .axi_w_ready(axi_w_ready), .axi_w_valid(axi_w_valid),
    .axi_w_bits_data(axi_w_bits_data), .axi_w_bits_strb(axi_w_bits_strb),
    .axi_w_bits_last(axi_w_bits_last),
    .axi_b_ready(axi_b_ready), .axi_b_valid(axi_b_valid),
    .axi_b_bits_resp(axi_b_bits_resp), .axi_b_bits_id(axi_b_bits_id),
    .axi_ar_ready(axi_ar_ready), .axi_ar_valid(axi_ar_valid),
    .axi_ar_bits_addr(axi_ar_bits_addr), .axi_ar_bits_id(axi_ar_bits_id),
    .axi_ar_bits_len(axi_ar_bits_len), .axi_ar_bits_size(axi_ar_bits_size),
    .axi_ar_bits_burst(axi_ar_bits_burst), .axi_ar_bits_lock(axi_ar_bits_lock),
    .axi_ar_bits_cache(axi_ar_bits_cache), .axi_ar_bits_prot(axi_ar_bits_prot),
    .axi_ar_bits_qos(axi_ar_bits_qos), .axi_ar_bits_region(),
    .axi_r_ready(axi_r_ready), .axi_r_valid(axi_r_valid),
    .axi_r_bits_data(axi_r_bits_data), .axi_r_bits_resp(axi_r_bits_resp),
    .axi_r_bits_id(axi_r_bits_id), .axi_r_bits_last(axi_r_bits_last),
    .status_trap(status_trap), .status_busy(status_busy), .status_sleep(status_sleep)
  );

  // Shared 64 KiB backing RAM serving both main AXI4 and SBA AXI4
  logic [7:0] mem[65536];
  logic [31:0] wr_addr_q = 0;
  logic [0:0] wr_id_q = 0;
  logic wr_have_aw = 0, wr_have_w = 0;
  logic [63:0] wr_data_q = 0;
  logic [7:0] wr_strb_q = 0;

  logic [31:0] sba_wr_addr_q = 0;
  logic sba_have_aw = 0, sba_have_w = 0;
  logic [63:0] sba_wr_data_q = 0;
  logic [7:0] sba_wr_strb_q = 0;
  logic sba_ar_stall = 0;
  integer sba_reads = 0, sba_writes = 0;

  // Live AXI4 VALID/payload stability monitor on SBA master port
  logic prev_sba_ar_v = 0, prev_sba_ar_r = 0, prev_sba_aw_v = 0, prev_sba_aw_r = 0, prev_sba_w_v = 0, prev_sba_w_r = 0;
  logic [31:0] prev_sba_ar_a = 0, prev_sba_aw_a = 0;
  logic [2:0] prev_sba_ar_s = 0, prev_sba_aw_s = 0;
  logic [63:0] prev_sba_w_d = 0;
  logic [7:0] prev_sba_w_strb = 0;

  always_comb begin
    axi_ar_ready = !systemResetActive && !axi_r_valid;
    axi_aw_ready = !systemResetActive && !wr_have_aw && !axi_b_valid;
    axi_w_ready  = !systemResetActive && !wr_have_w  && !axi_b_valid;
    sba_ar_ready = !reset && !sba_r_valid && !sba_ar_stall;
    sba_aw_ready = !reset && !sba_have_aw && !sba_b_valid;
    sba_w_ready  = !reset && !sba_have_w  && !sba_b_valid;
  end

  always @(posedge clock) begin
    if (reset) begin
      prev_sba_ar_v <= 0; prev_sba_aw_v <= 0; prev_sba_w_v <= 0;
    end else begin
      if (prev_sba_ar_v && !prev_sba_ar_r && (!sba_ar_valid || sba_ar_bits_addr != prev_sba_ar_a || sba_ar_bits_size != prev_sba_ar_s))
        $fatal(1, "SBA AXI4 AR VALID/payload dropped before handshake!");
      if (prev_sba_aw_v && !prev_sba_aw_r && (!sba_aw_valid || sba_aw_bits_addr != prev_sba_aw_a || sba_aw_bits_size != prev_sba_aw_s))
        $fatal(1, "SBA AXI4 AW VALID/payload dropped before handshake!");
      if (prev_sba_w_v && !prev_sba_w_r && (!sba_w_valid || sba_w_bits_data != prev_sba_w_d || sba_w_bits_strb != prev_sba_w_strb || !sba_w_bits_last))
        $fatal(1, "SBA AXI4 W VALID/payload dropped before handshake!");
      prev_sba_ar_v <= sba_ar_valid; prev_sba_ar_r <= sba_ar_ready; prev_sba_ar_a <= sba_ar_bits_addr; prev_sba_ar_s <= sba_ar_bits_size;
      prev_sba_aw_v <= sba_aw_valid; prev_sba_aw_r <= sba_aw_ready; prev_sba_aw_a <= sba_aw_bits_addr; prev_sba_aw_s <= sba_aw_bits_size;
      prev_sba_w_v <= sba_w_valid; prev_sba_w_r <= sba_w_ready; prev_sba_w_d <= sba_w_bits_data; prev_sba_w_strb <= sba_w_bits_strb;
    end
  end

  always @(posedge clock) begin
    if (systemResetActive) begin
      axi_r_valid <= 0; axi_b_valid <= 0;
      wr_have_aw <= 0; wr_have_w <= 0;
    end else begin
      if (axi_r_valid && axi_r_ready) axi_r_valid <= 0;
      if (axi_ar_valid && axi_ar_ready) begin
        logic [31:0] a;
        a = axi_ar_bits_addr & 32'hfff8;
        axi_r_valid <= 1;
        axi_r_bits_id <= axi_ar_bits_id;
        axi_r_bits_last <= 1;
        axi_r_bits_resp <= (axi_ar_bits_addr >= 32'h10000) ? 2'b10 : 2'b00;
        for (int b = 0; b < 8; b++) axi_r_bits_data[8*b +: 8] <= mem[a + b];
      end
      if (axi_aw_valid && axi_aw_ready) begin
        wr_have_aw <= 1; wr_addr_q <= axi_aw_bits_addr & 32'hfff8; wr_id_q <= axi_aw_bits_id;
      end
      if (axi_w_valid && axi_w_ready) begin
        wr_have_w <= 1; wr_data_q <= axi_w_bits_data; wr_strb_q <= axi_w_bits_strb;
      end
      if (axi_b_valid && axi_b_ready) axi_b_valid <= 0;
      if (wr_have_aw && wr_have_w && !axi_b_valid) begin
        for (int b = 0; b < 8; b++) if (wr_strb_q[b]) mem[wr_addr_q + b] <= wr_data_q[8*b +: 8];
        axi_b_valid <= 1; axi_b_bits_id <= wr_id_q; axi_b_bits_resp <= 2'b00;
        wr_have_aw <= 0; wr_have_w <= 0;
      end
    end

    // SBA AXI4 peer (independent of systemResetActive, lives in DM clock domain)
    if (reset) begin
      sba_r_valid <= 0; sba_b_valid <= 0;
      sba_have_aw <= 0; sba_have_w <= 0;
    end else begin
      if (sba_r_valid && sba_r_ready) sba_r_valid <= 0;
      if (sba_ar_valid && sba_ar_ready) begin
        logic [31:0] sa;
        sa = sba_ar_bits_addr & 32'hfff8;
        sba_r_valid <= 1;
        sba_r_bits_id <= sba_ar_bits_id;
        sba_r_bits_last <= 1;
        sba_r_bits_resp <= (sba_ar_bits_addr >= 32'h10000) ? 2'b10 : 2'b00;
        for (int b = 0; b < 8; b++) sba_r_bits_data[8*b +: 8] <= mem[sa + b];
        sba_reads <= sba_reads + 1;
      end
      if (sba_aw_valid && sba_aw_ready) begin
        sba_have_aw <= 1; sba_wr_addr_q <= sba_aw_bits_addr & 32'hfff8;
      end
      if (sba_w_valid && sba_w_ready) begin
        sba_have_w <= 1; sba_wr_data_q <= sba_w_bits_data; sba_wr_strb_q <= sba_w_bits_strb;
      end
      if (sba_b_valid && sba_b_ready) sba_b_valid <= 0;
      if (sba_have_aw && sba_have_w && !sba_b_valid) begin
        for (int b = 0; b < 8; b++) if (sba_wr_strb_q[b]) mem[sba_wr_addr_q + b] <= sba_wr_data_q[8*b +: 8];
        sba_b_valid <= 1; sba_b_bits_id <= 0; sba_b_bits_resp <= 2'b00;
        sba_have_aw <= 0; sba_have_w <= 0;
        sba_writes <= sba_writes + 1;
      end
    end
  end

  // Continuous Hardware Trace Ingress monitor for hart 0
  integer tr_retire_insns = 0, captured_tr_insns = -1;
  integer tr_seen_br_nt = 0, tr_seen_br_t = 0, tr_seen_br_plus4_t = 0, tr_seen_call = 0, tr_seen_ret = 0;
  integer tr_seen_exc = 0, tr_seen_mret = 0, tr_seen_comp = 0, tr_seen_word = 0;
  integer tr_seen_trig = 0;
  logic tr_monitor_en = 1;

  always @(posedge clock) begin
    if (!systemResetActive && tr_monitor_en) begin
      if (tr0_stall) begin
        if (tr0_iretire != 0 || tr0_itype != 0)
          $fatal(1, "Trace Ingress emitted activity during stall: iretire=%0d itype=%0d", tr0_iretire, tr0_itype);
      end
      if (tr0_iretire != 0) begin
        if (tr0_iaddr == MINSTRET_PC && captured_tr_insns == -1)
          captured_tr_insns <= tr_retire_insns;
        // Each retired 32-bit insn = 2 halfwords, 16-bit compressed = 1 halfword.
        // With issueWidth=2 and enableC=true, decode/commit tracks exact halfword count.
        // Count instructions from iretire + ilastsize:
        //   iretire=1 -> 1 compressed; iretire=2 & ilastsize=1 -> 1 word; iretire=2 & ilastsize=0 -> 2 compressed;
        //   iretire=3 -> 2 mixed; iretire=4 -> 2 words.
        if (tr0_iretire == 1) begin
          tr_retire_insns <= tr_retire_insns + 1; tr_seen_comp <= tr_seen_comp + 1;
        end else if (tr0_iretire == 2 && tr0_ilastsize) begin
          tr_retire_insns <= tr_retire_insns + 1; tr_seen_word <= tr_seen_word + 1;
        end else if (tr0_iretire == 2 && !tr0_ilastsize) begin
          tr_retire_insns <= tr_retire_insns + 2; tr_seen_comp <= tr_seen_comp + 2;
        end else if (tr0_iretire == 3) begin
          tr_retire_insns <= tr_retire_insns + 2; tr_seen_comp <= tr_seen_comp + 1; tr_seen_word <= tr_seen_word + 1;
        end else if (tr0_iretire == 4) begin
          tr_retire_insns <= tr_retire_insns + 2; tr_seen_word <= tr_seen_word + 2;
        end else begin
          tr_retire_insns <= tr_retire_insns + (tr0_iretire >> 1);
        end
        if (tr0_itype == 4'd3) tr_seen_mret <= tr_seen_mret + 1;
        if (tr0_itype == 4'd4) tr_seen_br_nt <= tr_seen_br_nt + 1;
        if (tr0_itype == 4'd5) begin
          tr_seen_br_t <= tr_seen_br_t + 1;
          if (tr0_iaddr == BR_PLUS4_PC || (tr0_iaddr + 4 == BR_PLUS4_PC && tr0_iretire == 4))
            tr_seen_br_plus4_t <= tr_seen_br_plus4_t + 1;
        end
        if (tr0_itype == 4'd11) tr_seen_call <= tr_seen_call + 1;
        if (tr0_itype == 4'd15) tr_seen_ret <= tr_seen_ret + 1;
      end else begin
        if (tr0_itype == 4'd1 && tr0_cause == 64'd11) tr_seen_exc <= tr_seen_exc + 1;
      end
      if (tr0_trigger) tr_seen_trig <= tr_seen_trig + 1;
    end
  end

  task automatic check(input bit cond, input string msg);
    if (!cond) $fatal(1, "FAIL: %s", msg);
  endtask

  function automatic logic [63:0] mem64(input integer addr);
    logic [63:0] v;
    for (int b = 0; b < 8; b++) v[8*b +: 8] = mem[addr + b];
    return v;
  endfunction

  task automatic jtag_cycle(input bit tms_v, input bit tdi_v, output bit tdo_v);
    jtag_tms = tms_v; jtag_tdi = tdi_v;
    #15; tdo_v = jtag_tdo;
    jtag_tck = 1; #15; jtag_tck = 0; #15;
  endtask

  task automatic jtag_reset();
    bit d;
    for (int i = 0; i < 6; i++) jtag_cycle(1, 0, d);
    jtag_cycle(0, 0, d);
  endtask

  task automatic jtag_idle(input int n = 8);
    bit d;
    for (int i = 0; i < n; i++) jtag_cycle(0, 0, d);
  endtask

  task automatic jtag_scan(input logic [40:0] val, input int width, input bit is_ir, output logic [40:0] res);
    bit b, d;
    res = '0;
    jtag_cycle(1, 0, d);
    if (is_ir) jtag_cycle(1, 0, d);
    jtag_cycle(0, 0, d);
    jtag_cycle(0, 0, d);
    for (int i = 0; i < width; i++) begin
      jtag_cycle(i == width - 1, val[i], b);
      res[i] = b;
    end
    jtag_cycle(1, 0, d);
    jtag_cycle(0, 0, d);
  endtask

  task automatic dmi(input logic [1:0] op, input logic [6:0] addr, input logic [31:0] wdata, output logic [31:0] rdata);
    logic [40:0] dummy, reply;
    jtag_scan(41'd17, 5, 1, dummy);
    jtag_scan({{addr, wdata, op}}, 41, 0, dummy);
    for (int tries = 0; tries < 200; tries++) begin
      jtag_idle(6);
      jtag_scan(41'd0, 41, 0, reply);
      if (reply[1:0] != 2'd3) begin
        check(reply[1:0] == 2'd0, $sformatf("DMI op=%0d addr=0x%02x bad status=%0d", op, addr, reply[1:0]));
        rdata = reply[33:2];
        return;
      end
      jtag_scan(41'd16, 5, 1, dummy);
      jtag_scan(41'h10000, 32, 0, dummy);
      jtag_scan(41'd17, 5, 1, dummy);
    end
    $fatal(1, "DMI timeout at addr 0x%02x", addr);
  endtask

  task automatic dmi_wr(input logic [6:0] addr, input logic [31:0] wdata);
    logic [31:0] tmp;
    dmi(2'd2, addr, wdata, tmp);
  endtask

  task automatic dmi_rd(input logic [6:0] addr, output logic [31:0] rdata);
    dmi(2'd1, addr, 32'd0, rdata);
  endtask

  task automatic run_cmd(input logic [31:0] cmd, input logic [2:0] exp_err = 3'd0);
    logic [31:0] st;
    dmi_wr(7'h17, cmd);
    for (int tries = 0; tries < 400; tries++) begin
      dmi_rd(7'h16, st);
      if (!st[12]) begin
        check(st[10:8] == exp_err, $sformatf("cmd 0x%08x cmderr=%0d expected=%0d", cmd, st[10:8], exp_err));
        if (exp_err != 0) dmi_wr(7'h16, 32'h700);
        return;
      end
    end
    $fatal(1, "Abstract command 0x%08x timed out", cmd);
  endtask

  task automatic abs_rd_reg(input logic [15:0] regno, output logic [63:0] val, input logic [2:0] sz = 3'd3, input bit postinc = 0);
    logic [31:0] lo, hi;
    run_cmd({{8'd0, 1'b0, sz, postinc, 1'b0, 1'b1, 1'b0, regno}});
    dmi_rd(7'h04, lo); dmi_rd(7'h05, hi);
    val = {{hi, lo}};
  endtask

  task automatic abs_wr_reg(input logic [15:0] regno, input logic [63:0] val, input logic [2:0] sz = 3'd3, input bit postinc = 0);
    dmi_wr(7'h04, val[31:0]); dmi_wr(7'h05, val[63:32]);
    run_cmd({{8'd0, 1'b0, sz, postinc, 1'b0, 1'b1, 1'b1, regno}});
  endtask

  task automatic wait_halted(input integer hart);
    logic [31:0] st;
    for (int i = 0; i < 400; i++) begin
      dmi_rd(7'h40, st);
      if (st[hart]) return;
    end
    $fatal(1, "Timeout waiting for hart %0d to halt", hart);
  endtask

  task automatic halt_hart(input integer hart);
    dmi_wr(7'h10, (hart << 16) | 32'h80000001);
    wait_halted(hart);
    dmi_wr(7'h10, (hart << 16) | 32'h00000001);
  endtask

  task automatic resume_hart(input integer hart);
    logic [31:0] st;
    dmi_wr(7'h10, (hart << 16) | 32'h40000001);
    for (int i = 0; i < 200; i++) begin
      dmi_rd(7'h11, st);
      if (st[17]) return;
    end
    $fatal(1, "Timeout resuming hart %0d", hart);
  endtask

  task automatic run_routine_until_flag(input logic [63:0] entry_pc, input integer flag_addr, input logic [63:0] expected_flag);
    abs_wr_reg(16'h07b1, entry_pc);
    resume_hart(0);
    for (int c = 0; c < 4000; c++) begin
      @(posedge clock);
      if (mem64(flag_addr) == expected_flag) break;
    end
    check(mem64(flag_addr) == expected_flag, $sformatf("Routine at 0x%x did not write flag at 0x%x (got 0x%x)", entry_pc, flag_addr, mem64(flag_addr)));
    halt_hart(0);
  endtask

  logic [31:0] v32, v32b;
  logic [63:0] v64, v64b, minstret_v, mcycle_a, mcycle_b, time_a, time_b;
  logic [40:0] idcode_v;
  integer saved_tr_insns;

  initial begin
    $readmemh("image.hex", mem);
    repeat (4) @(posedge clock);
    reset = 0;

    // Stall Trace Ingress for 10 cycles mid-boot to verify backpressure without loss
    repeat (12) @(posedge clock);
    tr0_stall = 1;
    repeat (10) @(posedge clock);
    tr0_stall = 0;

    // Wait for both harts to finish boot sequence
    for (int c = 0; c < 10000; c++) begin
      @(posedge clock);
      if (mem64(16'h500) != 64'd0 && mem64(16'h508) == 64'd1) break;
    end
    check(mem64(16'h500) != 64'd0 && mem64(16'h508) == 64'd1,
          $sformatf("Both harts reached ready markers: h0=0x%x h1=0x%x pc0=0x%x pc1=0x%x",
                    mem64(16'h500), mem64(16'h508), tr0_iaddr, tr1_iaddr));

    // Bring up JTAG and activate Debug Module
    jtag_reset();
    jtag_scan(41'd1, 5, 1, idcode_v);
    jtag_scan(41'd0, 32, 0, idcode_v);
    check(idcode_v[31:0] == 32'ha126afff, "JTAG IDCODE matches");
    dmi_wr(7'h10, 32'h00000001);

    // ------------------------------------------------------------------
    // 1. Check hartinfo, haltsum0, Trace Ingress parity vs minstret
    // ------------------------------------------------------------------
    dmi_rd(7'h12, v32);
    check(v32 == 32'h00200000, $sformatf("hartinfo=0x%08x expected 0x00200000", v32));
    dmi_rd(7'h40, v32);
    check(v32 == 32'h0, "haltsum0 == 0 while both harts run");

    halt_hart(0);
    tr_monitor_en = 0;
    dmi_rd(7'h40, v32);
    check(v32 == 32'h1, "haltsum0 == 1 after halting hart 0");

    // Verify exact Trace Ingress retirement parity against minstret captured at MINSTRET_PC
    minstret_v = mem64(16'h500);
    check(captured_tr_insns >= 0 && minstret_v == captured_tr_insns,
          $sformatf("Trace Ingress parity mismatch: hwTrace=%0d minstret=%0d", captured_tr_insns, minstret_v));
    check(tr_seen_br_nt > 0 && tr_seen_br_t > 0 && tr_seen_br_plus4_t > 0 && tr_seen_call > 0 && tr_seen_ret > 0 &&
          tr_seen_exc > 0 && tr_seen_mret > 0 && tr_seen_comp > 0 && tr_seen_word > 0,
          $sformatf("Trace Ingress coverage incomplete: nt=%0d t=%0d br4=%0d call=%0d ret=%0d exc=%0d mret=%0d comp=%0d word=%0d",
                    tr_seen_br_nt, tr_seen_br_t, tr_seen_br_plus4_t, tr_seen_call, tr_seen_ret, tr_seen_exc, tr_seen_mret, tr_seen_comp, tr_seen_word));
    $display("PASS_TRACE_INGRESS retired=%0d minstret=%0d", captured_tr_insns, minstret_v);

    // ------------------------------------------------------------------
    // 2. Full Debug Module: CSR, FPR, illegal CSR recovery, postinc, autoexecprogbuf,
    //    Access Memory, Quick Access, hasel/hawindow, Halt Groups, SBA
    // ------------------------------------------------------------------
    abs_rd_reg(16'h0f14, v64); check(v64 == 64'd0, "Abstract CSR read mhartid == 0");
    abs_wr_reg(16'h0340, 64'h123456789abcdef0);
    abs_rd_reg(16'h0340, v64); check(v64 == 64'h123456789abcdef0, "Abstract CSR write/read mscratch");
    abs_wr_reg(16'h1008, 64'h0102030405060708);
    abs_wr_reg(16'h1009, 64'h1112131415161718);
    // Illegal CSR read (0x7ff) must return cmderr=3 and preserve x8 & x9
    run_cmd(32'h003207ff, 3'd3);
    abs_rd_reg(16'h1008, v64); check(v64 == 64'h0102030405060708, "Illegal CSR preserves x8");
    abs_rd_reg(16'h1009, v64); check(v64 == 64'h1112131415161718, "Illegal CSR preserves x9");

    // Abstract FPR read/write (64-bit f5 and 32-bit f6) + mstatus.FS=Dirty preservation
    abs_rd_reg(16'h0300, v64b);
    abs_wr_reg(16'h0300, v64b & ~64'h6000); // clear mstatus.FS = Off
    abs_wr_reg(16'h1025, 64'h400921fb54442d18, 3'd3);
    abs_rd_reg(16'h1025, v64, 3'd3); check(v64 == 64'h400921fb54442d18, "Abstract FPR 64-bit f5");
    abs_rd_reg(16'h0300, v64);
    check(v64[14:13] == 2'b11 && v64[63] == 1'b1, $sformatf("FPR write preserved mstatus.FS=Dirty: 0x%x", v64));
    abs_wr_reg(16'h1026, 64'h000000003fc00000, 3'd2);
    abs_rd_reg(16'h1026, v64, 3'd2); check(v64[31:0] == 32'h3fc00000, "Abstract FPR 32-bit f6");

    // Abstract sstatus (0x100) write preserved across restoreStatus (and preserves MPRV!)
    abs_wr_reg(16'h0300, (v64b | 64'h20000) & ~64'h122); // MPRV=1, SPP=0, SPIE=0, SIE=0
    abs_wr_reg(16'h0100, 64'h122);                       // write sstatus SPP=1, SPIE=1, SIE=1
    abs_rd_reg(16'h0300, v64);
    check(v64[8] == 1'b1 && v64[5] == 1'b1 && v64[1] == 1'b1 && v64[17] == 1'b1,
          $sformatf("sstatus write preserved SPP/SPIE/SIE & MPRV=1: mstatus=0x%x", v64));
    abs_wr_reg(16'h0300, v64b);                          // restore mstatus

    // command (0x17) is WARZ (Debug Spec 1.0 §3.12.7); verify aarpostincrement via autoexecdata[0]
    abs_wr_reg(16'h1005, 64'hcafebabe00000005, 3'd3, 1'b1);
    dmi_rd(7'h17, v32);
    check(v32 == 32'h0, $sformatf("command WARZ got 0x%08x expected 0x0", v32));
    dmi_wr(7'h18, 32'h00000001); // autoexecdata[0] = 1
    dmi_wr(7'h05, 32'hdeadbeef); // data1
    dmi_wr(7'h04, 32'h00000006); // data0 -> auto-triggers post-incremented write to x6 (0x1006)!
    for (int i = 0; i < 200; i++) begin dmi_rd(7'h16, v32); if (!v32[12]) break; end
    check(!v32[12] && v32[10:8] == 0, "aarpostincrement autoexecdata completed cleanly");
    dmi_wr(7'h18, 32'h0);
    abs_rd_reg(16'h1005, v64); check(v64 == 64'hcafebabe00000005, "aarpostincrement preserved x5");
    abs_rd_reg(16'h1006, v64); check(v64 == 64'hdeadbeef00000006, "aarpostincrement targeted x6");

    // autoexecprogbuf[0]: writing progbuf0 triggers execution of command (postexec=1, transfer=0)
    dmi_wr(7'h20, 32'h02a00393); // addi x7, x0, 42
    dmi_wr(7'h21, 32'h00100073); // ebreak
    run_cmd(32'h00040000);
    abs_rd_reg(16'h1007, v64); check(v64 == 64'd42, "Initial progbuf write x7=42");
    run_cmd(32'h00040000);       // restore command = postexec=1 (transfer=0)
    dmi_wr(7'h18, 32'h00010000); // autoexecprogbuf[0] = 1
    dmi_wr(7'h20, 32'h06300393); // addi x7, x0, 99 -> auto-triggers!
    for (int i = 0; i < 200; i++) begin dmi_rd(7'h16, v32); if (!v32[12]) break; end
    check(!v32[12] && v32[10:8] == 0, "autoexecprogbuf completed cleanly");
    dmi_wr(7'h18, 32'h0);
    abs_rd_reg(16'h1007, v64); check(v64 == 64'd99, "autoexecprogbuf updated x7=99");

    // Access Memory (cmdtype=2) with aamsize=3/2/1/0 and aampostincrement=1
    dmi_wr(7'h06, 32'h00000680); dmi_wr(7'h07, 32'h0);
    dmi_wr(7'h04, 32'h89abcdef); dmi_wr(7'h05, 32'h01234567);
    run_cmd(32'h02390000); // cmdtype=2, aamsize=3 (64b), postinc=1, write=1
    dmi_rd(7'h06, v32); check(v32 == 32'h00000688, "AccessMem 64b postincrement");
    dmi_wr(7'h04, 32'h55667788);
    run_cmd(32'h02290000); // 32b write + postinc
    dmi_rd(7'h06, v32); check(v32 == 32'h0000068c, "AccessMem 32b postincrement");
    dmi_wr(7'h04, 32'h0000aabb);
    run_cmd(32'h02190000); // 16b write + postinc
    dmi_rd(7'h06, v32); check(v32 == 32'h0000068e, "AccessMem 16b postincrement");
    dmi_wr(7'h04, 32'h000000cc);
    run_cmd(32'h02090000); // 8b write + postinc
    dmi_rd(7'h06, v32); check(v32 == 32'h0000068f, "AccessMem 8b postincrement");
    // Read back via Access Memory
    dmi_wr(7'h06, 32'h00000680);
    run_cmd(32'h02380000); // 64b read + postinc
    dmi_rd(7'h04, v32); dmi_rd(7'h05, v32b);
    check({{v32b, v32}} == 64'h0123456789abcdef, "AccessMem 64b readback");
    run_cmd(32'h02280000); dmi_rd(7'h04, v32); check(v32 == 32'h55667788, "AccessMem 32b readback");
    run_cmd(32'h02180000); dmi_rd(7'h04, v32); check(v32[15:0] == 16'haabb, "AccessMem 16b readback");
    run_cmd(32'h02080000); dmi_rd(7'h04, v32); check(v32[7:0] == 8'hcc, "AccessMem 8b readback");

    // Quick Access (cmdtype=1) on running hart 0
    resume_hart(0);
    dmi_wr(7'h20, 32'h07700e13); // addi x28, x0, 0x77
    dmi_wr(7'h21, 32'h00100073); // ebreak
    run_cmd(32'h01000000);       // Quick Access
    dmi_rd(7'h40, v32); check(v32 == 32'h0, "Hart 0 resumed after Quick Access");
    halt_hart(0);
    abs_rd_reg(16'h101c, v64); check(v64 == 64'h77, "Quick Access executed progbuf (x28==0x77)");

    // hasel / hawindow / hawindowsel multi-hart halt & resume
    resume_hart(0);
    dmi_wr(7'h14, 32'h0);
    dmi_wr(7'h15, 32'h3); // select harts 0 & 1
    dmi_wr(7'h10, 32'h84000001); // haltreq=1, hasel=1, dmactive=1
    for (int i = 0; i < 400; i++) begin dmi_rd(7'h11, v32); if (v32[9]) break; end
    check(v32[9:8] == 2'b11, "hasel+hawindow halted both harts");
    dmi_rd(7'h40, v32); check(v32 == 32'h3, "haltsum0 == 3 for both halted harts");
    dmi_wr(7'h10, 32'h44000001); // resumereq=1, hasel=1
    for (int i = 0; i < 400; i++) begin dmi_rd(7'h11, v32); if (v32[17] && v32[11]) break; end
    check(v32[11:10] == 2'b11, "hasel+hawindow resumed both harts");

    // Halt Groups (dmcs2 at 0x32): put harts 0 & 1 in Halt Group 1
    dmi_wr(7'h10, 32'h04000001); // hasel=1, hawindow=3
    dmi_wr(7'h32, 32'h00000006); // group=1, hgwrite=1
    dmi_wr(7'h32, 32'h00000042); // group=16 (bit 6 set, out-of-range) -> must be ignored!
    dmi_wr(7'h10, 32'h00000001); // hasel=0, hartsel=0
    dmi_rd(7'h32, v32); check(v32[5:2] == 4'd1, "dmcs2 reads back halt group 1 (out-of-range group=16 ignored)");
    halt_hart(0);
    wait_halted(1);
    dmi_rd(7'h40, v32); check(v32 == 32'h3, "Halt Group 1 automatically halted hart 1");
    // Clear halt groups back to 0
    dmi_wr(7'h10, 32'h04000001);
    dmi_wr(7'h32, 32'h00000002); // group=0, hgwrite=1
    dmi_wr(7'h10, 32'h00000001);
    resume_hart(1);
    dmi_wr(7'h10, 32'h00000001); // select halted hart 0

    // SBA AXI4 Master (0x38..0x3d)
    dmi_rd(7'h38, v32);
    check(v32[31:29] == 3'd1 && v32[3:0] == 4'hf && v32[11:5] == 7'd32, $sformatf("sbcs=0x%08x", v32));
    // Write 64-bit word to 0x6a0 with sbaccess=3, sbautoincrement=1
    dmi_wr(7'h38, (3 << 17) | (1 << 16)); // sbaccess=3, sbautoincrement=1
    dmi_wr(7'h3a, 32'h0);
    dmi_wr(7'h39, 32'h000006a0);
    dmi_wr(7'h3d, 32'hfeedface);
    dmi_wr(7'h3c, 32'h13579bdf); // triggers AXI write
    for (int i = 0; i < 100; i++) begin dmi_rd(7'h38, v32); if (!v32[21]) break; end
    check(!v32[21] && v32[14:12] == 0, "SBA 64-bit write succeeded");
    dmi_rd(7'h39, v32); check(v32 == 32'h000006a8, "SBA autoincrement advanced sbaddress0 to 0x6a8");
    check(mem64(16'h6a0) == 64'hfeedface13579bdf, "SBA write landed in shared RAM");
    // Read back via sbreadonaddr=1
    dmi_wr(7'h38, (1 << 20) | (3 << 17) | (1 << 16) | (1 << 15));
    dmi_wr(7'h39, 32'h000006a0); // triggers AXI read
    for (int i = 0; i < 100; i++) begin dmi_rd(7'h38, v32); if (!v32[21]) break; end
    dmi_rd(7'h3d, v32b); dmi_rd(7'h3c, v32); // reading sbdata0 also triggers next read at 0x6a8
    check({{v32b, v32}} == 64'hfeedface13579bdf, "SBA sbreadonaddr readback matches");
    for (int i = 0; i < 100; i++) begin dmi_rd(7'h38, v32); if (!v32[21]) break; end
    // Alignment error check (sbaccess=3 at 0x6a4)
    dmi_wr(7'h38, (1 << 20) | (3 << 17));
    dmi_wr(7'h39, 32'h000006a4);
    dmi_rd(7'h38, v32); check(v32[14:12] == 3'd3, "SBA misalignment sets sberror=3");
    dmi_wr(7'h38, (7 << 12) | (4 << 17) | (1 << 20)); // clear sberror + set unsupported sbaccess=4
    dmi_wr(7'h39, 32'h000006a0);
    dmi_rd(7'h38, v32); check(v32[14:12] == 3'd4, "SBA unsupported size sets sberror=4");
    dmi_wr(7'h38, (7 << 12) | (2 << 17));
    // SBA AXI4 VALID stability across dmactive=0 mid-transaction + DMI NOP no sbbusyerror
    sba_ar_stall = 1;
    dmi_wr(7'h38, (1 << 20) | (2 << 17)); // sbreadonaddr=1, 32-bit
    dmi_wr(7'h39, 32'h000006a0);          // starts AXI AR while sba_ar_ready=0
    dmi_rd(7'h38, v32);
    check(v32[21] == 1'b1 && v32[22] == 1'b0, "SBA busy while AR stalled, no spurious sbbusyerror on NOP");
    // Deactivate DM mid-transaction: live AXI4 SVA enforces AR VALID/payload stays high until handshake!
    dmi_wr(7'h10, 32'h00000000);
    repeat (6) @(posedge clock);
    sba_ar_stall = 0;                     // release AR handshake so aborted tx drains cleanly
    repeat (10) @(posedge clock);
    dmi_wr(7'h10, 32'h00000001);          // reactivate DM
    dmi_rd(7'h38, v32);
    check(!v32[21] && v32[14:12] == 0, "SBA drained cleanly after dmactive=0 abort");
    check(sba_writes >= 1 && sba_reads >= 3, "SBA AXI4 transactions observed");
    $display("PASS_DEBUG_MODULE_SBA writes=%0d reads=%0d", sba_writes, sba_reads);

    // ------------------------------------------------------------------
    // 3. dcsr.stopcount, dcsr.stoptime, dcsr.stepie
    // ------------------------------------------------------------------
    // stopcount=1 freezes mcycle in Debug Mode
    abs_rd_reg(16'h07b0, v64);
    abs_wr_reg(16'h07b0, v64 | 64'h400); // stopcount=1
    abs_rd_reg(16'h0b00, mcycle_a);
    repeat (60) @(posedge clock);
    abs_rd_reg(16'h0b00, mcycle_b);
    check(mcycle_a == mcycle_b, $sformatf("dcsr.stopcount=1 failed: %0d vs %0d", mcycle_a, mcycle_b));
    abs_wr_reg(16'h07b0, v64 & ~64'h400); // stopcount=0
    abs_rd_reg(16'h0b00, mcycle_a);
    repeat (60) @(posedge clock);
    abs_rd_reg(16'h0b00, mcycle_b);
    check(mcycle_b > mcycle_a + 20, "dcsr.stopcount=0 allows mcycle to advance");

    // stoptime=1 freezes hart time CSR while external timeValue advances
    abs_rd_reg(16'h07b0, v64);
    abs_wr_reg(16'h07b0, v64 | 64'h200); // stoptime=1
    abs_rd_reg(16'h0c01, time_a);
    timeValue = timeValue + 64'd100;
    repeat (4) @(posedge clock);
    abs_rd_reg(16'h0c01, time_b);
    check(time_a == time_b, $sformatf("dcsr.stoptime=1 failed: %0d vs %0d", time_a, time_b));
    abs_wr_reg(16'h07b0, v64 & ~64'h200); // stoptime=0 -> time restores live mtime without drift
    timeValue = timeValue + 64'd25;
    repeat (4) @(posedge clock);
    abs_rd_reg(16'h0c01, time_b);
    check(time_b == time_a + 64'd125, $sformatf("dcsr.stoptime=0 live mtime restore failed: %0d vs %0d", time_b, time_a + 125));

    // stepie=0 vs stepie=1 with software interrupt pending
    abs_wr_reg(16'h0304, 64'h8);         // mie.MSIE = 1
    abs_wr_reg(16'h0300, 64'h8);         // mstatus.MIE = 1
    abs_wr_reg(16'h07b1, T6_IRQ_LOOP);
    interrupts_0_software = 1;
    // step=1, stepie=0
    abs_rd_reg(16'h07b0, v64);
    abs_wr_reg(16'h07b0, (v64 & ~64'h800) | 64'h4);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b1, v64b);
    check(v64b == T6_IRQ_LOOP + 64'd4, $sformatf("stepie=0 expected next PC 0x%x got 0x%x", T6_IRQ_LOOP + 4, v64b));
    // step=1, stepie=1
    abs_wr_reg(16'h07b0, v64 | 64'h804);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b1, v64b);
    check(v64b == TRAP_HANDLER, $sformatf("stepie=1 expected mtvec 0x%x got 0x%x", TRAP_HANDLER, v64b));
    abs_rd_reg(16'h07b0, v64b);
    check(v64b[8:6] == 3'd4, "stepie=1 reports dcsr.cause=4 (step)");
    interrupts_0_software = 0;
    abs_wr_reg(16'h07b0, v64 & ~64'h804);
    abs_wr_reg(16'h0304, 64'h0);
    abs_wr_reg(16'h0300, 64'h0);
    $display("PASS_DCSR_CONTROLS");

    // ------------------------------------------------------------------
    // 4. Sdtrig Hardware Triggers (T1..T7)
    // ------------------------------------------------------------------
    // T1: tselect bounds, tinfo, mcontrol6 execute PC action=0 (mte=0 vs mte=1)
    abs_wr_reg(16'h07a0, 64'd3); abs_rd_reg(16'h07a0, v64); check(v64 == 64'd3, "tselect=3 valid");
    abs_wr_reg(16'h07a0, 64'd4); abs_rd_reg(16'h07a0, v64); check(v64 == 64'd3, "tselect OOB write ignored");
    abs_rd_reg(16'h07a4, v64); check(v64 == 64'h0100807c, $sformatf("tinfo=0x%x", v64));
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, T1_TARGET);
    // type=6 (mcontrol6), dmode=0, action=0, match=0 (EQ), m=1, execute=1
    abs_wr_reg(16'h07a1, (64'd6 << 60) | 64'h44);
    // With tcontrol.mte=0 -> does NOT trap, x12 becomes 7!
    abs_wr_reg(16'h07a5, 64'h0);
    run_routine_until_flag(T1_ENTRY, 16'h510, 64'd7);
    // With tcontrol.mte=1 -> TRAPS at T1_TARGET (x12 stays 0, handler skips insn, writes 0 to 0x510, mret restores mte=1)
    for (int b = 0; b < 8; b++) mem[16'h510 + b] = 8'hff;
    tr_monitor_en = 1;
    abs_wr_reg(16'h07a5, 64'h8); // mte=1
    run_routine_until_flag(T1_ENTRY, 16'h510, 64'd0);
    tr_monitor_en = 0;
    check(mem64(16'h700) == 64'd3 && mem64(16'h708) == T1_TARGET && mem64(16'h710) == T1_TARGET,
          $sformatf("T1 breakpoint trap mismatch: cause=%0d epc=0x%x tval=0x%x", mem64(16'h700), mem64(16'h708), mem64(16'h710)));
    check(mem64(16'h718) == 64'h80, $sformatf("T1 tcontrol inside handler expected 0x80 (mpte=1,mte=0) got 0x%x", mem64(16'h718)));
    abs_rd_reg(16'h07a5, v64); check(v64 == 64'h88, $sformatf("T1 mret restores mte=1: tcontrol=0x%x", v64));
    abs_rd_reg(16'h07a1, v64); check(v64[22] == 1'b1, "T1 mcontrol6 hit0 set");
    check(tr_seen_trig > 0, "Trace Ingress trigger pulse observed");
    abs_wr_reg(16'h07a1, 64'hf << 60); // disable slot 0

    // T2: dmode=1 write protection from M-mode + action=1 Debug Mode entry
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, T2_TARGET);
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd1 << 12) | 64'h44); // dmode=1, action=1, m=1, exec=1
    abs_wr_reg(16'h07a5, 64'h0); // mte=0 (action=1 must STILL fire in M-mode!)
    abs_wr_reg(16'h07b1, T2_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, $sformatf("T2 expected dcsr.cause=2 got %0d", v64[8:6]));
    abs_rd_reg(16'h07b1, v64); check(v64 == T2_TARGET, $sformatf("T2 expected dpc=0x%x got 0x%x", T2_TARGET, v64));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T3a: Store watchpoint EQ (0x600) with action=1 fires BEFORE memory write
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, 64'h600);
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd1 << 12) | 64'h42); // m=1, store=1
    abs_wr_reg(16'h07b1, T3_STORE_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T3a store watchpoint dcsr.cause=2");
    abs_rd_reg(16'h07b1, v64); check(v64 == T3_STORE_PC, "T3a store watchpoint precise dpc");
    check(mem64(16'h600) == 64'h11223344, "T3a store watchpoint fired BEFORE modifying RAM");
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T3b: Load watchpoint NAPOT (0x600..0x60f => tdata2=0x607) with action=0
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, 64'h607);
    abs_wr_reg(16'h07a1, (64'd2 << 60) | (64'd1 << 7) | 64'h41); // mcontrol (type=2), match=1 (NAPOT), m=1, load=1
    abs_wr_reg(16'h07a5, 64'h8); // mte=1
    run_routine_until_flag(T3_LOAD_ENTRY, 16'h518, 64'd1);
    check(mem64(16'h700) == 64'd3 && mem64(16'h708) == T3_LOAD_HIT_PC && mem64(16'h710) == 64'h608,
          $sformatf("T3b NAPOT load watchpoint mismatch: cause=%0d epc=0x%x tval=0x%x", mem64(16'h700), mem64(16'h708), mem64(16'h710)));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T4: Chained range watchpoint (configure slot 1 dmode=1 first per Sdtrig 1.0, then slot 0 chain=1)
    abs_wr_reg(16'h07a0, 64'd1);
    abs_wr_reg(16'h07a2, 64'h630);
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd1 << 12) | (64'd3 << 7) | 64'h42); // dmode=1, action=1, match=LT, m=1, store=1
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, 64'h620);
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd1 << 11) | (64'd2 << 7) | 64'h42); // dmode=1, chain=1, match=GE, m=1, store=1
    abs_wr_reg(16'h07b1, T4_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T4 chained trigger dcsr.cause=2");
    abs_rd_reg(16'h07b1, v64); check(v64 == T4_HIT_PC, $sformatf("T4 chained trigger dpc=0x%x expected 0x%x", v64, T4_HIT_PC));
    check(mem64(16'h618) == 64'h11 && mem64(16'h630) == 64'h22 && mem64(16'h628) == 64'h0,
          "T4 out-of-range stores succeeded while in-range store was blocked");
    abs_wr_reg(16'h07a0, 64'd0); abs_wr_reg(16'h07a1, 64'hf << 60);
    abs_wr_reg(16'h07a0, 64'd1); abs_wr_reg(16'h07a1, 64'hf << 60);

    // T5: icount (count=3, action=1)
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a1, (64'd3 << 60) | (64'd1 << 59) | (64'd3 << 10) | (64'd1 << 9) | 64'd1); // type=3, dmode=1, count=3, m=1, action=1
    abs_wr_reg(16'h07b1, T5_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T5 icount dcsr.cause=2");
    abs_rd_reg(16'h07b1, v64); check(v64 == T5_ENTRY + 64'd12, $sformatf("T5 icount dpc=0x%x expected 0x%x", v64, T5_ENTRY + 12));
    abs_rd_reg(16'h1010, v64); check(v64 == 64'd7, $sformatf("T5 icount executed exactly 3 addis (x16=%0d)", v64));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T6a: etrigger (cause=11 ecall, action=1)
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, 64'd1 << 11);
    abs_wr_reg(16'h07a1, (64'd5 << 60) | (64'd1 << 59) | (64'd1 << 9) | 64'd1); // type=5, dmode=1, m=1, action=1
    abs_wr_reg(16'h07b1, T6_ECALL);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T6a etrigger dcsr.cause=2");
    abs_rd_reg(16'h07b1, v64); check(v64 == TRAP_HANDLER, $sformatf("T6a etrigger dpc=0x%x expected mtvec", v64));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T6b: itrigger (cause=3 MSIP, action=1)
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, 64'd1 << 3);
    abs_wr_reg(16'h07a1, (64'd4 << 60) | (64'd1 << 59) | (64'd1 << 9) | 64'd1); // type=4, dmode=1, m=1, action=1
    abs_wr_reg(16'h0304, 64'h8);
    abs_wr_reg(16'h0300, 64'h8);
    abs_wr_reg(16'h07b1, T6_IRQ_LOOP);
    interrupts_0_software = 1;
    resume_hart(0);
    wait_halted(0);
    interrupts_0_software = 0;
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T6b itrigger dcsr.cause=2");
    abs_rd_reg(16'h07b1, v64); check(v64 == TRAP_HANDLER, "T6b itrigger dpc == mtvec");
    abs_wr_reg(16'h07a1, 64'hf << 60);
    abs_wr_reg(16'h0304, 64'h0);
    abs_wr_reg(16'h0300, 64'h0);

    // T7: mcontext + tdata3 context matching
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, T7_TARGET);
    abs_wr_reg(16'h07a3, (64'h55 << 51) | (64'd1 << 50)); // mselect=1, mvalue=0x55
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd1 << 12) | 64'h44); // dmode=1, action=1, m=1, exec=1
    abs_wr_reg(16'h07a8, 64'h11); // mcontext=0x11 -> must NOT fire
    run_routine_until_flag(T7_ENTRY, 16'h520, 64'h42);
    abs_wr_reg(16'h07a8, 64'h55); // mcontext=0x55 -> MUST fire
    abs_wr_reg(16'h07b1, T7_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T7 mcontext match dcsr.cause=2");
    abs_rd_reg(16'h07b1, v64); check(v64 == T7_TARGET, "T7 mcontext match dpc");
    abs_wr_reg(16'h07a1, 64'hf << 60);
    abs_wr_reg(16'h07a3, 64'h0);

    // T8: Non-debug chain=1 into dmode=1 slot 1 blocked (cannot disable slot 1!)
    abs_wr_reg(16'h07a0, 64'd1);
    abs_wr_reg(16'h07a2, T8_TARGET);
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd1 << 12) | 64'h44); // dmode=1, action=1, m=1, exec=1
    abs_wr_reg(16'h07b1, T8_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T8 dmode=1 slot 1 still fires despite M-mode chain=1 attempt");
    abs_rd_reg(16'h07b1, v64); check(v64 == T8_TARGET, $sformatf("T8 dpc=0x%x expected 0x%x", v64, T8_TARGET));
    abs_rd_reg(16'h100b, v64); check(v64[11] == 1'b0, "T8 slot 0 chain bit forced 0 when slot 1 has dmode=1");
    abs_wr_reg(16'h07a0, 64'd0); abs_wr_reg(16'h07a1, 64'hf << 60);
    abs_wr_reg(16'h07a0, 64'd1); abs_wr_reg(16'h07a1, 64'hf << 60);

    // T9: 64-bit mcontrol6 size=5 watchpoint (sw ignored, sd fires!)
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, 64'h640);
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd5 << 16) | (64'd1 << 12) | 64'h42); // size=5 (64b), action=1, m=1, store=1
    abs_rd_reg(16'h07a1, v64); check(v64[19:16] == 4'd5, $sformatf("T9 mcontrol6 size=5 readback got %0d", v64[19:16]));
    abs_wr_reg(16'h07b1, T9_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b1, v64); check(v64 == T9_SD_PC, $sformatf("T9 size=5 fired on sd (0x%x), got 0x%x", T9_SD_PC, v64));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T10: Execute trigger on ecall fires BEFORE ecall (highest synchronous priority)
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, T10_ECALL);
    abs_wr_reg(16'h07a1, (64'd6 << 60) | (64'd1 << 59) | (64'd1 << 12) | 64'h44); // dmode=1, action=1, m=1, exec=1
    abs_wr_reg(16'h07b1, T10_ECALL);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T10 execute trigger on ecall dcsr.cause=2");
    abs_rd_reg(16'h07b1, v64); check(v64 == T10_ECALL, $sformatf("T10 dpc=0x%x expected T10_ECALL 0x%x", v64, T10_ECALL));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T11: etrigger action=0 on ecall into M-mode does NOT loop and leaves NO ghost tPending after mret
    v64b = mem64(16'h720); // current trap_count
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, (64'd1 << 11) | (64'd1 << 3)); // watch ecall (11) and breakpoint (3)
    abs_wr_reg(16'h07a1, (64'd5 << 60) | (64'd1 << 9)); // type=5, dmode=0, m=1, action=0
    abs_wr_reg(16'h07a5, 64'h8); // mte=1
    run_routine_until_flag(T11_ENTRY, 16'h528, 64'h11);
    check(mem64(16'h720) == v64b + 64'd1, $sformatf("T11 expected +1 trap (no loop/ghost), got %0d vs %0d", mem64(16'h720), v64b + 1));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    // T12: etrigger matches pre-trap privilege (S-mode ecall -> M-mode trap: m=1,s=0 does NOT fire; s=1,m=0 DOES fire!)
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a2, 64'd1 << 9); // cause=9 (S-mode ecall)
    abs_wr_reg(16'h07a1, (64'd5 << 60) | (64'd1 << 59) | (64'd1 << 9) | 64'd1); // m=1, s=0, action=1
    run_routine_until_flag(T12_ENTRY, 16'h530, 64'd1);
    // Restore M-mode privilege in dcsr.prv before re-entering T12_ENTRY
    abs_rd_reg(16'h07b0, v64);
    abs_wr_reg(16'h07b0, v64 | 64'h3);
    // Now arm s=1, m=0 -> MUST fire in Debug Mode at TRAP_HANDLER!
    abs_wr_reg(16'h07a1, (64'd5 << 60) | (64'd1 << 59) | (64'd1 << 7) | 64'd1); // s=1, m=0, action=1
    abs_wr_reg(16'h07b1, T12_ENTRY);
    resume_hart(0);
    wait_halted(0);
    abs_rd_reg(16'h07b0, v64); check(v64[8:6] == 3'd2, "T12 S-mode pre-trap etrigger fired with s=1,m=0");
    abs_rd_reg(16'h07b1, v64); check(v64 == TRAP_HANDLER, "T12 etrigger halted at mtvec");
    abs_wr_reg(16'h07a1, 64'hf << 60);
    // Restore M-mode privilege in dcsr.prv (bits [1:0]=3)
    abs_rd_reg(16'h07b0, v64);
    abs_wr_reg(16'h07b0, v64 | 64'h3);

    // T13: icount action=0 with mte=0 in M-mode does NOT decrement
    abs_wr_reg(16'h07a0, 64'd0);
    abs_wr_reg(16'h07a1, (64'd3 << 60) | (64'd2 << 10) | (64'd1 << 9)); // type=3, count=2, m=1, action=0
    abs_wr_reg(16'h07a5, 64'h0); // mte=0
    run_routine_until_flag(T13_ENTRY, 16'h538, 64'd4);
    abs_rd_reg(16'h07a1, v64);
    check(v64[23:10] == 14'd2, $sformatf("T13 icount must not decrement when mte=0 in M-mode (got count=%0d)", v64[23:10]));
    abs_wr_reg(16'h07a1, 64'hf << 60);

    $display("PASS_SDTRIG_ALL");

    // ------------------------------------------------------------------
    // 5. resethaltreq (setresethaltreq / clrresethaltreq) across ndmreset
    // ------------------------------------------------------------------
    dmi_wr(7'h10, 32'h00000009); // setresethaltreq=1, dmactive=1 (haltreq=0!)
    dmi_wr(7'h10, 32'h00000003); // ndmreset=1
    repeat (6) @(posedge clock);
    dmi_wr(7'h10, 32'h00000001); // ndmreset=0
    wait_halted(0);
    dmi_rd(7'h11, v32);
    check(v32[5] == 1'b1 && v32[9] == 1'b1 && v32[19] == 1'b1,
          $sformatf("resethaltreq dmstatus=0x%08x", v32));
    abs_rd_reg(16'h07b1, v64);
    check(v64 == 64'd0, $sformatf("resethaltreq halted at resetVector 0x0, got dpc=0x%x", v64));
    // clrresethaltreq: next ndmreset lets hart 0 run freely
    dmi_wr(7'h10, 32'h00000005); // clrresethaltreq=1
    dmi_wr(7'h10, 32'h00000003); // ndmreset=1
    repeat (6) @(posedge clock);
    dmi_wr(7'h10, 32'h00000001); // ndmreset=0
    repeat (30) @(posedge clock);
    dmi_rd(7'h11, v32);
    check(v32[11] == 1'b1 && v32[9] == 1'b0, "clrresethaltreq allows hart 0 to run freely out of reset");
    $display("PASS_RESETHALTREQ");
    $display("PASS");
    $finish;
  end

  initial begin
    #200000000;
    $fatal(1, "Simulation timeout");
  end
endmodule
"""
    tb_path.write_text(tb_code)
    return tb_path


def elaborate_rtl(output: Path) -> dict[str, Path]:
    """Elaborate full system RTL and Formal-layer unit RTL locally."""
    dirs: dict[str, Path] = {}
    sys_cfg = dict(
        configuration(64),
        hartCount=2,
        physicalAddressBits=32,
        virtualAddressBits=0,
        iCacheBytes=0,
        dCacheBytes=0,
        l2CacheBytes=0,
        pmpEntries=0,
        issueWidth=2,
        enableM=True,
        enableA=True,
        enableC=True,
        floatingPointBits=64,
        enableCounters=True,
        hpmCounters=2,
        enableInterrupts=True,
        enableUserMode=True,
        enableSupervisorMode=True,
        enableJtag=True,
        jtagIdcode=0xa126afff,
        debugBase="65536",
        triggerCount=4,
        enableDebugSba=True,
        enableHwTrace=True,
    )
    sys_cfg["memoryRegions"] = [{
        "base": "0", "size": "65536",
        "readable": True, "writable": True, "executable": True,
        "atomic": True, "device": False, "dataCacheable": False,
    }]
    cfg_path = output / "system_config.json"
    cfg_path.write_text(json.dumps(sys_cfg, indent=2) + "\n")

    for name, top, formal in [
        ("system", "DitDahA1", False),
        ("triggers_formal", "DitDahA1Triggers", True),
        ("dm_formal", "DitDahA1DebugModule", True),
        ("backend_trig4", "DitDahA1Backend", False),
    ]:
        rtl_dir = output / name
        cmd = ["build-ditdah-a1", "--top", top, "--config", str(cfg_path), "--no-trace", "--output", str(rtl_dir)]
        cmd.append("--formal-layers" if formal else "--no-formal-layers")
        subprocess.run(cmd, check=True, cwd=ROOT)
        dirs[name] = rtl_dir

    notrig_cfg = dict(sys_cfg, triggerCount=0)
    notrig_path = output / "backend_trig0_config.json"
    notrig_path.write_text(json.dumps(notrig_cfg, indent=2) + "\n")
    rtl_dir = output / "backend_trig0"
    subprocess.run(
        ["build-ditdah-a1", "--top", "DitDahA1Backend", "--config", str(notrig_path),
         "--no-trace", "--no-formal-layers", "--output", str(rtl_dir)],
        check=True, cwd=ROOT,
    )
    dirs["backend_trig0"] = rtl_dir
    return dirs


def run_remote(args: argparse.Namespace, work: Path, rtl_dirs: dict[str, Path], tb_path: Path) -> dict:
    """Copy RTL + testbench to remote host, run Verilator + SBY + Yosys under guard, and clean up."""
    stage = work / "stage"
    if stage.exists():
        shutil.rmtree(stage)
    stage.mkdir(parents=True)
    for key, src in rtl_dirs.items():
        shutil.copytree(src, stage / key)
    shutil.copy2(tb_path, stage / tb_path.name)
    shutil.copy2(work / "image.hex", stage / "image.hex")
    if args.mem_guard_script and Path(args.mem_guard_script).is_file():
        shutil.copy2(args.mem_guard_script, stage / "mem_guard.py")

    remote_dir = args.remote_dir
    host = args.remote_host
    guard_prefix = (
        f"python3 {shlex.quote(remote_dir + '/mem_guard.py')} "
        f"--max-rss-gb {args.remote_max_rss_gb} "
        f"--min-avail-gb {args.remote_min_avail_gb} "
        f"--max-swap-gb {args.remote_max_swap_gb} -- "
        if (stage / "mem_guard.py").is_file() else ""
    )
    mod_cmd = f"source /etc/profile.d/modules.sh 2>/dev/null || true; module load {shlex.quote(args.remote_gcc_module)}; " if args.remote_gcc_module else ""
    rpath_flag = f'-LDFLAGS "-Wl,-rpath,{args.remote_gcc_rpath}"' if args.remote_gcc_rpath else ""

    # Prepare SBY files locally inside stage using yosys-slang + sync reset bind
    sync_reset_tpl = """module ditdah_formal_sync_reset(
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

    def write_sby(sby_path: Path, top: str, rtl_sub: str, mode: str, depth: int, include_safety: bool, include_cover: bool, mut_rel: str | None = None):
        rtl_src = stage / rtl_sub
        sv_files = sorted(p.name for p in rtl_src.glob("*.sv"))
        fdir = rtl_src / "formal"
        formal_names: list[str] = []
        if fdir.is_dir():
            for fname in sorted(p.name for p in fdir.glob("*.sv")):
                if include_safety and ("Formal_Safety" in fname or "Formal-Safety" in fname):
                    formal_names.append(fname)
                if include_cover and ("Formal_Cover" in fname or "Formal-Cover" in fname):
                    formal_names.append(fname)
        headers = sorted(p.name for p in fdir.glob("layers-*-Formal.sv")) if fdir.is_dir() else []
        reset_name = f"reset_{sby_path.stem}.sv"
        (stage / "sby" / reset_name).write_text(
            sync_reset_tpl + f"bind {top} ditdah_formal_sync_reset u_sync_reset (.clock(clock), .reset(reset));\n"
        )
        slang_inputs = [*sv_files, *formal_names, reset_name]
        script = [
            "plugin -i slang",
            f"read_slang --top {top} -I . " + " ".join(slang_inputs),
            f"prep -top {top}",
        ]
        if mode in ("bmc", "prove") and not include_cover:
            script.append("chformal -cover -remove")
        files_sec = []
        for f in sv_files:
            if mut_rel is not None and f == f"{top}.sv":
                files_sec.append(mut_rel)
            else:
                files_sec.append(f"{rtl_sub}/{f}")
        for f in list(dict.fromkeys([*formal_names, *headers])):
            files_sec.append(f"{rtl_sub}/formal/{f}")
        files_sec.append(f"sby/{reset_name}")
        lines = [
            "[options]",
            f"mode {mode}",
            f"depth {depth}",
            "",
            "[engines]",
            "smtbmc yices",
            "",
            "[script]",
            *script,
            "",
            "[files]",
            *files_sec,
        ]
        sby_path.write_text("\n".join(lines) + "\n")

    # Negative-control mutations for formal proofs (all 4 mandatory)
    trig_sv = (stage / "triggers_formal" / "DitDahA1Triggers.sv").read_text()
    trig_mut_text, trig_cnt = re.subn(
        r"csr_debugMode \| canWrite_layerCapture",
        "1'h1",
        trig_sv,
        count=1,
    )
    assert trig_cnt == 1, "Failed to inject dmode write negative-control mutation into DitDahA1Triggers.sv"
    trig_chain_text, trig_chain_cnt = re.subn(
        r"parsedDmode == tDmode_0",
        "1'h1",
        trig_sv,
        count=1,
    )
    assert trig_chain_cnt == 1, "Failed to inject chain dmode-bypass negative-control mutation into DitDahA1Triggers.sv"
    dm_sv = (stage / "dm_formal" / "DitDahA1DebugModule.sv").read_text()
    dm_mut_text, dm_cnt = re.subn(
        r"halt \| resetHaltPending \|",
        "halt | 1'h0 |",
        dm_sv,
        count=1,
    )
    assert dm_cnt == 1, "Failed to inject resethaltreq negative-control mutation into DitDahA1DebugModule.sv"
    dm_sba_text, dm_sba_cnt = re.subn(
        r"sba_ar_valid_0 = sbState == 3'h1;",
        "sba_ar_valid_0 = active & (sbState == 3'h1);",
        dm_sv,
        count=1,
    )
    assert dm_sba_cnt == 1, "Failed to inject SBA AXI4 VALID stability negative-control mutation into DitDahA1DebugModule.sv"
    sby_dir = stage / "sby"
    sby_dir.mkdir(exist_ok=True)
    write_sby(sby_dir / "triggers_prove.sby", "DitDahA1Triggers", "triggers_formal", "prove", 10, True, False)
    write_sby(sby_dir / "triggers_cover.sby", "DitDahA1Triggers", "triggers_formal", "cover", 12, False, True)
    write_sby(sby_dir / "dm_prove.sby", "DitDahA1DebugModule", "dm_formal", "prove", 10, True, False)
    write_sby(sby_dir / "dm_cover.sby", "DitDahA1DebugModule", "dm_formal", "cover", 12, False, True)
    (stage / "mut_trig").mkdir(exist_ok=True)
    (stage / "mut_trig" / "DitDahA1Triggers.sv").write_text(trig_mut_text)
    write_sby(sby_dir / "triggers_neg.sby", "DitDahA1Triggers", "triggers_formal", "bmc", 8, True, False, "mut_trig/DitDahA1Triggers.sv")
    (stage / "mut_trig_chain").mkdir(exist_ok=True)
    (stage / "mut_trig_chain" / "DitDahA1Triggers.sv").write_text(trig_chain_text)
    write_sby(sby_dir / "triggers_chain_neg.sby", "DitDahA1Triggers", "triggers_formal", "bmc", 8, True, False, "mut_trig_chain/DitDahA1Triggers.sv")
    (stage / "mut_dm").mkdir(exist_ok=True)
    (stage / "mut_dm" / "DitDahA1DebugModule.sv").write_text(dm_mut_text)
    write_sby(sby_dir / "dm_neg.sby", "DitDahA1DebugModule", "dm_formal", "bmc", 8, True, False, "mut_dm/DitDahA1DebugModule.sv")
    (stage / "mut_dm_sba").mkdir(exist_ok=True)
    (stage / "mut_dm_sba" / "DitDahA1DebugModule.sv").write_text(dm_sba_text)
    write_sby(sby_dir / "dm_sba_neg.sby", "DitDahA1DebugModule", "dm_formal", "bmc", 12, True, False, "mut_dm_sba/DitDahA1DebugModule.sv")

    # Create remote runner script (executed inside remote_dir with cleanup trap)
    runner_sh = f"""#!/usr/bin/env bash
set -euo pipefail
trap 'cd / && rm -rf {shlex.quote(remote_dir)}' EXIT
{mod_cmd}
cd {shlex.quote(remote_dir)}

echo "=== Verilator Simulation (Full System) ==="
{guard_prefix}verilator --binary --timing --assert -j 8 --build-jobs 8 \\
  --x-assign fast --x-initial fast -O1 -CFLAGS -O1 -Wno-fatal -Wno-WIDTHEXPAND -Wno-WIDTHTRUNC -Wno-TIMESCALEMOD \\
  {rpath_flag} \\
  --top-module debug_triggers_tb \\
  --Mdir obj_sim \\
  system/*.sv debug_triggers_tb.sv
{guard_prefix}./obj_sim/Vdebug_triggers_tb

echo "=== SBY Formal Proofs & Negative Controls ==="
for task in triggers_prove triggers_cover dm_prove dm_cover; do
  echo "--- SBY $task ---"
  {guard_prefix}sby -f sby/$task.sby
done
for pair in "triggers_neg:PASS_NEG_TRIGGERS" "triggers_chain_neg:PASS_NEG_TRIG_CHAIN" "dm_neg:PASS_NEG_DM" "dm_sba_neg:PASS_NEG_DM_SBA"; do
  task="${{pair%%:*}}"
  tag="${{pair#*:}}"
  echo "--- SBY $task (expect FAIL) ---"
  if {guard_prefix}sby -f sby/$task.sby; then
    echo "ERROR: $task unexpectedly passed!"; exit 1
  else
    echo "$tag"
  fi
done

echo "=== Yosys Logic Depth Audit ==="
echo "--- Yosys DitDahA1Triggers ---"
{guard_prefix}yosys -p "read_verilog -sv triggers_formal/DitDahA1Triggers.sv; synth -top DitDahA1Triggers; abc -g AND; ltp -noff" > yosys_triggers.log 2>&1
grep -E "Longest topological path|Number of cells:" yosys_triggers.log || tail -n 20 yosys_triggers.log
echo "--- Yosys DitDahA1DebugModule ---"
{guard_prefix}yosys -p "read_verilog -sv dm_formal/DitDahA1DebugModule.sv; synth -top DitDahA1DebugModule; abc -g AND; ltp -noff" > yosys_dm.log 2>&1
grep -E "Longest topological path|Number of cells:" yosys_dm.log || tail -n 20 yosys_dm.log
echo "--- Yosys DitDahA1Backend (triggerCount=4) ---"
{guard_prefix}yosys -p "read_verilog -sv backend_trig4/*.sv; synth -top DitDahA1Backend -flatten; abc -g AND; ltp -noff" > yosys_be4.log 2>&1
grep -E "Longest topological path|Number of cells:" yosys_be4.log | sed 's/DitDahA1Backend/DitDahA1Backend_trig4/' || tail -n 20 yosys_be4.log
echo "--- Yosys DitDahA1Backend (triggerCount=0) ---"
{guard_prefix}yosys -p "read_verilog -sv backend_trig0/*.sv; synth -top DitDahA1Backend -flatten; abc -g AND; ltp -noff" > yosys_be0.log 2>&1
grep -E "Longest topological path|Number of cells:" yosys_be0.log | sed 's/DitDahA1Backend/DitDahA1Backend_trig0/' || tail -n 20 yosys_be0.log
echo "ALL_REMOTE_CHECKS_DONE"
"""
    (stage / "run_remote.sh").write_text(runner_sh)
    os.chmod(stage / "run_remote.sh", 0o755)

    subprocess.run(["ssh", "-o", "BatchMode=yes", host, f"mkdir -p {shlex.quote(remote_dir)}"], check=True)
    subprocess.run(["rsync", "-az", "--delete", f"{stage}/", f"{host}:{remote_dir}/"], check=True)
    proc = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", host, "bash -s"],
        input=runner_sh,
        text=True,
        capture_output=True,
    )
    (work / "remote.log").write_text(proc.stdout + "\n--- STDERR ---\n" + proc.stderr)
    print(proc.stdout)
    if proc.stderr:
        print(proc.stderr, file=sys.stderr)
    if proc.returncode != 0:
        raise RuntimeError(f"Remote verification failed with rc={proc.returncode}")
    assert "PASS_TRACE_INGRESS" in proc.stdout
    assert "PASS_DEBUG_MODULE_SBA" in proc.stdout
    assert "PASS_DCSR_CONTROLS" in proc.stdout
    assert "PASS_SDTRIG_ALL" in proc.stdout
    assert "PASS_RESETHALTREQ" in proc.stdout
    assert "PASS_NEG_TRIGGERS" in proc.stdout
    assert "PASS_NEG_TRIG_CHAIN" in proc.stdout
    assert "PASS_NEG_DM" in proc.stdout
    assert "PASS_NEG_DM_SBA" in proc.stdout
    assert "ALL_REMOTE_CHECKS_DONE" in proc.stdout
    depths = re.findall(r"Longest topological path in (\w+) \(length=(\d+)\)", proc.stdout)
    return {
        "status": "PASS",
        "negativeControls": ["triggers_neg", "triggers_chain_neg", "dm_neg", "dm_sba_neg"],
        "logicDepth": {mod: int(length) for mod, length in depths},
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/debug-triggers"))
    parser.add_argument("--remote-host", default=os.environ.get("DITDAH_REMOTE_HOST", ""))
    parser.add_argument("--remote-dir", default=os.environ.get("DITDAH_REMOTE_DIR", ""))
    parser.add_argument("--mem-guard-script", default=os.environ.get("DITDAH_MEM_GUARD", ""))
    parser.add_argument("--remote-gcc-module", default=os.environ.get("DITDAH_REMOTE_GCC_MODULE", ""))
    parser.add_argument("--remote-gcc-rpath", default=os.environ.get("DITDAH_REMOTE_GCC_RPATH", ""))
    parser.add_argument("--remote-max-rss-gb", type=int, default=32)
    parser.add_argument("--remote-min-avail-gb", type=int, default=64)
    parser.add_argument("--remote-max-swap-gb", type=int, default=8)
    args = parser.parse_args()

    t0 = monotonic()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    syms = build_firmware(out)
    tb_path = write_testbench(out, syms)
    rtl_dirs = elaborate_rtl(out)

    if args.remote_host:
        assert args.remote_dir, "--remote-dir is required with --remote-host"
        res = run_remote(args, out, rtl_dirs, tb_path)
    else:
        sim_dir = out / "sim"
        sim_dir.mkdir(exist_ok=True)
        sv_files = [str(p) for p in sorted(rtl_dirs["system"].glob("*.sv"))]
        subprocess.run(
            ["verilator", "--binary", "--timing", "--assert", "-j", "2", "-Wno-fatal",
             "--top-module", "debug_triggers_tb", "--Mdir", str(sim_dir), *sv_files, str(tb_path)],
            check=True, cwd=out,
        )
        proc = subprocess.run([str(sim_dir / "Vdebug_triggers_tb")], cwd=out, text=True, capture_output=True, check=True)
        print(proc.stdout)
        assert "PASS\n" in proc.stdout
        res = {"status": "PASS", "local": True}

    res["totalSeconds"] = round(monotonic() - t0, 3)
    (out / "summary.json").write_text(json.dumps(res, indent=2) + "\n")
    print(f"Debug/Triggers/Trace verification PASSED in {res['totalSeconds']:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
