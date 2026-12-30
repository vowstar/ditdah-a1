# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Unified commit-trace and Spike/Sail differential verification harness for RVV 1.0."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import glob
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from time import monotonic
from typing import Any

from elftools.elf.elffile import ELFFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dag_runner import worker_limit  # noqa: E402
from simulator_cache import compile_sim, rtl_dv_sources, rtl_probe_file  # noqa: E402


def resolve_jobs(requested: int | None) -> int:
    if requested is not None:
        if requested < 1:
            raise ValueError("--jobs must be positive")
        return requested
    env_slots = os.environ.get("DITDAH_PARALLEL_SLOTS")
    if env_slots:
        return max(1, int(env_slots))
    return worker_limit(min(6, os.cpu_count() or 1), 2)

RAM_BASE = 0x80000000
RAM_SIZE = 0x00100000  # 1 MiB
TOHOST_ADDR = 0x80001000

SPIKE_CAUSE_MAP = {
    "trap_instruction_address_misaligned": 0,
    "trap_instruction_access_fault": 1,
    "trap_illegal_instruction": 2,
    "trap_breakpoint": 3,
    "trap_load_address_misaligned": 4,
    "trap_load_access_fault": 5,
    "trap_store_address_misaligned": 6,
    "trap_store_access_fault": 7,
    "trap_user_ecall": 8,
    "trap_supervisor_ecall": 9,
    "trap_virtual_supervisor_ecall": 10,
    "trap_machine_ecall": 11,
    "trap_instruction_page_fault": 12,
    "trap_load_page_fault": 13,
    "trap_store_page_fault": 15,
    "trap_instruction_guest_page_fault": 20,
    "trap_load_guest_page_fault": 21,
    "trap_virtual_instruction": 22,
    "trap_store_guest_page_fault": 23,
    "interrupt_supervisor_software": (1 << 63) | 1,
    "interrupt_machine_software": (1 << 63) | 3,
    "interrupt_supervisor_timer": (1 << 63) | 5,
    "interrupt_machine_timer": (1 << 63) | 7,
    "interrupt_supervisor_external": (1 << 63) | 9,
    "interrupt_machine_external": (1 << 63) | 11,
}

LINKER_LD = """
ENTRY(_start)
SECTIONS {
  . = 0x80000000;
  .text : { *(.text.init) *(.text*) }
  . = 0x80001000;
  .tohost : {
    tohost = .;
    QUAD(0);
    fromhost = .;
    QUAD(0);
  }
  . = ALIGN(0x1000);
  .data : { *(.data*) *(.rodata*) }
  .bss : { *(.bss*) }
}
"""

SKELETON_DIFF_ASM = r"""
.section .text.init
.globl _start
_start:
    # Setup M-mode trap handler
    la t0, trap_handler
    csrw mtvec, t0
    li t1, 0
    csrw mscratch, t1

    # 1. Verify mstatus.VS == 0 traps on vsetivli and csrr vlenb
    li s0, 0
    vsetivli t0, 4, e32, m1, ta, ma
    li t1, 2
    bne s0, t1, fail

    li s0, 0
    csrr t0, vlenb
    li t1, 2
    bne s0, t1, fail

    # 2. Enable mstatus.VS = Initial (01), FS = Initial (01)
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0

    # Check reset vtype.vill == 1 and vlenb == EXPECTED_VLENB
    csrr t0, vtype
    bgez t0, fail
    csrr t0, vlenb
    li t1, EXPECTED_VLENB
    bne t0, t1, fail

    # Illegal vsetivli (e64, mf2 -> SEW/LMUL = 128 > ELEN=64 => vill=1, vl=0)
    vsetivli t0, 4, e64, mf2, ta, ma
    bnez t0, fail
    csrr t1, vtype
    bgez t1, fail

    # 3. End-to-end vector arithmetic + mask + load/store (e32, m2, vl=8)
    li a1, 0x80003000
    li a2, 0x80003100
    li a3, 0x80003200
    li a4, 0x80003300

    li t0, 0
    li t1, 8
1:
    addi t2, t0, 10
    slli t3, t0, 2
    add t4, a1, t3
    sw t2, 0(t4)
    addi t2, t0, 100
    add t4, a2, t3
    sw t2, 0(t4)
    addi t0, t0, 1
    blt t0, t1, 1b

    # Mask byte 0b10100101 = 0xa5
    li t0, 0xa5
    sb t0, 0(a4)
    vsetivli t0, 8, e8, m1, ta, ma
    vle8.v v0, (a4)

    li t0, 8
    vsetvli t1, t0, e32, m2, ta, ma
    bne t1, t0, fail
    vle32.v v2, (a1)
    vle32.v v4, (a2)
    vadd.vv v6, v2, v4
    vadd.vi v6, v6, 5
    li t2, 1000
    vadd.vx v6, v6, t2, v0.t
    vse32.v v6, (a3)

    # Also test tu/mu policy with vl=5 (< VLMAX)
    li t0, 5
    vsetvli t1, t0, e32, m2, tu, mu
    li t2, 7
    vadd.vx v6, v2, t2, v0.t
    vse32.v v6, (a3)

    # 4. Sv39 cross-page precise load/store fault + vstart resume + masked suppression
    li t0, 0x80004ff0
    li t1, 0x101
    sw t1, 0(t0)
    li t1, 0x102
    sw t1, 4(t0)
    li t1, 0x103
    sw t1, 8(t0)
    li t1, 0x104
    sw t1, 12(t0)
    li t1, 0x205
    sw t1, 16(t0)
    li t1, 0x206
    sw t1, 20(t0)
    li t1, 0x207
    sw t1, 24(t0)
    li t1, 0x208
    sw t1, 28(t0)

    # Identity Sv39 page tables at 0x80010000 (L2), 0x80011000 (L1), 0x80012000 (L0)
    li t0, 0x80010000
    li t1, 0x80013000
zero_pt:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, zero_pt

    # L2[2] -> L1
    li t0, 0x80010000 + (2 * 8)
    li t1, ((0x80011000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    # L1[0] -> L0
    li t0, 0x80011000
    li t1, ((0x80012000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    # Map 0x80000000..0x80004000 (pages 0..4) RWXAD; leave page 5 (0x80005000) UNMAPPED
    li t2, 0
    li t3, 5
    li t4, 0x80012000
map_loop:
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    ori t5, t5, 0xCF
    sd t5, 0(t4)
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, map_loop

    # Configure satp = Sv39 | (0x80010000 >> 12)
    li t0, (8 << 60) | (0x80010000 >> 12)
    csrw satp, t0
    sfence.vma

    # PMP open all
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1F
    csrw pmpcfg0, t0

    # Enter S-mode
    csrr t0, mstatus
    li t1, ~(3 << 11)
    and t0, t0, t1
    li t1, (1 << 11)
    or t0, t0, t1
    csrw mstatus, t0
    la t0, smode_entry
    csrw mepc, t0
    mret

smode_entry:
    li t0, 8
    vsetvli t1, t0, e32, m2, ta, ma
    li a0, 0x80004ff0

    # 4A. Straddling vle32.v -> Page-2 load fault (cause=13, tval=0x80005000, vstart=4)
    li s0, 0
    li s1, 0
    li s2, 0
    li s3, 0
    vle32.v v8, (a0)

    li t0, 13
    bne s0, t0, fail
    li t0, 0x80005000
    bne s1, t0, fail
    li t0, 4
    bne s2, t0, fail
    csrr t0, vstart
    bnez t0, fail

    # Store v8 to 0x80003400 to verify all 8 elements loaded accurately
    li a5, 0x80003400
    vse32.v v8, (a5)

    # 4B. Unmap Page 5 via ecall, then straddling vse32.v -> Page-2 store fault (cause=15)
    li a7, 1
    ecall
    vadd.vi v10, v8, 1
    li s0, 0
    li s1, 0
    li s2, 0
    li s3, 0
    vse32.v v10, (a0)

    li t0, 15
    bne s0, t0, fail
    li t0, 0x80005000
    bne s1, t0, fail
    li t0, 4
    bne s2, t0, fail
    csrr t0, vstart
    bnez t0, fail

    # 4C. Unmap Page 5 again, run masked-off vle32.v with v0=0x0f -> ZERO trap, ZERO Page-2 reads
    li a7, 1
    ecall
    li t0, 0x0f
    li a4, 0x80003300
    sb t0, 0(a4)
    vsetivli t0, 8, e8, m1, ta, ma
    vle8.v v0, (a4)
    li t0, 8
    vsetvli t1, t0, e32, m2, ta, ma
    li s0, 0
    vle32.v v12, (a0), v0.t
    bnez s0, fail

    # Exit pass via ecall -> M-mode tohost=1
    li a7, 2
    ecall

pass:
    la t0, tohost
    li t1, 1
    sd t1, 0(t0)
1:  j 1b

fail:
    la t0, tohost
    li t1, 3
    sd t1, 0(t0)
2:  j 2b

.align 4
trap_handler:
    csrr t5, mcause
    csrr t6, mtval
    csrr t4, mepc
    li t3, 9
    beq t5, t3, handle_ecall

    mv s0, t5
    mv s1, t6
    addi s3, s3, 1

    li t3, 13
    beq t5, t3, map_page5_and_resume
    li t3, 15
    beq t5, t3, map_page5_and_resume

    # Illegal instruction: advance mepc by 4
    addi t4, t4, 4
    csrw mepc, t4
    mret

map_page5_and_resume:
    csrr s2, vstart
    li t0, 0x80012000 + (5 * 8)
    li t1, ((0x80005000 >> 12) << 10) | 0xCF
    sd t1, 0(t0)
    sfence.vma
    mret

handle_ecall:
    li t0, 2
    beq a7, t0, pass
    # a7 == 1: unmap Page 5
    li t0, 0x80012000 + (5 * 8)
    sd zero, 0(t0)
    sfence.vma
    addi t4, t4, 4
    csrw mepc, t4
    mret
"""


def find_tool(name: str, env_var: str, nix_glob: str) -> str:
    env_path = os.environ.get(env_var)
    if env_path and Path(env_path).is_file():
        return env_path
    found = shutil.which(name)
    if found:
        return found
    matches = sorted(glob.glob(nix_glob))
    if matches:
        return matches[-1]
    raise FileNotFoundError(f"Required tool {name!r} not found (set {env_var} or install in PATH)")


def run_cmd(cmd: list[str], cwd: Path | None = None, timeout: int = 240) -> subprocess.CompletedProcess[str]:
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    if res.returncode != 0:
        raise RuntimeError(
            f"Command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{res.stdout[-3000:]}\nSTDERR:\n{res.stderr[-3000:]}"
        )
    return res


def elf_to_bin(elf_path: Path, bin_path: Path, ram_base: int = RAM_BASE, size: int = RAM_SIZE) -> None:
    buf = bytearray(size)
    with elf_path.open("rb") as f:
        elf = ELFFile(f)
        for seg in elf.iter_segments():
            if seg["p_type"] == "PT_LOAD":
                off = seg["p_paddr"] - ram_base
                data = seg.data()
                buf[off : off + len(data)] = data
    bin_path.write_bytes(buf)


def assemble_elf(asm_source: str, work_dir: Path, name: str = "test") -> tuple[Path, Path]:
    work_dir.mkdir(parents=True, exist_ok=True)
    asm_path = work_dir / f"{name}.S"
    ld_path = work_dir / f"{name}.ld"
    elf_path = work_dir / f"{name}.elf"
    bin_path = work_dir / f"{name}.bin"
    asm_path.write_text(asm_source)
    ld_path.write_text(LINKER_LD)
    run_cmd([
        "riscv64-unknown-elf-gcc",
        "-march=rv64imafdv_zba_zbb_zbs_zicond_zvfhmin_zvbb_zvkt",
        "-mabi=lp64d",
        "-nostdlib",
        "-nostartfiles",
        "-static",
        "-T",
        str(ld_path),
        str(asm_path),
        "-o",
        str(elf_path),
    ])
    elf_to_bin(elf_path, bin_path)
    return elf_path, bin_path


def generate_sv_wrapper(rtl_dir: Path, out_sv: Path) -> dict[str, Any]:
    cfg = json.loads((rtl_dir / "ditdah_a1_config.json").read_text())["parameters"]
    probes = dict(
        re.findall(
            r"`define\s+ref_DitDahA1Backend_(\w+)\s+(\S+)",
            rtl_probe_file(rtl_dir).read_text(),
        )
    )
    lanes = cfg["vectorDlen"] // 64
    vlen = cfg["vectorVlen"]
    addr_bits = 5 + max(0, int(math.log2(vlen // cfg["vectorDlen"])))
    width = cfg["issueWidth"]
    axi_bits = cfg["axiDataBits"]
    axi_strb = axi_bits // 8
    be = "dut.core_0.backend"

    ports = [
        "  input wire clock",
        "  input wire reset",
        "  input wire interrupts_0_software",
        "  input wire interrupts_0_timer",
        "  input wire interrupts_0_external",
        "  output wire axi_ar_valid",
        "  input wire axi_ar_ready",
        "  output wire [63:0] axi_ar_bits_addr",
        "  output wire [2:0] axi_ar_bits_size",
        "  output wire [7:0] axi_ar_bits_len",
        "  output wire [1:0] axi_ar_bits_burst",
        "  output wire [1:0] axi_ar_bits_id",
        "  output wire axi_ar_bits_lock",
        "  input wire axi_r_valid",
        "  output wire axi_r_ready",
        f"  input wire [{axi_bits - 1}:0] axi_r_bits_data",
        "  input wire [1:0] axi_r_bits_resp",
        "  input wire [1:0] axi_r_bits_id",
        "  input wire axi_r_bits_last",
        "  output wire axi_aw_valid",
        "  input wire axi_aw_ready",
        "  output wire [63:0] axi_aw_bits_addr",
        "  output wire [2:0] axi_aw_bits_size",
        "  output wire [7:0] axi_aw_bits_len",
        "  output wire [1:0] axi_aw_bits_burst",
        "  output wire [1:0] axi_aw_bits_id",
        "  output wire axi_aw_bits_lock",
        "  output wire axi_w_valid",
        "  input wire axi_w_ready",
        f"  output wire [{axi_bits - 1}:0] axi_w_bits_data",
        f"  output wire [{axi_strb - 1}:0] axi_w_bits_strb",
        "  output wire axi_w_bits_last",
        "  input wire axi_b_valid",
        "  output wire axi_b_ready",
        "  input wire [1:0] axi_b_bits_resp",
        "  input wire [1:0] axi_b_bits_id",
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

    top_sv = (rtl_dir / "DitDahA1.sv").read_text()
    has_time_tick = "timeTick_tick" in top_sv
    irq_conn = (
        "    .timeTick_tick(1'b0),\n"
        + "    .meip_lines(interrupts_0_external),\n"
        if has_time_tick
        else (
            "    .meip_lines(interrupts_0_external),\n"
            + "    .msip_lines(interrupts_0_software),\n"
            + "    .mtip_lines(interrupts_0_timer),\n"
        )
    )
    sv = (
        "module DitDahA1DiffTop (\n"
        + ",\n".join(ports)
        + "\n);\n"
        + "  DitDahA1 dut (\n"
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
        "axi_bits": axi_bits,
    }


def generate_cpp_harness(meta: dict[str, Any], out_cpp: Path) -> None:
    vlen = meta["vlen"]
    vlenb = vlen // 8
    lanes = meta["lanes"]
    words_shift = meta["words_shift"]
    width = meta["issue_width"]
    axi_bits = meta.get("axi_bits", 64)
    axi_bytes = axi_bits // 8
    axi_words = axi_bits // 32
    wide_axi = axi_bits > 64
    r_init = (
        "\n".join(f"    dut.axi_r_bits_data[{w}] = 0;" for w in range(axi_words))
        if wide_axi else "    dut.axi_r_bits_data = 0;"
    )
    r_drive = (
        f"""            uint64_t beat_addr = (rd_addr & ~{axi_bytes - 1}ULL) + uint64_t(rd_beat) * {axi_bytes}ULL;
            uint32_t words[{axi_words}] = {{0}};
            if (beat_addr >= RAM_BASE && beat_addr + {axi_bytes}ULL <= RAM_BASE + RAM_SIZE) {{
                std::memcpy(words, &mem[beat_addr - RAM_BASE], {axi_bytes});
            }}
            for (int w = 0; w < {axi_words}; w++) dut.axi_r_bits_data[w] = words[w];"""
        if wide_axi else
        """            uint64_t beat_addr = (rd_addr & ~7ULL) + uint64_t(rd_beat) * 8ULL;
            uint64_t val = 0;
            if (beat_addr >= RAM_BASE && beat_addr + 8 <= RAM_BASE + RAM_SIZE) {
                std::memcpy(&val, &mem[beat_addr - RAM_BASE], 8);
            }
            dut.axi_r_bits_data = val;"""
    )
    w_decl = f"    uint32_t wr_words[{axi_words}] = {{0}};" if wide_axi else "    uint64_t wr_data = 0;"
    w_sample = (
        f"        uint32_t new_w_words[{axi_words}];\n"
        f"        for (int w = 0; w < {axi_words}; w++) new_w_words[w] = dut.axi_w_bits_data[w];\n"
        f"        uint64_t new_w_strb = dut.axi_w_bits_strb;\n"
        f"        bool new_w_last = dut.axi_w_bits_last;"
        if wide_axi else
        "        uint64_t new_w_data = dut.axi_w_bits_data;\n"
        "        uint64_t new_w_strb = dut.axi_w_bits_strb;\n"
        "        bool new_w_last = dut.axi_w_bits_last;"
    )
    w_capture = (
        f"        if (w_fire) {{ w_got = true; std::memcpy(wr_words, new_w_words, sizeof(wr_words)); wr_strb = new_w_strb; wr_last = new_w_last; }}"
        if wide_axi else
        "        if (w_fire) { w_got = true; wr_data = new_w_data; wr_strb = new_w_strb; wr_last = new_w_last; }"
    )
    w_apply = (
        f"""            uint64_t base = (wr_addr & ~{axi_bytes - 1}ULL) + uint64_t(wr_beat) * {axi_bytes}ULL;
            if (base == 0x10000000ULL) {{
                timer_irq = false;
            }} else if (base >= RAM_BASE && base + {axi_bytes}ULL <= RAM_BASE + RAM_SIZE) {{
                for (int b = 0; b < {axi_bytes}; b++) {{
                    if ((wr_strb >> b) & 1ULL) {{
                        mem[base + b - RAM_BASE] = static_cast<uint8_t>((wr_words[b / 4] >> (8 * (b % 4))) & 0xffu);
                    }}
                }}
                if (base <= TOHOST_ADDR && TOHOST_ADDR + 8 <= base + {axi_bytes}ULL) {{
                    uint64_t th = 0;
                    std::memcpy(&th, &mem[TOHOST_ADDR - RAM_BASE], 8);
                    if (th != 0) {{
                        tohost_val = th;
                        tohost_written = true;
                    }}
                }}
            }}"""
        if wide_axi else
        """            uint64_t base = (wr_addr & ~7ULL) + uint64_t(wr_beat) * 8ULL;
            if (base == 0x10000000ULL) {
                timer_irq = false;
            } else if (base >= RAM_BASE && base + 8 <= RAM_BASE + RAM_SIZE) {
                for (int b = 0; b < 8; b++) {
                    if ((wr_strb >> b) & 1ULL) {
                        mem[base + b - RAM_BASE] = static_cast<uint8_t>((wr_data >> (8 * b)) & 0xffu);
                    }
                }
                if (base == TOHOST_ADDR && wr_data != 0) {
                    tohost_val = wr_data;
                    tohost_written = true;
                }
            }"""
    )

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

    cpp = f"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>
#include "VDitDahA1DiffTop.h"
#include "verilated.h"

static constexpr uint64_t RAM_BASE = {RAM_BASE}ULL;
static constexpr uint64_t RAM_SIZE = {RAM_SIZE}ULL;
static constexpr uint64_t TOHOST_ADDR = {TOHOST_ADDR}ULL;
static constexpr int VLENB = {vlenb};
static constexpr int LANES = {lanes};
static constexpr int WORDS_SHIFT = {words_shift};
static constexpr int WORDS_MASK = (1 << WORDS_SHIFT) - 1;

struct MemTxn {{
    bool write;
    uint64_t addr;
    uint8_t mask;
    uint64_t data;
}};

struct SlotRec {{
    uint64_t order;
    uint64_t pc;
    uint32_t insn;
    uint64_t next_pc;
    uint8_t rd;
    bool rd_write;
    uint64_t val;
    bool fp_write;
    uint64_t fp_val;
    uint8_t fp_flags;
    bool trap;
    uint64_t cause;
    uint64_t tval;
    uint8_t priv;
}};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    Verilated::defaultContextp()->threads(1);
    if (argc < 4) {{
        std::fprintf(stderr, "Usage: %s <image.bin> <max_cycles> <trace.jsonl>\\n", argv[0]);
        return 2;
    }}
    std::vector<uint8_t> mem(RAM_SIZE, 0);
    {{
        std::ifstream f(argv[1], std::ios::binary);
        if (!f) {{ std::perror("open image"); return 2; }}
        f.read(reinterpret_cast<char*>(mem.data()), RAM_SIZE);
    }}
    uint64_t max_cycles = std::strtoull(argv[2], nullptr, 0);
    uint64_t timer_period = (argc >= 5) ? std::strtoull(argv[4], nullptr, 0) : 0ULL;
    std::FILE* tf = std::fopen(argv[3], "w");
    if (!tf) {{ std::perror("open trace"); return 2; }}

    VDitDahA1DiffTop dut;
    dut.clock = 0;
    dut.reset = 1;
    dut.interrupts_0_software = 0;
    dut.interrupts_0_timer = 0;
    dut.interrupts_0_external = 0;
    dut.axi_ar_ready = 1;
    dut.axi_r_valid = 0;
{r_init}
    dut.axi_r_bits_resp = 0;
    dut.axi_r_bits_id = 0;
    dut.axi_r_bits_last = 1;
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

    auto apply_vrf_write = [&](int lane, uint16_t addr, uint8_t mask, uint64_t data) {{
        int reg = (addr >> WORDS_SHIFT) & 31;
        int beat = addr & WORDS_MASK;
        int word_idx = beat * LANES + lane;
        int base_byte = word_idx * 8;
        bool touched = false;
        for (int b = 0; b < 8; b++) {{
            if ((mask & (1u << b)) && (base_byte + b < VLENB)) {{
                shadow_vrf[reg][base_byte + b] = static_cast<uint8_t>((data >> (8 * b)) & 0xffu);
                touched = true;
            }}
        }}
        if (touched) dirty_vregs |= (1u << reg);
    }};

    bool rd_pending = false;
    uint64_t rd_addr = 0;
    uint32_t rd_id = 0, rd_len = 0, rd_beat = 0;
    bool aw_got = false, w_got = false, wr_last = true, b_pending = false;
    uint64_t wr_addr = 0, wr_strb = 0;
{w_decl}
    uint32_t wr_id = 0, wr_beat = 0, b_id = 0;
    uint64_t timer_cnt = 0;
    bool timer_irq = false;
    uint64_t loop_pc = argc >= 7 ? std::strtoull(argv[5], nullptr, 0) : 0;
    unsigned irq_count = argc >= 7 ? std::strtoul(argv[6], nullptr, 0) : 0;
    unsigned delivered = 0;
    uint64_t assert_at = UINT64_MAX;
    uint64_t tohost_val = 0;
    bool tohost_written = false;
    int drain_after_tohost = -1;

    for (uint64_t cyc = 0; cyc < max_cycles; cyc++) {{
        if (timer_period > 0 && !timer_irq) {{
            if (++timer_cnt >= timer_period) {{
                timer_irq = true;
                timer_cnt = 0;
            }}
        }}
        bool pending = cyc >= assert_at;
        dut.interrupts_0_software = pending && delivered % 3 == 0;
        dut.interrupts_0_timer = timer_irq || (pending && delivered % 3 == 1);
        dut.interrupts_0_external = pending && delivered % 3 == 2;
        dut.axi_ar_ready = !rd_pending;
        dut.axi_r_valid = rd_pending;
        if (rd_pending) {{
{r_drive}
            dut.axi_r_bits_resp = 0;
            dut.axi_r_bits_id = rd_id;
            dut.axi_r_bits_last = (rd_beat == rd_len);
        }}
        dut.axi_aw_ready = !b_pending && !aw_got;
        dut.axi_w_ready = !b_pending && !w_got;
        dut.axi_b_valid = b_pending;
        dut.axi_b_bits_resp = 0;
        dut.axi_b_bits_id = b_id;

        dut.clock = 0;
        dut.eval();

        bool ar_fire = dut.axi_ar_valid && dut.axi_ar_ready;
        bool r_fire = dut.axi_r_valid && dut.axi_r_ready;
        bool aw_fire = dut.axi_aw_valid && dut.axi_aw_ready;
        bool w_fire = dut.axi_w_valid && dut.axi_w_ready;
        bool b_fire = dut.axi_b_valid && dut.axi_b_ready;
        uint64_t new_ar_addr = dut.axi_ar_bits_addr;
        uint32_t new_ar_id = dut.axi_ar_bits_id;
        uint32_t new_ar_len = dut.axi_ar_bits_len;
        uint64_t new_aw_addr = dut.axi_aw_bits_addr;
        uint32_t new_aw_id = dut.axi_aw_bits_id;
{w_sample}

        if (dut.tr_dmem_fire) {{
            pending_mem.push_back(MemTxn{{
                bool(dut.tr_dmem_write),
                uint64_t(dut.tr_dmem_addr),
                uint8_t(dut.tr_dmem_mask),
                uint64_t(dut.tr_dmem_data)
            }});
        }}
{chr(10).join(lane_snoop_lines)}

        std::vector<SlotRec> retired;
        if (dut.tr_valid) {{
            int cnt = int(dut.tr_count);
            for (int s = 0; s < cnt; s++) {{
{chr(10).join(slot_capture_lines)}
            }}
        }}

        dut.clock = 1;
        dut.eval();

        if (!retired.empty()) {{
            uint8_t post_vs = dut.tr_vec_vs;
            uint8_t post_fs = dut.tr_vec_fs;
            uint64_t post_vl = dut.tr_vec_vl;
            uint64_t post_vtype = dut.tr_vec_vtype;
            uint64_t post_vstart = dut.tr_vec_vstart;
            uint8_t post_vxrm = dut.tr_vec_vxrm;
            bool post_vxsat = dut.tr_vec_vxsat;
            uint8_t post_fflags = dut.tr_vec_fflags;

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
                if (irq_count && r.trap) {{
                    if (!pending) return 3;
                    delivered++;
                }} else if (delivered < irq_count && r.pc == loop_pc && assert_at == UINT64_MAX) {{
                    // Sweep the load, arithmetic, store and loop back edge.
                    assert_at = cyc + 1 + (delivered * 7) % 32;
                }}
                std::fprintf(
                    tf,
                    "{{\\"order\\":%llu,\\"pc\\":%llu,\\"insn\\":%u,\\"priv\\":%u,\\"trap\\":%s,\\"cause\\":%llu,\\"tval\\":%llu,"
                    "\\"rd\\":%u,\\"rd_write\\":%s,\\"rd_val\\":%llu,\\"fp_write\\":%s,\\"fp_val\\":%llu,\\"fp_flags\\":%u,"
                    "\\"vs\\":%u,\\"fs\\":%u,\\"vl\\":%llu,\\"vtype\\":%llu,\\"vstart\\":%llu,\\"vxrm\\":%u,\\"vxsat\\":%u,\\"fflags\\":%u,\\"vregs\\":{{",
                    (unsigned long long)r.order, (unsigned long long)r.pc, (unsigned)r.insn, (unsigned)r.priv,
                    r.trap ? "true" : "false", (unsigned long long)r.cause, (unsigned long long)r.tval,
                    (unsigned)r.rd, r.rd_write ? "true" : "false", (unsigned long long)r.val,
                    r.fp_write ? "true" : "false", (unsigned long long)r.fp_val, (unsigned)r.fp_flags,
                    (unsigned)post_vs, (unsigned)post_fs, (unsigned long long)post_vl,
                    (unsigned long long)post_vtype, (unsigned long long)post_vstart,
                    (unsigned)post_vxrm, (unsigned)post_vxsat, (unsigned)post_fflags
                );
                uint32_t op7 = r.insn & 0x7fu;
                uint32_t f3 = (r.insn >> 12) & 0x7u;
                bool vec_vrf_insn = (op7 == 0x57u && f3 != 7u && !r.trap) ||
                                    (op7 == 0x07u && (f3 == 0u || f3 >= 5u));
                if (idx == 0 && vec_vrf_insn && dirty_vregs) {{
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
                std::fputs("}},", tf);
                if (irq_count && r.trap) {{
                    std::fprintf(tf, "\\"irq_latency\\":%llu,", (unsigned long long)(cyc - assert_at));
                    assert_at = UINT64_MAX;
                }}
                std::fputs("\\"mem\\":[", tf);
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
            if (tohost_written && drain_after_tohost < 0) {{
                drain_after_tohost = 0;
            }}
        }}

        if (r_fire) {{
            if (rd_beat == rd_len) rd_pending = false;
            else rd_beat++;
        }}
        if (ar_fire) {{
            rd_pending = true;
            rd_addr = new_ar_addr;
            rd_id = new_ar_id;
            rd_len = new_ar_len;
            rd_beat = 0;
        }}
        if (b_fire) b_pending = false;
        if (aw_fire) {{ aw_got = true; wr_addr = new_aw_addr; wr_id = new_aw_id; wr_beat = 0; }}
{w_capture}
        if (aw_got && w_got) {{
{w_apply}
            w_got = false;
            if (wr_last) {{
                aw_got = false;
                b_pending = true;
                b_id = wr_id;
            }} else {{
                wr_beat++;
            }}
        }}
        if (drain_after_tohost >= 0) {{
            break;
        }}
    }}

    std::fclose(tf);
    std::printf("TOHOST=%llu WRITTEN=%d\\n", (unsigned long long)tohost_val, tohost_written ? 1 : 0);
    return (tohost_written && tohost_val == 1) ? 0 : 1;
}}
"""
    out_cpp.write_text(cpp)


def compile_dut_sim(
    rtl_dir: Path,
    build_dir: Path,
    build_jobs: int = 4,
) -> tuple[Path, dict[str, Any]]:
    build_dir.mkdir(parents=True, exist_ok=True)
    dv_files, dv_inc = rtl_dv_sources(rtl_dir)
    sv_files = [
        (rtl_dir / name).resolve()
        for name in (rtl_dir / "filelist.f").read_text().splitlines()
        if name.strip() and not name.startswith("ref_")
    ] + dv_files
    with tempfile.TemporaryDirectory() as temp:
        bench = Path(temp)
        wrapper_sv = bench / "dut_diff_top.sv"
        harness_cpp = bench / "diff_harness.cpp"
        meta = generate_sv_wrapper(rtl_dir, wrapper_sv)
        generate_cpp_harness(meta, harness_cpp)
        extra_flags: list[str] = []
        extra_files: list[Path] = []
        if meta["lanes"] > 1:
            vlt = bench / "hier_lanes.sv"
            vlt.write_text(
                '`verilator_config\n'
                'hier_block -module "DitDahA1VectorInt"\n'
                'hier_block -module "DitDahA1VectorFp"\n'
            )
            extra_flags.append("--hierarchical")
            extra_files.append(vlt)
        command = [
            "verilator", "--cc", "--exe", "--build", "-j", str(build_jobs), "-Wno-fatal",
            *extra_flags,
            "--output-split", "20000",
            "-MAKEFLAGS", "OPT_FAST=-O1 OPT_SLOW=-O0 OPT_GLOBAL=-O1",
            f"-I{rtl_dir.resolve()}", *dv_inc,
            "--top-module", "DitDahA1DiffTop",
            "--Mdir", build_dir / "obj",
            *extra_files,
            *sv_files,
            wrapper_sv,
            harness_cpp,
        ]
        binary = compile_sim(command, rtl_dir, bench, build_dir)
    return binary, meta


def run_dut_trace(
    sim_bin: Path,
    bin_path: Path,
    trace_path: Path,
    max_cycles: int = 300000,
    timer_period: int = 0,
) -> list[dict[str, Any]]:
    cmd = [str(sim_bin), str(bin_path), str(max_cycles), str(trace_path)]
    if timer_period > 0:
        cmd.append(str(timer_period))
    res = run_cmd(cmd, timeout=180)
    assert "TOHOST=1 WRITTEN=1" in res.stdout, f"DUT did not pass tohost: {res.stdout}"
    records = [json.loads(line) for line in trace_path.read_text().splitlines() if line.strip()]
    return records


def run_spike_trace(elf_path: Path, vlen: int, log_path: Path) -> list[dict[str, Any]]:
    spike = find_tool("spike", "SPIKE", "/nix/store/*-spike-*/bin/spike")
    isa = f"rv64imafdv_zba_zbb_zbs_zicond_zvl{vlen}b_zvfhmin_zvbb_zvkt"
    run_cmd(
        [
            spike,
            f"--isa={isa}",
            f"--pc=0x{RAM_BASE:x}",
            f"-m0x{RAM_BASE:x}:0x{RAM_SIZE:x}",
            "-l",
            "--log-commits",
            f"--log={log_path}",
            str(elf_path),
        ],
        timeout=120,
    )
    return parse_spike_log(log_path, vlen)


def parse_spike_log(log_path: Path, vlen: int) -> list[dict[str, Any]]:
    vlenb = vlen // 8
    commit_re = re.compile(
        r"^core\s+\d+:\s+(\d+)\s+0x([0-9a-fA-F]+)\s+\(0x([0-9a-fA-F]+)\)(.*)$"
    )
    exc_re = re.compile(r"^core\s+\d+:\s+exception\s+(interrupt #\d+|\w+),\s+epc\s+0x([0-9a-fA-F]+)")
    def _parse_spike_cause(tok: str) -> int:
        if tok.startswith("interrupt #"):
            return (1 << 63) | int(tok.split("#", 1)[1])
        return SPIKE_CAUSE_MAP[tok]
    tval_re = re.compile(r"^core\s+\d+:\s+tval\s+0x([0-9a-fA-F]+)")

    events: list[dict[str, Any]] = []
    # Track running architectural CSRs
    state = {
        "vl": 0,
        "vtype": 1 << 63,
        "vstart": 0,
        "vxrm": 0,
        "vxsat": 0,
        "fflags": 0,
        "vs": 0,
        "fs": 0,
    }
    lines = log_path.read_text().splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        m = commit_re.match(line)
        if m:
            priv = int(m.group(1))
            pc = int(m.group(2), 16)
            insn = int(m.group(3), 16)
            rest = m.group(4).strip()
            i += 1
            if pc < RAM_BASE:
                continue
            rec: dict[str, Any] = {
                "pc": pc,
                "insn": insn,
                "priv": priv,
                "trap": False,
                "cause": 0,
                "tval": 0,
                "rd": 0,
                "rd_write": False,
                "rd_val": 0,
                "fp_write": False,
                "fp_val": 0,
                "vregs": {},
                "mem": [],
            }
            tokens = rest.split()
            j = 0
            while j < len(tokens):
                tok = tokens[j]
                if tok.startswith("e") and tok[1:].isdigit():
                    j += 1
                elif tok.startswith("m") and (tok[1:].isdigit() or tok.startswith("mf")):
                    j += 1
                elif tok.startswith("l") and tok[1:].isdigit():
                    j += 1
                elif tok.startswith("x") and tok[1:].isdigit() and j + 1 < len(tokens):
                    rec["rd"] = int(tok[1:])
                    rec["rd_write"] = True
                    rec["rd_val"] = int(tokens[j + 1], 16)
                    j += 2
                elif tok.startswith("f") and tok[1:].isdigit() and j + 1 < len(tokens):
                    rec["rd"] = int(tok[1:])
                    rec["fp_write"] = True
                    rec["fp_val"] = int(tokens[j + 1], 16)
                    j += 2
                elif tok.startswith("v") and tok[1:].isdigit() and j + 1 < len(tokens):
                    vhex = tokens[j + 1].lower().removeprefix("0x").zfill(vlenb * 2)
                    rec["vregs"][tok] = vhex
                    j += 2
                elif tok == "mem" and j + 1 < len(tokens):
                    addr = int(tokens[j + 1], 16)
                    if j + 2 < len(tokens) and tokens[j + 2].startswith("0x"):
                        val = int(tokens[j + 2], 16)
                        rec["mem"].append({"w": True, "a": addr, "d": val})
                        j += 3
                    else:
                        rec["mem"].append({"w": False, "a": addr, "d": 0})
                        j += 2
                elif tok.startswith("c") and "_" in tok and j + 1 < len(tokens):
                    val = int(tokens[j + 1], 16)
                    cname = tok.split("_", 1)[1]
                    if cname == "vl":
                        state["vl"] = val
                    elif cname == "vtype":
                        state["vtype"] = val
                    elif cname == "vstart":
                        state["vstart"] = val
                    elif cname == "vxrm":
                        state["vxrm"] = val & 3
                    elif cname == "vxsat":
                        state["vxsat"] = val & 1
                    elif cname == "vcsr":
                        state["vxsat"] = val & 1
                        state["vxrm"] = (val >> 1) & 3
                    elif cname == "fflags":
                        state["fflags"] = val & 0x1F
                    elif cname == "fcsr":
                        state["fflags"] = val & 0x1F
                    elif cname in ("mstatus", "sstatus"):
                        state["vs"] = (val >> 9) & 3
                        state["fs"] = (val >> 13) & 3
                    j += 2
                else:
                    j += 1

            # Check if an exception immediately follows for this same PC (partial-completion vector fault)
            if i < len(lines):
                em = exc_re.match(lines[i])
                if em and int(em.group(2), 16) == pc:
                    rec["trap"] = True
                    rec["cause"] = _parse_spike_cause(em.group(1))
                    i += 1
                    if i < len(lines):
                        tm = tval_re.match(lines[i])
                        if tm:
                            rec["tval"] = int(tm.group(1), 16)
                            i += 1

            rec.update(state)
            events.append(rec)
            if any(mt["w"] and mt["a"] == TOHOST_ADDR for mt in rec["mem"]):
                break
            continue

        em = exc_re.match(line)
        if em:
            cause = _parse_spike_cause(em.group(1))
            epc = int(em.group(2), 16)
            tval = 0
            i += 1
            if i < len(lines):
                tm = tval_re.match(lines[i])
                if tm:
                    tval = int(tm.group(1), 16)
                    i += 1
            if epc >= RAM_BASE:
                rec = {
                    "pc": epc,
                    "insn": tval if cause == 2 else 0,
                    "priv": 0,
                    "trap": True,
                    "cause": cause,
                    "tval": tval,
                    "rd": 0,
                    "rd_write": False,
                    "rd_val": 0,
                    "fp_write": False,
                    "fp_val": 0,
                    "vregs": {},
                    "mem": [],
                }
                rec.update(state)
                events.append(rec)
            continue

        i += 1

    return events


def run_sail_check(
    elf_path: Path,
    vlen: int,
    work_dir: Path,
    expected_final_vrf: dict[str, str] | None = None,
    extra_cfg: dict[str, Any] | None = None,
) -> None:
    work_dir.mkdir(parents=True, exist_ok=True)
    sail = find_tool("sail_riscv_sim", "SAIL_RISCV_SIM", "/nix/store/*-sail-riscv-*/bin/sail_riscv_sim")
    vlen_exp = int(math.log2(vlen))
    vlenb = vlen // 8
    cfg: dict[str, Any] = {
        "extensions": {
            "V": {"support_level": "Full", "vlen_exp": vlen_exp, "elen_exp": 6},
            "Zvfhmin": {"supported": True},
            "Zvbb": {"supported": True},
            "Zvkt": {"supported": True},
        }
    }
    if extra_cfg:
        cfg.update(extra_cfg)
    cfg_path = work_dir / f"sail_vlen_{vlen}.json"
    trace_path = work_dir / f"sail_vlen_{vlen}.trace"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    run_cmd(
        [
            sail,
            "--config-override",
            str(cfg_path),
            "--trace-vreg",
            "--trace-exception",
            "--trace-output",
            str(trace_path),
            str(elf_path),
        ],
        timeout=120,
    )
    if expected_final_vrf is not None:
        sail_vrf = {f"v{r}": "00" * vlenb for r in range(32)}
        vreg_re = re.compile(r"^(v\d+)\s*<-\s*0x([0-9a-fA-F]+)$")
        vreg_hits = 0
        for line in trace_path.read_text().splitlines():
            m = vreg_re.match(line.strip())
            if m:
                sail_vrf[m.group(1)] = m.group(2).lower().zfill(vlenb * 2)
                vreg_hits += 1
        assert vreg_hits > 0, f"Sail 0.12 produced zero VRF updates on VLEN={vlen}"
        for vr, expected_hex in expected_final_vrf.items():
            if sail_vrf[vr] != expected_hex:
                raise AssertionError(
                    f"Sail 0.12 vs DUT/Spike final VRF mismatch on {vr}:\n"
                    f"  SAIL={sail_vrf[vr]}\n  DUT ={expected_hex}"
                )


def is_vector_mem_insn(insn: int) -> bool:
    op = insn & 0x7F
    f3 = (insn >> 12) & 7
    return op in (0x07, 0x27) and f3 in (0, 5, 6, 7)


def compare_traces(
    dut_events: list[dict[str, Any]],
    ref_events: list[dict[str, Any]],
    vlen: int,
    agnostic_policy: str = "undisturbed",
) -> dict[str, Any]:
    """Compare DUT commit trace against Spike reference trace field-by-field."""
    vlenb = vlen // 8
    if len(dut_events) != len(ref_events):
        min_n = min(len(dut_events), len(ref_events))
        first_div = None
        for idx in range(min_n):
            if dut_events[idx]["pc"] != ref_events[idx]["pc"] or dut_events[idx]["trap"] != ref_events[idx]["trap"]:
                first_div = (idx, dut_events[idx]["pc"], ref_events[idx]["pc"])
                break
        raise AssertionError(
            f"Trace length mismatch: DUT={len(dut_events)} vs REF={len(ref_events)} (first_div={first_div})"
        )

    dut_vrf = {f"v{r}": "00" * vlenb for r in range(32)}
    ref_vrf = {f"v{r}": "00" * vlenb for r in range(32)}
    vec_insns = 0
    vec_mem_txns_checked = 0

    for idx, (d, r) in enumerate(zip(dut_events, ref_events)):
        ctx = f"step={idx} pc=0x{d['pc']:08x} insn=0x{d['insn']:08x}"
        if d["pc"] != r["pc"]:
            raise AssertionError(f"[{ctx}] PC mismatch: DUT=0x{d['pc']:x} REF=0x{r['pc']:x}")
        if d["trap"] != r["trap"]:
            raise AssertionError(f"[{ctx}] trap mismatch: DUT={d['trap']} REF={r['trap']}")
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

        # Always compare all architectural vector CSRs + fflags
        for field in ("vl", "vtype", "vstart", "vxrm", "vxsat", "fflags"):
            if d[field] != r[field]:
                raise AssertionError(f"[{ctx}] CSR {field} mismatch: DUT=0x{d[field]:x} REF=0x{r[field]:x}")

        # Verify VS dirty transition whenever VRF changed
        if d["vregs"] and d["vs"] != 3:
            raise AssertionError(f"[{ctx}] VRF updated without mstatus.VS == Dirty (got {d['vs']})")

        # Compare VRF writes (canonical hex, MSB first)
        all_vregs = sorted(set(d["vregs"].keys()) | set(r["vregs"].keys()))
        if all_vregs:
            vec_insns += 1
        for vr in all_vregs:
            prev_bytes = bytes.fromhex(dut_vrf[vr])
            dut_hex = d["vregs"].get(vr, dut_vrf[vr])
            ref_hex = r["vregs"].get(vr, ref_vrf[vr])
            dut_bytes = bytes.fromhex(dut_hex)
            ref_bytes = bytes.fromhex(ref_hex)
            if dut_bytes != ref_bytes:
                # Check if difference is strictly legal agnostic policy under vta/vma
                vtype = r["vtype"]
                vta = (vtype >> 6) & 1
                vma = (vtype >> 7) & 1
                if agnostic_policy == "ones" and (vta or vma):
                    legal = all(
                        db == rb or db == 0xFF
                        for db, rb in zip(dut_bytes, ref_bytes)
                    )
                else:
                    legal = False
                if not legal:
                    raise AssertionError(
                        f"[{ctx}] VRF {vr} mismatch:\n  DUT={dut_hex}\n  REF={ref_hex}\n  PRV={prev_bytes.hex()}"
                    )
            dut_vrf[vr] = dut_hex
            ref_vrf[vr] = ref_hex

        # On vector memory instructions, verify exact bus transaction parity (catches masked leaks & duplicate stores)
        if is_vector_mem_insn(d["insn"]):
            dmem = d["mem"]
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
                    # MemoryPort store data is LSB-aligned with byte-enable mask in low bits
                    mask_bits = bin(dt["m"]).count("1") * 8
                    val_mask = (1 << mask_bits) - 1
                    dut_store_val = dt["d"] & val_mask
                    if dut_store_val != (rt["d"] & val_mask):
                        raise AssertionError(
                            f"[{ctx}] Vector store[{mi}] data mismatch at 0x{dt['a']:x}: "
                            f"DUT=0x{dut_store_val:x} REF=0x{rt['d'] & val_mask:x}"
                        )
            vec_mem_txns_checked += len(dmem)

    return {
        "commits": len(dut_events),
        "vreg_updates": vec_insns,
        "vec_mem_txns": vec_mem_txns_checked,
        "final_vrf": dut_vrf,
    }


def run_negative_controls(dut_events: list[dict[str, Any]], ref_events: list[dict[str, Any]], vlen: int) -> None:
    """Prove the differential checker rejects all 6 required defect classes."""
    # Find real vector commit, resumed vector store, masked-off vector load, and page-fault events
    vreg_idx = next(i for i, e in enumerate(dut_events) if e["vregs"] and not e["trap"])
    trap_idx = next(i for i, e in enumerate(dut_events) if e["trap"] and e["cause"] == 15)
    vstore_resumed_idx = next(
        i for i, e in enumerate(dut_events)
        if i > trap_idx and is_vector_mem_insn(e["insn"]) and any(m["w"] for m in e["mem"])
    )
    masked_load_idx = next(
        i for i, e in enumerate(dut_events)
        if i > vstore_resumed_idx and is_vector_mem_insn(e["insn"]) and ((e["insn"] >> 25) & 1) == 0 and not e["trap"]
    )

    mutations: list[tuple[str, Any]] = []

    # 1. VRF 1-bit flip
    m1 = copy.deepcopy(dut_events)
    vr = next(iter(m1[vreg_idx]["vregs"]))
    bs = bytearray.fromhex(m1[vreg_idx]["vregs"][vr])
    bs[-1] ^= 0x01
    m1[vreg_idx]["vregs"][vr] = bs.hex()
    mutations.append(("neg_vrf_bit_flip", m1))

    # 2. vstart not cleared after resume
    m2 = copy.deepcopy(dut_events)
    m2[vstore_resumed_idx]["vstart"] = 4
    mutations.append(("neg_vstart_not_cleared", m2))

    # 3. Masked-off element leaks a Page-2 read transaction
    m3 = copy.deepcopy(dut_events)
    m3[masked_load_idx]["mem"].append({"w": False, "a": 0x80005000, "m": 0x0F, "d": 0})
    mutations.append(("neg_masked_mem_leak", m3))

    # 4. Resumed vector store duplicates a Page-1 store
    m4 = copy.deepcopy(dut_events)
    m4[vstore_resumed_idx]["mem"].insert(0, {"w": True, "a": 0x80004FF0, "m": 0x0F, "d": 0x102})
    mutations.append(("neg_duplicate_page1_store", m4))

    # 5. Wrong trap cause on Page-2 store fault
    m5 = copy.deepcopy(dut_events)
    m5[trap_idx]["cause"] = 13
    mutations.append(("neg_wrong_trap_cause", m5))

    # 6. Spurious vxsat / fflags mutation
    m6 = copy.deepcopy(dut_events)
    m6[vreg_idx]["vxsat"] = 1
    mutations.append(("neg_spurious_vxsat", m6))

    for name, mutated in mutations:
        try:
            compare_traces(mutated, ref_events, vlen)
        except AssertionError as exc:
            print(f"  [NEG PASS] {name} rejected: {str(exc).splitlines()[0]}")
        else:
            raise RuntimeError(f"Negative control {name} was NOT rejected by compare_traces!")


def build_trace_rtl(
    rtl_root: Path,
    base_config: Path,
    profiles: list[tuple[str, int, int, int]],
    jobs: int | None = None,
) -> dict[str, float]:
    rtl_root.mkdir(parents=True, exist_ok=True)
    base = json.loads(base_config.read_text())
    base = base.get("parameters", base)

    def _build_one(spec: tuple[str, int, int, int]) -> tuple[str, float]:
        name, vlen, dlen, mem_bits = spec
        t0 = monotonic()
        cfg = copy.deepcopy(base)
        cfg.update(
            hartCount=1,
            axiDataBits=64,
            pmpEntries=16,
            enableUserMode=True,
            enableSupervisorMode=True,
            enableInterrupts=True,
            virtualAddressBits=39,
            floatingPointBits=64,
            enableVector=True,
            vectorVlen=vlen,
            vectorDlen=dlen,
            vectorMemBits=mem_bits,
            vectorQueueEntries=8,
            enableZvfhmin=True,
            enableZvbb=True,
            iCacheBytes=0,
            dCacheBytes=0,
            l2CacheBytes=0,
        )
        cfg_path = rtl_root / f"cfg_{name}.json"
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        out_dir = rtl_root / f"rtl_{name}"
        run_cmd(
            ["build-ditdah-a1", "--trace", "--config", str(cfg_path), "--output", str(out_dir)],
            timeout=300,
        )
        return name, round(monotonic() - t0, 3)

    if len(profiles) <= 1:
        return dict(_build_one(p) for p in profiles)
    workers = min(resolve_jobs(jobs), len(profiles))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        return dict(pool.map(_build_one, profiles))


def verify_asm_case(
    name: str,
    asm_source: str,
    rtl_dir: Path,
    work_dir: Path,
    run_sail: bool = True,
    run_negatives: bool = False,
    build_jobs: int = 4,
) -> dict[str, Any]:
    t_case = monotonic()
    timing: dict[str, float] = {}

    t0 = monotonic()
    sim_bin, meta = compile_dut_sim(rtl_dir, work_dir / "sim", build_jobs=build_jobs)
    timing["compile"] = round(monotonic() - t0, 3)

    vlen = meta["vlen"]
    asm_expanded = asm_source.replace("EXPECTED_VLENB", str(vlen // 8))

    t0 = monotonic()
    elf_path, bin_path = assemble_elf(asm_expanded, work_dir / "elf", name=name)
    timing["assemble"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    dut_events = run_dut_trace(sim_bin, bin_path, work_dir / f"{name}_dut.jsonl")
    timing["sim"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    ref_events = run_spike_trace(elf_path, vlen, work_dir / f"{name}_spike.log")
    timing["spike"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    stats = compare_traces(dut_events, ref_events, vlen)
    timing["diff_check"] = round(monotonic() - t0, 3)

    if run_sail:
        t0 = monotonic()
        run_sail_check(elf_path, vlen, work_dir / "sail", expected_final_vrf=stats["final_vrf"])
        timing["sail"] = round(monotonic() - t0, 3)

    if run_negatives:
        t0 = monotonic()
        run_negative_controls(dut_events, ref_events, vlen)
        timing["negatives"] = round(monotonic() - t0, 3)

    sec = round(monotonic() - t_case, 3)
    stats["seconds"] = sec
    stats["timing"] = timing
    print(
        f"[DIFF PASS] {name} VLEN={vlen}/DLEN={meta['dlen']}: "
        f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
        f"vec_mem_txns={stats['vec_mem_txns']} (Spike+{'Sail' if run_sail else 'no-Sail'}, {sec:.2f}s)"
    )
    return stats


IRQ_LOOP_ASM = r"""
.option norvc
.section .text.init
.globl _start, loop, handler, output, samples
_start:
    la t0, handler
    csrw mtvec, t0
    li t0, (1 << 9)
    csrs mstatus, t0
    vsetivli zero, 2, e64, m1, tu, mu
    vmv.v.i v1, 0
    vmv.v.i v2, 0
    la a0, input
    la a1, output
    la a2, samples
    li a3, 512
    li t0, (1 << 3) | (1 << 7) | (1 << 11)
    csrw mie, t0
    csrsi mstatus, 8
loop:
    vsetivli zero, 2, e64, m1, tu, mu
    vle64.v v1, (a0)
    vadd.vi v2, v1, 3
    vse64.v v2, (a1)
    addi a0, a0, 16
    addi a1, a1, 16
    addi a3, a3, -1
    bnez a3, loop
    csrci mstatus, 8
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
1:  j 1b
handler:
    csrr t2, mepc
    csrr t3, vstart
    vse64.v v1, (a2)
    addi a2, a2, 16
    vse64.v v2, (a2)
    addi a2, a2, 16
    mret

.section .data
.balign 64
input:
    .set i, 1
    .rept 512
    .dword i, 4096 + i
    .set i, i + 1
    .endr
output:
    .zero 8192
samples:
    .zero 4096
"""


def verify_irq_loop(base_config: Path, work: Path, build_jobs: int) -> None:
    """Hold each interrupt until taken and sample real VRF contents in the handler."""
    work.mkdir(parents=True, exist_ok=True)
    base = json.loads(base_config.read_text())
    cfg = base.get("parameters", base)
    cfg.update(localInterruptBase=None, issueWidth=3, iCacheBytes=8192,
               enableBranchPrediction=True, branchPredictorEntries=16,
               enableVector=True, vectorVlen=128, vectorDlen=128, vectorMemBits=64,
               vectorQueueEntries=8, floatingPointBits=64, enableInterrupts=True)
    config = work / "config.json"
    config.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl = work / "rtl"
    run_cmd(["build-ditdah-a1", "--trace", "--config", str(config), "--output", str(rtl)], timeout=300)
    sim, _ = compile_dut_sim(rtl, work / "sim", build_jobs)
    elf, image = assemble_elf(IRQ_LOOP_ASM, work, "irq_loop")
    with elf.open("rb") as f:
        symbols = ELFFile(f).get_section_by_name(".symtab")
        loop, handler, output, samples = [
            symbols.get_symbol_by_name(name)[0]["st_value"]
            for name in ("loop", "handler", "output", "samples")
        ]
    trace = work / "irq_loop.jsonl"
    count = 96
    run_cmd([str(sim), str(image), "200000", str(trace), "0", str(loop), str(count)])
    events = [json.loads(line) for line in trace.read_text().splitlines()]
    latencies = []
    # Predict the next unretired PC independently, including each loop back edge.
    steps = 0
    v1 = v2 = (0, 0)
    expected = []
    for idx, event in enumerate(events):
        pc = event["pc"]
        if event["trap"]:
            cause = (3, 7, 11)[len(latencies) % 3]
            assert event["cause"] == (1 << 63) | cause, event
            assert event["vl"] == 2 and event["vtype"] == 0x18 and event["vs"] == 3, event
            assert event["vstart"] == event["vxsat"] == 0, event
            assert 0 < steps < 512 * 8 and pc == loop + 4 * (steps % 8), (steps, event)
            service = events[idx + 1:idx + 8]
            assert [e["pc"] for e in service] == list(range(handler, handler + 28, 4)), service
            assert service[0]["rd_val"] == pc and service[1]["rd_val"] == 0, service
            assert events[idx + 8]["pc"] == pc, (pc, events[idx + 8])
            # Maximum on this deterministic RAM model with the original queue.
            assert event["irq_latency"] <= 164, event
            addr = samples + 32 * len(latencies)
            expected.extend((addr + i * 8, word) for i, word in enumerate(v1 + v2))
            latencies.append(event["irq_latency"])
        elif loop <= pc < loop + 32:
            iteration, op = divmod(steps, 8)
            assert pc == loop + 4 * op, (steps, event)
            if op == 1:
                v1 = (iteration + 1, iteration + 4097)
            elif op == 2:
                v2 = tuple(word + 3 for word in v1)
            elif op == 3:
                addr = output + iteration * 16
                expected.extend((addr + i * 8, word) for i, word in enumerate(v2))
            steps += 1
    assert steps == 512 * 8 and len(latencies) == count, (steps, latencies)
    writes = [(t["a"], t["m"], t["d"]) for e in events for t in e["mem"]
              if t["w"] and t["a"] != TOHOST_ADDR]
    assert len(writes) == len(expected), (len(writes), len(expected))
    for index, (actual, (addr, value)) in enumerate(zip(writes, expected)):
        assert actual == (addr, 0xff, value), (index, actual, addr, value)
    result = {"interrupts": count, "cycles": latencies, "max_cycles": max(latencies),
              "checked_store_beats": len(writes)}
    (work / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"IRQ_LOOP_PASS interrupts={count} max_latency={max(latencies)} stores={len(writes)}")


def main() -> None:
    t_total = monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-diff"))
    parser.add_argument("--rtl-root", type=Path, default=None)
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--skip-sail", action="store_true")
    parser.add_argument("--jobs", type=int, default=None)
    parser.add_argument("--irq-loop", action="store_true")
    args = parser.parse_args()
    if args.irq_loop:
        verify_irq_loop(args.base_config, args.output, resolve_jobs(args.jobs))
        return

    workers = resolve_jobs(args.jobs)
    build_jobs = min(4, workers)

    profiles = [
        ("128_64", 128, 64, 64),
        ("512_512", 512, 512, 256),
    ]
    rtl_root = args.rtl_root
    rtl_timing: dict[str, float] = {}
    if rtl_root is None:
        rtl_root = args.output / "rtl"
        rtl_timing = build_trace_rtl(rtl_root, args.base_config, profiles, jobs=workers)

    # Compile simulators sequentially with canonical build_jobs to populate shared cache,
    # then run skeleton simulations + Spike/Sail + negatives in parallel.
    compiled: dict[str, tuple[Path, dict[str, Any], float]] = {}
    for name, _, _, _ in profiles:
        t0 = monotonic()
        sim_bin, meta = compile_dut_sim(rtl_root / f"rtl_{name}", args.output / f"run_{name}" / "sim", build_jobs=build_jobs)
        compiled[name] = (sim_bin, meta, round(monotonic() - t0, 3))

    def _run_skeleton(idx: int, name: str) -> dict[str, Any]:
        sim_bin, meta, compile_sec = compiled[name]
        vlen = meta["vlen"]
        work_dir = args.output / f"run_{name}"
        case_name = f"skeleton_{name}"
        timing: dict[str, float] = {"rtl_gen": rtl_timing.get(name, 0.0), "compile": compile_sec}
        t_exec = monotonic()

        t0 = monotonic()
        asm_expanded = SKELETON_DIFF_ASM.replace("EXPECTED_VLENB", str(vlen // 8))
        elf_path, bin_path = assemble_elf(asm_expanded, work_dir / "elf", name=case_name)
        timing["assemble"] = round(monotonic() - t0, 3)

        t0 = monotonic()
        dut_events = run_dut_trace(sim_bin, bin_path, work_dir / f"{case_name}_dut.jsonl")
        timing["sim"] = round(monotonic() - t0, 3)

        t0 = monotonic()
        ref_events = run_spike_trace(elf_path, vlen, work_dir / f"{case_name}_spike.log")
        timing["spike"] = round(monotonic() - t0, 3)

        t0 = monotonic()
        stats = compare_traces(dut_events, ref_events, vlen)
        timing["diff_check"] = round(monotonic() - t0, 3)

        if not args.skip_sail:
            t0 = monotonic()
            run_sail_check(elf_path, vlen, work_dir / "sail", expected_final_vrf=stats["final_vrf"])
            timing["sail"] = round(monotonic() - t0, 3)

        if idx == 1:
            t0 = monotonic()
            run_negative_controls(dut_events, ref_events, vlen)
            timing["negatives"] = round(monotonic() - t0, 3)

        exec_sec = round(monotonic() - t_exec, 3)
        print(
            f"[DIFF PASS] {case_name} VLEN={vlen}/DLEN={meta['dlen']}: "
            f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
            f"vec_mem_txns={stats['vec_mem_txns']} (Spike+{'Sail' if not args.skip_sail else 'no-Sail'}, {exec_sec:.2f}s)"
        )
        return {
            "profile": name,
            "vlen": vlen,
            "dlen": meta["dlen"],
            "commits": stats["commits"],
            "vreg_updates": stats["vreg_updates"],
            "vec_mem_txns": stats["vec_mem_txns"],
            "seconds": round(rtl_timing.get(name, 0.0) + compile_sec + exec_sec, 3),
            "timing": timing,
        }

    with ThreadPoolExecutor(max_workers=min(workers, len(profiles))) as pool:
        futs = [pool.submit(_run_skeleton, idx, name) for idx, (name, _, _, _) in enumerate(profiles)]
        profile_summaries = [f.result() for f in futs]

    args.output.mkdir(parents=True, exist_ok=True)
    summary = {
        "total_seconds": round(monotonic() - t_total, 3),
        "profiles": profile_summaries,
    }
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ALL_VECTOR_DIFF_TESTS_PASS")


if __name__ == "__main__":
    main()
