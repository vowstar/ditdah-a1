# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Automated RVV 1.0 VectorLsu verification suite covering all 58 base / 310 mnemonics."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from time import monotonic
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from dag_runner import worker_limit  # noqa: E402
from simulator_cache import compile_sim, rtl_dv_sources  # noqa: E402
import vector_diff as vd  # noqa: E402


def _resolve_jobs(requested: int | None) -> int:
    if requested is not None:
        if requested < 1:
            raise ValueError("--jobs must be positive")
        return requested
    env_slots = os.environ.get("DITDAH_PARALLEL_SLOTS")
    if env_slots:
        return max(1, int(env_slots))
    return worker_limit(min(6, os.cpu_count() or 1), 2)


def _compile_diff_sim(rtl_dir: Path, build_dir: Path, build_jobs: int) -> tuple[Path, dict[str, Any]]:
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
        meta = vd.generate_sv_wrapper(rtl_dir, wrapper_sv)
        vd.generate_cpp_harness(meta, harness_cpp)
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

EEWS = (8, 16, 32, 64)
SEG_NFS = (2, 3, 4, 5, 6, 7, 8)
WHOLE_NRS = (1, 2, 4, 8)


def expected_lsu_inventory() -> tuple[set[str], set[str]]:
    """Return exact (58 base opcodes, 310 total mnemonics including nf=2..8 segments)."""
    base: set[str] = set()
    mnemonics: set[str] = set()

    for eew in EEWS:
        for prefix in ("vle", "vse", "vlse", "vsse"):
            op = f"{prefix}{eew}.v"
            base.add(op)
            mnemonics.add(op)
        for prefix in ("vluxei", "vsuxei", "vloxei", "vsoxei"):
            op = f"{prefix}{eew}.v"
            base.add(op)
            mnemonics.add(op)
        fof = f"vle{eew}ff.v"
        base.add(fof)
        mnemonics.add(fof)

        for nf in SEG_NFS:
            for sp in ("vlseg", "vsseg", "vlsseg", "vssseg"):
                mnemonics.add(f"{sp}{nf}e{eew}.v")
            for ip in ("vluxseg", "vsuxseg", "vloxseg", "vsoxseg"):
                mnemonics.add(f"{ip}{nf}ei{eew}.v")
            mnemonics.add(f"vlseg{nf}e{eew}ff.v")

    for mop in ("vlm.v", "vsm.v"):
        base.add(mop)
        mnemonics.add(mop)

    for nr in WHOLE_NRS:
        for eew in EEWS:
            op = f"vl{nr}re{eew}.v"
            base.add(op)
            mnemonics.add(op)
        sop = f"vs{nr}r.v"
        base.add(sop)
        mnemonics.add(sop)

    assert len(base) == 58, f"Expected 58 base opcodes, got {len(base)}"
    assert len(mnemonics) == 310, f"Expected 310 mnemonics, got {len(mnemonics)}"
    return base, mnemonics


def extract_mnemonics(asm_texts: list[str]) -> set[str]:
    """Extract all RVV load/store mnemonics emitted across the generated assembly suite."""
    pat = re.compile(r"^\s*(v[ls][a-z0-9]+\.v)\b")
    found: set[str] = set()
    for text in asm_texts:
        for line in text.splitlines():
            m = pat.match(line)
            if m:
                found.add(m.group(1))
    return found


def _prologue(trap_handler_label: str = "trap_handler") -> str:
    return f"""
.section .text.init
.globl _start
_start:
    la t0, {trap_handler_label}
    csrw mtvec, t0
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0

    # Fill deterministic 3 KiB pattern at 0x80010000..0x80010bff
    li a0, 0x80010000
    li t0, 0
    li t1, 768
1:
    slli t2, t0, 2
    add t3, a0, t2
    li t4, 0x10203000
    add t4, t4, t0
    sw t4, 0(t3)
    addi t0, t0, 1
    blt t0, t1, 1b

    # Prepare mask bytes at 0x80003000: alternating + edge pattern (0x5a, 0xa5, 0x3c, 0xc3)
    li a4, 0x80003000
    li t0, 0xc33ca55a
    sw t0, 0(a4)
    li t0, 0x0f55aa33
    sw t0, 4(a4)
    vsetivli t0, 8, e8, m1, ta, ma
    vle8.v v0, (a4)
"""


def _epilogue() -> str:
    return """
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
    mv s0, t5
    csrr t6, mtval
    mv s1, t6
    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4
    mret
"""


def build_unit_strided_mask_whole_asm() -> str:
    """Cover unit-stride (8+56), strided (8+56), mask (2), and whole-register (20) = 150 mnemonics."""
    lines: list[str] = [_prologue()]
    lines.append("""
    li s2, 0x80010000   # source buffer (8 KiB)
    li s3, 0x80014000   # scratch store buffer (8 KiB)
    li s4, 0x80010800   # midpoint for negative strides
""")

    # 1. Unit-stride base (8) across EEW, LMUL, masked/unmasked, tu/mu, vl=0, non-zero vstart
    for eew in EEWS:
        lines.append(f"""
    # Unit-stride base e{eew}: m1, m2, masked, tu/mu, vl=0, vstart=2
    vsetivli t0, 0, e{eew}, m1, ta, ma
    vle{eew}.v v2, (s2)
    vse{eew}.v v2, (s3)
    vsetivli t0, 4, e{eew}, m2, ta, ma
    vle{eew}.v v2, (s2)
    vse{eew}.v v2, (s3)
    vsetivli t0, 3, e{eew}, m1, tu, mu
    vle{eew}.v v4, (s2), v0.t
    vse{eew}.v v4, (s3), v0.t
    li t1, 1
    csrw vstart, t1
    vle{eew}.v v4, (s2)
    li t1, 1
    csrw vstart, t1
    vse{eew}.v v4, (s3)
""")

    # 2. All 56 unit-stride segment mnemonics (nf=2..8 x e8/16/32/64) + EMUL=2/4 segments
    for eew in EEWS:
        lines.append(f"    vsetivli t0, 2, e{eew}, m1, tu, mu")
        for nf in SEG_NFS:
            lines.append(f"    vlseg{nf}e{eew}.v v8, (s2)")
            lines.append(f"    vsseg{nf}e{eew}.v v8, (s3)")
        # Masked segment + EMUL=2 (nf=2,4) + EMUL=4 (nf=2)
        lines.append(f"    vlseg2e{eew}.v v8, (s2), v0.t")
        lines.append(f"    vsseg2e{eew}.v v8, (s3), v0.t")
        lines.append(f"    vsetivli t0, 4, e{eew}, m2, ta, ma")
        lines.append(f"    vlseg2e{eew}.v v8, (s2)")
        lines.append(f"    vsseg2e{eew}.v v8, (s3)")
        lines.append(f"    vlseg4e{eew}.v v8, (s2)")
        lines.append(f"    vsseg4e{eew}.v v8, (s3)")
        lines.append(f"    vsetivli t0, 4, e{eew}, m4, ta, ma")
        lines.append(f"    vlseg2e{eew}.v v8, (s2)")
        lines.append(f"    vsseg2e{eew}.v v8, (s3)")

    # 3. Strided base (8): positive stride, stride=0, negative stride, masked, non-zero vstart
    for eew in EEWS:
        pos_stride = (eew // 8) * 3
        neg_stride = -((eew // 8) * 2)
        lines.append(f"""
    # Strided base e{eew}: positive, zero, negative stride + vstart resume
    vsetivli t0, 4, e{eew}, m2, tu, mu
    li t2, {pos_stride}
    vlse{eew}.v v2, (s2), t2
    vsse{eew}.v v2, (s3), t2
    li t2, 0
    vlse{eew}.v v4, (s2), t2
    vsse{eew}.v v4, (s3), t2
    li t2, {neg_stride}
    vlse{eew}.v v6, (s4), t2
    vsse{eew}.v v6, (s4), t2
    vlse{eew}.v v6, (s4), t2, v0.t
    vsse{eew}.v v6, (s4), t2, v0.t
    li t1, 2
    csrw vstart, t1
    vlse{eew}.v v6, (s4), t2
    li t1, 2
    csrw vstart, t1
    vsse{eew}.v v6, (s4), t2
""")

    # 4. All 56 strided segment mnemonics (nf=2..8 x e8/16/32/64) + negative stride & EMUL=2
    for eew in EEWS:
        lines.append(f"    vsetivli t0, 2, e{eew}, m1, tu, mu")
        lines.append(f"    li t2, 64")
        for nf in SEG_NFS:
            lines.append(f"    vlsseg{nf}e{eew}.v v8, (s2), t2")
            lines.append(f"    vssseg{nf}e{eew}.v v8, (s3), t2")
        lines.append("    li t2, -64")
        lines.append(f"    vlsseg2e{eew}.v v8, (s4), t2, v0.t")
        lines.append(f"    vssseg2e{eew}.v v8, (s4), t2, v0.t")
        lines.append(f"    vsetivli t0, 4, e{eew}, m2, ta, ma")
        lines.append("    li t2, 32")
        lines.append(f"    vlsseg2e{eew}.v v8, (s2), t2")
        lines.append(f"    vssseg2e{eew}.v v8, (s3), t2")

    # 5. Mask load/store (2): vlm.v, vsm.v across vl in {0, 1, 7, 8, 9, 16}
    for vl in (0, 1, 7, 8, 9, 16):
        lines.append(f"""
    vsetivli t0, {vl}, e8, m1, ta, ma
    vlm.v v3, (s2)
    vsm.v v3, (s3)
""")

    # 6. All 20 whole-register loads/stores (vl{1,2,4,8}re{8,16,32,64}.v + vs{1,2,4,8}r.v)
    # Test with vill=1 and vl=0 (must succeed!), plus non-zero vstart!
    lines.append("""
    # Set vill=1, vl=0 via illegal vsetivli; whole-reg loads/stores MUST ignore vtype and vl!
    vsetivli t0, 4, e64, mf2, ta, ma
    li s5, 0x80018000   # dedicated 8 KiB whole-reg store area
""")
    for nr in WHOLE_NRS:
        reg = 8
        for eew in EEWS:
            lines.append(f"    vl{nr}re{eew}.v v{reg}, (s2)")
        lines.append(f"    vs{nr}r.v v{reg}, (s5)")

    # Whole-register with non-zero vstart
    lines.append("""
    li t1, 2
    csrw vstart, t1
    vl2re32.v v8, (s2)
    li t1, 5
    csrw vstart, t1
    vs2r.v v8, (s5)
""")

    lines.append("    j pass")
    lines.append(_epilogue())
    return "\n".join(lines)


def build_indexed_asm() -> str:
    """Cover indexed unordered (8+56) and indexed ordered (8+56) = 128 mnemonics."""
    lines: list[str] = [_prologue()]
    lines.append("""
    li s2, 0x80010000   # data source buffer
    li s3, 0x80014000   # data store buffer
    li s4, 0x80003400   # index scratch area

    # Populate 8-bit indices (including >= 0x80 to verify ZERO-extension, NOT sign-extension!)
    li t0, 0x00; sb t0, 0(s4)
    li t0, 0x80; sb t0, 1(s4)
    li t0, 0x10; sb t0, 2(s4)
    li t0, 0xf8; sb t0, 3(s4)
    li t0, 0x08; sb t0, 4(s4)
    li t0, 0x88; sb t0, 5(s4)
    li t0, 0x20; sb t0, 6(s4)
    li t0, 0xf0; sb t0, 7(s4)

    # Populate 16-bit indices at s4+0x20 (including duplicate + >= 0x8000? Keep within 4 KiB buffer: 0x0000..0x0ff0)
    addi a5, s4, 0x20
    li t0, 0x0008; sh t0, 0(a5)
    li t0, 0x0000; sh t0, 2(a5)
    li t0, 0x0008; sh t0, 4(a5)
    li t0, 0x0000; sh t0, 6(a5)
    li t0, 0x0010; sh t0, 8(a5)
    li t0, 0x0008; sh t0, 10(a5)
    li t0, 0x0020; sh t0, 12(a5)
    li t0, 0x0000; sh t0, 14(a5)

    # Populate 32-bit indices at s4+0x40 (with duplicate addresses for vsoxei order verification!)
    addi a6, s4, 0x40
    li t0, 0x0008; sw t0, 0(a6)
    li t0, 0x0000; sw t0, 4(a6)
    li t0, 0x0008; sw t0, 8(a6)
    li t0, 0x0000; sw t0, 12(a6)
    li t0, 0x0008; sw t0, 16(a6)
    li t0, 0x0018; sw t0, 20(a6)
    li t0, 0x0000; sw t0, 24(a6)
    li t0, 0x0008; sw t0, 28(a6)

    # Populate 64-bit indices at s4+0x80 (with duplicate addresses!)
    addi a7, s4, 0x80
    li t0, 0x0010; sd t0, 0(a7)
    li t0, 0x0000; sd t0, 8(a7)
    li t0, 0x0010; sd t0, 16(a7)
    li t0, 0x0000; sd t0, 24(a7)
    li t0, 0x0020; sd t0, 32(a7)
    li t0, 0x0010; sd t0, 40(a7)
    li t0, 0x0000; sd t0, 48(a7)
    li t0, 0x0010; sd t0, 56(a7)

    # Load index vectors: v1=8-bit, v2=16-bit, v4=32-bit (m2), v6=64-bit (m2)
    vsetivli t0, 8, e8, m1, ta, ma
    vle8.v v1, (s4)
    vsetivli t0, 8, e16, m1, ta, ma
    vle16.v v2, (a5)
    vsetivli t0, 8, e32, m2, ta, ma
    vle32.v v4, (a6)
    vsetivli t0, 4, e64, m2, ta, ma
    vle64.v v6, (a7)
""")

    idx_reg = {8: "v1", 16: "v2", 32: "v4", 64: "v6"}
    # 1. Base indexed unordered (8) & ordered (8) across all index EEWs + mixed data SEWs
    for ieew in EEWS:
        ireg = idx_reg[ieew]
        lines.append(f"""
    # Indexed base ieew={ieew} with matching data SEW={ieew} (including duplicate-index vsoxei!)
    vsetivli t0, 4, e{ieew}, m1, tu, mu
    vluxei{ieew}.v v8, (s2), {ireg}
    vsuxei{ieew}.v v8, (s3), {ireg}
    vloxei{ieew}.v v10, (s2), {ireg}
    vsoxei{ieew}.v v10, (s3), {ireg}
    vluxei{ieew}.v v8, (s2), {ireg}, v0.t
    vsuxei{ieew}.v v8, (s3), {ireg}, v0.t
    vloxei{ieew}.v v10, (s2), {ireg}, v0.t
    vsoxei{ieew}.v v10, (s3), {ireg}, v0.t
    # Non-zero vstart
    li t1, 1
    csrw vstart, t1
    vloxei{ieew}.v v10, (s2), {ireg}
    li t1, 1
    csrw vstart, t1
    vsoxei{ieew}.v v10, (s3), {ireg}
""")

    # Mixed SEW != indexEew + legal vd == vs2 overlap
    lines.append("""
    # Mixed SEW=32 with indexEew=8 (zero-extended 0x80/0xf8 offsets!)
    vsetivli t0, 4, e32, m1, tu, mu
    vluxei8.v v8, (s2), v1
    vsoxei8.v v8, (s3), v1
    # Mixed SEW=64 with indexEew=16
    vsetivli t0, 4, e64, m2, ta, ma
    vloxei16.v v8, (s2), v2
    vsoxei16.v v8, (s3), v2
    # Mixed SEW=8 with indexEew=32
    vsetivli t0, 4, e8, mf2, ta, ma
    vluxei32.v v8, (s2), v4
    vsuxei32.v v8, (s3), v4
    # Legal exact overlap vd == vs2 when EEW_data == EEW_index
    vsetivli t0, 4, e32, m1, ta, ma
    vle32.v v12, (a6)
    vloxei32.v v12, (s2), v12
""")

    # 2. All 56 indexed-unordered segment + all 56 indexed-ordered segment (nf=2..8 x ieew=8,16,32,64)
    for ieew in EEWS:
        ireg = idx_reg[ieew]
        lines.append(f"    vsetivli t0, 2, e{ieew}, m1, tu, mu")
        for nf in SEG_NFS:
            lines.append(f"    vluxseg{nf}ei{ieew}.v v8, (s2), {ireg}")
            lines.append(f"    vsuxseg{nf}ei{ieew}.v v8, (s3), {ireg}")
            lines.append(f"    vloxseg{nf}ei{ieew}.v v8, (s2), {ireg}")
            lines.append(f"    vsoxseg{nf}ei{ieew}.v v8, (s3), {ireg}")
        # Masked & EMUL=2 indexed segments (stride[1:0] carries emulLog2=1)
        lines.append(f"    vloxseg2ei{ieew}.v v8, (s2), {ireg}, v0.t")
        lines.append(f"    vsoxseg2ei{ieew}.v v8, (s3), {ireg}, v0.t")
        if ieew in (8, 16, 32):
            lines.append(f"    vsetivli t0, 4, e{ieew}, m2, ta, ma")
            lines.append(f"    vluxseg2ei{ieew}.v v8, (s2), {ireg}")
            lines.append(f"    vsoxseg2ei{ieew}.v v8, (s3), {ireg}")

    lines.append("    j pass")
    lines.append(_epilogue())
    return "\n".join(lines)


def build_fof_and_sv39_asm() -> str:
    """Cover FOF (4+28=32 mnemonics), Sv39 cross-page faults, vstart resume, zero-dup stores, zero-masked reads, PMP & illegals."""
    seg_fof_lines = []
    for eew in EEWS:
        seg_fof_lines.append(f"    vsetivli t0, 2, e{eew}, m1, tu, mu")
        for nf in SEG_NFS:
            seg_fof_lines.append(f"    vlseg{nf}e{eew}ff.v v8, (s5)")

    return f"""
.section .text.init
.globl _start
_start:
    la t0, trap_handler
    csrw mtvec, t0
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0

    # Pre-populate Page 3 (0x80003000), Page 4 tail (0x80004fc0..0x80004ffc), Page 5 head (0x80005000..0x8000503c)
    li t0, 0x80003000
    li t1, 0
    li t2, 128
1:
    slli t3, t1, 2
    add t4, t0, t3
    li t5, 0x33000000
    add t5, t5, t1
    sw t5, 0(t4)
    addi t1, t1, 1
    blt t1, t2, 1b

    li t0, 0x80004fc0
    li t1, 0
    li t2, 32
2:
    slli t3, t1, 2
    add t4, t0, t3
    li t5, 0x45000100
    add t5, t5, t1
    sw t5, 0(t4)
    addi t1, t1, 1
    blt t1, t2, 2b

    # Illegal encoding negative checks (must all trap cause=2 matching Spike & Sail!)
    # A. vlm.v with vill=1
    vsetivli t0, 4, e64, mf2, ta, ma
    li s0, 0
    li a0, 0x80003000
    vlm.v v1, (a0)
    li t0, 2
    bne s0, t0, fail

    # B. Masked vle32.v targeting v0 (vd==0 with vm==0)
    vsetivli t0, 4, e32, m1, ta, ma
    li s0, 0
    vle32.v v0, (a0), v0.t
    li t0, 2
    bne s0, t0, fail

    # C. Unaligned vd for EMUL=2 (vle32.v v1 at e32,m2)
    vsetivli t0, 4, e32, m2, ta, ma
    li s0, 0
    vle32.v v1, (a0)
    li t0, 2
    bne s0, t0, fail

    # D. Segment EMUL*NFIELDS > 8 (vlseg5e32.v v8 at e32,m2 -> 2*5=10 > 8)
    li s0, 0
    vlseg5e32.v v8, (a0)
    li t0, 2
    bne s0, t0, fail

    # E. Whole-reg unaligned vd (vl2re32.v v1)
    li s0, 0
    vl2re32.v v1, (a0)
    li t0, 2
    bne s0, t0, fail

    # Exercise all 28 segment FOF mnemonics on mapped RAM (0x80003000)
    li s5, 0x80003000
{chr(10).join(seg_fof_lines)}

    # Build Sv39 page tables at 0x80010000 (L2), 0x80011000 (L1), 0x80012000 (L0)
    li t0, 0x80010000
    li t1, 0x80013000
zero_pt:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, zero_pt

    li t0, 0x80010000 + (2 * 8)
    li t1, ((0x80011000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    li t0, 0x80011000
    li t1, ((0x80012000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    # Map pages 0..4 (0x80000000..0x80004fff) RWXAD; leave page 5 (0x80005000) UNMAPPED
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
    # Also map page 6 (0x80006000) for PMP deny test (t4 is now 0x80012000 + 40 -> +8 is entry 6)
    li t5, (0x80006 << 10) | 0xCF
    sd t5, 8(t4)

    li t0, (8 << 60) | (0x80010000 >> 12)
    csrw satp, t0
    sfence.vma

    # PMP: entry 0 denies 0x80006000..0x80006fff (NAPOT 4 KiB, R=0 W=0 X=0), entry 1 allows all else
    li t0, (0x80006000 >> 2) | 0x1FF
    csrw pmpaddr0, t0
    li t0, -1
    csrw pmpaddr1, t0
    li t0, (0x1F << 8) | 0x18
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
    # ------------------------------------------------------------------
    # FOF 1: elem==0 fault MUST trap (cause=13, vl unchanged=4, vstart=0)
    # ------------------------------------------------------------------
    vsetivli t0, 4, e32, m1, tu, mu
    li a0, 0x80005000
    li s0, 0
    li s1, 0
    li a7, 0
    vle32ff.v v2, (a0)
    li t0, 13
    bne s0, t0, fail
    li t0, 0x80005000
    bne s1, t0, fail
    csrr t0, vl
    li t1, 4
    bne t0, t1, fail
    csrr t0, vstart
    bnez t0, fail

    # ------------------------------------------------------------------
    # FOF 2: elem=k>0 fault suppresses trap & shrinks vl=k across e8/16/32/64
    # ------------------------------------------------------------------
    # e8: 0x80004ffd -> 3 bytes mapped, elem 3 faults => vl=3
    vsetivli t0, 8, e8, m1, tu, mu
    li a0, 0x80004ffd
    li s0, 0
    vle8ff.v v2, (a0)
    bnez s0, fail
    csrr t0, vl
    li t1, 3
    bne t0, t1, fail

    # e16: 0x80004ffa -> 3 halfwords mapped, elem 3 faults => vl=3
    vsetivli t0, 8, e16, m1, tu, mu
    li a0, 0x80004ffa
    li s0, 0
    vle16ff.v v3, (a0)
    bnez s0, fail
    csrr t0, vl
    li t1, 3
    bne t0, t1, fail

    # e32: 0x80004ff8 -> 2 words mapped, elem 2 faults => vl=2
    vsetivli t0, 4, e32, m1, tu, mu
    li a0, 0x80004ff8
    li s0, 0
    vle32ff.v v4, (a0)
    bnez s0, fail
    csrr t0, vl
    li t1, 2
    bne t0, t1, fail

    # e64: 0x80004ff8 -> 1 dword mapped, elem 1 faults => vl=1
    vsetivli t0, 2, e64, m1, tu, mu
    li a0, 0x80004ff8
    li s0, 0
    vle64ff.v v5, (a0)
    bnez s0, fail
    csrr t0, vl
    li t1, 1
    bne t0, t1, fail

    # ------------------------------------------------------------------
    # FOF 3: Masked-off guard page -> ZERO trap, ZERO Page-5 reads, vl unchanged
    # ------------------------------------------------------------------
    li a4, 0x80003300
    li t0, 0x03
    sb t0, 0(a4)
    vsetivli t0, 1, e8, m1, ta, ma
    vle8.v v0, (a4)
    vsetivli t0, 4, e32, m1, tu, mu
    li a0, 0x80004ff8
    li s0, 0
    vle32ff.v v6, (a0), v0.t
    bnez s0, fail
    csrr t0, vl
    li t1, 4
    bne t0, t1, fail

    # ------------------------------------------------------------------
    # FOF 4: elem 0 masked off, elem 1 faults -> trap suppressed, vl=1
    # ------------------------------------------------------------------
    li t0, 0x02
    sb t0, 0(a4)
    vsetivli t0, 1, e8, m1, ta, ma
    vle8.v v0, (a4)
    vsetivli t0, 4, e32, m1, tu, mu
    li a0, 0x80004ffc
    li s0, 0
    vle32ff.v v6, (a0), v0.t
    bnez s0, fail
    csrr t0, vl
    li t1, 1
    bne t0, t1, fail

    # ------------------------------------------------------------------
    # FOF 5: vstart=2 faulting at elem 2 -> trap suppressed, vl=2, vstart=0
    # ------------------------------------------------------------------
    vsetivli t0, 4, e32, m1, tu, mu
    li t0, 2
    csrw vstart, t0
    li a0, 0x80004ff8
    li s0, 0
    vle32ff.v v6, (a0)
    bnez s0, fail
    csrr t0, vl
    li t1, 2
    bne t0, t1, fail
    csrr t0, vstart
    bnez t0, fail

    # ------------------------------------------------------------------
    # FOF 6: Segment FOF straddling Page 4 -> Page 5 (elem 1 field 1 faults -> vl=1)
    # ------------------------------------------------------------------
    vsetivli t0, 4, e32, m1, tu, mu
    li a0, 0x80004ff4
    li s0, 0
    vlseg2e32ff.v v8, (a0)
    bnez s0, fail
    csrr t0, vl
    li t1, 1
    bne t0, t1, fail

    # ------------------------------------------------------------------
    # FOF 7: PMP deny at 0x80006000 (elem 0 traps cause=5; straddling elem>0 shrinks vl)
    # ------------------------------------------------------------------
    vsetivli t0, 4, e32, m1, tu, mu
    li a0, 0x80006000
    li s0, 0
    vle32ff.v v7, (a0)
    li t0, 5
    bne s0, t0, fail
    csrr t0, vl
    li t1, 4
    bne t0, t1, fail

    # ------------------------------------------------------------------
    # Cross-page precise fault + vstart resume (ZERO duplicate Page-1 stores!):
    # A. Strided store (positive stride +8) straddling Page 4 -> Page 5
    # ------------------------------------------------------------------
    li a7, 1            # trap handler mode 1: map Page 5 & resume same mepc
    vsetivli t0, 4, e32, m1, ta, ma
    li a1, 0x80003000
    vle32.v v12, (a1)
    li a0, 0x80004ff0
    li t2, 8            # elem0=4ff0, elem1=4ff8, elem2=5000 (FAULT, vstart=2), elem3=5008
    li s0, 0
    li s2, 0
    vsse32.v v12, (a0), t2
    li t0, 15
    bne s0, t0, fail
    li t0, 2
    bne s2, t0, fail

    # B. Unmap Page 5, strided load (negative stride -8) starting at 0x80005008 -> elem0=5008 faults?
    # Better: start on mapped 0x80004ff8 with +4? No, test negative stride resume:
    # Start at 0x80004ff8, wait: Page 4 is mapped, Page 5 unmapped, so start at 0x80004ff0 +16 -> elem1=5000!
    # Also test negative stride from 0x80006008 (PMP denied -> Wait: map Page 5, unmap Page 4? No, keep Page 4 mapped!)
    # Instead unmap Page 5 and run indexed-ordered store straddling Page 4 -> Page 5!
    li a7, 10
    ecall               # unmap Page 5
    li a7, 1            # map Page 5 on fault & resume
    li a4, 0x80003380
    li t0, 0x0000; sw t0, 0(a4)
    li t0, 0x0004; sw t0, 4(a4)
    li t0, 0x0010; sw t0, 8(a4)   # 0x80004ff0 + 0x10 = 0x80005000 (FAULT at elem 2!)
    li t0, 0x0014; sw t0, 12(a4)
    vsetivli t0, 4, e32, m1, ta, ma
    vle32.v v13, (a4)
    li a0, 0x80004ff0
    li s0, 0
    li s2, 0
    vsoxei32.v v12, (a0), v13
    li t0, 15
    bne s0, t0, fail
    li t0, 2
    bne s2, t0, fail

    # C. Unmap Page 5 and run segment store vsseg2e32.v straddling Page 4 -> Page 5!
    li a7, 10
    ecall
    li a7, 1
    vsetivli t0, 4, e32, m1, ta, ma
    li a0, 0x80004ff0   # elem0=(4ff0,4ff4), elem1=(4ff8,4ffc), elem2=(5000,5004) FAULT at vstart=2
    li s0, 0
    li s2, 0
    vsseg2e32.v v12, (a0)
    li t0, 15
    bne s0, t0, fail
    li t0, 2
    bne s2, t0, fail

    # D. Unmap Page 5 and run whole-register store vs1r.v straddling Page 4 -> Page 5!
    li a7, 10
    ecall
    li a7, 1
    li a0, 0x80004ff8   # bytes 0..7 on Page 4, byte 8 on Page 5 (FAULT at vstart=8!)
    li s0, 0
    li s2, 0
    vs1r.v v12, (a0)
    li t0, 15
    bne s0, t0, fail
    li t0, 8
    bne s2, t0, fail

    # E. Unmap Page 5 and run masked-off strided/indexed/segment loads & stores pointing to Page 5
    # -> ZERO traps and ZERO Page-5 bus transactions!
    li a7, 10
    ecall
    li a4, 0x80003300
    li t0, 0x03         # only elem 0, 1 active (Page 4); elem 2, 3 masked off (Page 5)
    sb t0, 0(a4)
    vsetivli t0, 1, e8, m1, ta, ma
    vle8.v v0, (a4)
    vsetivli t0, 4, e32, m1, ta, ma
    li a0, 0x80004ff0
    li t2, 8
    li s0, 0
    vlse32.v v14, (a0), t2, v0.t
    vsse32.v v14, (a0), t2, v0.t
    vloxei32.v v14, (a0), v13, v0.t
    vsoxei32.v v14, (a0), v13, v0.t
    vlseg2e32.v v14, (a0), v0.t
    vsseg2e32.v v14, (a0), v0.t
    bnez s0, fail

    # Exit cleanly via ecall -> M-mode tohost=1
    li a7, 99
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
    csrr s2, vstart

    li t3, 1
    beq a7, t3, map_page5_and_resume

    # Default mode: advance mepc += 4
    addi t4, t4, 4
    csrw mepc, t4
    mret

map_page5_and_resume:
    li t0, 0x80012000 + (5 * 8)
    li t1, ((0x80005000 >> 12) << 10) | 0xCF
    sd t1, 0(t0)
    sfence.vma
    mret

handle_ecall:
    li t0, 99
    beq a7, t0, pass
    # a7 == 10: unmap Page 5
    li t0, 0x80012000 + (5 * 8)
    sd zero, 0(t0)
    sfence.vma
    addi t4, t4, 4
    csrw mepc, t4
    mret
"""


def build_2048_smoke_asm() -> str:
    """Compact high-VLEN (2048/512) smoke exercising unit, strided, indexed, segment, FOF, mask, whole-reg."""
    return f"""
{_prologue()}
    li s2, 0x80010000
    li s3, 0x80014000
    li s4, 0x80010800

    # Unit-stride e64 m1 (32 elems @ VLEN=2048 -> 4 beats across 8 lanes!)
    vsetvli t0, zero, e64, m1, ta, ma
    vle64.v v2, (s2)
    vse64.v v2, (s3)
    vle64.v v3, (s2), v0.t
    vse64.v v3, (s3), v0.t

    # Strided positive, zero, negative
    li t2, 16
    vlse32.v v4, (s2), t2
    vsse32.v v4, (s3), t2
    li t2, -16
    vlse32.v v5, (s4), t2
    vsse32.v v5, (s4), t2

    # Indexed ordered with duplicates
    li a6, 0x80003400
    li t0, 0x0008; sw t0, 0(a6)
    li t0, 0x0000; sw t0, 4(a6)
    li t0, 0x0008; sw t0, 8(a6)
    li t0, 0x0010; sw t0, 12(a6)
    vsetivli t0, 4, e32, m1, ta, ma
    vle32.v v6, (a6)
    vloxei32.v v7, (s2), v6
    vsoxei32.v v7, (s3), v6

    # Segment load/store (nf=4, EMUL=2) + FOF + Mask + Whole-reg
    vsetivli t0, 4, e32, m2, ta, ma
    vlseg4e32.v v8, (s2)
    vsseg4e32.v v8, (s3)
    vlseg2e32ff.v v8, (s2)
    vsetivli t0, 24, e8, m1, ta, ma
    vlm.v v16, (s2)
    vsm.v v16, (s3)
    vl2re64.v v18, (s2)
    vs2r.v v18, (s3)

    j pass
{_epilogue()}
"""


WIDE_EQUIV_TB_CPP = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include "VDitDahA1VectorLsuHarness.h"
#include "verilated.h"

static constexpr uint64_t RAM_BASE = 0x80000000ULL;
static constexpr uint64_t RAM_SIZE = 0x00008000ULL;
static constexpr uint64_t DEV_BASE = 0x10000000ULL;
static constexpr int LANES = 8;
static constexpr int VLENB = 64;

struct RunResult {
    std::vector<uint8_t> ram;
    uint8_t vrf[32][VLENB];
    uint64_t wide_txns = 0;
    uint64_t slow_txns = 0;
    bool fault = false;
    uint64_t cause = 0;
    uint64_t tval = 0;
    uint32_t next_vstart = 0;
    bool set_vs_dirty = false;
    bool fault_free_seen = false;
};

struct LsuOp {
    bool is_store;
    uint8_t eew;
    bool whole_reg;
    uint8_t nf;
    uint32_t vl;
    uint32_t vstart;
    uint8_t vd;
    uint64_t base_addr;
    bool pmp_deny_mid;
    bool flush_mid;
    int wide_delay;
};

static RunResult run_op(bool enable_wide, const LsuOp& op, const std::vector<uint8_t>& init_ram) {
    VDitDahA1VectorLsuHarness dut;
    RunResult res;
    res.ram = init_ram;
    std::memset(res.vrf, 0, sizeof(res.vrf));

    // Seed VRF with deterministic bytes before running stores/loads
    for (int r = 0; r < 32; r++) {
        for (int b = 0; b < VLENB; b++) {
            res.vrf[r][b] = static_cast<uint8_t>((r * 37 + b * 13 + 7) & 0xff);
        }
    }

    auto set_vrf_in = [&]() {
        // Initialize inputs
    };
    (void)set_vrf_in;

    dut.clock = 0;
    dut.reset = 1;
    dut.flush = 0;
    dut.storeAllowed = 1;
    dut.req_valid = 0;
    dut.resp_ready = 1;
    dut.wideMem_request_ready = enable_wide ? 1 : 0;
    dut.wideMem_response_valid = 0;
    dut.wideMem_response_bits_fault = 0;
    dut.wideMem_response_bits_tag = 0;
    dut.slowMem_request_ready = 1;
    dut.slowMem_response_valid = 0;
    dut.slowMem_response_bits_data = 0;
    dut.slowMem_response_bits_fault = 0;
    dut.slowMem_response_bits_tag = 0;
    dut.slowMem_response_bits_last = 1;
    dut.init_vrf_we = 0;
    dut.init_vrf_lane = 0;
    dut.init_vrf_addr = 0;
    dut.init_vrf_data = 0;

    // Configure PMP: either allow all, or deny 0x80000110..0x80000117 inside a 32B-aligned block!
    for (int i = 0; i < 4; i++) dut.pmp_config[i] = 0;
    for (int i = 0; i < 15; i++) dut.pmp_address[i] = 0;
    if (op.pmp_deny_mid) {
        // Entry 0: NAPOT 8-byte deny at 0x80000110 (base=0x80000110, size=8 => addr=(base>>2)|0)
        // NAPOT size 8 => bit 0 = 0? No: NAPOT mask=(a ^ (a+1))<<2 | 3. For a=...0 (even), size=8!
        uint64_t a0 = (0x80000110ULL >> 2); // ends in 0b00 -> size 8 bytes (0x80000110..0x80000117)
        uint64_t a1 = (1ULL << 30) - 1;     // all 32-bit physical space
        dut.pmp_config[0] = 0x00001f18u;    // cfg0=0x18 (NAPOT, no R/W/X), cfg1=0x1f (NAPOT RWX)
        // Pack 30-bit addresses into pmp_address[16] (16 * 30 = 480 bits)
        dut.pmp_address[0] = static_cast<uint32_t>(a0 & 0x3fffffffULL);
        uint64_t shifted1 = a1 << 30;
        dut.pmp_address[0] |= static_cast<uint32_t>(shifted1 & 0xffffffffULL);
        dut.pmp_address[1] = static_cast<uint32_t>((shifted1 >> 32) & 0xffffffffULL);
    } else {
        uint64_t a0 = (1ULL << 30) - 1;
        dut.pmp_config[0] = 0x0000001fu;
        dut.pmp_address[0] = static_cast<uint32_t>(a0 & 0x3fffffffULL);
    }

    auto tick = [&]() {
        dut.clock = 0; dut.eval();
        dut.clock = 1; dut.eval();
    };
    for (int i = 0; i < 4; i++) tick();
    dut.reset = 0;
    tick();

    // Preload VRF through init port
    for (int r = 0; r < 32; r++) {
        for (int l = 0; l < LANES; l++) {
            uint64_t word = 0;
            for (int b = 0; b < 8; b++) word |= uint64_t(res.vrf[r][l * 8 + b]) << (8 * b);
            dut.init_vrf_we = 1;
            dut.init_vrf_lane = l;
            dut.init_vrf_addr = r;
            dut.init_vrf_data = word;
            tick();
        }
    }
    dut.init_vrf_we = 0;
    tick();

    // Drive VectorLsuReq
    dut.req_valid = 1;
    dut.req_bits_tag = 0;
    dut.req_bits_isStore = op.is_store ? 1 : 0;
    dut.req_bits_mode = 0;
    dut.req_bits_fof = 0;
    dut.req_bits_wholeReg = op.whole_reg ? 1 : 0;
    dut.req_bits_maskMem = 0;
    dut.req_bits_nf = op.nf;
    dut.req_bits_dataEew = op.eew;
    dut.req_bits_indexEew = 0;
    dut.req_bits_masked = 0;
    dut.req_bits_ta = 1;
    dut.req_bits_ma = 1;
    dut.req_bits_vl = op.vl;
    dut.req_bits_vstart = op.vstart;
    dut.req_bits_vd = op.vd;
    dut.req_bits_vs2 = 0;
    dut.req_bits_baseAddr = op.base_addr;
    dut.req_bits_stride = 0;
    dut.req_bits_privilege = 1; // S-mode so PMP applies

    bool req_accepted = false;
    bool slow_pending = false;
    uint64_t slow_resp_data = 0;
    uint8_t slow_resp_tag = 0;
    bool wide_pending = false;
    int wide_wait = 0;
    uint32_t wide_resp_words[8] = {0};
    uint8_t wide_resp_tag = 0;
    bool flushed_once = false;

    for (int cyc = 0; cyc < 5000; cyc++) {
        dut.req_valid = !req_accepted ? 1 : 0;
        dut.wideMem_request_ready = enable_wide ? (!wide_pending ? 1 : 0) : 0;
        dut.wideMem_response_valid = (wide_pending && wide_wait == 0) ? 1 : 0;
        for (int i = 0; i < 8; i++) dut.wideMem_response_bits_data[i] = wide_resp_words[i];
        dut.wideMem_response_bits_fault = 0;
        dut.wideMem_response_bits_tag = wide_resp_tag;

        dut.slowMem_request_ready = !slow_pending ? 1 : 0;
        dut.slowMem_response_valid = slow_pending ? 1 : 0;
        dut.slowMem_response_bits_data = slow_resp_data;
        dut.slowMem_response_bits_fault = 0;
        dut.slowMem_response_bits_tag = slow_resp_tag;
        dut.slowMem_response_bits_last = 1;

        dut.flush = (op.flush_mid && wide_pending && !flushed_once) ? 1 : 0;

        dut.clock = 0;
        dut.eval();

        if (dut.faultFree) res.fault_free_seen = true;
        bool req_fire = dut.req_valid && dut.req_ready;
        bool resp_fire = dut.resp_valid && dut.resp_ready;
        bool w_req_fire = dut.wideMem_request_valid && dut.wideMem_request_ready;
        bool w_resp_fire = dut.wideMem_response_valid && dut.wideMem_response_ready;
        bool s_req_fire = dut.slowMem_request_valid && dut.slowMem_request_ready;
        bool s_resp_fire = dut.slowMem_response_valid && dut.slowMem_response_ready;

        if (dut.flush) flushed_once = true;

        // Snoop VRF aux writes into shadow VRF
        for (int l = 0; l < LANES; l++) {
            if ((dut.obs_wvalid >> l) & 1u) {
                uint8_t addr = 0, mask = 0;
                uint64_t data = 0;
                switch (l) {
                    case 0: addr = dut.obs_waddr_0; mask = dut.obs_wmask_0; data = dut.obs_wdata_0; break;
                    case 1: addr = dut.obs_waddr_1; mask = dut.obs_wmask_1; data = dut.obs_wdata_1; break;
                    case 2: addr = dut.obs_waddr_2; mask = dut.obs_wmask_2; data = dut.obs_wdata_2; break;
                    case 3: addr = dut.obs_waddr_3; mask = dut.obs_wmask_3; data = dut.obs_wdata_3; break;
                    case 4: addr = dut.obs_waddr_4; mask = dut.obs_wmask_4; data = dut.obs_wdata_4; break;
                    case 5: addr = dut.obs_waddr_5; mask = dut.obs_wmask_5; data = dut.obs_wdata_5; break;
                    case 6: addr = dut.obs_waddr_6; mask = dut.obs_wmask_6; data = dut.obs_wdata_6; break;
                    case 7: addr = dut.obs_waddr_7; mask = dut.obs_wmask_7; data = dut.obs_wdata_7; break;
                }
                int vr = addr & 31;
                for (int b = 0; b < 8; b++) {
                    if (mask & (1u << b)) res.vrf[vr][l * 8 + b] = uint8_t((data >> (8 * b)) & 0xffu);
                }
            }
        }

        uint64_t w_addr = dut.wideMem_request_bits_address;
        bool w_wr = dut.wideMem_request_bits_write;
        uint32_t w_mask = dut.wideMem_request_bits_mask;
        uint32_t w_data_in[8];
        for (int i = 0; i < 8; i++) w_data_in[i] = dut.wideMem_request_bits_data[i];
        uint8_t w_tag = dut.wideMem_request_bits_tag;

        uint64_t s_addr = dut.slowMem_request_bits_address;
        bool s_wr = dut.slowMem_request_bits_write;
        uint8_t s_mask = dut.slowMem_request_bits_mask;
        uint64_t s_data_in = dut.slowMem_request_bits_data;
        uint8_t s_tag = dut.slowMem_request_bits_tag;

        dut.clock = 1;
        dut.eval();

        if (req_fire) req_accepted = true;
        if (wide_pending && wide_wait > 0) wide_wait--;
        if (w_resp_fire) wide_pending = false;
        if (s_resp_fire) slow_pending = false;

        if (w_req_fire) {
            res.wide_txns++;
            wide_pending = true;
            wide_wait = op.wide_delay;
            wide_resp_tag = w_tag;
            std::memset(wide_resp_words, 0, sizeof(wide_resp_words));
            if (w_addr >= RAM_BASE && w_addr + 32 <= RAM_BASE + RAM_SIZE) {
                uint64_t off = w_addr - RAM_BASE;
                if (w_wr) {
                    for (int b = 0; b < 32; b++) {
                        if ((w_mask >> b) & 1u) {
                            uint8_t bv = (w_data_in[b / 4] >> ((b % 4) * 8)) & 0xffu;
                            res.ram[off + b] = bv;
                        }
                    }
                } else {
                    for (int i = 0; i < 8; i++) {
                        uint32_t wv = 0;
                        std::memcpy(&wv, &res.ram[off + i * 4], 4);
                        wide_resp_words[i] = wv;
                    }
                }
            }
        }
        if (s_req_fire) {
            res.slow_txns++;
            slow_pending = true;
            slow_resp_tag = s_tag;
            slow_resp_data = 0;
            if (s_addr >= RAM_BASE && s_addr + 8 <= RAM_BASE + RAM_SIZE) {
                uint64_t off = s_addr - RAM_BASE;
                if (s_wr) {
                    for (int b = 0; b < 8; b++) {
                        if ((s_mask >> b) & 1u) res.ram[off + b] = uint8_t((s_data_in >> (8 * b)) & 0xffu);
                    }
                } else {
                    std::memcpy(&slow_resp_data, &res.ram[off], 8);
                }
            } else if (s_addr >= DEV_BASE && s_addr < DEV_BASE + 0x1000ULL) {
                // Writable-only console device at 0x10000000
                slow_resp_data = 0;
            }
        }

        if (resp_fire) {
            res.fault = dut.resp_bits_fault;
            res.cause = dut.resp_bits_cause;
            res.tval = dut.resp_bits_tval;
            res.next_vstart = dut.resp_bits_nextVstart;
            res.set_vs_dirty = dut.resp_bits_setVsDirty;
            return res;
        }
        if (flushed_once && !wide_pending && !slow_pending && dut.req_ready) {
            return res;
        }
    }
    std::fprintf(stderr, "TIMEOUT in standalone wide equivalence harness!\n");
    std::exit(1);
}

int main(int argc, char** argv) {
    Verilated::defaultContextp()->threads(1);
    Verilated::commandArgs(argc, argv);
    std::vector<uint8_t> init_ram(RAM_SIZE, 0);
    for (size_t i = 0; i < RAM_SIZE; i++) init_ram[i] = uint8_t((i * 29 + 3) & 0xffu);

    std::vector<LsuOp> ops = {
        // 1. Aligned bulk load & store (e32, vl=16 => 64B = 2 wide 32B txns)
        {false, 2, false, 0, 16, 0, 4, RAM_BASE + 0x100, false, false, 0},
        {true,  2, false, 0, 16, 0, 6, RAM_BASE + 0x200, false, false, 0},
        // 2. Aligned bulk + slow tail (e32, vl=11 => 32B wide + 3x4B slow!)
        {false, 2, false, 0, 11, 0, 8, RAM_BASE + 0x100, false, false, 0},
        {true,  2, false, 0, 11, 0, 8, RAM_BASE + 0x300, false, false, 0},
        // 3. Whole-register vl2re64 + vs2r (128B = 4 wide 32B txns)
        {false, 3, true,  1, 0,  0, 10, RAM_BASE + 0x400, false, false, 0},
        {true,  0, true,  1, 0,  0, 10, RAM_BASE + 0x500, false, false, 0},
        // 4. Unaligned base (0x104 -> must use slow path cleanly)
        {false, 2, false, 0, 8,  0, 12, RAM_BASE + 0x104, false, false, 0},
        // 5. PMP deny splitting 32B aligned chunk at +0x10 (elem 4 faults! Wide MUST fall back to slow!)
        {false, 2, false, 0, 8,  0, 14, RAM_BASE + 0x100, true,  false, 0},
        {true,  2, false, 0, 8,  0, 14, RAM_BASE + 0x100, true,  false, 0},
        // 6. Device address store (0x10000000 -> MUST NOT coalesce on wideMem!)
        {true,  2, false, 0, 8,  0, 4,  DEV_BASE,         false, false, 0},
    };

    uint64_t total_wide = 0;
    for (size_t idx = 0; idx < ops.size(); idx++) {
        auto fast = run_op(true, ops[idx], init_ram);
        auto slow = run_op(false, ops[idx], init_ram);
        if (fast.ram != slow.ram || std::memcmp(fast.vrf, slow.vrf, sizeof(fast.vrf)) != 0 ||
            fast.fault != slow.fault || fast.cause != slow.cause || fast.tval != slow.tval ||
            fast.next_vstart != slow.next_vstart || fast.set_vs_dirty != slow.set_vs_dirty) {
            std::fprintf(stderr, "FAIL: Wide vs Slow mismatch on op %zu! "
                         "fast(f=%d,c=%llu,tv=0x%llx,vs=%u) vs slow(f=%d,c=%llu,tv=0x%llx,vs=%u)\n",
                         idx, fast.fault, (unsigned long long)fast.cause, (unsigned long long)fast.tval, fast.next_vstart,
                         slow.fault, (unsigned long long)slow.cause, (unsigned long long)slow.tval, slow.next_vstart);
            return 1;
        }
        if (idx == 0 && (fast.wide_txns != 2 || fast.slow_txns != 0 || !fast.fault_free_seen)) {
            std::fprintf(stderr, "FAIL: op 0 expected wide_txns=2 slow_txns=0 faultFree=1, got %llu/%llu/%d\n",
                         (unsigned long long)fast.wide_txns, (unsigned long long)fast.slow_txns, fast.fault_free_seen);
            return 1;
        }
        if (idx == 2 && (fast.wide_txns != 1 || fast.slow_txns != 3)) {
            std::fprintf(stderr, "FAIL: op 2 mixed wide+tail expected 1/3, got %llu/%llu\n",
                         (unsigned long long)fast.wide_txns, (unsigned long long)fast.slow_txns);
            return 1;
        }
        if ((idx == 7 || idx == 8) && (!fast.fault || fast.next_vstart != 4 || fast.wide_txns != 0)) {
            std::fprintf(stderr, "FAIL: PMP split op %zu expected fallback fault at vstart=4 wide=0, got f=%d vs=%u w=%llu\n",
                         idx, fast.fault, fast.next_vstart, (unsigned long long)fast.wide_txns);
            return 1;
        }
        if (idx == 9 && (fast.wide_txns != 0 || fast.slow_txns != 8)) {
            std::fprintf(stderr, "FAIL: Device op 9 must not coalesce on wideMem, got w=%llu s=%llu\n",
                         (unsigned long long)fast.wide_txns, (unsigned long long)fast.slow_txns);
            return 1;
        }
        total_wide += fast.wide_txns;
    }

    // 7. Mid-flight flush during sWideMemResp (both same-cycle and multi-cycle delayed response!)
    for (int delay : {0, 3}) {
        LsuOp flush_op = {false, 2, false, 0, 16, 0, 4, RAM_BASE + 0x100, false, true, delay};
        auto flushed = run_op(true, flush_op, init_ram);
        if (flushed.wide_txns != 1) {
            std::fprintf(stderr, "FAIL: flush op (delay=%d) expected 1 drained wide txn, got %llu\n",
                         delay, (unsigned long long)flushed.wide_txns);
            return 1;
        }
        for (int b = 0; b < VLENB; b++) {
            uint8_t seed = uint8_t((4 * 37 + b * 13 + 7) & 0xff);
            if (flushed.vrf[4][b] != seed) {
                std::fprintf(stderr, "FAIL: flushed wide load (delay=%d) corrupted v4 byte %d\n", delay, b);
                return 1;
            }
        }
    }

    std::printf("WIDE_FASTPATH_EQUIV_PASS ops=%zu total_wide_txns=%llu flush_drain=OK\n",
                ops.size(), (unsigned long long)total_wide);
    return 0;
}
"""


def run_standalone_wide_equiv(rtl_dir: Path, work_dir: Path, build_jobs: int = 4) -> dict[str, Any]:
    """Verify the 256-bit wide fast path is 100% equivalent to the slow path on VLEN=512/DLEN=512."""
    t_start = monotonic()
    work_dir.mkdir(parents=True, exist_ok=True)
    sv_wrap = work_dir / "DitDahA1VectorLsuHarness.sv"
    tb_cpp = work_dir / "wide_equiv_tb.cpp"

    ports_obs = []
    assigns_obs = []
    for l in range(8):
        ports_obs += [
            f"  output wire [4:0] obs_waddr_{l}",
            f"  output wire [7:0] obs_wmask_{l}",
            f"  output wire [63:0] obs_wdata_{l}",
        ]
        assigns_obs += [
            f"  assign obs_wvalid[{l}] = lsu_vrfWrite_{l}_req_valid & lsu_vrfWrite_{l}_req_ready;",
            f"  assign obs_waddr_{l} = lsu_vrfWrite_{l}_req_bits_addr;",
            f"  assign obs_wmask_{l} = lsu_vrfWrite_{l}_req_bits_byteMask;",
            f"  assign obs_wdata_{l} = lsu_vrfWrite_{l}_req_bits_data;",
        ]

    lane_wires = []
    lsu_conns = []
    vrf_conns = []
    for l in range(8):
        lane_wires += [
            f"  wire lsu_vrfRead_{l}_req_valid, lsu_vrfRead_{l}_req_ready;",
            f"  wire [4:0] lsu_vrfRead_{l}_req_bits_addr;",
            f"  wire lsu_vrfRead_{l}_resp_valid, lsu_vrfRead_{l}_resp_ready;",
            f"  wire [63:0] lsu_vrfRead_{l}_resp_bits_data;",
            f"  wire lsu_vrfWrite_{l}_req_valid, lsu_vrfWrite_{l}_req_ready;",
            f"  wire [4:0] lsu_vrfWrite_{l}_req_bits_addr;",
            f"  wire [63:0] lsu_vrfWrite_{l}_req_bits_data;",
            f"  wire [7:0] lsu_vrfWrite_{l}_req_bits_byteMask;",
        ]
        lsu_conns += [
            f"    .vrfRead_{l}_req_valid(lsu_vrfRead_{l}_req_valid)",
            f"    .vrfRead_{l}_req_ready(lsu_vrfRead_{l}_req_ready)",
            f"    .vrfRead_{l}_req_bits_addr(lsu_vrfRead_{l}_req_bits_addr)",
            f"    .vrfRead_{l}_resp_valid(lsu_vrfRead_{l}_resp_valid)",
            f"    .vrfRead_{l}_resp_ready(lsu_vrfRead_{l}_resp_ready)",
            f"    .vrfRead_{l}_resp_bits_data(lsu_vrfRead_{l}_resp_bits_data)",
            f"    .vrfWrite_{l}_req_valid(lsu_vrfWrite_{l}_req_valid)",
            f"    .vrfWrite_{l}_req_ready(lsu_vrfWrite_{l}_req_ready)",
            f"    .vrfWrite_{l}_req_bits_addr(lsu_vrfWrite_{l}_req_bits_addr)",
            f"    .vrfWrite_{l}_req_bits_data(lsu_vrfWrite_{l}_req_bits_data)",
            f"    .vrfWrite_{l}_req_bits_byteMask(lsu_vrfWrite_{l}_req_bits_byteMask)",
        ]
        vrf_conns += [
            f"    .lanes_{l}_read_0_req_valid(1'b0)",
            f"    .lanes_{l}_read_0_req_ready()",
            f"    .lanes_{l}_read_0_req_bits_addr(5'b0)",
            f"    .lanes_{l}_read_0_resp_valid()",
            f"    .lanes_{l}_read_0_resp_ready(1'b1)",
            f"    .lanes_{l}_read_0_resp_bits_data()",
            f"    .lanes_{l}_read_1_req_valid(1'b0)",
            f"    .lanes_{l}_read_1_req_ready()",
            f"    .lanes_{l}_read_1_req_bits_addr(5'b0)",
            f"    .lanes_{l}_read_1_resp_valid()",
            f"    .lanes_{l}_read_1_resp_ready(1'b1)",
            f"    .lanes_{l}_read_1_resp_bits_data()",
            f"    .lanes_{l}_read_2_req_valid(1'b0)",
            f"    .lanes_{l}_read_2_req_ready()",
            f"    .lanes_{l}_read_2_req_bits_addr(5'b0)",
            f"    .lanes_{l}_read_2_resp_valid()",
            f"    .lanes_{l}_read_2_resp_ready(1'b1)",
            f"    .lanes_{l}_read_2_resp_bits_data()",
            f"    .lanes_{l}_auxRead_req_valid(lsu_vrfRead_{l}_req_valid)",
            f"    .lanes_{l}_auxRead_req_ready(lsu_vrfRead_{l}_req_ready)",
            f"    .lanes_{l}_auxRead_req_bits_addr(lsu_vrfRead_{l}_req_bits_addr)",
            f"    .lanes_{l}_auxRead_resp_valid(lsu_vrfRead_{l}_resp_valid)",
            f"    .lanes_{l}_auxRead_resp_ready(lsu_vrfRead_{l}_resp_ready)",
            f"    .lanes_{l}_auxRead_resp_bits_data(lsu_vrfRead_{l}_resp_bits_data)",
            f"    .lanes_{l}_write_req_valid(init_vrf_we & (init_vrf_lane == 3'd{l}))",
            f"    .lanes_{l}_write_req_ready()",
            f"    .lanes_{l}_write_req_bits_addr(init_vrf_addr)",
            f"    .lanes_{l}_write_req_bits_data(init_vrf_data)",
            f"    .lanes_{l}_write_req_bits_byteMask(8'hff)",
            f"    .lanes_{l}_auxWrite_req_valid(lsu_vrfWrite_{l}_req_valid)",
            f"    .lanes_{l}_auxWrite_req_ready(lsu_vrfWrite_{l}_req_ready)",
            f"    .lanes_{l}_auxWrite_req_bits_addr(lsu_vrfWrite_{l}_req_bits_addr)",
            f"    .lanes_{l}_auxWrite_req_bits_data(lsu_vrfWrite_{l}_req_bits_data)",
            f"    .lanes_{l}_auxWrite_req_bits_byteMask(lsu_vrfWrite_{l}_req_bits_byteMask)",
            f"    .lanes_{l}_v0Mask()",
        ]

    sv = f"""module DitDahA1VectorLsuHarness (
  input wire clock,
  input wire reset,
  input wire flush,
  input wire storeAllowed,
  output wire faultFree,
  input wire req_valid,
  output wire req_ready,
  input wire [2:0] req_bits_tag,
  input wire req_bits_isStore,
  input wire [1:0] req_bits_mode,
  input wire req_bits_fof,
  input wire req_bits_wholeReg,
  input wire req_bits_maskMem,
  input wire [2:0] req_bits_nf,
  input wire [1:0] req_bits_dataEew,
  input wire [1:0] req_bits_indexEew,
  input wire req_bits_masked,
  input wire req_bits_ta,
  input wire req_bits_ma,
  input wire [9:0] req_bits_vl,
  input wire [8:0] req_bits_vstart,
  input wire [4:0] req_bits_vd,
  input wire [4:0] req_bits_vs2,
  input wire [63:0] req_bits_baseAddr,
  input wire [63:0] req_bits_stride,
  input wire [1:0] req_bits_privilege,
  output wire resp_valid,
  input wire resp_ready,
  output wire [2:0] resp_bits_tag,
  output wire resp_bits_fofTruncated,
  output wire [9:0] resp_bits_newVl,
  output wire [8:0] resp_bits_nextVstart,
  output wire resp_bits_setVsDirty,
  output wire resp_bits_fault,
  output wire [63:0] resp_bits_cause,
  output wire [63:0] resp_bits_tval,
  input wire [127:0] pmp_config,
  input wire [479:0] pmp_address,
  output wire wideMem_request_valid,
  input wire wideMem_request_ready,
  output wire [63:0] wideMem_request_bits_address,
  output wire [255:0] wideMem_request_bits_data,
  output wire [31:0] wideMem_request_bits_mask,
  output wire wideMem_request_bits_write,
  output wire [7:0] wideMem_request_bits_tag,
  output wire wideMem_request_bits_privileged,
  input wire wideMem_response_valid,
  output wire wideMem_response_ready,
  input wire [255:0] wideMem_response_bits_data,
  input wire wideMem_response_bits_fault,
  input wire [7:0] wideMem_response_bits_tag,
  output wire slowMem_request_valid,
  input wire slowMem_request_ready,
  output wire [63:0] slowMem_request_bits_address,
  output wire [63:0] slowMem_request_bits_data,
  output wire [2:0] slowMem_request_bits_size,
  output wire [7:0] slowMem_request_bits_mask,
  output wire [7:0] slowMem_request_bits_tag,
  output wire slowMem_request_bits_write,
  input wire slowMem_response_valid,
  output wire slowMem_response_ready,
  input wire [63:0] slowMem_response_bits_data,
  input wire slowMem_response_bits_fault,
  input wire [7:0] slowMem_response_bits_tag,
  input wire slowMem_response_bits_last,
  input wire init_vrf_we,
  input wire [2:0] init_vrf_lane,
  input wire [4:0] init_vrf_addr,
  input wire [63:0] init_vrf_data,
  output wire [7:0] obs_wvalid,
{",\n".join(ports_obs)}
);
{chr(10).join(lane_wires)}
  wire [511:0] v0Full;

  // Supply the decoded protection state normally provided by the CSR unit.
  wire [495:0] napot_mask;
  wire [15:0] tor_nonempty, pmp_active;
  for (genvar i = 0; i < 16; i++) begin : pmp_decode
    wire [30:0] point = {{1'b0, pmp_address[30*i +: 30]}};
    assign napot_mask[31*i +: 31] = pmp_config[8*i+3] ?
        ~(point ^ (point + 31'd1)) : 31'h7fffffff;
    if (i == 0) assign tor_nonempty[i] = |point;
    else assign tor_nonempty[i] = point > pmp_address[30*(i-1) +: 30];
    assign pmp_active[i] = |pmp_config[8*i+3 +: 3];
  end

  DitDahA1VectorVrf vrf (
    .clock(clock),
    .reset(reset),
{",\n".join(vrf_conns)},
    .v0Full(v0Full)
  );

  DitDahA1VectorLsu lsu (
    .clock(clock),
    .reset(reset),
    .flush(flush),
    .storeAllowed(storeAllowed),
    .faultFree(faultFree),
    .req_valid(req_valid),
    .req_ready(req_ready),
    .req_bits_tag(req_bits_tag),
    .req_bits_isStore(req_bits_isStore),
    .req_bits_mode(req_bits_mode),
    .req_bits_fof(req_bits_fof),
    .req_bits_wholeReg(req_bits_wholeReg),
    .req_bits_maskMem(req_bits_maskMem),
    .req_bits_nf(req_bits_nf),
    .req_bits_dataEew(req_bits_dataEew),
    .req_bits_indexEew(req_bits_indexEew),
    .req_bits_masked(req_bits_masked),
    .req_bits_ta(req_bits_ta),
    .req_bits_ma(req_bits_ma),
    .req_bits_vl(req_bits_vl),
    .req_bits_vstart(req_bits_vstart),
    .req_bits_vd(req_bits_vd),
    .req_bits_vs2(req_bits_vs2),
    .req_bits_baseAddr(req_bits_baseAddr),
    .req_bits_stride(req_bits_stride),
    .req_bits_v0Mask(v0Full),
    .req_bits_privilege(req_bits_privilege),
    .resp_valid(resp_valid),
    .resp_ready(resp_ready),
    .resp_bits_tag(resp_bits_tag),
    .resp_bits_fofTruncated(resp_bits_fofTruncated),
    .resp_bits_newVl(resp_bits_newVl),
    .resp_bits_nextVstart(resp_bits_nextVstart),
    .resp_bits_setVsDirty(resp_bits_setVsDirty),
    .resp_bits_fault(resp_bits_fault),
    .resp_bits_cause(resp_bits_cause),
    .resp_bits_tval(resp_bits_tval),
{",\n".join(lsu_conns)},
    .pmp_config(pmp_config),
    .pmp_address(pmp_address),
    .pmp_napotMask(napot_mask),
    .pmp_torNonempty(tor_nonempty),
    .pmp_anyActive(|pmp_active),
    .wideMem_request_valid(wideMem_request_valid),
    .wideMem_request_ready(wideMem_request_ready),
    .wideMem_request_bits_address(wideMem_request_bits_address),
    .wideMem_request_bits_data(wideMem_request_bits_data),
    .wideMem_request_bits_mask(wideMem_request_bits_mask),
    .wideMem_request_bits_write(wideMem_request_bits_write),
    .wideMem_request_bits_tag(wideMem_request_bits_tag),
    .wideMem_request_bits_privileged(wideMem_request_bits_privileged),
    .wideMem_response_valid(wideMem_response_valid),
    .wideMem_response_ready(wideMem_response_ready),
    .wideMem_response_bits_data(wideMem_response_bits_data),
    .wideMem_response_bits_fault(wideMem_response_bits_fault),
    .wideMem_response_bits_tag(wideMem_response_bits_tag),
    .slowMem_request_valid(slowMem_request_valid),
    .slowMem_request_ready(slowMem_request_ready),
    .slowMem_request_bits_address(slowMem_request_bits_address),
    .slowMem_request_bits_data(slowMem_request_bits_data),
    .slowMem_request_bits_size(slowMem_request_bits_size),
    .slowMem_request_bits_mask(slowMem_request_bits_mask),
    .slowMem_request_bits_tag(slowMem_request_bits_tag),
    .slowMem_request_bits_write(slowMem_request_bits_write),
    .slowMem_request_bits_fetch(),
    .slowMem_request_bits_privileged(),
    .slowMem_request_bits_atomic(),
    .slowMem_request_bits_atomicOperation(),
    .slowMem_request_bits_scEligible(),
    .slowMem_request_bits_refillSize(),
    .slowMem_request_bits_cacheOperation(),
    .slowMem_response_valid(slowMem_response_valid),
    .slowMem_response_ready(slowMem_response_ready),
    .slowMem_response_bits_data(slowMem_response_bits_data),
    .slowMem_response_bits_fault(slowMem_response_bits_fault),
    .slowMem_response_bits_tag(slowMem_response_bits_tag),
    .slowMem_response_bits_last(slowMem_response_bits_last)
  );
{chr(10).join(assigns_obs)}
endmodule
"""
    sv_wrap.write_text(sv)
    tb_cpp.write_text(WIDE_EQUIV_TB_CPP)

    sv_files = [
        (rtl_dir / name).resolve()
        for name in (rtl_dir / "filelist.f").read_text().splitlines()
        if name.strip() and not name.startswith("ref_") and (
            name in ("DitDahA1VectorLsu.sv", "DitDahA1VectorVrf.sv", "DitDahA1Pmp.sv", "StorageArray.sv")
            or name.startswith("vrf_")
        )
    ]
    t0 = monotonic()
    with tempfile.TemporaryDirectory() as temp:
        bench = Path(temp)
        b_sv = bench / "DitDahA1VectorLsuHarness.sv"
        b_cpp = bench / "wide_equiv_tb.cpp"
        b_sv.write_text(sv)
        b_cpp.write_text(WIDE_EQUIV_TB_CPP)
        command = [
            "verilator", "--cc", "--exe", "--build", "-j", str(build_jobs), "-Wno-fatal",
            "--output-split", "20000",
            "-MAKEFLAGS", "OPT_FAST=-O1 OPT_SLOW=-O0 OPT_GLOBAL=-O1",
            f"-I{rtl_dir.resolve()}",
            "--top-module", "DitDahA1VectorLsuHarness",
            "--Mdir", work_dir / "obj",
            *sv_files, b_sv, b_cpp,
        ]
        sim_bin = compile_sim(command, rtl_dir, bench, work_dir)
    compile_sec = round(monotonic() - t0, 3)

    t0 = monotonic()
    res = vd.run_cmd([str(sim_bin)], timeout=120)
    sim_sec = round(monotonic() - t0, 3)
    print(res.stdout.strip())
    assert "WIDE_FASTPATH_EQUIV_PASS" in res.stdout
    return {
        "passed": True,
        "seconds": round(monotonic() - t_start, 3),
        "timing": {"compile": compile_sec, "sim": sim_sec},
    }


def build_vstart_megapage_preempt_asm(enable_async_mtie: bool = False) -> str:
    """Sv39 RVV LMUL=8 (VLEN=256, vl=256) cross-4KiB/2MiB-split page-fault, vstart, SFENCE.VMA, sret & timer preemption."""
    mtie_setup = "    li t0, (1 << 7)\n    csrs mie, t0" if enable_async_mtie else "    # Async MTIE disabled in deterministic Spike/Sail diff run"
    return (r"""
.section .text.init
.globl _start
_start:
    # M-mode trap handler and stack (0x80009800)
    la t0, m_trap_handler
    csrw mtvec, t0
    li t0, 0x80009800
    csrw mscratch, t0
    li t0, 0x80009f00
    sd zero, 0(t0)

    # Enable VS=Initial, FS=Initial and verify VLENB == 32 (VLEN=256)
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0
    csrr t0, vlenb
    li t1, 32
    bne t0, t1, m_fail

    # Initialize valid vtype before enabling async MTIE
    li t0, 256
    vsetvli t1, t0, e8, m8, ta, ma
    bne t1, t0, m_fail

    # Delegate Load/Store Page Faults (13, 15) and STIP (5) to S-mode
    li t0, (1 << 13) | (1 << 15)
    csrw medeleg, t0
    li t0, (1 << 5)
    csrw mideleg, t0

    # Open PMP0 across all memory
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x1F
    csrw pmpcfg0, t0

    # Zero Sv39 page tables at 0x80010000 (L2), 0x80011000 (L1), 0x80012000 (L0_A), 0x80013000 (L0_B)
    li t0, 0x80010000
    li t1, 0x80014000
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 1b

    # L2[2] -> L1 (0x80011000)
    li t0, 0x80010000 + (2 * 8)
    li t1, ((0x80011000 >> 12) << 10) | 0x01
    sd t1, 0(t0)

    # L1[0] -> L0_A (0x80012000)
    li t0, 0x80011000
    li t1, ((0x80012000 >> 12) << 10) | 0x01
    sd t1, 0(t0)

    # L1[1] -> 2 MiB megapage leaf PTE: VA 0x80200000..0x803FFFFF -> PA 0x80000000..0x801FFFFF (RWXAD)
    li t0, 0x80011000 + (1 * 8)
    li t1, ((0x80000000 >> 12) << 10) | 0xCF
    sd t1, 0(t0)

    # Map L0_A pages 0..19 (0x80000000..0x80013FFF) RWXAD, leaving page 5 (0x80005000) UNMAPPED (V=0)
    li t2, 0
    li t3, 20
    li t4, 0x80012000
2:
    li t5, 5
    beq t2, t5, 3f
    li t5, 0x80000
    add t5, t5, t2
    slli t5, t5, 10
    ori t5, t5, 0xCF
    sd t5, 0(t4)
3:
    addi t4, t4, 8
    addi t2, t2, 1
    blt t2, t3, 2b

    # Seed golden 256-byte pattern at 0x80006000: pat[i] = ((i ^ 0x5A) & 0x7F) | 0x40 (range 0x40..0xBF)
    li t0, 0x80006000
    li t1, 0
    li t2, 256
4:
    xori t3, t1, 0x5A
    andi t3, t3, 0x7F
    ori t3, t3, 0x40
    add t4, t0, t1
    sb t3, 0(t4)
    addi t1, t1, 1
    blt t1, t2, 4b

    # Poison physical page 4 tail (0x80004FE0..0x80004FFF) and page 5 head (0x80005000..0x8000510F) with 0xFF
    li t0, 0x80004FE0
    li t1, 0x80005110
    li t2, 0xFF
5:
    sb t2, 0(t0)
    addi t0, t0, 1
    blt t0, t1, 5b

    # Zero S-mode telemetry block at 0x80008C00
    li t0, 0x80008C00
    li t1, 0x80008C80
6:
    sd zero, 0(t0)
    addi t0, t0, 8
    blt t0, t1, 6b

    # Enable Sv39 translation
    li t0, (8 << 60) | (0x80010000 >> 12)
    csrw satp, t0
    sfence.vma

    # Configure S-mode trap handler and stack
    la t0, s_trap_handler
    csrw stvec, t0
    li t0, 0x80008800
    csrw sscratch, t0

    # Async MTIE setup (enabled in wide hardware preemption run)
__MTIE_SETUP__

    # Drop to S-mode
    csrr t0, mstatus
    li t1, ~(3 << 11)
    and t0, t0, t1
    li t1, (1 << 11)
    or t0, t0, t1
    csrw mstatus, t0
    la t0, smode_main
    csrw mepc, t0
    mret

smode_main:
    li s9, 0x80008C00

    # Load golden 256-byte pattern into v8..v15 (LMUL=8, e8, vl=256)
    li t0, 256
    vsetvli t1, t0, e8, m8, ta, ma
    bne t1, t0, s_fail
    li a1, 0x80006000
    vle8.v v8, (a1)

    # ------------------------------------------------------------------
    # Case A: Unaligned vse8.v (LMUL=8, vl=256) at 0x80004FF0 straddling
    # 4 KiB page boundary (page 5 V=0) -> Store Page Fault at vstart=16
    # (240 bytes remaining), trap maps page 5 + SFENCE.VMA + sret resume
    # ------------------------------------------------------------------
    li t0, 0x80012000 + (5 * 8)
    sd t0, 48(s9)
    li t0, ((0x80005000 >> 12) << 10) | 0xCF
    sd t0, 56(s9)
    sd zero, 64(s9)
    sd zero, 24(s9)

    li a0, 0x80004FF0
    vse8.v v8, (a0)

    # Verify exact Store Page Fault telemetry and vstart cleared
    ld t0, 0(s9);  li t1, 15;         bne t0, t1, s_fail
    ld t0, 8(s9);  li t1, 0x80005000; bne t0, t1, s_fail
    ld t0, 16(s9); li t1, 16;         bne t0, t1, s_fail
    ld t0, 24(s9); li t1, 1;          bne t0, t1, s_fail
    csrr t0, vstart; bnez t0, s_fail

    # Verify guard bytes before (0x80004FE0..0x80004FEF) and after (0x800050F0..0x800050FF) remain 0xFF
    li a2, 0x80004FE0; li a3, 16;  li a4, 0xFF; call verify_const
    li a2, 0x800050F0; li a3, 16;  li a4, 0xFF; call verify_const
    # Verify ALL 256 stored bytes (0x80004FF0..0x800050EF) match golden pattern at 0x80006000
    li a2, 0x80004FF0; li a3, 0x80006000; li a4, 256; call verify_eq

    # ------------------------------------------------------------------
    # Case B: Odd-unaligned vle8.v (LMUL=8, vl=256) at 0x80004FF3 with
    # page 5 unmapped (V=0) -> Load Page Fault at vstart=13 (243 bytes)
    # ------------------------------------------------------------------
    li t0, 0x80012000 + (5 * 8)
    sd zero, 0(t0)
    sfence.vma

    li t0, 256
    vsetvli t1, t0, e8, m8, ta, ma
    vmv.v.i v16, -1

    li t0, 0x80012000 + (5 * 8)
    sd t0, 48(s9)
    li t0, ((0x80005000 >> 12) << 10) | 0xCF
    sd t0, 56(s9)
    sd zero, 64(s9)
    sd zero, 24(s9)

    li a0, 0x80004FF3
    vle8.v v16, (a0)

    ld t0, 0(s9);  li t1, 13;         bne t0, t1, s_fail
    ld t0, 8(s9);  li t1, 0x80005000; bne t0, t1, s_fail
    ld t0, 16(s9); li t1, 13;         bne t0, t1, s_fail
    ld t0, 24(s9); li t1, 1;          bne t0, t1, s_fail
    csrr t0, vstart; bnez t0, s_fail

    li a5, 0x80006200
    vse8.v v16, (a5)
    # First 253 bytes equal golden[3..255], last 3 bytes equal 0xFF guard from 0x800050F0..0x800050F2
    li a2, 0x80006200; li a3, 0x80006003; li a4, 253; call verify_eq
    li a2, 0x800062FD; li a3, 3;          li a4, 0xFF; call verify_const

    # ------------------------------------------------------------------
    # Case C: 2 MiB megapage warm-up -> split to 4 KiB pages (W=0 on new
    # upper PA 0x80007000) + SFENCE.VMA + vse8.v (LMUL=8, vstart=16) +
    # STIP timer preemption on sret resume
    # ------------------------------------------------------------------
    # Warm up DTLB/STLB/VTLB via 2 MiB megapage L1[1] at VA 0x80204FF0
    li a0, 0x80204FF0
    vle8.v v24, (a0)
    vse8.v v24, (a0)

    # Mark old megapage upper PA 0x80005000..0x8000510F with 0xCC sentinel
    li a2, 0x80005000; li a3, 0x110; li a4, 0xCC; call fill_const
    # Poison lower PA tail 0x80004FE0..0x80004FFF and NEW upper PA 0x80007000..0x8000710F with 0xFF
    li a2, 0x80004FE0; li a3, 0x20;  li a4, 0xFF; call fill_const
    li a2, 0x80007000; li a3, 0x110; li a4, 0xFF; call fill_const

    # Build L0_B (0x80013000): page 4 -> PA 0x80004000 (RW), page 5 -> PA 0x80007000 (RO, W=0)
    li t0, 0x80013000 + (4 * 8)
    li t1, ((0x80004000 >> 12) << 10) | 0xC7
    sd t1, 0(t0)
    li t0, 0x80013000 + (5 * 8)
    li t1, ((0x80007000 >> 12) << 10) | 0xC3
    sd t1, 0(t0)

    # Replace 2 MiB megapage L1[1] with pointer to L0_B and flush TLBs
    li t0, 0x80011000 + (1 * 8)
    li t1, ((0x80013000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    sfence.vma

    # Configure S-mode trap handler to upgrade L0_B[5] -> RW and arm STIP before sret
    li t0, 0x80013000 + (5 * 8)
    sd t0, 48(s9)
    li t0, ((0x80007000 >> 12) << 10) | 0xC7
    sd t0, 56(s9)
    li t0, 1
    sd t0, 64(s9)
    sd zero, 24(s9)
    sd zero, 32(s9)
    sd zero, 40(s9)

    li t0, 256
    vsetvli t1, t0, e8, m8, ta, ma
    li a0, 0x80204FF0
    vse8.v v8, (a0)

    # Verify Store Page Fault (vstart=16) AND STIP preemption right on resumed vse8.v (stip_vstart=16)
    ld t0, 0(s9);  li t1, 15;         bne t0, t1, s_fail
    ld t0, 8(s9);  li t1, 0x80205000; bne t0, t1, s_fail
    ld t0, 16(s9); li t1, 16;         bne t0, t1, s_fail
    ld t0, 24(s9); li t1, 1;          bne t0, t1, s_fail
    ld t0, 32(s9); li t1, 1;          bne t0, t1, s_fail
    ld t0, 40(s9); li t1, 16;         bne t0, t1, s_fail
    csrr t0, vstart; bnez t0, s_fail

    # Verify lower 16 bytes on PA 0x80004FF0, upper 240 bytes on NEW PA 0x80007000, guards, and untouched old PA 0x80005000
    li a2, 0x80004FE0; li a3, 16;          li a4, 0xFF; call verify_const
    li a2, 0x80004FF0; li a3, 0x80006000;  li a4, 16;   call verify_eq
    li a2, 0x80007000; li a3, 0x80006010;  li a4, 240;  call verify_eq
    li a2, 0x800070F0; li a3, 16;          li a4, 0xFF; call verify_const
    li a2, 0x80005000; li a3, 0x110;       li a4, 0xCC; call verify_const

    # ------------------------------------------------------------------
    # Case D: Post-split vle8.v (LMUL=8, vl=256) at VA 0x80204FF0 with
    # L0_B[5] V=0 -> Load Page Fault (vstart=16) + STIP preemption + sret
    # ------------------------------------------------------------------
    li t0, 0x80013000 + (5 * 8)
    sd zero, 0(t0)
    sfence.vma

    li t0, 256
    vsetvli t1, t0, e8, m8, ta, ma
    vmv.v.i v24, -1

    li t0, 0x80013000 + (5 * 8)
    sd t0, 48(s9)
    li t0, ((0x80007000 >> 12) << 10) | 0xC7
    sd t0, 56(s9)
    li t0, 1
    sd t0, 64(s9)
    sd zero, 24(s9)
    sd zero, 32(s9)
    sd zero, 40(s9)

    li a0, 0x80204FF0
    vle8.v v24, (a0)

    ld t0, 0(s9);  li t1, 13;         bne t0, t1, s_fail
    ld t0, 8(s9);  li t1, 0x80205000; bne t0, t1, s_fail
    ld t0, 16(s9); li t1, 16;         bne t0, t1, s_fail
    ld t0, 24(s9); li t1, 1;          bne t0, t1, s_fail
    ld t0, 32(s9); li t1, 1;          bne t0, t1, s_fail
    ld t0, 40(s9); li t1, 16;         bne t0, t1, s_fail
    csrr t0, vstart; bnez t0, s_fail

    li a5, 0x80006400
    vse8.v v24, (a5)
    li a2, 0x80006400; li a3, 0x80006000; li a4, 256; call verify_eq

    # All checks passed -> exit via M-mode ecall a7=99
    li a7, 99
    ecall

s_fail:
    li a7, 98
    ecall

# Helper: fill [a2 .. a2+a3) with byte a4
fill_const:
    li t0, 0
1:
    add t1, a2, t0
    sb a4, 0(t1)
    addi t0, t0, 1
    blt t0, a3, 1b
    ret

# Helper: verify [a2 .. a2+a3) all equal byte a4
verify_const:
    li t0, 0
1:
    add t1, a2, t0
    lbu t2, 0(t1)
    bne t2, a4, s_fail
    addi t0, t0, 1
    blt t0, a3, 1b
    ret

# Helper: verify [a2 .. a2+a4) == [a3 .. a3+a4)
verify_eq:
    li t0, 0
1:
    add t1, a2, t0
    add t2, a3, t0
    lbu t3, 0(t1)
    lbu t4, 0(t2)
    bne t3, t4, s_fail
    addi t0, t0, 1
    blt t0, a4, 1b
    ret

.align 4
s_trap_handler:
    csrrw sp, sscratch, sp
    sd t0, 0(sp)
    sd t1, 8(sp)
    sd t2, 16(sp)
    sd t3, 24(sp)
    sd t4, 32(sp)
    sd t5, 40(sp)
    sd t6, 48(sp)
    sd a7, 56(sp)

    csrr t1, scause
    li t6, 0x80008C00
    li t0, 15
    beq t1, t0, s_handle_pf
    li t0, 13
    beq t1, t0, s_handle_pf
    li t0, (1 << 63) | 5
    beq t1, t0, s_handle_stip
    j s_fail

s_handle_pf:
    csrr t2, stval
    csrr t3, vstart
    sd t1, 0(t6)
    sd t2, 8(t6)
    sd t3, 16(t6)
    ld t4, 24(t6)
    addi t4, t4, 1
    sd t4, 24(t6)

    # Save vector CSRs and all 32 vector registers, then clobber v0..v31 with 0xFF
    sd t3, 64(sp)
    csrr t0, vcsr;  sd t0, 72(sp)
    csrr t0, vl;    sd t0, 80(sp)
    csrr t0, vtype; sd t0, 88(sp)
    csrw vstart, zero

    li t0, 0x80008000
    csrr t1, vlenb
    slli t1, t1, 3
    vs8r.v v0, (t0);  add t0, t0, t1
    vs8r.v v8, (t0);  add t0, t0, t1
    vs8r.v v16, (t0); add t0, t0, t1
    vs8r.v v24, (t0)

    vsetvli zero, zero, e8, m8, ta, ma
    vmv.v.i v0, -1
    vmv.v.i v8, -1
    vmv.v.i v16, -1
    vmv.v.i v24, -1

    # Map/upgrade target PTE and execute SFENCE.VMA
    ld t2, 48(t6)
    ld t3, 56(t6)
    sd t3, 0(t2)
    sfence.vma

    # Optionally arm delegated STIP before sret to preempt right on resumed instruction
    ld t4, 64(t6)
    beqz t4, 1f
    sd zero, 64(t6)
    li a7, 1
    ecall
    li t0, (1 << 5)
    csrs sie, t0
    csrs sstatus, t0
1:
    # Restore all 32 vector registers and exact vector CSRs including non-zero vstart
    li t0, 0x80008000
    csrr t1, vlenb
    slli t1, t1, 3
    vl8r.v v0, (t0);  add t0, t0, t1
    vl8r.v v8, (t0);  add t0, t0, t1
    vl8r.v v16, (t0); add t0, t0, t1
    vl8r.v v24, (t0)

    ld t2, 80(sp)
    ld t3, 88(sp)
    vsetvl zero, t2, t3
    ld t0, 72(sp)
    csrw vcsr, t0
    ld t0, 64(sp)
    csrw vstart, t0

    ld t0, 0(sp)
    ld t1, 8(sp)
    ld t2, 16(sp)
    ld t3, 24(sp)
    ld t4, 32(sp)
    ld t5, 40(sp)
    ld t6, 48(sp)
    ld a7, 56(sp)
    csrrw sp, sscratch, sp
    sret

s_handle_stip:
    csrr t3, vstart
    sd t3, 40(t6)
    ld t4, 32(t6)
    addi t4, t4, 1
    sd t4, 32(t6)

    # Clear STIP via M-mode ecall
    li a7, 2
    ecall

    # Save/clobber-with-0xFF/restore v0..v31 and non-zero vstart + SFENCE.VMA
    sd t3, 64(sp)
    csrr t0, vcsr;  sd t0, 72(sp)
    csrr t0, vl;    sd t0, 80(sp)
    csrr t0, vtype; sd t0, 88(sp)
    csrw vstart, zero

    li t0, 0x80008000
    csrr t1, vlenb
    slli t1, t1, 3
    vs8r.v v0, (t0);  add t0, t0, t1
    vs8r.v v8, (t0);  add t0, t0, t1
    vs8r.v v16, (t0); add t0, t0, t1
    vs8r.v v24, (t0)

    vsetvli zero, zero, e8, m8, ta, ma
    vmv.v.i v0, -1
    vmv.v.i v8, -1
    vmv.v.i v16, -1
    vmv.v.i v24, -1
    sfence.vma

    li t0, 0x80008000
    csrr t1, vlenb
    slli t1, t1, 3
    vl8r.v v0, (t0);  add t0, t0, t1
    vl8r.v v8, (t0);  add t0, t0, t1
    vl8r.v v16, (t0); add t0, t0, t1
    vl8r.v v24, (t0)

    ld t2, 80(sp)
    ld t3, 88(sp)
    vsetvl zero, t2, t3
    ld t0, 72(sp)
    csrw vcsr, t0
    ld t0, 64(sp)
    csrw vstart, t0

    ld t0, 0(sp)
    ld t1, 8(sp)
    ld t2, 16(sp)
    ld t3, 24(sp)
    ld t4, 32(sp)
    ld t5, 40(sp)
    ld t6, 48(sp)
    ld a7, 56(sp)
    csrrw sp, sscratch, sp
    sret

.align 4
m_trap_handler:
    csrrw sp, mscratch, sp
    sd t0, 0(sp)
    sd t1, 8(sp)
    sd t2, 16(sp)
    sd t3, 24(sp)
    sd t4, 32(sp)
    sd t5, 40(sp)

    csrr t0, mcause
    li t1, 9
    beq t0, t1, m_handle_ecall
    li t1, (1 << 63) | 7
    beq t0, t1, m_handle_mtip
    j m_fail

m_handle_ecall:
    li t1, 99
    beq a7, t1, m_pass
    li t1, 98
    beq a7, t1, m_fail
    li t1, 1
    beq a7, t1, 1f
    li t1, 2
    beq a7, t1, 2f
    j m_fail
1:
    li t0, (1 << 5)
    csrs mip, t0
    j 3f
2:
    li t0, (1 << 5)
    csrc mip, t0
3:
    csrr t0, mepc
    addi t0, t0, 4
    csrw mepc, t0
    j m_ret

m_handle_mtip:
    # Acknowledge external timer IRQ and count async preemptions
    li t0, 0x10000000
    sd zero, 0(t0)
    li t0, 0x80009f00
    ld t1, 0(t0)
    addi t1, t1, 1
    sd t1, 0(t0)

    # Save/clobber-with-0xFF/restore v0..v31 and exact vstart in isolated M-mode buffer 0x80009000
    csrr t0, vstart; sd t0, 48(sp)
    csrr t0, vcsr;   sd t0, 56(sp)
    csrr t0, vl;     sd t0, 64(sp)
    csrr t0, vtype;  sd t0, 72(sp)
    csrw vstart, zero

    li t0, 0x80009000
    csrr t1, vlenb
    slli t1, t1, 3
    vs8r.v v0, (t0);  add t0, t0, t1
    vs8r.v v8, (t0);  add t0, t0, t1
    vs8r.v v16, (t0); add t0, t0, t1
    vs8r.v v24, (t0)

    vsetvli zero, zero, e8, m8, ta, ma
    vmv.v.i v0, -1
    vmv.v.i v8, -1
    vmv.v.i v16, -1
    vmv.v.i v24, -1

    li t0, 0x80009000
    csrr t1, vlenb
    slli t1, t1, 3
    vl8r.v v0, (t0);  add t0, t0, t1
    vl8r.v v8, (t0);  add t0, t0, t1
    vl8r.v v16, (t0); add t0, t0, t1
    vl8r.v v24, (t0)

    ld t2, 64(sp)
    ld t3, 72(sp)
    vsetvl zero, t2, t3
    ld t0, 56(sp)
    csrw vcsr, t0
    ld t0, 48(sp)
    csrw vstart, t0

m_ret:
    ld t0, 0(sp)
    ld t1, 8(sp)
    ld t2, 16(sp)
    ld t3, 24(sp)
    ld t4, 32(sp)
    ld t5, 40(sp)
    csrrw sp, mscratch, sp
    mret

m_pass:
    la t0, tohost
    li t1, 1
    sd t1, 0(t0)
1:  j 1b

m_fail:
    la t0, tohost
    li t1, 3
    sd t1, 0(t0)
2:  j 2b
""").replace("__MTIE_SETUP__", mtie_setup)


def run_vstart_megapage_regression(
    rtl_root: Path,
    base_config: Path,
    out_dir: Path,
    build_jobs: int = 4,
    run_sail: bool = True,
) -> dict[str, Any]:
    """Verify RVV LMUL=8 (VLEN=256) cross-4KiB/2MiB-split page faults, vstart, SFENCE.VMA, sret & timer preemption."""
    t_start = monotonic()
    out_dir.mkdir(parents=True, exist_ok=True)
    base = json.loads(base_config.read_text())
    base = base.get("parameters", base)

    def _build_profile(tag: str, axi_bits: int, mem_bits: int) -> tuple[Path, float]:
        rdir = rtl_root / f"rtl_{tag}"
        if (rdir / "filelist.f").is_file():
            return rdir, 0.0
        t0 = monotonic()
        cfg = copy.deepcopy(base)
        cfg.update(
            hartCount=1,
            axiDataBits=axi_bits,
            pmpEntries=16,
            localInterruptBase=None,
            enableUserMode=True,
            enableSupervisorMode=True,
            enableInterrupts=True,
            virtualAddressBits=39,
            iTlbEntries=4,
            dTlbEntries=4,
            l2TlbEntries=16,
            floatingPointBits=64,
            enableVector=True,
            vectorVlen=256,
            vectorDlen=256,
            vectorMemBits=mem_bits,
            vectorQueueEntries=8,
            enableZvfhmin=True,
            enableZvbb=True,
            iCacheBytes=8192,
            dCacheBytes=8192,
            dCacheWriteback=False,
            l2CacheBytes=0,
        )
        cfg_path = rtl_root / f"cfg_{tag}.json"
        cfg_path.parent.mkdir(parents=True, exist_ok=True)
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        vd.run_cmd(
            ["build-ditdah-a1", "--trace", "--config", str(cfg_path), "--output", str(rdir)],
            timeout=300,
        )
        return rdir, round(monotonic() - t0, 3)

    rtl_diff, rtl_diff_s = _build_profile("256_256_sv39_diff", 64, 64)
    rtl_wide, rtl_wide_s = _build_profile("256_256_sv39_wide", 256, 256)

    t0 = monotonic()
    sim_diff, _ = _compile_diff_sim(rtl_diff, out_dir / "sim_diff", build_jobs)
    comp_diff_s = round(monotonic() - t0, 3)
    t0 = monotonic()
    sim_wide, _ = _compile_diff_sim(rtl_wide, out_dir / "sim_wide", build_jobs)
    comp_wide_s = round(monotonic() - t0, 3)

    asm_diff = build_vstart_megapage_preempt_asm(enable_async_mtie=False)
    elf_path, bin_path = vd.assemble_elf(asm_diff, out_dir / "elf_diff", name="rvv_vstart_megapage_diff")
    asm_wide = build_vstart_megapage_preempt_asm(enable_async_mtie=True)
    _, bin_wide = vd.assemble_elf(asm_wide, out_dir / "elf_wide", name="rvv_vstart_megapage_wide")

    # Run A: exact Spike differential trace (+ optional Sail) with DTLB/STLB/VTLB + L1 caches + delegated STIP
    t0 = monotonic()
    dut_diff = vd.run_dut_trace(sim_diff, bin_path, out_dir / "diff_dut.jsonl", max_cycles=500000)
    sim_diff_s = round(monotonic() - t0, 3)
    t0 = monotonic()
    ref_events = vd.run_spike_trace(elf_path, 256, out_dir / "diff_spike.log")
    spike_s = round(monotonic() - t0, 3)
    stats = vd.compare_traces(dut_diff, ref_events, 256)

    pf_causes = [e["cause"] for e in dut_diff if e["trap"] and e["cause"] in (13, 15)]
    pf_vstarts = [e["vstart"] for e in dut_diff if e["trap"] and e["cause"] in (13, 15)]
    stip_traps = [e for e in dut_diff if e["trap"] and e["cause"] == ((1 << 63) | 5)]
    assert pf_causes == [15, 13, 15, 13], f"Unexpected page-fault causes: {pf_causes}"
    assert pf_vstarts == [16, 13, 16, 16], f"Unexpected page-fault vstart values: {pf_vstarts}"
    assert len(stip_traps) == 2 and all(e["vstart"] == 16 for e in stip_traps), (
        f"Expected 2 STIP preemptions at vstart=16, got {[(e['cause'], e['vstart']) for e in stip_traps]}"
    )

    sail_s = 0.0
    if run_sail:
        t0 = monotonic()
        vd.run_sail_check(elf_path, 256, out_dir / "sail", expected_final_vrf=stats["final_vrf"])
        sail_s = round(monotonic() - t0, 3)

    # Run B: 256-bit native wide vector burst + shiftedWindow + async hardware MTIP preemption every 1217 cycles
    t0 = monotonic()
    dut_wide = vd.run_dut_trace(
        sim_wide, bin_wide, out_dir / "wide_preempt_dut.jsonl", max_cycles=800000, timer_period=1217,
    )
    sim_wide_s = round(monotonic() - t0, 3)
    mtip_traps = [e for e in dut_wide if e["trap"] and e["cause"] == ((1 << 63) | 7)]
    wide_pf_vstarts = [e["vstart"] for e in dut_wide if e["trap"] and e["cause"] in (13, 15)]
    wide_stip_traps = [e for e in dut_wide if e["trap"] and e["cause"] == ((1 << 63) | 5)]
    assert len(mtip_traps) >= 10, f"Expected >=10 async MTIP preemptions, got {len(mtip_traps)}"
    assert wide_pf_vstarts == [16, 13, 16, 16], f"Unexpected wide page-fault vstart values: {wide_pf_vstarts}"
    assert len(wide_stip_traps) == 2 and all(e["vstart"] == 16 for e in wide_stip_traps)

    sec = round(monotonic() - t_start, 3)
    print(
        f"[VSTART+MEGAPAGE PASS] VLEN=256 LMUL=8: diff_commits={stats['commits']} "
        f"vec_mem_txns={stats['vec_mem_txns']} pf_vstarts={pf_vstarts} "
        f"stip={len(stip_traps)} wide_async_mtip={len(mtip_traps)} ({sec:.2f}s)"
    )
    return {
        "passed": True,
        "commits": stats["commits"],
        "vreg_updates": stats["vreg_updates"],
        "vec_mem_txns": stats["vec_mem_txns"],
        "pf_causes": pf_causes,
        "pf_vstarts": pf_vstarts,
        "stip_preemptions": len(stip_traps),
        "wide_commits": len(dut_wide),
        "wide_async_mtip_preemptions": len(mtip_traps),
        "seconds": sec,
        "timing": {
            "rtl_diff": rtl_diff_s,
            "rtl_wide": rtl_wide_s,
            "compile_diff": comp_diff_s,
            "compile_wide": comp_wide_s,
            "sim_diff": sim_diff_s,
            "spike": spike_s,
            "sail": sail_s,
            "sim_wide": sim_wide_s,
        },
    }


def _run_lsu_case(
    prof_name: str,
    vlen: int,
    dlen: int,
    cname: str,
    asm_src: str,
    sim_bin: Path,
    cdir: Path,
    run_sail: bool,
) -> dict[str, Any]:
    t_case = monotonic()
    timing: dict[str, float] = {}
    asm_exp = asm_src.replace("EXPECTED_VLENB", str(vlen // 8))

    t0 = monotonic()
    elf_path, bin_path = vd.assemble_elf(asm_exp, cdir / "elf", name=cname)
    timing["assemble"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    dut_events = vd.run_dut_trace(sim_bin, bin_path, cdir / f"{cname}_dut.jsonl", max_cycles=500000)
    timing["sim"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    ref_events = vd.run_spike_trace(elf_path, vlen, cdir / f"{cname}_spike.log")
    timing["spike"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    stats = vd.compare_traces(dut_events, ref_events, vlen)
    timing["diff_check"] = round(monotonic() - t0, 3)

    if run_sail:
        t0 = monotonic()
        vd.run_sail_check(elf_path, vlen, cdir / "sail", expected_final_vrf=stats["final_vrf"])
        timing["sail"] = round(monotonic() - t0, 3)

    sec = round(monotonic() - t_case, 3)
    print(
        f"[LSU DIFF PASS] {cname} {vlen}/{dlen}: "
        f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
        f"vec_mem_txns={stats['vec_mem_txns']} (Spike+{'Sail' if run_sail else 'no-Sail'}, {sec:.2f}s)"
    )
    return {
        "commits": stats["commits"],
        "vreg_updates": stats["vreg_updates"],
        "vec_mem_txns": stats["vec_mem_txns"],
        "seconds": sec,
        "timing": timing,
    }


def lint_rtl_dir(rtl_dir: Path, top: str = "DitDahA1") -> float:
    t0 = monotonic()
    sv_files = [
        str((rtl_dir / name).resolve())
        for name in (rtl_dir / "filelist.f").read_text().splitlines()
        if name.strip() and not name.startswith("ref_")
    ]
    vd.run_cmd(
        ["verilator", "--lint-only", "-Wno-fatal", f"-I{rtl_dir.resolve()}", "--top-module", top, *sv_files],
        timeout=180,
    )
    sec = round(monotonic() - t0, 3)
    print(f"[LINT PASS] {rtl_dir.name} ({top}, {len(sv_files)} SV files, {sec:.2f}s)")
    return sec


def native_row_program() -> str:
    """Check masked shifted loads, restart and both halves of split stores."""
    text = r"""
.option norvc
.section .text.init
.globl _start
_start:
    li t0, 0x200
    csrs mstatus, t0
    la t0, fail
    csrw mtvec, t0
"""
    for size, scalar in [(1, "lbu"), (2, "lhu"), (4, "lwu"), (8, "ld")]:
        bits = size * 8
        sentinel = int("55" * size, 16)
        value = int("11" * size, 16)
        text += f"""
    li s0, 0
1:  la a0, source
    la a1, target
    add a0, a0, s0
    add a1, a1, s0
    vsetvli a2, zero, e{bits}, m2, tu, mu
    vid.v v8
    vse{bits}.v v8, (a1)
    vle{bits}.v v4, (a1)
    vadd.vi v6, v4, 3
    vse{bits}.v v6, (a1)
    mv t0, a1
    li t1, 0
4:  {scalar} t2, 0(t0)
    addi t3, t1, 3
    bne t2, t3, fail
    addi t0, t0, {size}
    addi t1, t1, 1
    bne t1, a2, 4b
    li t0, {sentinel}
    vmv.v.x v4, t0
    vse{bits}.v v4, (a1)
    vand.vi v8, v8, 1
    vmseq.vi v0, v8, 0
    vle{bits}.v v4, (a0), v0.t
    vadd.vi v6, v4, 3
    vse{bits}.v v6, (a1), v0.t
    mv t0, a1
    li t1, 0
2:  {scalar} t2, 0(t0)
    li t3, {value + 3}
    bne t2, t3, fail
    {scalar} t2, {size}(t0)
    li t3, {sentinel}
    bne t2, t3, fail
    addi t0, t0, {2 * size}
    addi t1, t1, 2
    bne t1, a2, 2b
    vle{bits}ff.v v4, (a0)
    csrr t0, vl
    bne t0, a2, fail
    vadd.vi v6, v4, 5
    li t0, {16 // size}
    csrw vstart, t0
    vse{bits}.v v6, (a1)
    csrr t0, vstart
    bnez t0, fail
    {scalar} t2, 0(a1)
    li t3, {value + 3}
    bne t2, t3, fail
    {scalar} t2, 16(a1)
    li t3, {value + 5}
    bne t2, t3, fail
    {scalar} t2, {32 - size}(a1)
    bne t2, t3, fail
    addi s0, s0, {size}
    li t0, 32
    bne s0, t0, 1b
"""
    return text + r"""
    li a0, 1
    j finish
fail:
    li a0, 3
finish:
    la t0, tohost
    sd a0, 0(t0)
3:  j 3b
.data
.balign 4096
.space 4080
source:
    .fill 64, 1, 0x11
.balign 4096
.space 4080
target:
    .space 64
"""


def verify_native_rows(base_config: Path, work: Path, build_jobs: int) -> dict[str, Any]:
    work.mkdir(parents=True, exist_ok=True)
    base = json.loads(base_config.read_text())
    cfg = base.get("parameters", base)
    # Keep the completion word outside the writeback cache.
    ram = dict(readable=True, writable=True, executable=True, device=False,
               atomic=True, dataCacheable=True)
    cfg.update(
        axiDataBits=128, issueWidth=3, localInterruptBase=None,
        enableVector=True, vectorVlen=128, vectorDlen=128, vectorMemBits=128,
        vectorQueueEntries=8, floatingPointBits=64, enableMisaligned=True,
        iCacheBytes=8192, dCacheBytes=32768, dCacheWriteback=True, dCacheWriteAllocate=True,
        memoryRegions=[
            dict(ram, base=str(vd.RAM_BASE), size="4096"),
            dict(base=str(vd.TOHOST_ADDR), size="4096", readable=True, writable=True,
                 executable=False, device=True, atomic=False, dataCacheable=False),
            dict(ram, base=str(vd.TOHOST_ADDR + 4096), size=str(vd.RAM_SIZE - 8192)),
        ],
    )
    config = work / "config.json"
    config.write_text(json.dumps(cfg, indent=2) + "\n")
    rtl = work / "rtl"
    vd.run_cmd(["build-ditdah-a1", "--trace", "--config", str(config), "--output", str(rtl)], timeout=300)
    sim, _ = vd.compile_dut_sim(rtl, work / "sim", build_jobs)
    _, image = vd.assemble_elf(native_row_program(), work / "elf")
    events = vd.run_dut_trace(sim, image, work / "trace.jsonl", max_cycles=400000)
    assert events and not any(e["trap"] for e in events)
    result = {"commits": len(events), "element_bits": [8, 16, 32, 64], "offset_cases": 60}
    (work / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"NATIVE_ROWS_PASS commits={len(events)} offset_cases=60")
    return result


def main() -> None:
    t_total = monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-lsu"))
    parser.add_argument("--rtl-root", type=Path, default=None)
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--skip-sail", action="store_true")
    parser.add_argument("--skip-2048", action="store_true")
    parser.add_argument("--skip-wide", action="store_true")
    parser.add_argument("--only-native-rows", action="store_true")
    parser.add_argument("--only-vstart-megapage", action="store_true")
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()

    workers = _resolve_jobs(args.jobs)
    build_jobs = min(4, workers)

    if args.only_native_rows:
        verify_native_rows(args.base_config, args.output, build_jobs)
        return

    if args.only_vstart_megapage:
        rtl_root = args.rtl_root or (args.output / "rtl")
        rtl_root.mkdir(parents=True, exist_ok=True)
        res = run_vstart_megapage_regression(
            rtl_root, args.base_config, args.output / "vstart_megapage", build_jobs, not args.skip_sail,
        )
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / "summary.json").write_text(json.dumps({"vstart_megapage": res}, indent=2) + "\n")
        print("VSTART_MEGAPAGE_REGRESSION_PASS")
        return

    # 1. Verify exact 58 base / 310 mnemonic coverage in generated assembly before running
    asm_unit_strided = build_unit_strided_mask_whole_asm()
    asm_indexed = build_indexed_asm()
    asm_fof_sv39 = build_fof_and_sv39_asm()
    asm_2048 = build_2048_smoke_asm()

    exp_base, exp_all = expected_lsu_inventory()
    covered = extract_mnemonics([asm_unit_strided, asm_indexed, asm_fof_sv39])
    missing = sorted(exp_all - covered)
    assert not missing, f"Missing RVV LSU mnemonics ({len(missing)}): {missing[:20]}"
    covered_base = covered & exp_base
    assert len(covered_base) == 58 and len(covered & exp_all) == 310
    print(f"[INVENTORY PASS] Verified {len(covered_base)}/58 base opcodes and {len(covered & exp_all)}/310 mnemonics")

    rtl_root = args.rtl_root or (args.output / "rtl")
    rtl_root.mkdir(parents=True, exist_ok=True)
    profiles_main = [
        ("128_64", 128, 64, 64),
        ("512_512", 512, 512, 256),
    ]
    profiles_extra = [] if args.skip_2048 else [
        ("2048_512", 2048, 512, 256),
        ("2048_2048", 2048, 2048, 512),
    ]
    needed_build = [p for p in [*profiles_main, *profiles_extra] if not (rtl_root / f"rtl_{p[0]}" / "filelist.f").is_file()]
    bare_dir = rtl_root / "rtl_wide_512"
    need_wide_rtl = (not args.skip_wide) and not (bare_dir / "filelist.f").is_file()

    def _build_wide_rtl() -> float:
        t0 = monotonic()
        base = json.loads(args.base_config.read_text())
        base = base.get("parameters", base)
        cfg = copy.deepcopy(base)
        cfg.update(
            hartCount=1, axiDataBits=64, pmpEntries=16,
            enableUserMode=True, enableSupervisorMode=False, enableInterrupts=True,
            virtualAddressBits=0, floatingPointBits=64,
            enableVector=True, vectorVlen=512, vectorDlen=512, vectorMemBits=256,
            vectorQueueEntries=8, enableZvfhmin=True, enableZvbb=True,
            iCacheBytes=0, dCacheBytes=0, l2CacheBytes=0,
        )
        cfg_path = rtl_root / "cfg_wide_512.json"
        cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
        vd.run_cmd(
            ["build-ditdah-a1", "--no-trace", "--top", "DitDahA1VectorTop",
             "--config", str(cfg_path), "--output", str(bare_dir)],
            timeout=300,
        )
        return round(monotonic() - t0, 3)

    wide_rtl_sec = 0.0
    rtl_jobs = len(needed_build) + (1 if need_wide_rtl else 0)
    if rtl_jobs:
        with ThreadPoolExecutor(max_workers=min(workers, rtl_jobs)) as pool:
            futs = [pool.submit(vd.build_trace_rtl, rtl_root, args.base_config, [p]) for p in needed_build]
            wide_fut = pool.submit(_build_wide_rtl) if need_wide_rtl else None
            for fut in futs:
                fut.result()
            if wide_fut is not None:
                wide_rtl_sec = wide_fut.result()

    sim_profiles = list(profiles_main) + ([] if args.skip_2048 else [("2048_512", 2048, 512, 256)])
    compiled: dict[str, tuple[Path, dict[str, Any], float]] = {}
    for prof_name, _, _, _ in sim_profiles:
        t0 = monotonic()
        sim_bin, meta = _compile_diff_sim(rtl_root / f"rtl_{prof_name}", args.output / f"sim_{prof_name}", build_jobs)
        compiled[prof_name] = (sim_bin, meta, round(monotonic() - t0, 3))

    cases = [
        ("lsu_unit_strided_mask_whole", asm_unit_strided),
        ("lsu_indexed_ord_unord", asm_indexed),
        ("lsu_fof_sv39_pmp_faults", asm_fof_sv39),
    ]
    priority = {"lsu_unit_strided_mask_whole": 0, "lsu_fof_sv39_pmp_faults": 1, "lsu_indexed_ord_unord": 2}
    tasks: list[tuple[int, str, int, int, str, str, Path]] = []
    for prof_name, vlen, dlen, _ in profiles_main:
        pw = 0 if vlen >= 512 else 100
        for cname, asm_src in cases:
            tasks.append((pw + priority.get(cname, 10), prof_name, vlen, dlen, cname, asm_src, args.output / f"{cname}_{prof_name}"))
    if not args.skip_2048:
        tasks.append((5, "2048_512", 2048, 512, "smoke_2048", asm_2048, args.output / "lsu_smoke_2048_512"))
    tasks.sort(key=lambda item: item[0])

    case_results: dict[tuple[str, str], dict[str, Any]] = {}
    wide_summary: dict[str, Any] | None = None
    lint_sec: float | None = None
    extra_tasks = (0 if args.skip_wide else 1) + (0 if args.skip_2048 else 1)
    with ThreadPoolExecutor(max_workers=min(workers, len(tasks) + extra_tasks)) as pool:
        wide_fut = (
            pool.submit(run_standalone_wide_equiv, bare_dir, args.output / "wide_equiv", build_jobs)
            if not args.skip_wide else None
        )
        lint_fut = (
            pool.submit(lint_rtl_dir, rtl_root / "rtl_2048_2048", "DitDahA1")
            if not args.skip_2048 else None
        )
        futs = {
            pool.submit(
                _run_lsu_case,
                prof_name, vlen, dlen, cname, asm_src, compiled[prof_name][0], cdir, not args.skip_sail,
            ): (prof_name, cname)
            for _, prof_name, vlen, dlen, cname, asm_src, cdir in tasks
        }
        for fut, key in futs.items():
            case_results[key] = fut.result()
        if wide_fut is not None:
            wide_summary = wide_fut.result()
            wide_summary["timing"]["rtl_gen"] = wide_rtl_sec
        if lint_fut is not None:
            lint_sec = lint_fut.result()

    summary: dict[str, Any] = {
        "base_opcodes": len(covered_base),
        "mnemonics": len(covered & exp_all),
        "total_seconds": round(monotonic() - t_total, 3),
        "profiles": {},
    }
    for prof_name, vlen, dlen, _ in profiles_main:
        ordered_cases = {cname: case_results[(prof_name, cname)] for cname, _ in cases}
        summary["profiles"][prof_name] = {
            "vlen": vlen,
            "dlen": dlen,
            "compile_seconds": compiled[prof_name][2],
            "commits": sum(c["commits"] for c in ordered_cases.values()),
            "vreg_updates": sum(c["vreg_updates"] for c in ordered_cases.values()),
            "vec_mem_txns": sum(c["vec_mem_txns"] for c in ordered_cases.values()),
            "cases": ordered_cases,
        }
    if not args.skip_2048:
        summary["profiles"]["2048_512"] = {
            "vlen": 2048,
            "dlen": 512,
            "compile_seconds": compiled["2048_512"][2],
            "cases": {"smoke_2048": case_results[("2048_512", "smoke_2048")]},
        }
        summary["lint_2048_seconds"] = lint_sec
    if wide_summary is not None:
        summary["wide_equiv"] = wide_summary
        summary["native_rows"] = verify_native_rows(args.base_config, args.output / "native_rows", build_jobs)
    summary["vstart_megapage"] = run_vstart_megapage_regression(
        rtl_root, args.base_config, args.output / "vstart_megapage", build_jobs, not args.skip_sail,
    )

    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ALL_VECTOR_LSU_TESTS_PASS")


if __name__ == "__main__":
    main()
