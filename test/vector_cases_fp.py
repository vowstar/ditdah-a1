# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Automated RVV 1.0 floating-point and Zvfhmin differential verification suite."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import struct
import sys
import tempfile
from time import monotonic
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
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

ALL_FP_OPCODES: tuple[str, ...] = (
    # Single-width add/sub/mul/div/sqrt (11)
    "vfadd.vv", "vfadd.vf", "vfsub.vv", "vfsub.vf", "vfrsub.vf",
    "vfmul.vv", "vfmul.vf", "vfdiv.vv", "vfdiv.vf", "vfrdiv.vf", "vfsqrt.v",
    # 7-bit reciprocal / rsqrt estimates (2)
    "vfrsqrt7.v", "vfrec7.v",
    # Single-width FMA (16)
    "vfmacc.vv", "vfmacc.vf", "vfnmacc.vv", "vfnmacc.vf",
    "vfmsac.vv", "vfmsac.vf", "vfnmsac.vv", "vfnmsac.vf",
    "vfmadd.vv", "vfmadd.vf", "vfnmadd.vv", "vfnmadd.vf",
    "vfmsub.vv", "vfmsub.vf", "vfnmsub.vv", "vfnmsub.vf",
    # Widening arithmetic & FMA (18)
    "vfwadd.vv", "vfwadd.vf", "vfwadd.wv", "vfwadd.wf",
    "vfwsub.vv", "vfwsub.vf", "vfwsub.wv", "vfwsub.wf",
    "vfwmul.vv", "vfwmul.vf",
    "vfwmacc.vv", "vfwmacc.vf", "vfwnmacc.vv", "vfwnmacc.vf",
    "vfwmsac.vv", "vfwmsac.vf", "vfwnmsac.vv", "vfwnmsac.vf",
    # Min/max, sign-injection, classify (11)
    "vfmin.vv", "vfmin.vf", "vfmax.vv", "vfmax.vf",
    "vfsgnj.vv", "vfsgnj.vf", "vfsgnjn.vv", "vfsgnjn.vf",
    "vfsgnjx.vv", "vfsgnjx.vf", "vfclass.v",
    # Comparisons (10)
    "vmfeq.vv", "vmfeq.vf", "vmfne.vv", "vmfne.vf",
    "vmflt.vv", "vmflt.vf", "vmfle.vv", "vmfle.vf",
    "vmfgt.vf", "vmfge.vf",
    # Conversions (21; includes Zvfhmin on vfwcvt.f.f.v & vfncvt.f.f.w at SEW=16)
    "vfcvt.xu.f.v", "vfcvt.x.f.v", "vfcvt.f.xu.v", "vfcvt.f.x.v",
    "vfcvt.rtz.xu.f.v", "vfcvt.rtz.x.f.v",
    "vfwcvt.xu.f.v", "vfwcvt.x.f.v", "vfwcvt.f.xu.v", "vfwcvt.f.x.v",
    "vfwcvt.f.f.v", "vfwcvt.rtz.xu.f.v", "vfwcvt.rtz.x.f.v",
    "vfncvt.xu.f.w", "vfncvt.x.f.w", "vfncvt.f.xu.w", "vfncvt.f.x.w",
    "vfncvt.f.f.w", "vfncvt.rod.f.f.w", "vfncvt.rtz.xu.f.w", "vfncvt.rtz.x.f.w",
    # Reductions (6)
    "vfredusum.vs", "vfredosum.vs", "vfredmin.vs", "vfredmax.vs",
    "vfwredusum.vs", "vfwredosum.vs",
    # Merge, scalar moves, slide1 (6)
    "vfmerge.vfm", "vfmv.v.f", "vfmv.f.s", "vfmv.s.f",
    "vfslide1up.vf", "vfslide1down.vf",
)
assert len(ALL_FP_OPCODES) == 101


def f32_bits(x: float) -> int:
    return struct.unpack("<I", struct.pack("<f", x))[0]


def f64_bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def wrap_bare_asm(body_lines: list[str], data_lines: list[str]) -> str:
    header = [
        ".section .text.init",
        ".globl _start",
        "_start:",
        "    la t0, trap_handler",
        "    csrw mtvec, t0",
        "    li t0, (1 << 9) | (1 << 13)",
        "    csrs mstatus, t0",
        "    li s0, 0",
        "    li s1, 0",
    ]
    footer = [
        "pass:",
        "    la t0, tohost",
        "    li t1, 1",
        "    sd t1, 0(t0)",
        "1:  j 1b",
        "fail:",
        "    la t0, tohost",
        "    li t1, 3",
        "    sd t1, 0(t0)",
        "2:  j 2b",
        ".align 4",
        "trap_handler:",
        "    csrr s0, mcause",
        "    csrr s1, mtval",
        "    csrr t4, mepc",
        "    addi t4, t4, 4",
        "    csrw mepc, t4",
        "    mret",
        ".section .data",
        ".align 4",
    ]
    return "\n".join(header + body_lines + footer + data_lines) + "\n"


def gen_suite_single_arith() -> str:
    """Exercise all 48 single-width FP32/FP64 arithmetic, FMA, min/max, sgnj, class, and compare ops."""
    # 16 FP32 special & normal values
    f32_a = [
        0x00000000,  # +0.0
        0x80000000,  # -0.0
        0x3f800000,  # +1.0
        0xbf800000,  # -1.0
        0x40200000,  # +2.5
        0xc0700000,  # -3.75
        0x7f800000,  # +Inf
        0xff800000,  # -Inf
        0x7fc12345,  # non-canon qNaN
        0x7f800001,  # sNaN
        0x00000001,  # min +subnormal
        0x80000001,  # min -subnormal
        0x007fffff,  # max +subnormal
        0x00800000,  # min +normal
        0x7f7fffff,  # max finite
        0x3eaaaaab,  # ~1/3
    ]
    f32_b = [
        0x80000000,  # -0.0
        0x00000000,  # +0.0
        0x3fc00000,  # +1.5
        0x40400000,  # +3.0
        0xbf400000,  # -0.75
        0x41100000,  # +9.0
        0xff800000,  # -Inf
        0x7f800000,  # +Inf
        0x40000000,  # +2.0
        0x7fc00000,  # canon qNaN
        0x3f800000,  # +1.0
        0xbf800000,  # -1.0
        0x00800000,  # min +normal
        0x00000001,  # min +subnormal
        0x40000000,  # +2.0
        0x40400000,  # +3.0
    ]
    f32_c = [
        0x3f800000, 0xbf800000, 0x3e800000, 0xbe800000,
        0x40a00000, 0xc0a00000, 0x00000000, 0x80000000,
        0x3f000000, 0xbf000000, 0x00000002, 0x80000002,
        0x7f7fffff, 0xff7fffff, 0x7fc00000, 0x3f800000,
    ]
    # 8 FP64 special & normal values
    f64_a = [
        0x0000000000000000,  # +0.0
        0x8000000000000000,  # -0.0
        0x3ff5555555555555,  # ~4/3
        0xc00e000000000000,  # -3.75
        0x7ff0000000000000,  # +Inf
        0xfff0000000000000,  # -Inf
        0x7ff8123456789abc,  # non-canon qNaN
        0x0000000000000001,  # min +subnormal
    ]
    f64_b = [
        0x8000000000000000,
        0x3ff0000000000000,
        0x4008000000000000,  # 3.0
        0x3fe8000000000000,  # 0.75
        0xfff0000000000000,
        0x7ff0000000000001,  # sNaN
        0x4010000000000000,  # 4.0
        0x7fefffffffffffff,  # max finite
    ]
    f64_c = [
        0x3ff0000000000000,
        0xbff0000000000000,
        0x3fd5555555555555,
        0xc014000000000000,
        0x0000000000000000,
        0x8000000000000000,
        0x3fe0000000000000,
        0x0010000000000000,
    ]

    body: list[str] = []
    # Load FP32 operands (e32, m4 fits 16 elements even at VLEN=128!)
    body += [
        "    la a0, mask_alt",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    li t1, 16",
        "    vsetvli t0, t1, e32, m4, tu, mu",
        "    la a1, f32_a",
        "    la a2, f32_b",
        "    la a3, f32_c",
        "    vle32.v v4, (a1)",
        "    vle32.v v8, (a2)",
        "    vle32.v v12, (a3)",
        "    la a4, scalar_f32",
        "    flw f1, 0(a4)",
        "    fld f2, 8(a4)",  # unboxed FP32 in f2 (upper 32 bits == 0)
    ]

    # Sweep all 5 rounding modes on add/sub/mul/div/sqrt/FMA at SEW=32
    vv_bin = ["vfadd.vv", "vfsub.vv", "vfmul.vv", "vfdiv.vv",
              "vfmin.vv", "vfmax.vv", "vfsgnj.vv", "vfsgnjn.vv", "vfsgnjx.vv"]
    vf_bin = ["vfadd.vf", "vfsub.vf", "vfrsub.vf", "vfmul.vf", "vfdiv.vf", "vfrdiv.vf",
              "vfmin.vf", "vfmax.vf", "vfsgnj.vf", "vfsgnjn.vf", "vfsgnjx.vf"]
    fma_vv = ["vfmacc.vv", "vfnmacc.vv", "vfmsac.vv", "vfnmsac.vv",
              "vfmadd.vv", "vfnmadd.vv", "vfmsub.vv", "vfnmsub.vv"]
    fma_vf = ["vfmacc.vf", "vfnmacc.vf", "vfmsac.vf", "vfnmsac.vf",
              "vfmadd.vf", "vfnmadd.vf", "vfmsub.vf", "vfnmsub.vf"]
    cmp_vv = ["vmfeq.vv", "vmfne.vv", "vmflt.vv", "vmfle.vv"]
    cmp_vf = ["vmfeq.vf", "vmfne.vf", "vmflt.vf", "vmfle.vf", "vmfgt.vf", "vmfge.vf"]

    for rm in range(5):
        body.append(f"    fsrmi {rm}")
        body.append("    csrwi fflags, 0")
        body.append("    vfadd.vv v16, v4, v8")
        body.append("    csrwi fflags, 0")
        body.append("    vfsub.vf v16, v4, f1")
        body.append("    csrwi fflags, 0")
        body.append("    vfmul.vv v16, v4, v8")
        body.append("    csrwi fflags, 0")
        body.append("    vfdiv.vv v16, v4, v8")
        body.append("    csrwi fflags, 0")
        body.append("    vfsqrt.v v16, v4")
        body.append("    csrwi fflags, 0")
        body.append("    vle32.v v16, (a3)")
        body.append("    vfmacc.vv v16, v4, v8")

    # Full opcode coverage at SEW=32 (rm=0), both unmasked & masked, plus unboxed f2
    body.append("    fsrmi 0")
    for op in vv_bin:
        body += ["    csrwi fflags, 0", f"    {op} v16, v4, v8", f"    {op} v20, v4, v8, v0.t"]
    for op in vf_bin:
        body += ["    csrwi fflags, 0", f"    {op} v16, v4, f1", f"    {op} v20, v4, f2, v0.t"]
    body += ["    csrwi fflags, 0", "    vfsqrt.v v16, v4", "    vfsqrt.v v20, v4, v0.t"]
    body += ["    csrwi fflags, 0", "    vfclass.v v16, v4", "    vfclass.v v20, v4, v0.t"]
    for op in fma_vv:
        body += ["    csrwi fflags, 0", "    vle32.v v16, (a3)", f"    {op} v16, v4, v8", f"    {op} v16, v4, v8, v0.t"]
    for op in fma_vf:
        body += ["    csrwi fflags, 0", "    vle32.v v16, (a3)", f"    {op} v16, f1, v8", f"    {op} v16, f2, v8, v0.t"]
    for op in cmp_vv:
        body += ["    csrwi fflags, 0", f"    {op} v24, v4, v8", f"    {op} v25, v4, v8, v0.t"]
    for op in cmp_vf:
        body += ["    csrwi fflags, 0", f"    {op} v24, v4, f1", f"    {op} v25, v4, f2, v0.t"]

    # Masked-off sNaN and div-by-zero MUST NOT pollute fflags!
    body += [
        "    la a0, mask_only_elem2",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    li t1, 16",
        "    vsetvli t0, t1, e32, m4, tu, mu",
        "    csrwi fflags, 0",
        "    vfdiv.vv v16, v4, v8, v0.t",
        "    csrwi fflags, 0",
        "    vfadd.vv v16, v4, v8, v0.t",
        "    csrr t2, fflags",
        "    bnez t2, fail",
        "    csrwi fflags, 0",
        "    vmflt.vv v0, v4, v8, v0.t",
        "    csrr t2, fflags",
        "    bnez t2, fail",
        # Fractional LMUL (e32, mf2), partial vl (tu, mu), and vstart != 0 trap check
        "    vsetivli t0, 2, e32, mf2, tu, mu",
        "    csrwi fflags, 0",
        "    vfadd.vv v28, v4, v8",
        "    vfwadd.vv v26, v4, v8",
        "    vsetivli t0, 5, e32, m2, tu, mu",
        "    csrwi vstart, 2",
        "    li s0, 0",
        "    vfadd.vv v16, v4, v8",
        "    li t2, 2",
        "    bne s0, t2, fail",
        "    csrwi vstart, 0",
        "    csrwi fflags, 0",
        "    vfadd.vv v16, v4, v8",
        "    csrr t2, vstart",
        "    bnez t2, fail",
    ]

    # Full opcode coverage at SEW=64 (e64, m4 fits 8 elements at VLEN=128!)
    body += [
        "    la a0, mask_alt",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    li t1, 8",
        "    vsetvli t0, t1, e64, m4, tu, mu",
        "    la a1, f64_a",
        "    la a2, f64_b",
        "    la a3, f64_c",
        "    vle64.v v4, (a1)",
        "    vle64.v v8, (a2)",
        "    vle64.v v12, (a3)",
        "    la a4, scalar_f64",
        "    fld f1, 0(a4)",
    ]
    for rm in range(5):
        body += [f"    fsrmi {rm}", "    csrwi fflags, 0", "    vfadd.vv v16, v4, v8", "    vfdiv.vv v16, v4, v8"]
    body.append("    fsrmi 0")
    for op in vv_bin:
        body += ["    csrwi fflags, 0", f"    {op} v16, v4, v8", f"    {op} v20, v4, v8, v0.t"]
    for op in vf_bin:
        body += ["    csrwi fflags, 0", f"    {op} v16, v4, f1", f"    {op} v20, v4, f1, v0.t"]
    body += ["    csrwi fflags, 0", "    vfsqrt.v v16, v4", "    vfclass.v v16, v4"]
    for op in fma_vv:
        body += ["    csrwi fflags, 0", "    vle64.v v16, (a3)", f"    {op} v16, v4, v8"]
    for op in fma_vf:
        body += ["    csrwi fflags, 0", "    vle64.v v16, (a3)", f"    {op} v16, f1, v8"]
    for op in cmp_vv:
        body += ["    csrwi fflags, 0", f"    {op} v24, v4, v8", f"    {op} v25, v4, v8, v0.t"]
    for op in cmp_vf:
        body += ["    csrwi fflags, 0", f"    {op} v24, v4, f1", f"    {op} v25, v4, f1, v0.t"]

    data: list[str] = [
        "mask_alt:",
        "    .byte 0xa5, 0x5a, 0x0f, 0xf0",
        "mask_only_elem2:",
        "    .byte 0x04, 0x00, 0x00, 0x00",
        ".align 4",
        "scalar_f32:",
        "    .word 0xbfc00000",  # -1.5f
        "    .word 0x00000000",
        "    .quad 0x000000003f800000",  # unboxed FP32 -> canonical qNaN
        "scalar_f64:",
        "    .quad 0xbff8000000000000",  # -1.5
        ".align 4",
        "f32_a:",
        *[f"    .word 0x{w:08x}" for w in f32_a],
        "f32_b:",
        *[f"    .word 0x{w:08x}" for w in f32_b],
        "f32_c:",
        *[f"    .word 0x{w:08x}" for w in f32_c],
        ".align 4",
        "f64_a:",
        *[f"    .quad 0x{w:016x}" for w in f64_a],
        "f64_b:",
        *[f"    .quad 0x{w:016x}" for w in f64_b],
        "f64_c:",
        *[f"    .quad 0x{w:016x}" for w in f64_c],
    ]
    return wrap_bare_asm(body, data)


def gen_suite_widen_cvt_zvfhmin() -> str:
    """Exercise all 18 widening FP ops + all 21 conversions + Zvfhmin FP16<->FP32 across all 5 frm modes + rod."""
    f32_s1 = [
        0x00000000, 0x80000000, 0x3f800000, 0xbf800000,
        0x40200000, 0x7f800000, 0x7f800001, 0x00000001,
    ]
    f32_s2 = [
        0x80000000, 0x3fc00000, 0x40400000, 0xc0700000,
        0x3eaaaaab, 0xff800000, 0x7fc00000, 0x7f7fffff,
    ]
    f64_w = [
        0x3ff0000000000000, 0xbff8000000000000, 0x4024000000000000, 0xc059000000000000,
        0x43e0000000000000, 0x7ff0000000000000, 0x7ff0000000000001, 0x36a0000000000001,
    ]
    # FP64 inputs tailored for vfncvt.rod.f.f.w & vfncvt.f.f.w:
    # midpoint, sticky bits, exact, total underflow to subnormal, overflow to max finite, -0.0, sNaN, -Inf
    f64_rod = [
        0x3ff0000010000000,  # 1.0 + 0.5 ulp_f32 (exact midpoint -> even=0, odd=1!)
        0x3ff0000000000001,  # 1.0 + tiny sticky bit -> rod sets LSB to 1!
        0x3ff0000000000000,  # exact 1.0 -> LSB stays 0
        0x3000000000000001,  # total FP32 underflow -> rod pegs min subnormal 0x00000001!
        0x47f0000000000000,  # FP32 overflow -> rod pegs max finite 0x7f7fffff!
        0x8000000000000000,  # -0.0
        0x7ff0000000000001,  # sNaN
        0xfff0000000000000,  # -Inf
    ]
    i32_vals = [0, 1, 0xffffffff, 0x7fffffff, 0x80000000, 0x12345678, 0xdeadbeef, 0x0000002a]
    i64_vals = [
        0, 1, 0xffffffffffffffff, 0x7fffffffffffffff,
        0x8000000000000000, 0x0000000100000001, 0xffffffffff000001, 0x123456789abcdef0,
    ]
    # 16 FP16 values for Zvfhmin (vfwcvt.f.f.v at SEW=16)
    f16_vals = [
        0x0000,  # +0.0
        0x8000,  # -0.0
        0x3c00,  # +1.0
        0xbc00,  # -1.0
        0x3e00,  # +1.5
        0xc080,  # -2.25
        0x7bff,  # max finite 65504.0
        0xfbff,  # -65504.0
        0x0400,  # min normal
        0x03ff,  # max subnormal
        0x0001,  # min +subnormal
        0x8001,  # min -subnormal
        0x7c00,  # +Inf
        0xfc00,  # -Inf
        0x7e01,  # non-canon qNaN
        0x7c01,  # sNaN
    ]
    # 16 FP32 values for Zvfhmin (vfncvt.f.f.w at SEW=16) & FP32->INT16
    f32_to_f16 = [
        0x00000000,  # +0.0
        0x80000000,  # -0.0
        0x3fc00000,  # +1.5
        0xc0100000,  # -2.25
        0x477fe000,  # 65504.0 (max FP16)
        0x47800000,  # 65536.0 (FP16 overflow!)
        0xc7800000,  # -65536.0 (FP16 -overflow!)
        0x38800000,  # min FP16 normal 2^-14
        0x33800000,  # min FP16 subnormal 2^-24
        0x33000000,  # half min FP16 subnormal 2^-25 (rounding edge!)
        0x3f801000,  # 1.0 + 0.5 ulp_f16 (tie-to-even!)
        0x3f803000,  # 1.0 + 1.5 ulp_f16
        0x7f800000,  # +Inf
        0xff800000,  # -Inf
        0x7fc01234,  # qNaN
        0x7f800001,  # sNaN
    ]
    i16_vals = [0, 1, 0xffff, 0x7fff, 0x8000, 0x1234, 0xfedc, 0x0042,
                0x0002, 0xfffe, 0x4000, 0xc000, 0x0100, 0xff00, 0x7ffe, 0x8001]

    body: list[str] = [
        "    la a0, mask_pat",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    la a4, scalar_f32",
        "    flw f1, 0(a4)",
        "    fld f2, 8(a4)",  # unboxed FP32 -> qNaN
        # Load 8 FP32 elements (e32, m2 -> widening dest is e64, m4!)
        "    li t1, 8",
        "    vsetvli t0, t1, e32, m2, tu, mu",
        "    la a1, f32_s1",
        "    la a2, f32_s2",
        "    vle32.v v2, (a1)",
        "    vle32.v v4, (a2)",
        # Load 8 FP64 wide elements into v8..v11
        "    vsetvli t0, t1, e64, m4, tu, mu",
        "    la a3, f64_w",
        "    vle64.v v8, (a3)",
        # Back to e32, m2 for all 18 widening arithmetic & FMA opcodes
        "    vsetvli t0, t1, e32, m2, tu, mu",
    ]
    w_vv = ["vfwadd.vv", "vfwsub.vv", "vfwmul.vv"]
    w_vf = ["vfwadd.vf", "vfwsub.vf", "vfwmul.vf"]
    w_wv = ["vfwadd.wv", "vfwsub.wv"]
    w_wf = ["vfwadd.wf", "vfwsub.wf"]
    w_fma_vv = ["vfwmacc.vv", "vfwnmacc.vv", "vfwmsac.vv", "vfwnmsac.vv"]
    w_fma_vf = ["vfwmacc.vf", "vfwnmacc.vf", "vfwmsac.vf", "vfwnmsac.vf"]

    for op in w_vv:
        body += ["    csrwi fflags, 0", f"    {op} v12, v2, v4", f"    {op} v16, v2, v4, v0.t"]
    for op in w_vf:
        body += ["    csrwi fflags, 0", f"    {op} v12, v2, f1", f"    {op} v16, v2, f2, v0.t"]
    for op in w_wv:
        body += ["    csrwi fflags, 0", f"    {op} v12, v8, v4", f"    {op} v16, v8, v4, v0.t"]
    for op in w_wf:
        body += ["    csrwi fflags, 0", f"    {op} v12, v8, f1", f"    {op} v16, v8, f2, v0.t"]
    for op in w_fma_vv:
        body += [
            "    vsetvli t0, t1, e64, m4, tu, mu",
            "    vle64.v v12, (a3)",
            "    vsetvli t0, t1, e32, m2, tu, mu",
            "    csrwi fflags, 0",
            f"    {op} v12, v2, v4",
            f"    {op} v12, v2, v4, v0.t",
        ]
    for op in w_fma_vf:
        body += [
            "    vsetvli t0, t1, e64, m4, tu, mu",
            "    vle64.v v12, (a3)",
            "    vsetvli t0, t1, e32, m2, tu, mu",
            "    csrwi fflags, 0",
            f"    {op} v12, f1, v4",
            f"    {op} v12, f2, v4, v0.t",
        ]

    # Legal widening overlap test: vd = v20..v23, vs2 = v22..v23 (high half of vd!)
    body += [
        "    vle32.v v22, (a1)",
        "    csrwi fflags, 0",
        "    vfwadd.vv v20, v22, v4",
    ]

    # Single-width vfcvt.* at SEW=32 (all 6 opcodes) and SEW=64 (all 6 opcodes)
    body += [
        "    la a5, i32_vals",
        "    vle32.v v6, (a5)",
    ]
    for rm in (0, 1, 2, 3, 4):
        body += [
            f"    fsrmi {rm}",
            "    csrwi fflags, 0",
            "    vfcvt.xu.f.v v12, v2",
            "    vfcvt.x.f.v  v14, v2",
            "    vfcvt.f.xu.v v16, v6",
            "    vfcvt.f.x.v  v18, v6",
        ]
    body += [
        "    fsrmi 0",
        "    csrwi fflags, 0",
        "    vfcvt.rtz.xu.f.v v12, v2",
        "    vfcvt.rtz.x.f.v  v14, v2",
        "    vfcvt.x.f.v      v14, v2, v0.t",
        # Widening vfwcvt.* at SEW=32 (all 7 opcodes)
        "    csrwi fflags, 0",
        "    vfwcvt.xu.f.v     v12, v2",
        "    vfwcvt.x.f.v      v16, v2",
        "    vfwcvt.f.xu.v     v12, v6",
        "    vfwcvt.f.x.v      v16, v6",
        "    vfwcvt.f.f.v      v12, v2",
        "    vfwcvt.rtz.xu.f.v v16, v2",
        "    vfwcvt.rtz.x.f.v  v12, v2",
        "    vfwcvt.f.f.v      v16, v2, v0.t",
        # Narrowing vfncvt.* at SEW=32 (all 8 opcodes, including rod!)
        "    vsetvli t0, t1, e64, m4, tu, mu",
        "    la a5, i64_vals",
        "    vle64.v v20, (a5)",
        "    la a5, f64_rod",
        "    vle64.v v24, (a5)",
        "    vsetvli t0, t1, e32, m2, tu, mu",
        "    csrwi fflags, 0",
        "    vfncvt.xu.f.w     v12, v8",
        "    vfncvt.x.f.w      v14, v8",
        "    vfncvt.f.xu.w     v12, v20",
        "    vfncvt.f.x.w      v14, v20",
        "    vfncvt.f.f.w      v12, v24",
        "    csrwi fflags, 0",
        "    vfncvt.rod.f.f.w  v14, v24",
        "    vfncvt.rtz.xu.f.w v12, v8",
        "    vfncvt.rtz.x.f.w  v14, v8",
        "    vfncvt.f.f.w      v12, v24, v0.t",
        # Legal narrowing overlap test: vd = v24..v25 (low half of vs2 = v24..v27)
        "    csrwi fflags, 0",
        "    vfncvt.f.f.w      v24, v24",
        # Single-width vfcvt.* at SEW=64 (all 6 opcodes)
        "    vsetvli t0, t1, e64, m4, tu, mu",
        "    csrwi fflags, 0",
        "    vfcvt.xu.f.v     v12, v8",
        "    vfcvt.x.f.v      v16, v8",
        "    vfcvt.f.xu.v     v12, v20",
        "    vfcvt.f.x.v      v16, v20",
        "    vfcvt.rtz.xu.f.v v12, v8",
        "    vfcvt.rtz.x.f.v  v16, v8",
    ]

    # Zvfhmin & SEW=16 conversions (16 elements -> e16, m2; wide = e32, m4)
    body += [
        "    li t1, 16",
        "    vsetvli t0, t1, e16, m2, tu, mu",
        "    la a1, f16_vals",
        "    la a2, i16_vals",
        "    vle16.v v2, (a1)",
        "    vle16.v v4, (a2)",
        "    vsetvli t0, t1, e32, m4, tu, mu",
        "    la a3, f32_to_f16",
        "    vle32.v v8, (a3)",
        "    vsetvli t0, t1, e16, m2, tu, mu",
        # Zvfhmin vfwcvt.f.f.v (FP16 -> FP32) unmasked & masked
        "    csrwi fflags, 0",
        "    vfwcvt.f.f.v  v12, v2",
        "    csrwi fflags, 0",
        "    vfwcvt.f.f.v  v16, v2, v0.t",
        # INT16 -> FP32
        "    csrwi fflags, 0",
        "    vfwcvt.f.xu.v v12, v4",
        "    vfwcvt.f.x.v  v16, v4",
        # FP32 -> INT16
        "    csrwi fflags, 0",
        "    vfncvt.xu.f.w     v6, v8",
        "    vfncvt.x.f.w      v6, v8",
        "    vfncvt.rtz.xu.f.w v6, v8",
        "    vfncvt.rtz.x.f.w  v6, v8",
    ]
    # Zvfhmin vfncvt.f.f.w (FP32 -> FP16) across ALL 5 rounding modes + masked!
    for rm in range(5):
        body += [
            f"    fsrmi {rm}",
            "    csrwi fflags, 0",
            "    vfncvt.f.f.w v6, v8",
            "    csrwi fflags, 0",
            "    vfncvt.f.f.w v20, v8, v0.t",
        ]
    # Masked-off sNaN/overflow in Zvfhmin (only elem 2 = +1.5 active -> fflags MUST be 0!)
    body += [
        "    fsrmi 0",
        "    la a0, mask_only_e2",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    li t1, 16",
        "    vsetvli t0, t1, e16, m2, tu, mu",
        "    csrwi fflags, 0",
        "    vfwcvt.f.f.v v12, v2, v0.t",
        "    csrr t2, fflags",
        "    bnez t2, fail",
        "    csrwi fflags, 0",
        "    vfncvt.f.f.w v6, v8, v0.t",
        "    csrr t2, fflags",
        "    bnez t2, fail",
    ]

    data: list[str] = [
        "mask_pat:",
        "    .byte 0xb5, 0x3c, 0x55, 0xaa",
        "mask_only_e2:",
        "    .byte 0x04, 0x00, 0x00, 0x00",
        ".align 4",
        "scalar_f32:",
        "    .word 0x40200000",  # +2.5f
        "    .word 0x00000000",
        "    .quad 0x000000003f800000",
        ".align 4",
        "f32_s1:",
        *[f"    .word 0x{w:08x}" for w in f32_s1],
        "f32_s2:",
        *[f"    .word 0x{w:08x}" for w in f32_s2],
        ".align 4",
        "f64_w:",
        *[f"    .quad 0x{w:016x}" for w in f64_w],
        "f64_rod:",
        *[f"    .quad 0x{w:016x}" for w in f64_rod],
        ".align 4",
        "i32_vals:",
        *[f"    .word 0x{w:08x}" for w in i32_vals],
        ".align 4",
        "i64_vals:",
        *[f"    .quad 0x{w:016x}" for w in i64_vals],
        ".align 4",
        "f16_vals:",
        *[f"    .half 0x{w:04x}" for w in f16_vals],
        ".align 4",
        "i16_vals:",
        *[f"    .half 0x{w:04x}" for w in i16_vals],
        ".align 4",
        "f32_to_f16:",
        *[f"    .word 0x{w:08x}" for w in f32_to_f16],
    ]
    return wrap_bare_asm(body, data)


def gen_suite_est7_red_misc() -> str:
    """Exercise all 128 vfrsqrt7/vfrec7 table entries (FP32+FP64), 6 reductions, 6 merge/move/slide1, and traps."""
    # 128 exact table inputs for vfrsqrt7 (FP32): 0..63 exp=128, 64..127 exp=127
    rsqrt32_in = [0x40000000 | (i << 17) for i in range(64)] + [0x3f800000 | (i << 17) for i in range(64)]
    # 128 exact table inputs for vfrec7 (FP32): exp=127, top 7 frac bits = 0..127
    rec32_in = [0x3f800000 | (i << 16) for i in range(128)]
    # 16 FP32 special/subnormal/overflow inputs for vfrsqrt7 & vfrec7
    est32_spec = [
        0x00000000, 0x80000000, 0x7f800000, 0xff800000,
        0x7fc01234, 0x7f800001, 0xbf800000, 0x80000001,
        0x00400000, 0x00200000, 0x00100000, 0x80100000,
        0x00000001, 0x7e800000, 0x7f000000, 0x7f7f0000,
    ]
    # 128 exact table inputs for vfrsqrt7 (FP64): 0..63 exp=1024, 64..127 exp=1023
    rsqrt64_in = [0x4000000000000000 | (i << 46) for i in range(64)] + [0x3ff0000000000000 | (i << 46) for i in range(64)]
    # 128 exact table inputs for vfrec7 (FP64): exp=1023, top 7 frac bits = 0..127
    rec64_in = [0x3ff0000000000000 | (i << 45) for i in range(128)]
    # 8 FP64 special/subnormal/overflow inputs
    est64_spec = [
        0x0000000000000000, 0x8000000000000000,
        0x7ff0000000000000, 0xfff0000000000000,
        0x0008000000000000, 0x0004000000000000,
        0x0002000000000000, 0x7fe0000000000000,
    ]
    # Reduction test inputs: non-associative FP32 [1e20, 1.0, -1e20, 2.0, 0.5, -0.25, 3.0, -1.0]
    red32_in = [
        0x60ad78ec, 0x3f800000, 0xe0ad78ec, 0x40000000,
        0x3f000000, 0xbe800000, 0x40400000, 0xbf800000,
    ]
    red64_in = [
        0x4415af1d78b58c40,  # 1e20
        0x3ff0000000000000,  # 1.0
        0xc415af1d78b58c40,  # -1e20
        0x4000000000000000,  # 2.0
    ]

    body: list[str] = [
        # 1. Exhaustive 128-entry vfrsqrt7.v & vfrec7.v at SEW=32 (loop in chunks of vlmax!)
        "    la a0, rsqrt32_in",
        "    li t2, 128",
        "1:",
        "    vsetvli t0, t2, e32, m4, ta, ma",
        "    vle32.v v4, (a0)",
        "    vfrsqrt7.v v8, v4",
        "    slli t1, t0, 2",
        "    add a0, a0, t1",
        "    sub t2, t2, t0",
        "    bnez t2, 1b",

        "    la a0, rec32_in",
        "    li t2, 128",
        "2:",
        "    vsetvli t0, t2, e32, m4, ta, ma",
        "    vle32.v v4, (a0)",
        "    vfrec7.v v8, v4",
        "    slli t1, t0, 2",
        "    add a0, a0, t1",
        "    sub t2, t2, t0",
        "    bnez t2, 2b",

        # Special/subnormal/overflow cases for vfrsqrt7 & vfrec7 across all 5 frm modes (FP32)
        "    li t1, 16",
        "    vsetvli t0, t1, e32, m4, tu, mu",
        "    la a0, est32_spec",
        "    vle32.v v4, (a0)",
        "    csrwi fflags, 0",
        "    vfrsqrt7.v v8, v4",
    ]
    for rm in range(5):
        body += [f"    fsrmi {rm}", "    csrwi fflags, 0", "    vfrec7.v v12, v4"]

    # 2. Exhaustive 128-entry vfrsqrt7.v & vfrec7.v at SEW=64
    body += [
        "    fsrmi 0",
        "    la a0, rsqrt64_in",
        "    li t2, 128",
        "3:",
        "    vsetvli t0, t2, e64, m4, ta, ma",
        "    vle64.v v4, (a0)",
        "    vfrsqrt7.v v8, v4",
        "    slli t1, t0, 3",
        "    add a0, a0, t1",
        "    sub t2, t2, t0",
        "    bnez t2, 3b",

        "    la a0, rec64_in",
        "    li t2, 128",
        "4:",
        "    vsetvli t0, t2, e64, m4, ta, ma",
        "    vle64.v v4, (a0)",
        "    vfrec7.v v8, v4",
        "    slli t1, t0, 3",
        "    add a0, a0, t1",
        "    sub t2, t2, t0",
        "    bnez t2, 4b",

        "    li t1, 8",
        "    vsetvli t0, t1, e64, m4, tu, mu",
        "    la a0, est64_spec",
        "    vle64.v v4, (a0)",
        "    csrwi fflags, 0",
        "    vfrsqrt7.v v8, v4",
    ]
    for rm in range(5):
        body += [f"    fsrmi {rm}", "    csrwi fflags, 0", "    vfrec7.v v12, v4"]

    # 3. All 6 FP reductions (unmasked, masked, all-masked-off with sNaN, vl=0, SEW=32 & SEW=64)
    body += [
        "    fsrmi 0",
        "    la a0, mask_red",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    li t1, 8",
        "    vsetvli t0, t1, e32, m2, tu, mu",
        "    la a1, red32_in",
        "    vle32.v v2, (a1)",
        "    la a2, red_init_f32",
        "    flw f1, 0(a2)",
        "    fld f2, 8(a2)",
        "    vfmv.s.f v4, f1",
        "    csrwi fflags, 0",
        "    vfredosum.vs v6, v2, v4",
        "    csrwi fflags, 0",
        "    vfredusum.vs v7, v2, v4",
        "    csrwi fflags, 0",
        "    vfredmin.vs  v8, v2, v4",
        "    csrwi fflags, 0",
        "    vfredmax.vs  v9, v2, v4",
        "    csrwi fflags, 0",
        "    vfredosum.vs v6, v2, v4, v0.t",
        "    vfredusum.vs v7, v2, v4, v0.t",
        "    vfredmin.vs  v8, v2, v4, v0.t",
        "    vfredmax.vs  v9, v2, v4, v0.t",
        # Widening reductions (vs1 and vd are e64!)
        "    vsetivli t0, 1, e64, m1, tu, mu",
        "    vfmv.s.f v10, f2",
        "    li t1, 8",
        "    vsetvli t0, t1, e32, m2, tu, mu",
        "    csrwi fflags, 0",
        "    vfwredosum.vs v12, v2, v10",
        "    csrwi fflags, 0",
        "    vfwredusum.vs v13, v2, v10",
        "    csrwi fflags, 0",
        "    vfwredosum.vs v12, v2, v10, v0.t",
        "    vfwredusum.vs v13, v2, v10, v0.t",
        # All masked off (v0=0) with sNaN in vs1[0]: verbatim copy, fflags MUST be 0!
        "    la a0, mask_zero",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    li t1, 8",
        "    vsetvli t0, t1, e32, m2, tu, mu",
        "    la a2, snan_f32",
        "    flw f3, 0(a2)",
        "    vfmv.s.f v4, f3",
        "    csrwi fflags, 0",
        "    vfredosum.vs v6, v2, v4, v0.t",
        "    csrr t2, fflags",
        "    bnez t2, fail",
        # SEW=64 reductions
        "    li t1, 4",
        "    vsetvli t0, t1, e64, m2, tu, mu",
        "    la a1, red64_in",
        "    vle64.v v2, (a1)",
        "    vfmv.s.f v4, f2",
        "    csrwi fflags, 0",
        "    vfredosum.vs v6, v2, v4",
        "    vfredusum.vs v7, v2, v4",
        "    vfredmin.vs  v8, v2, v4",
        "    vfredmax.vs  v9, v2, v4",
        # vl == 0 reductions: no-op
        "    vsetivli t0, 0, e32, m1, tu, mu",
        "    vfredosum.vs v6, v2, v4",
        "    vfwredosum.vs v12, v2, v10",
    ]

    # 4. FP merge, scalar moves (vfmv.v.f, vfmv.s.f, vfmv.f.s), and DIEL vfslide1{up,down}.vf
    body += [
        "    la a0, mask_red",
        "    vsetivli t0, 4, e8, m1, ta, ma",
        "    vle8.v v0, (a0)",
        "    li t1, 8",
        "    vsetvli t0, t1, e32, m2, tu, mu",
        "    la a1, red32_in",
        "    vle32.v v2, (a1)",
        "    la a2, red_init_f32",
        "    flw f1, 0(a2)",
        "    fld f4, 16(a2)",  # unboxed FP32 -> qNaN
        "    vfmv.v.f v6, f1",
        "    vfmv.v.f v8, f4",
        "    vfmerge.vfm v6, v2, f1, v0",
        "    vfmerge.vfm v8, v2, f4, v0",
        "    vfmv.s.f v10, f1",
        "    vfmv.s.f v11, f4",
        "    vfmv.f.s f5, v2",
        "    vfslide1up.vf v12, v2, f1",
        "    vfslide1up.vf v14, v2, f4, v0.t",
        "    vfslide1down.vf v16, v2, f1",
        "    vfslide1down.vf v2, v2, f4, v0.t",  # in-place vd == vs2 legal for slide1down!
        # vfmv.f.s at vl == 0 MUST still copy vs2[0] to f[rd]! vfmv.s.f at vl == 0 MUST be no-op!
        "    vsetivli t0, 0, e32, m1, tu, mu",
        "    vfmv.f.s f6, v10",
        "    vfmv.s.f v10, f4",
        # SEW=64 merge/move/slide1
        "    li t1, 4",
        "    vsetvli t0, t1, e64, m2, tu, mu",
        "    la a1, red64_in",
        "    vle64.v v2, (a1)",
        "    vfmv.v.f v6, f2",
        "    vfmerge.vfm v6, v2, f2, v0",
        "    vfmv.s.f v10, f2",
        "    vfmv.f.s f7, v2",
        "    vfslide1up.vf v12, v2, f2",
        "    vfslide1down.vf v14, v2, f2",
        "    vfslide1down.vf v14, v14, f2, v0.t",
    ]

    # 5. Negative controls & traps: FS == Off MUST trap (cause=2), frm=5 MUST trap, illegal overlap/vstart MUST trap!
    body += [
        "    vsetivli t0, 4, e32, m1, ta, ma",
        # Illegal vfslide1up vd == vs2
        "    li s0, 0",
        "    vfslide1up.vf v2, v2, f1",
        "    li t0, 2",
        "    bne s0, t0, fail",
        # Illegal vfmerge vd == v0
        "    li s0, 0",
        "    vfmerge.vfm v0, v2, f1, v0",
        "    li t0, 2",
        "    bne s0, t0, fail",
        # Illegal vstart != 0 on reduction
        "    csrwi vstart, 1",
        "    li s0, 0",
        "    vfredosum.vs v6, v2, v4",
        "    li t0, 2",
        "    bne s0, t0, fail",
        "    csrwi vstart, 0",
        # Illegal frm = 5
        "    li t0, 5",
        "    fsrm t0",
        "    li s0, 0",
        "    vfadd.vv v4, v2, v2",
        "    li t0, 2",
        "    bne s0, t0, fail",
        "    fsrmi 0",
        # mstatus.FS == Off (clear bits 14:13 while keeping VS enabled) -> MUST trap on vector FP!
        "    li t0, (3 << 13)",
        "    csrc mstatus, t0",
        "    li s0, 0",
        "    vfadd.vv v4, v2, v2",
        "    li t0, 2",
        "    bne s0, t0, fail",
        "    li s0, 0",
        "    vfmv.f.s f5, v2",
        "    li t0, 2",
        "    bne s0, t0, fail",
        # Re-enable FS
        "    li t0, (1 << 13)",
        "    csrs mstatus, t0",
    ]

    data: list[str] = [
        "mask_red:",
        "    .byte 0x55, 0xaa, 0x0f, 0xf0",
        "mask_zero:",
        "    .byte 0x00, 0x00, 0x00, 0x00",
        ".align 4",
        "red_init_f32:",
        "    .word 0x3f800000",  # +1.0f
        "    .word 0x00000000",
        "    .quad 0x3ff0000000000000",  # +1.0
        "    .quad 0x000000003f800000",  # unboxed FP32
        "snan_f32:",
        "    .word 0x7f800001",
        ".align 4",
        "rsqrt32_in:",
        *[f"    .word 0x{w:08x}" for w in rsqrt32_in],
        "rec32_in:",
        *[f"    .word 0x{w:08x}" for w in rec32_in],
        "est32_spec:",
        *[f"    .word 0x{w:08x}" for w in est32_spec],
        ".align 4",
        "rsqrt64_in:",
        *[f"    .quad 0x{w:016x}" for w in rsqrt64_in],
        "rec64_in:",
        *[f"    .quad 0x{w:016x}" for w in rec64_in],
        "est64_spec:",
        *[f"    .quad 0x{w:016x}" for w in est64_spec],
        ".align 4",
        "red32_in:",
        *[f"    .word 0x{w:08x}" for w in red32_in],
        ".align 4",
        "red64_in:",
        *[f"    .quad 0x{w:016x}" for w in red64_in],
    ]
    return wrap_bare_asm(body, data)


def gen_suite_smoke_2048() -> str:
    """Compact smoke test exercising FP32/FP64/Zvfhmin/est7/reduction/slide1 at VLEN=2048/DLEN=512."""
    body = [
        "    li t1, 64",
        "    vsetvli t0, t1, e32, m1, tu, mu",
        "    la a0, s2048_f32",
        "    flw f1, 0(a0)",
        "    flw f2, 4(a0)",
        "    vfmv.v.f v2, f1",
        "    vfmv.v.f v4, f2",
        "    vfadd.vv v6, v2, v4",
        "    vfmacc.vv v6, v2, v4",
        "    vfdiv.vf v8, v6, f2",
        "    vfsqrt.v v10, v8",
        "    vfrsqrt7.v v12, v10",
        "    vfrec7.v v14, v10",
        "    vfwadd.vv v16, v2, v4",
        "    vfncvt.rod.f.f.w v18, v16",
        "    vfredosum.vs v20, v6, v2",
        "    vfslide1up.vf v22, v6, f1",
        "    vfslide1down.vf v24, v6, f2",
        "    vfmv.f.s f3, v20",
        # Zvfhmin at VLEN=2048
        "    li t1, 16",
        "    vsetvli t0, t1, e16, m1, tu, mu",
        "    vfncvt.f.f.w v26, v2",
        "    vfwcvt.f.f.v v28, v26",
    ]
    data = [
        "s2048_f32:",
        "    .word 0x3fc00000",  # 1.5f
        "    .word 0x40200000",  # 2.5f
    ]
    return wrap_bare_asm(body, data)


def assert_all_opcodes_covered(asms: list[str]) -> None:
    joined = "\n".join(asms)
    missing = [op for op in ALL_FP_OPCODES if op not in joined]
    assert not missing, f"Missing FP opcodes from generated suites ({len(missing)}): {missing}"


def run_fp_negative_controls(dut_events: list[dict[str, Any]], ref_events: list[dict[str, Any]], vlen: int) -> None:
    """Verify differential checker catches fflags pollution, FPR mismatch, VRF bit-flip, and FS==Off trap miss."""
    fflags_idx = next(i for i, e in enumerate(dut_events) if e["fflags"] != 0 and not e["trap"])
    fp_wr_idx = next(i for i, e in enumerate(dut_events) if e["fp_write"] and not e["trap"])
    vrf_idx = next(i for i, e in enumerate(dut_events) if e["vregs"] and not e["trap"])
    fs_off_idx = next(i for i, e in enumerate(dut_events) if e["trap"] and e["cause"] == 2 and e["fs"] == 0)

    mutations = []

    m1 = copy.deepcopy(dut_events)
    m1[fflags_idx]["fflags"] ^= 0x01
    mutations.append(("neg_fp_fflags_mutation", m1))

    m2 = copy.deepcopy(dut_events)
    m2[fp_wr_idx]["fp_val"] ^= 0x1
    mutations.append(("neg_fp_scalar_write_flip", m2))

    m3 = copy.deepcopy(dut_events)
    vr = next(iter(m3[vrf_idx]["vregs"]))
    bs = bytearray.fromhex(m3[vrf_idx]["vregs"][vr])
    bs[-1] ^= 0x01
    m3[vrf_idx]["vregs"][vr] = bs.hex()
    mutations.append(("neg_fp_vrf_bit_flip", m3))

    m4 = copy.deepcopy(dut_events)
    m4[fs_off_idx]["trap"] = False
    mutations.append(("neg_fs_off_trap_missed", m4))

    for name, mutated in mutations:
        try:
            vd.compare_traces(mutated, ref_events, vlen)
        except AssertionError as exc:
            print(f"  [NEG PASS] {name} rejected: {str(exc).splitlines()[0]}")
        else:
            raise RuntimeError(f"Negative control {name} was NOT rejected!")


def run_verilator_lint_2048(rtl_root: Path, base_config: Path) -> None:
    base = json.loads(base_config.read_text())
    base = base.get("parameters", base)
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
        vectorVlen=2048,
        vectorDlen=2048,
        vectorMemBits=512,
        vectorQueueEntries=8,
        enableZvfhmin=True,
        enableZvbb=True,
        iCacheBytes=0,
        dCacheBytes=0,
        l2CacheBytes=0,
    )
    cfg_path = rtl_root / "cfg_2048_2048.json"
    cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
    out_dir = rtl_root / "rtl_2048_2048"
    vd.run_cmd(
        ["python3", "scripts/build_rtl.py", "--no-trace", "--config", str(cfg_path), "--output", str(out_dir)],
        timeout=600,
    )
    sv_files = [
        str((out_dir / name).resolve())
        for name in (out_dir / "filelist.f").read_text().splitlines()
        if name.strip() and not name.startswith("ref_")
    ]
    vd.run_cmd(
        [
            "verilator", "--lint-only", "-Wno-fatal",
            f"-I{out_dir.resolve()}",
            "--top-module", "DitDahA1",
            *sv_files,
        ],
        timeout=300,
    )
    print("[LINT PASS] DitDahA1 VLEN=2048/DLEN=2048 (32 lanes) Verilator lint clean")


def _run_fp_case(
    pname: str,
    vlen: int,
    dlen: int,
    sname: str,
    asm: str,
    sim_bin: Path,
    work_dir: Path,
    run_sail: bool,
    run_negatives: bool,
) -> dict[str, Any]:
    t_case = monotonic()
    timing: dict[str, float] = {}

    t0 = monotonic()
    elf_path, bin_path = vd.assemble_elf(asm, work_dir / "elf", name=sname)
    timing["assemble"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    dut_events = vd.run_dut_trace(sim_bin, bin_path, work_dir / f"{sname}_dut.jsonl", max_cycles=1500000)
    timing["sim"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    ref_events = vd.run_spike_trace(elf_path, vlen, work_dir / f"{sname}_spike.log")
    timing["spike"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    stats = vd.compare_traces(dut_events, ref_events, vlen)
    timing["diff_check"] = round(monotonic() - t0, 3)

    if run_sail:
        t0 = monotonic()
        vd.run_sail_check(elf_path, vlen, work_dir / "sail", expected_final_vrf=stats["final_vrf"])
        timing["sail"] = round(monotonic() - t0, 3)

    if run_negatives:
        t0 = monotonic()
        run_fp_negative_controls(dut_events, ref_events, vlen)
        timing["negatives"] = round(monotonic() - t0, 3)

    sec = round(monotonic() - t_case, 3)
    print(
        f"[FP DIFF PASS] {sname} VLEN={vlen}/DLEN={dlen}: "
        f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
        f"(Spike+{'Sail' if run_sail else 'no-Sail'}, {sec:.2f}s)"
    )
    return {
        "commits": stats["commits"],
        "vreg_updates": stats["vreg_updates"],
        "seconds": sec,
        "timing": timing,
    }


def main() -> None:
    t_total = monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-fp"))
    parser.add_argument("--rtl-root", type=Path, default=None)
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--skip-sail", action="store_true")
    parser.add_argument("--skip-2048", action="store_true")
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()

    workers = _resolve_jobs(args.jobs)
    build_jobs = min(4, workers)

    suites = [
        ("fp_single_arith", gen_suite_single_arith()),
        ("fp_widen_cvt_zvfhmin", gen_suite_widen_cvt_zvfhmin()),
        ("fp_est7_red_misc", gen_suite_est7_red_misc()),
    ]
    assert_all_opcodes_covered([asm for _, asm in suites])
    print(f"[INVENTORY PASS] Verified all {len(ALL_FP_OPCODES)}/101 RVV FP opcodes + Zvfhmin present in test suites")

    profiles = [
        ("128_64", 128, 64, 64),
        ("512_512", 512, 512, 256),
    ]
    if not args.skip_2048:
        profiles.append(("2048_512", 2048, 512, 256))

    rtl_root = args.rtl_root
    if rtl_root is None:
        rtl_root = args.output / "rtl"
        rtl_root.mkdir(parents=True, exist_ok=True)
        base = json.loads(args.base_config.read_text())
        base = base.get("parameters", base)

        def _build_rtl(item: tuple[str, int, int, int]) -> None:
            name, vlen, dlen, mem_bits = item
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
            vd.run_cmd(
                ["python3", "scripts/build_rtl.py", "--trace", "--config", str(cfg_path), "--output", str(out_dir)],
                timeout=600,
            )

        with ThreadPoolExecutor(max_workers=min(workers, len(profiles))) as pool:
            list(pool.map(_build_rtl, profiles))

    compiled: dict[str, tuple[Path, dict[str, Any], float]] = {}
    for pname, _, _, _ in profiles:
        rtl_dir = rtl_root / f"rtl_{pname}"
        t0 = monotonic()
        sim_bin, meta = _compile_diff_sim(rtl_dir, args.output / f"sim_{pname}", build_jobs)
        compiled[pname] = (sim_bin, meta, round(monotonic() - t0, 3))

    priority = {"fp_single_arith": 0, "fp_est7_red_misc": 1, "fp_widen_cvt_zvfhmin": 2, "fp_smoke_2048": 0}
    tasks: list[tuple[int, str, int, int, str, str, bool]] = []
    for pname, vlen, dlen, _ in profiles:
        case_list = [("fp_smoke_2048", gen_suite_smoke_2048())] if pname == "2048_512" else suites
        prof_w = 0 if vlen >= 512 else 100
        for sname, asm in case_list:
            tasks.append((prof_w + priority.get(sname, 10), pname, vlen, dlen, sname, asm,
                          pname == "512_512" and sname == "fp_est7_red_misc"))
    tasks.sort(key=lambda item: item[0])

    case_results: dict[tuple[str, str], dict[str, Any]] = {}
    lint_sec: float | None = None
    with ThreadPoolExecutor(max_workers=min(workers, len(tasks) + (0 if args.skip_2048 else 1))) as pool:
        lint_fut = None
        if not args.skip_2048:
            def _lint_timed() -> float:
                t0 = monotonic()
                run_verilator_lint_2048(rtl_root, args.base_config)
                return round(monotonic() - t0, 3)
            lint_fut = pool.submit(_lint_timed)
        futs = {
            pool.submit(
                _run_fp_case,
                pname, vlen, dlen, sname, asm, compiled[pname][0],
                args.output / f"run_{pname}_{sname}", not args.skip_sail, run_neg,
            ): (pname, sname)
            for _, pname, vlen, dlen, sname, asm, run_neg in tasks
        }
        for fut, key in futs.items():
            case_results[key] = fut.result()
        if lint_fut is not None:
            lint_sec = lint_fut.result()

    summary: dict[str, Any] = {
        "opcodes": len(ALL_FP_OPCODES),
        "total_seconds": round(monotonic() - t_total, 3),
        "profiles": {},
    }
    for pname, vlen, dlen, _ in profiles:
        case_list = [("fp_smoke_2048", "")] if pname == "2048_512" else suites
        ordered_cases = {sname: case_results[(pname, sname)] for sname, _ in case_list}
        summary["profiles"][pname] = {
            "vlen": vlen,
            "dlen": dlen,
            "compile_seconds": compiled[pname][2],
            "commits": sum(c["commits"] for c in ordered_cases.values()),
            "vreg_updates": sum(c["vreg_updates"] for c in ordered_cases.values()),
            "cases": ordered_cases,
        }
    if lint_sec is not None:
        summary["lint_2048_seconds"] = lint_sec
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ALL_VECTOR_FP_TESTS_PASS")


if __name__ == "__main__":
    main()
