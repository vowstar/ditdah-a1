# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Automated RVV 1.0 integer, fixed-point, and Zvbb verification suite (187 opcodes)."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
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

# Complete 187-opcode VectorInt inventory (171 RVV 1.0 + 16 Zvbb; 139 DIEL / 48 exempt).
# Each entry: (mnemonic, form, legal_sews, diel, group)
VECTOR_INT_OPCODES: list[tuple[str, str, tuple[int, ...], bool, str]] = [
    # 1. Single-width ALU & shifts (33: 25 DIEL, 8 exempt)
    ("vadd.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vadd.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vadd.vi", "vi_s", (8, 16, 32, 64), True, "alu"),
    ("vsub.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vsub.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vrsub.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vrsub.vi", "vi_s", (8, 16, 32, 64), True, "alu"),
    ("vand.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vand.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vand.vi", "vi_s", (8, 16, 32, 64), True, "alu"),
    ("vor.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vor.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vor.vi", "vi_s", (8, 16, 32, 64), True, "alu"),
    ("vxor.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vxor.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vxor.vi", "vi_s", (8, 16, 32, 64), True, "alu"),
    ("vsll.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vsll.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vsll.vi", "vi_u", (8, 16, 32, 64), True, "alu"),
    ("vsrl.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vsrl.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vsrl.vi", "vi_u", (8, 16, 32, 64), True, "alu"),
    ("vsra.vv", "vv", (8, 16, 32, 64), True, "alu"),
    ("vsra.vx", "vx", (8, 16, 32, 64), True, "alu"),
    ("vsra.vi", "vi_u", (8, 16, 32, 64), True, "alu"),
    ("vminu.vv", "vv", (8, 16, 32, 64), False, "alu"),
    ("vminu.vx", "vx", (8, 16, 32, 64), False, "alu"),
    ("vmin.vv", "vv", (8, 16, 32, 64), False, "alu"),
    ("vmin.vx", "vx", (8, 16, 32, 64), False, "alu"),
    ("vmaxu.vv", "vv", (8, 16, 32, 64), False, "alu"),
    ("vmaxu.vx", "vx", (8, 16, 32, 64), False, "alu"),
    ("vmax.vv", "vv", (8, 16, 32, 64), False, "alu"),
    ("vmax.vx", "vx", (8, 16, 32, 64), False, "alu"),
    # 2. Add/sub with carry/borrow (15: all DIEL)
    ("vadc.vvm", "vvm", (8, 16, 32, 64), True, "carry"),
    ("vadc.vxm", "vxm", (8, 16, 32, 64), True, "carry"),
    ("vadc.vim", "vim", (8, 16, 32, 64), True, "carry"),
    ("vmadc.vvm", "mvvm", (8, 16, 32, 64), True, "carry"),
    ("vmadc.vxm", "mvxm", (8, 16, 32, 64), True, "carry"),
    ("vmadc.vim", "mvim", (8, 16, 32, 64), True, "carry"),
    ("vmadc.vv", "mvv_nomask", (8, 16, 32, 64), True, "carry"),
    ("vmadc.vx", "mvx_nomask", (8, 16, 32, 64), True, "carry"),
    ("vmadc.vi", "mvi_nomask", (8, 16, 32, 64), True, "carry"),
    ("vsbc.vvm", "vvm", (8, 16, 32, 64), True, "carry"),
    ("vsbc.vxm", "vxm", (8, 16, 32, 64), True, "carry"),
    ("vmsbc.vvm", "mvvm", (8, 16, 32, 64), True, "carry"),
    ("vmsbc.vxm", "mvxm", (8, 16, 32, 64), True, "carry"),
    ("vmsbc.vv", "mvv_nomask", (8, 16, 32, 64), True, "carry"),
    ("vmsbc.vx", "mvx_nomask", (8, 16, 32, 64), True, "carry"),
    # 3. Comparisons (20: all DIEL)
    ("vmseq.vv", "cmp_vv", (8, 16, 32, 64), True, "cmp"),
    ("vmseq.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmseq.vi", "cmp_vi", (8, 16, 32, 64), True, "cmp"),
    ("vmsne.vv", "cmp_vv", (8, 16, 32, 64), True, "cmp"),
    ("vmsne.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmsne.vi", "cmp_vi", (8, 16, 32, 64), True, "cmp"),
    ("vmsltu.vv", "cmp_vv", (8, 16, 32, 64), True, "cmp"),
    ("vmsltu.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmslt.vv", "cmp_vv", (8, 16, 32, 64), True, "cmp"),
    ("vmslt.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmsleu.vv", "cmp_vv", (8, 16, 32, 64), True, "cmp"),
    ("vmsleu.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmsleu.vi", "cmp_vi", (8, 16, 32, 64), True, "cmp"),
    ("vmsle.vv", "cmp_vv", (8, 16, 32, 64), True, "cmp"),
    ("vmsle.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmsle.vi", "cmp_vi", (8, 16, 32, 64), True, "cmp"),
    ("vmsgtu.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmsgtu.vi", "cmp_vi", (8, 16, 32, 64), True, "cmp"),
    ("vmsgt.vx", "cmp_vx", (8, 16, 32, 64), True, "cmp"),
    ("vmsgt.vi", "cmp_vi", (8, 16, 32, 64), True, "cmp"),
    # 4. Merge & vector move (6: all DIEL)
    ("vmerge.vvm", "vvm", (8, 16, 32, 64), True, "merge"),
    ("vmerge.vxm", "vxm", (8, 16, 32, 64), True, "merge"),
    ("vmerge.vim", "vim", (8, 16, 32, 64), True, "merge"),
    ("vmv.v.v", "mv_v", (8, 16, 32, 64), True, "merge"),
    ("vmv.v.x", "mv_x", (8, 16, 32, 64), True, "merge"),
    ("vmv.v.i", "mv_i", (8, 16, 32, 64), True, "merge"),
    # 5. Sign/zero extensions (6: all DIEL)
    ("vzext.vf2", "ext", (16, 32, 64), True, "ext"),
    ("vsext.vf2", "ext", (16, 32, 64), True, "ext"),
    ("vzext.vf4", "ext", (32, 64), True, "ext"),
    ("vsext.vf4", "ext", (32, 64), True, "ext"),
    ("vzext.vf8", "ext", (64,), True, "ext"),
    ("vsext.vf8", "ext", (64,), True, "ext"),
    # 6. Widening add/sub (16: all DIEL)
    ("vwaddu.vv", "w_vv", (8, 16, 32), True, "wadd"),
    ("vwaddu.vx", "w_vx", (8, 16, 32), True, "wadd"),
    ("vwadd.vv", "w_vv", (8, 16, 32), True, "wadd"),
    ("vwadd.vx", "w_vx", (8, 16, 32), True, "wadd"),
    ("vwsubu.vv", "w_vv", (8, 16, 32), True, "wadd"),
    ("vwsubu.vx", "w_vx", (8, 16, 32), True, "wadd"),
    ("vwsub.vv", "w_vv", (8, 16, 32), True, "wadd"),
    ("vwsub.vx", "w_vx", (8, 16, 32), True, "wadd"),
    ("vwaddu.wv", "w_wv", (8, 16, 32), True, "wadd"),
    ("vwaddu.wx", "w_wx", (8, 16, 32), True, "wadd"),
    ("vwadd.wv", "w_wv", (8, 16, 32), True, "wadd"),
    ("vwadd.wx", "w_wx", (8, 16, 32), True, "wadd"),
    ("vwsubu.wv", "w_wv", (8, 16, 32), True, "wadd"),
    ("vwsubu.wx", "w_wx", (8, 16, 32), True, "wadd"),
    ("vwsub.wv", "w_wv", (8, 16, 32), True, "wadd"),
    ("vwsub.wx", "w_wx", (8, 16, 32), True, "wadd"),
    # 7. Narrowing shifts (6: all DIEL)
    ("vnsrl.wv", "n_wv", (8, 16, 32), True, "nshift"),
    ("vnsrl.wx", "n_wx", (8, 16, 32), True, "nshift"),
    ("vnsrl.wi", "n_wi", (8, 16, 32), True, "nshift"),
    ("vnsra.wv", "n_wv", (8, 16, 32), True, "nshift"),
    ("vnsra.wx", "n_wx", (8, 16, 32), True, "nshift"),
    ("vnsra.wi", "n_wi", (8, 16, 32), True, "nshift"),
    # 8. Fixed-point (32: all exempt)
    ("vsaddu.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vsaddu.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vsaddu.vi", "vi_s", (8, 16, 32, 64), False, "fixed"),
    ("vsadd.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vsadd.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vsadd.vi", "vi_s", (8, 16, 32, 64), False, "fixed"),
    ("vssubu.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vssubu.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vssub.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vssub.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vaaddu.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vaaddu.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vaadd.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vaadd.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vasubu.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vasubu.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vasub.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vasub.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vsmul.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vsmul.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vssrl.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vssrl.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vssrl.vi", "vi_u", (8, 16, 32, 64), False, "fixed"),
    ("vssra.vv", "vv", (8, 16, 32, 64), False, "fixed"),
    ("vssra.vx", "vx", (8, 16, 32, 64), False, "fixed"),
    ("vssra.vi", "vi_u", (8, 16, 32, 64), False, "fixed"),
    ("vnclipu.wv", "n_wv", (8, 16, 32), False, "fixed"),
    ("vnclipu.wx", "n_wx", (8, 16, 32), False, "fixed"),
    ("vnclipu.wi", "n_wi", (8, 16, 32), False, "fixed"),
    ("vnclip.wv", "n_wv", (8, 16, 32), False, "fixed"),
    ("vnclip.wx", "n_wx", (8, 16, 32), False, "fixed"),
    ("vnclip.wi", "n_wi", (8, 16, 32), False, "fixed"),
    # 9. Mul & MAC (29: all DIEL)
    ("vmul.vv", "vv", (8, 16, 32, 64), True, "mul"),
    ("vmul.vx", "vx", (8, 16, 32, 64), True, "mul"),
    ("vmulh.vv", "vv", (8, 16, 32, 64), True, "mul"),
    ("vmulh.vx", "vx", (8, 16, 32, 64), True, "mul"),
    ("vmulhu.vv", "vv", (8, 16, 32, 64), True, "mul"),
    ("vmulhu.vx", "vx", (8, 16, 32, 64), True, "mul"),
    ("vmulhsu.vv", "vv", (8, 16, 32, 64), True, "mul"),
    ("vmulhsu.vx", "vx", (8, 16, 32, 64), True, "mul"),
    ("vmadd.vv", "mac_vv", (8, 16, 32, 64), True, "mul"),
    ("vmadd.vx", "mac_vx", (8, 16, 32, 64), True, "mul"),
    ("vnmsub.vv", "mac_vv", (8, 16, 32, 64), True, "mul"),
    ("vnmsub.vx", "mac_vx", (8, 16, 32, 64), True, "mul"),
    ("vmacc.vv", "mac_vv", (8, 16, 32, 64), True, "mul"),
    ("vmacc.vx", "mac_vx", (8, 16, 32, 64), True, "mul"),
    ("vnmsac.vv", "mac_vv", (8, 16, 32, 64), True, "mul"),
    ("vnmsac.vx", "mac_vx", (8, 16, 32, 64), True, "mul"),
    ("vwmulu.vv", "w_vv", (8, 16, 32), True, "mul"),
    ("vwmulu.vx", "w_vx", (8, 16, 32), True, "mul"),
    ("vwmulsu.vv", "w_vv", (8, 16, 32), True, "mul"),
    ("vwmulsu.vx", "w_vx", (8, 16, 32), True, "mul"),
    ("vwmul.vv", "w_vv", (8, 16, 32), True, "mul"),
    ("vwmul.vx", "w_vx", (8, 16, 32), True, "mul"),
    ("vwmaccu.vv", "wmac_vv", (8, 16, 32), True, "mul"),
    ("vwmaccu.vx", "wmac_vx", (8, 16, 32), True, "mul"),
    ("vwmacc.vv", "wmac_vv", (8, 16, 32), True, "mul"),
    ("vwmacc.vx", "wmac_vx", (8, 16, 32), True, "mul"),
    ("vwmaccsu.vv", "wmac_vv", (8, 16, 32), True, "mul"),
    ("vwmaccsu.vx", "wmac_vx", (8, 16, 32), True, "mul"),
    ("vwmaccus.vx", "wmac_vx", (8, 16, 32), True, "mul"),
    # 10. Div & Rem (8: all exempt)
    ("vdivu.vv", "vv", (8, 16, 32, 64), False, "div"),
    ("vdivu.vx", "vx", (8, 16, 32, 64), False, "div"),
    ("vdiv.vv", "vv", (8, 16, 32, 64), False, "div"),
    ("vdiv.vx", "vx", (8, 16, 32, 64), False, "div"),
    ("vremu.vv", "vv", (8, 16, 32, 64), False, "div"),
    ("vremu.vx", "vx", (8, 16, 32, 64), False, "div"),
    ("vrem.vv", "vv", (8, 16, 32, 64), False, "div"),
    ("vrem.vx", "vx", (8, 16, 32, 64), False, "div"),
    # 11. Zvbb (16: all DIEL)
    ("vandn.vv", "vv", (8, 16, 32, 64), True, "zvbb"),
    ("vandn.vx", "vx", (8, 16, 32, 64), True, "zvbb"),
    ("vbrev.v", "unary", (8, 16, 32, 64), True, "zvbb"),
    ("vbrev8.v", "unary", (8, 16, 32, 64), True, "zvbb"),
    ("vrev8.v", "unary", (8, 16, 32, 64), True, "zvbb"),
    ("vclz.v", "unary", (8, 16, 32, 64), True, "zvbb"),
    ("vctz.v", "unary", (8, 16, 32, 64), True, "zvbb"),
    ("vcpop.v", "unary", (8, 16, 32, 64), True, "zvbb"),
    ("vrol.vv", "vv", (8, 16, 32, 64), True, "zvbb"),
    ("vrol.vx", "vx", (8, 16, 32, 64), True, "zvbb"),
    ("vror.vv", "vv", (8, 16, 32, 64), True, "zvbb"),
    ("vror.vx", "vx", (8, 16, 32, 64), True, "zvbb"),
    ("vror.vi", "vi_ror", (8, 16, 32, 64), True, "zvbb"),
    ("vwsll.vv", "w_vv", (8, 16, 32), True, "zvbb"),
    ("vwsll.vx", "w_vx", (8, 16, 32), True, "zvbb"),
    ("vwsll.vi", "w_vi", (8, 16, 32), True, "zvbb"),
]

assert len(VECTOR_INT_OPCODES) == 187
assert len({entry[0] for entry in VECTOR_INT_OPCODES}) == 187
assert sum(1 for entry in VECTOR_INT_OPCODES if entry[3]) == 139


def corner_values(sew: int) -> tuple[list[int], list[int], list[int]]:
    """Return corner-case operand lists (vs2, vs1, vd_init) of length >= 256 bytes."""
    mask = (1 << sew) - 1
    int_min = 1 << (sew - 1)
    int_max = int_min - 1
    alt55 = int("55" * (sew // 8), 16)
    altaa = int("aa" * (sew // 8), 16)
    pat01 = int(("0123456789abcdef"[: sew // 4]), 16)
    a_vals = [
        0, 1, 2, mask, int_min, int_max, int_min + 1, int_max - 1,
        alt55, altaa, pat01, int_min | 1, 3, mask - 1, 7, 0x81 & mask,
    ]
    b_vals = [
        0, 1, mask, int_min, int_max, 2, sew - 1, sew,
        sew + 3, mask, int_min, 3, mask - 1, 0, 1, mask,
    ]
    c_vals = [
        (0xA5A5A5A5A5A5A5A5 ^ (i * 0x13579BDF)) & mask for i in range(16)
    ]
    # Tile to 512 bytes (supports up to m2 at VLEN=2048 or m8 at VLEN=512)
    per_512 = 512 // (sew // 8)
    a_full = [a_vals[i % len(a_vals)] for i in range(per_512)]
    b_full = [b_vals[i % len(b_vals)] for i in range(per_512)]
    c_full = [c_vals[i % len(c_vals)] for i in range(per_512)]
    return a_full, b_full, c_full


def emit_data_section() -> str:
    lines = [".section .data", ".align 4"]
    # Mask patterns (256 bytes each for VLEN up to 2048)
    mask_alt = [0xA5, 0x5A, 0xC3, 0x3C, 0xF0, 0x0F, 0x99, 0x66]
    lines.append("mask_alt:")
    lines.append("  .byte " + ", ".join(f"0x{mask_alt[i % 8]:02x}" for i in range(256)))
    lines.append("mask_zero:")
    lines.append("  .byte " + ", ".join("0x00" for _ in range(256)))
    lines.append("mask_ones:")
    lines.append("  .byte " + ", ".join("0xff" for _ in range(256)))
    lines.append("mask_edge:")
    lines.append("  .byte " + ", ".join("0x81" if i % 2 == 0 else "0x42" for i in range(256)))
    for sew in (8, 16, 32, 64):
        a_vals, b_vals, c_vals = corner_values(sew)
        directive = {8: ".byte", 16: ".half", 32: ".word", 64: ".quad"}[sew]
        for label, vals in ((f"vec_a_e{sew}", a_vals), (f"vec_b_e{sew}", b_vals), (f"vec_c_e{sew}", c_vals)):
            lines.append(f".align 4\n{label}:")
            for off in range(0, len(vals), 8):
                chunk = vals[off : off + 8]
                lines.append(f"  {directive} " + ", ".join(f"0x{v:x}" for v in chunk))
    # Special wide-source corner vector for vnclip / vnclipu (rounding-to-overflow cases)
    for sew in (8, 16, 32):
        w2 = sew * 2
        directive = {16: ".half", 32: ".word", 64: ".quad"}[w2]
        wmax = (1 << w2) - 1
        wsmax = (1 << (w2 - 1)) - 1
        wsmin = 1 << (w2 - 1)
        smin_shifted = ((1 << (sew - 1)) << sew) & wmax  # -2^(sew-1) * 2^sew
        smin_m1 = (smin_shifted - 1) & wmax
        vals = [
            wsmax, wmax, wsmin, 0, 1, wmax - 1, smin_shifted, smin_m1,
            (1 << sew) - 1, (1 << sew), ((1 << (sew - 1)) - 1) << 1 | 1,
            (wsmax >> 1), (wsmin >> 1) | wsmin, 0x5555555555555555 & wmax,
            0xAAAAAAAAAAAAAAAA & wmax, (1 << (w2 - 2)) + 1,
        ]
        per_512 = 512 // (w2 // 8)
        full = [vals[i % len(vals)] for i in range(per_512)]
        lines.append(f".align 4\nvec_wide_e{sew}:")
        for off in range(0, len(full), 8):
            lines.append(f"  {directive} " + ", ".join(f"0x{v:x}" for v in full[off : off + 8]))
    return "\n".join(lines) + "\n"


def asm_header(trap_handler: bool = False) -> str:
    hdr = [
        ".section .text.init",
        ".globl _start",
        "_start:",
    ]
    if trap_handler:
        hdr += [
            "    la t0, trap_handler",
            "    csrw mtvec, t0",
            "    li s0, 0",
        ]
    hdr += [
        "    li t0, (1 << 9) | (1 << 13)",
        "    csrs mstatus, t0",
        "    csrwi vxrm, 0",
        "    csrwi vxsat, 0",
        "    la t0, mask_alt",
        "    vsetvli t1, zero, e8, m1, ta, ma",
        "    vle8.v v0, (t0)",
    ]
    return "\n".join(hdr) + "\n"


def asm_footer(trap_handler: bool = False) -> str:
    foot = [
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
    ]
    if trap_handler:
        foot += [
            ".align 4",
            "trap_handler:",
            "    csrr s0, mcause",
            "    csrr t4, mepc",
            "    addi t4, t4, 4",
            "    csrw mepc, t4",
            "    mret",
        ]
    return "\n".join(foot) + "\n"


def emit_op_insn(mnemonic: str, form: str, sew: int, masked: bool, imm_val: int | None = None) -> list[str]:
    """Emit one vector instruction with valid non-overlapping registers (v2=vs2, v4=vs1, v8=vd, v12=wide_vs2)."""
    m_suf = ", v0.t" if masked else ""
    if form == "vv":
        return [f"    {mnemonic} v8, v2, v4{m_suf}"]
    if form == "vx":
        return [f"    {mnemonic} v8, v2, a0{m_suf}"]
    if form == "vi_s":
        imm = -1 if imm_val is None else imm_val
        return [f"    {mnemonic} v8, v2, {imm}{m_suf}"]
    if form == "vi_u":
        imm = min(31, sew + 3) if imm_val is None else imm_val
        return [f"    {mnemonic} v8, v2, {imm}{m_suf}"]
    if form == "vi_ror":
        imm = (sew - 1) if imm_val is None else imm_val
        return [f"    {mnemonic} v8, v2, {imm}{m_suf}"]
    if form == "vvm":
        return [f"    {mnemonic} v8, v2, v4, v0"]
    if form == "vxm":
        return [f"    {mnemonic} v8, v2, a0, v0"]
    if form == "vim":
        imm = -1 if imm_val is None else imm_val
        return [f"    {mnemonic} v8, v2, {imm}, v0"]
    if form == "mvvm":
        return [f"    {mnemonic} v10, v2, v4, v0"]
    if form == "mvxm":
        return [f"    {mnemonic} v10, v2, a0, v0"]
    if form == "mvim":
        imm = -1 if imm_val is None else imm_val
        return [f"    {mnemonic} v10, v2, {imm}, v0"]
    if form == "mvv_nomask":
        return [f"    {mnemonic} v10, v2, v4"]
    if form == "mvx_nomask":
        return [f"    {mnemonic} v10, v2, a0"]
    if form == "mvi_nomask":
        imm = -1 if imm_val is None else imm_val
        return [f"    {mnemonic} v10, v2, {imm}"]
    if form == "cmp_vv":
        return [f"    {mnemonic} v10, v2, v4{m_suf}"]
    if form == "cmp_vx":
        return [f"    {mnemonic} v10, v2, a0{m_suf}"]
    if form == "cmp_vi":
        imm = -1 if imm_val is None else imm_val
        return [f"    {mnemonic} v10, v2, {imm}{m_suf}"]
    if form == "mv_v":
        return [f"    {mnemonic} v8, v4"]
    if form == "mv_x":
        return [f"    {mnemonic} v8, a0"]
    if form == "mv_i":
        imm = -16 if imm_val is None else imm_val
        return [f"    {mnemonic} v8, {imm}"]
    if form == "ext":
        return [f"    {mnemonic} v8, v2{m_suf}"]
    if form == "unary":
        return [f"    {mnemonic} v8, v2{m_suf}"]
    if form == "mac_vv":
        return [f"    {mnemonic} v8, v4, v2{m_suf}"]
    if form == "mac_vx":
        return [f"    {mnemonic} v8, a0, v2{m_suf}"]
    if form == "w_vv":
        return [f"    {mnemonic} v8, v2, v4{m_suf}"]
    if form == "w_vx":
        return [f"    {mnemonic} v8, v2, a0{m_suf}"]
    if form == "w_vi":
        imm = min(31, sew + 1) if imm_val is None else imm_val
        return [f"    {mnemonic} v8, v2, {imm}{m_suf}"]
    if form == "w_wv":
        return [f"    {mnemonic} v8, v12, v4{m_suf}"]
    if form == "w_wx":
        return [f"    {mnemonic} v8, v12, a0{m_suf}"]
    if form == "wmac_vv":
        return [f"    {mnemonic} v8, v4, v2{m_suf}"]
    if form == "wmac_vx":
        return [f"    {mnemonic} v8, a0, v2{m_suf}"]
    if form == "n_wv":
        return [f"    {mnemonic} v8, v12, v4{m_suf}"]
    if form == "n_wx":
        return [f"    {mnemonic} v8, v12, a0{m_suf}"]
    if form == "n_wi":
        imm = min(31, sew) if imm_val is None else imm_val
        return [f"    {mnemonic} v8, v12, {imm}{m_suf}"]
    raise ValueError(f"Unknown form {form!r} for {mnemonic}")


def emit_load_operands(sew: int, lmul: str, vl_expr: str, policy: str = "ta, ma") -> list[str]:
    """Load v2 (vs2), v4 (vs1), v8 (vd init), v10 (mask vd init), v12 (wide vs2) cleanly."""
    lines = [
        f"    vsetvli t1, {vl_expr}, e{sew}, {lmul}, {policy}",
        f"    la t2, vec_a_e{sew}",
        f"    vle{sew}.v v2, (t2)",
        f"    la t2, vec_b_e{sew}",
        f"    vle{sew}.v v4, (t2)",
        f"    la t2, vec_c_e{sew}",
        f"    vle{sew}.v v8, (t2)",
        f"    la t2, mask_edge",
        f"    vsetvli t3, zero, e8, m1, ta, ma",
        f"    vle8.v v10, (t2)",
    ]
    if sew < 64 and lmul in ("mf8", "mf4", "mf2", "m1", "m2", "m4"):
        wide_lmul = {"mf8": "mf4", "mf4": "mf2", "mf2": "m1", "m1": "m2", "m2": "m4", "m4": "m8"}[lmul]
        lines += [
            f"    vsetvli t3, {vl_expr}, e{sew * 2}, {wide_lmul}, ta, ma",
            f"    la t2, vec_wide_e{sew}",
            f"    vle{sew * 2}.v v12, (t2)",
            f"    la t2, vec_c_e{sew * 2}",
            f"    vle{sew * 2}.v v8, (t2)",
        ]
    lines.append(f"    vsetvli t1, {vl_expr}, e{sew}, {lmul}, {policy}")
    return lines


def build_group_suite(
    groups: tuple[str, ...],
    vlen: int,
    emitted: set[str],
    sweep_vxrm: bool = False,
    compact: bool = False,
    sews_filter: tuple[int, ...] = (8, 16, 32, 64),
    include_masked_vxsat: bool = False,
) -> str:
    """Build an assembly test program covering all opcodes in the requested groups."""
    ops = [entry for entry in VECTOR_INT_OPCODES if entry[4] in groups]
    lines = [asm_header()]
    scalar_vals = {
        8: [0xFF, 0x80, 0x05],
        16: [0xFFFF, 0x8000, 0x0013],
        32: [0xFFFFFFFF, 0x80000000, 0x00000025],
        64: [0xFFFFFFFFFFFFFFFF, 0x8000000000000000, 0x0000000000000043],
    }

    for sew in sews_filter:
        sew_ops = [entry for entry in ops if sew in entry[2]]
        if not sew_ops:
            continue
        vlmax = vlen // sew
        vl_mid = max(1, vlmax - 1) if vlmax > 1 else 1
        configs = [(vlmax, "ta, ma", False)]
        if not compact:
            configs.append((vl_mid, "tu, mu", True))
        for vl_val, policy, masked in configs:
            lines.append(f"    li t0, {vl_val}")
            lines += emit_load_operands(sew, "m1", "t0", policy)
            vxrm_list = (0, 1, 2, 3) if (sweep_vxrm and not compact) else (0, 1) if sweep_vxrm else (0,)
            for vxrm in vxrm_list:
                if sweep_vxrm:
                    lines.append(f"    csrwi vxrm, {vxrm}")
                for mnemonic, form, _, _, grp in sew_ops:
                    emitted.add(mnemonic)
                    if grp == "fixed":
                        lines.append("    csrwi vxsat, 0")
                    sc = scalar_vals[sew][vxrm % len(scalar_vals[sew])]
                    if form in ("vx", "vxm", "mvxm", "mvx_nomask", "cmp_vx", "mv_x", "mac_vx", "w_vx", "w_wx", "wmac_vx", "n_wx"):
                        lines.append(f"    li a0, 0x{sc:x}")
                    lines += emit_op_insn(mnemonic, form, sew, masked)
                    # Extra corner checks for immediate sign-extension, vror.vi bit 26, and shift>=SEW
                    if not compact and not masked:
                        if mnemonic == "vror.vi":
                            for extra_imm in (0, 1, 31, 32, 33, 63):
                                lines += emit_op_insn(mnemonic, form, sew, False, imm_val=extra_imm)
                        elif mnemonic in ("vsaddu.vi", "vmsleu.vi", "vmsgtu.vi", "vadd.vi"):
                            lines += emit_op_insn(mnemonic, form, sew, False, imm_val=-16)
                            lines += emit_op_insn(mnemonic, form, sew, False, imm_val=15)
                        elif mnemonic in ("vsll.vi", "vsrl.vi", "vsra.vi", "vssrl.vi", "vssra.vi", "vnsrl.wi", "vnsra.wi", "vnclipu.wi", "vnclip.wi", "vwsll.vi"):
                            lines += emit_op_insn(mnemonic, form, sew, False, imm_val=0)
                            lines += emit_op_insn(mnemonic, form, sew, False, imm_val=31)
                        elif grp == "div" and form == "vx":
                            # Explicit divide-by-zero and INT_MIN / -1 checks
                            lines.append("    li a0, 0")
                            lines += emit_op_insn(mnemonic, form, sew, False)
                            lines.append("    li a0, -1")
                            lines += emit_op_insn(mnemonic, form, sew, False)
                    # Restore v8 initial pattern after destructive MAC/widening ops
                    if form in ("mac_vv", "mac_vx", "wmac_vv", "wmac_vx"):
                        if sew < 64 and form.startswith("wmac"):
                            lines += [
                                f"    vsetvli t3, t0, e{sew * 2}, m2, ta, ma",
                                f"    la t2, vec_c_e{sew * 2}",
                                f"    vle{sew * 2}.v v8, (t2)",
                                f"    vsetvli t1, t0, e{sew}, m1, {policy}",
                            ]
                        else:
                            lines += [
                                f"    la t2, vec_c_e{sew}",
                                f"    vle{sew}.v v8, (t2)",
                            ]

    # Dedicated masked-off vxsat non-pollution test
    if include_masked_vxsat:
        lines += [
            "    la t0, mask_zero",
            "    vsetvli t1, zero, e8, m1, ta, ma",
            "    vle8.v v0, (t0)",
            "    li t0, 4",
            "    vsetvli t1, t0, e32, m1, tu, mu",
            "    la t2, vec_a_e32",
            "    vle32.v v2, (t2)",
            "    la t2, vec_b_e32",
            "    vle32.v v4, (t2)",
            "    la t2, vec_c_e32",
            "    vle32.v v8, (t2)",
            "    csrwi vxsat, 0",
            "    vsaddu.vv v8, v2, v4, v0.t",
            "    vsadd.vv v8, v2, v4, v0.t",
            "    vsmul.vv v8, v2, v4, v0.t",
            "    csrr t3, vxsat",
            "    bnez t3, fail",
            "    # Also verify vl=0 does not set vxsat",
            "    vsetvli t1, zero, e32, m1, ta, ma",
            "    li t0, 0",
            "    vsetvli t1, t0, e32, m1, ta, ma",
            "    vsaddu.vv v8, v2, v4",
            "    csrr t3, vxsat",
            "    bnez t3, fail",
        ]

    lines.append(asm_footer())
    lines.append(emit_data_section())
    return "\n".join(lines)


def build_lmul_vl_illegal_suite(vlen: int) -> str:
    """Exercise all LMULs (mf8..m8), vl in {0,1,mid,VLMAX}, legal overlaps, and illegal traps."""
    lines = [asm_header(trap_handler=True)]

    # 1. Sweep ALL legal LMULs at SEW=8 (mf8, mf4, mf2, m1, m2, m4, m8)
    for lmul, ratio_num, ratio_den in (
        ("mf8", 1, 8), ("mf4", 1, 4), ("mf2", 1, 2),
        ("m1", 1, 1), ("m2", 2, 1), ("m4", 4, 1), ("m8", 8, 1),
    ):
        vlmax = (vlen // 8) * ratio_num // ratio_den
        if vlmax == 0:
            continue
        vl_points = sorted({0, 1, max(1, vlmax // 2), max(1, vlmax - 1), vlmax})
        # Choose non-overlapping aligned register bases for m1..m8
        regs = max(1, ratio_num)
        v_a = regs
        v_b = regs * 2
        v_d = regs * 3
        if v_d + regs > 32:
            v_a, v_b, v_d = 8, 16, 24
        for vl_val in vl_points:
            lines += [
                f"    li t0, {vl_val}",
                f"    vsetvli t1, t0, e8, {lmul}, tu, mu",
                f"    la t2, vec_a_e8",
                f"    vle8.v v{v_a}, (t2)",
                f"    la t2, vec_b_e8",
                f"    vle8.v v{v_b}, (t2)",
                f"    la t2, vec_c_e8",
                f"    vle8.v v{v_d}, (t2)",
                f"    vadd.vv v{v_d}, v{v_a}, v{v_b}, v0.t",
                f"    vmseq.vv v1, v{v_a}, v{v_b}, v0.t",
                f"    vadc.vvm v{v_d}, v{v_a}, v{v_b}, v0",
                f"    vmadc.vvm v1, v{v_a}, v{v_b}, v0",
                f"    vrol.vv v{v_d}, v{v_a}, v{v_b}, v0.t",
                f"    vmul.vv v{v_d}, v{v_a}, v{v_b}, v0.t",
            ]
        # Widening & narrowing for mf8..m4
        if lmul != "m8":
            w_lmul = {"mf8": "mf4", "mf4": "mf2", "mf2": "m1", "m1": "m2", "m2": "m4", "m4": "m8"}[lmul]
            w_regs = max(1, regs * 2)
            # Disjoint aligned groups: wide dest/src at v16 (aligned to 8), narrow srcs at v4, v8
            nv_a = 4 if regs <= 4 else 8
            nv_b = 8 if regs <= 4 else 12
            wv_d = 16
            lines += [
                f"    li t0, {vlmax}",
                f"    vsetvli t1, t0, e16, {w_lmul}, ta, ma",
                f"    la t2, vec_wide_e8",
                f"    vle16.v v{wv_d}, (t2)",
                f"    vsetvli t1, t0, e8, {lmul}, tu, mu",
                f"    la t2, vec_a_e8",
                f"    vle8.v v{nv_a}, (t2)",
                f"    la t2, vec_b_e8",
                f"    vle8.v v{nv_b}, (t2)",
                f"    vwadd.vv v{wv_d}, v{nv_a}, v{nv_b}, v0.t",
                f"    vwmacc.vv v{wv_d}, v{nv_b}, v{nv_a}, v0.t",
                f"    vwsll.vv v{wv_d}, v{nv_a}, v{nv_b}, v0.t",
                f"    csrwi vxsat, 0",
                f"    vnclip.wv v{nv_a}, v{wv_d}, v{nv_b}, v0.t",
                f"    vnsra.wv v{nv_a}, v{wv_d}, v{nv_b}, v0.t",
            ]

    # 2. Legal mixed-width overlaps (RVV 1.0 Section 31.5.2)
    lines += [
        "    li t0, 4",
        "    vsetvli t1, t0, e16, m1, ta, ma",
        "    la t2, vec_a_e16",
        "    vle16.v v5, (t2)",
        "    la t2, vec_b_e16",
        "    vle16.v v6, (t2)",
        "    # Legal widening overlap: vd=[v4,v5], vs2=v5 (highest-numbered half)",
        "    vwadd.vv v4, v5, v6",
        "    # Legal narrowing overlap: vs2=[v4,v5], vd=v4 (lowest-numbered half)",
        "    vnsrl.wv v4, v4, v6",
        "    # Legal extension overlap: vd=[v8,v9], vs2=v9 (m2, vf2)",
        "    vsetvli t1, t0, e16, m2, ta, ma",
        "    la t2, vec_a_e8",
        "    vsetvli t3, t0, e8, m1, ta, ma",
        "    vle8.v v9, (t2)",
        "    vsetvli t1, t0, e16, m2, ta, ma",
        "    vzext.vf2 v8, v9",
    ]

    # 3. Illegal encoding & overlap traps (must trap with mcause == 2 and not pollute vxsat)
    lines += [
        "    # 3a. Widening at SEW=64 -> illegal instruction",
        "    vsetivli t0, 2, e64, m1, ta, ma",
        "    li s0, 0",
        "    vwadd.vv v8, v2, v4",
        "    li t1, 2",
        "    bne s0, t1, fail",
        "    # 3b. Widening overlap in lower half: vd=[v4,v5], vs2=v4 at m1 -> illegal",
        "    vsetivli t0, 4, e16, m1, ta, ma",
        "    li s0, 0",
        "    vwadd.vv v4, v4, v6",
        "    li t1, 2",
        "    bne s0, t1, fail",
        "    # 3c. Narrowing overlap in upper half: vs2=[v4,v5], vd=v5 at m1 -> illegal",
        "    li s0, 0",
        "    vnsrl.wv v5, v4, v6",
        "    li t1, 2",
        "    bne s0, t1, fail",
        "    # 3d. Masked vd == v0 on saturating op -> illegal & vxsat stays 0",
        "    csrwi vxsat, 0",
        "    li s0, 0",
        "    vsaddu.vv v0, v2, v4, v0.t",
        "    li t1, 2",
        "    bne s0, t1, fail",
        "    csrr t2, vxsat",
        "    bnez t2, fail",
        "    # 3e. Unaligned register group at m2 -> illegal",
        "    vsetivli t0, 4, e32, m2, ta, ma",
        "    li s0, 0",
        "    vadd.vv v3, v2, v4",
        "    li t1, 2",
        "    bne s0, t1, fail",
    ]

    lines.append(asm_footer(trap_handler=True))
    lines.append(emit_data_section())
    return "\n".join(lines)


def run_int_negative_controls(
    dut_events: list[dict[str, Any]],
    ref_events: list[dict[str, Any]],
    vlen: int,
) -> None:
    """Verify differential checker catches missed vxsat, spurious vxsat, and VRF bit flips."""
    sat_idx = next(
        i for i in range(1, len(dut_events))
        if dut_events[i]["vxsat"] == 1 and dut_events[i - 1]["vxsat"] == 0 and dut_events[i]["vregs"]
    )
    nosat_idx = next(
        i for i in range(1, len(dut_events))
        if dut_events[i]["vxsat"] == 0 and dut_events[i - 1]["vxsat"] == 0 and dut_events[i]["vregs"]
    )

    # 1. Missed vxsat on a saturating fixed-point op
    m1 = copy.deepcopy(dut_events)
    m1[sat_idx]["vxsat"] = 0

    # 2. Spurious vxsat on a non-saturating / masked-off op
    m2 = copy.deepcopy(dut_events)
    m2[nosat_idx]["vxsat"] = 1

    # 3. Single-bit VRF corruption on VectorInt result
    m3 = copy.deepcopy(dut_events)
    vr = next(iter(m3[sat_idx]["vregs"]))
    bs = bytearray.fromhex(m3[sat_idx]["vregs"][vr])
    bs[0] ^= 0x80
    m3[sat_idx]["vregs"][vr] = bs.hex()

    for name, mutated in (
        ("neg_missed_vxsat", m1),
        ("neg_spurious_vxsat", m2),
        ("neg_int_vrf_bit_flip", m3),
    ):
        try:
            vd.compare_traces(mutated, ref_events, vlen)
        except AssertionError as exc:
            print(f"  [NEG PASS] {name} rejected: {str(exc).splitlines()[0]}")
        else:
            raise RuntimeError(f"Negative control {name} was NOT rejected!")


def run_verilator_lint(rtl_dir: Path) -> None:
    sv_files = [
        str((rtl_dir / name).resolve())
        for name in (rtl_dir / "filelist.f").read_text().splitlines()
        if name.strip() and not name.startswith("ref_")
    ]
    vd.run_cmd(
        [
            "verilator",
            "--lint-only",
            "-Wno-fatal",
            f"-I{rtl_dir.resolve()}",
            "--top-module",
            "DitDahA1",
            *sv_files,
        ],
        timeout=300,
    )
    print(f"[LINT PASS] {rtl_dir.name}: Verilator --lint-only clean")


def _build_profile_suites(vlen: int, compact: bool) -> tuple[list[tuple[str, str]], set[str]]:
    emitted: set[str] = set()
    suite_specs: list[tuple[str, str]] = [
        ("alu_shifts", build_group_suite(("alu",), vlen, emitted, compact=compact)),
        ("carry_cmp_merge", build_group_suite(("carry", "cmp", "merge"), vlen, emitted, compact=compact)),
        ("ext_widen_narrow", build_group_suite(("ext", "wadd", "nshift"), vlen, emitted, compact=compact)),
        ("fixed_e8", build_group_suite(("fixed",), vlen, emitted, sweep_vxrm=True, compact=compact, sews_filter=(8,))),
        ("fixed_e16", build_group_suite(("fixed",), vlen, emitted, sweep_vxrm=True, compact=compact, sews_filter=(16,))),
        ("fixed_e32", build_group_suite(("fixed",), vlen, emitted, sweep_vxrm=True, compact=compact, sews_filter=(32,), include_masked_vxsat=True)),
        ("fixed_e64", build_group_suite(("fixed",), vlen, emitted, sweep_vxrm=True, compact=compact, sews_filter=(64,))),
        ("mul_mac_e8_e16", build_group_suite(("mul", "div"), vlen, emitted, compact=compact, sews_filter=(8, 16))),
        ("mul_mac_e32_e64", build_group_suite(("mul", "div"), vlen, emitted, compact=compact, sews_filter=(32, 64))),
        ("zvbb_bitmanip", build_group_suite(("zvbb",), vlen, emitted, compact=compact)),
    ]
    if not compact:
        suite_specs.append(("lmul_vl_illegal", build_lmul_vl_illegal_suite(vlen)))
    assert len(emitted) == 187, f"Expected 187 opcodes emitted, got {len(emitted)}"
    return suite_specs, emitted


def _run_int_case(
    profile_name: str,
    suite_name: str,
    asm_src: str,
    sim_bin: Path,
    meta: dict[str, Any],
    work_dir: Path,
    run_sail: bool,
    run_negatives: bool,
) -> dict[str, Any]:
    t_case = monotonic()
    vlen = meta["vlen"]
    case_dir = work_dir / suite_name
    timing: dict[str, float] = {}

    t0 = monotonic()
    elf_path, bin_path = vd.assemble_elf(asm_src, case_dir / "elf", name=suite_name)
    timing["assemble"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    dut_events = vd.run_dut_trace(sim_bin, bin_path, case_dir / f"{suite_name}_dut.jsonl", max_cycles=1200000)
    timing["sim"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    ref_events = vd.run_spike_trace(elf_path, vlen, case_dir / f"{suite_name}_spike.log")
    timing["spike"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    stats = vd.compare_traces(dut_events, ref_events, vlen)
    timing["diff_check"] = round(monotonic() - t0, 3)

    if run_sail:
        t0 = monotonic()
        vd.run_sail_check(elf_path, vlen, case_dir / "sail", expected_final_vrf=stats["final_vrf"])
        timing["sail"] = round(monotonic() - t0, 3)

    if run_negatives and suite_name == "fixed_e32":
        t0 = monotonic()
        run_int_negative_controls(dut_events, ref_events, vlen)
        timing["negatives"] = round(monotonic() - t0, 3)

    sec = round(monotonic() - t_case, 3)
    print(
        f"[INT DIFF PASS] {profile_name}/{suite_name} (VLEN={vlen}/DLEN={meta['dlen']}): "
        f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
        f"(Spike+{'Sail' if run_sail else 'no-Sail'}, {sec:.2f}s)"
    )
    return {
        "commits": stats["commits"],
        "vreg_updates": stats["vreg_updates"],
        "seconds": sec,
        "timing": timing,
    }


def verify_profile(
    profile_name: str,
    rtl_dir: Path,
    work_dir: Path,
    run_sail: bool,
    compact: bool = False,
    run_negatives: bool = False,
    jobs: int = 1,
) -> dict[str, Any]:
    t_prof = monotonic()
    t0 = monotonic()
    sim_bin, meta = _compile_diff_sim(rtl_dir, work_dir / "sim", min(4, max(1, jobs)))
    compile_sec = round(monotonic() - t0, 3)
    vlen = meta["vlen"]
    suite_specs, emitted = _build_profile_suites(vlen, compact)
    priority = {"lmul_vl_illegal": 0, "mul_mac_e8_e16": 1, "zvbb_bitmanip": 2, "ext_widen_narrow": 3}
    ordered = sorted(suite_specs, key=lambda item: priority.get(item[0], 10))

    cases_out: dict[str, dict[str, Any]] = {}
    with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(ordered)))) as pool:
        futs = {
            pool.submit(
                _run_int_case, profile_name, sname, asm_src, sim_bin, meta, work_dir, run_sail, run_negatives,
            ): sname
            for sname, asm_src in ordered
        }
        for fut, sname in futs.items():
            cases_out[sname] = fut.result()

    ordered_cases = {sname: cases_out[sname] for sname, _ in suite_specs}
    return {
        "profile": profile_name,
        "vlen": vlen,
        "dlen": meta["dlen"],
        "opcodes": len(emitted),
        "suites": len(suite_specs),
        "commits": sum(c["commits"] for c in ordered_cases.values()),
        "vreg_updates": sum(c["vreg_updates"] for c in ordered_cases.values()),
        "compile_seconds": compile_sec,
        "seconds": round(monotonic() - t_prof, 3),
        "cases": ordered_cases,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-int"))
    parser.add_argument("--rtl-root", type=Path, default=None)
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--skip-sail", action="store_true")
    parser.add_argument("--skip-2048", action="store_true")
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()

    workers = _resolve_jobs(args.jobs)
    build_jobs = min(4, workers)

    profiles = [
        ("128_64", 128, 64, 64),
        ("512_512", 512, 512, 256),
    ]
    if not args.skip_2048:
        profiles += [
            ("2048_512", 2048, 512, 256),
            ("2048_2048", 2048, 2048, 512),
        ]

    rtl_root = args.rtl_root
    if rtl_root is None:
        rtl_root = args.output / "rtl"
        with ThreadPoolExecutor(max_workers=min(workers, len(profiles))) as pool:
            list(pool.map(lambda p: vd.build_trace_rtl(rtl_root, args.base_config, [p]), profiles))

    run_profiles: list[tuple[str, bool, bool]] = [
        ("128_64", False, False),
        ("512_512", False, True),
    ]
    if not args.skip_2048:
        run_profiles.append(("2048_512", True, False))

    # Compile simulators first (cached across suites), then fan out all cases across one worker pool.
    compiled: dict[str, tuple[Path, dict[str, Any], float, list[tuple[str, str]], int]] = {}
    for pname, compact, _ in run_profiles:
        t0 = monotonic()
        sim_bin, meta = _compile_diff_sim(rtl_root / f"rtl_{pname}", args.output / f"run_{pname}" / "sim", build_jobs)
        compile_sec = round(monotonic() - t0, 3)
        suite_specs, emitted = _build_profile_suites(meta["vlen"], compact)
        compiled[pname] = (sim_bin, meta, compile_sec, suite_specs, len(emitted))

    priority = {"lmul_vl_illegal": 0, "mul_mac_e8_e16": 1, "zvbb_bitmanip": 2, "ext_widen_narrow": 3}
    case_tasks: list[tuple[int, str, str, str, bool]] = []
    for pname, _, run_neg in run_profiles:
        _, meta, _, suite_specs, _ = compiled[pname]
        prof_weight = 0 if meta["vlen"] >= 512 else 100
        for sname, asm_src in suite_specs:
            case_tasks.append((prof_weight + priority.get(sname, 10), pname, sname, asm_src, run_neg))
    case_tasks.sort(key=lambda item: item[0])

    case_results: dict[tuple[str, str], dict[str, Any]] = {}
    t_exec = monotonic()
    with ThreadPoolExecutor(max_workers=min(workers, len(case_tasks) + (0 if args.skip_2048 else 1))) as pool:
        lint_fut = None
        if not args.skip_2048:
            lint_fut = pool.submit(run_verilator_lint, rtl_root / "rtl_2048_2048")
        futs = {
            pool.submit(
                _run_int_case,
                pname, sname, asm_src, compiled[pname][0], compiled[pname][1],
                args.output / f"run_{pname}", not args.skip_sail, run_neg,
            ): (pname, sname)
            for _, pname, sname, asm_src, run_neg in case_tasks
        }
        for fut, key in futs.items():
            case_results[key] = fut.result()
        if lint_fut is not None:
            lint_fut.result()
    exec_sec = round(monotonic() - t_exec, 3)

    summaries = []
    for pname, _, _ in run_profiles:
        _, meta, compile_sec, suite_specs, op_count = compiled[pname]
        ordered_cases = {sname: case_results[(pname, sname)] for sname, _ in suite_specs}
        summaries.append({
            "profile": pname,
            "vlen": meta["vlen"],
            "dlen": meta["dlen"],
            "opcodes": op_count,
            "suites": len(suite_specs),
            "commits": sum(c["commits"] for c in ordered_cases.values()),
            "vreg_updates": sum(c["vreg_updates"] for c in ordered_cases.values()),
            "compile_seconds": compile_sec,
            "seconds": round(compile_sec + sum(c["seconds"] for c in ordered_cases.values()), 3),
            "wall_exec_seconds": exec_sec,
            "cases": ordered_cases,
        })

    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "summary.json").write_text(json.dumps(summaries, indent=2) + "\n")
    print("ALL_VECTOR_INT_187_OPCODES_PASS")


if __name__ == "__main__":
    main()
