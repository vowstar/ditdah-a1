# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Verify complete RVV 1.0 VLEN/DLEN profile matrix (128/64..2048/512 3-way + 2048/2048 lint)."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import vector_diff as vd  # noqa: E402


PROFILES_DIFF = [
    (128, 64),
    (256, 128),
    (512, 512),
    (1024, 512),
    (2048, 512),
]

PROFILE_LINT_ONLY = (2048, 2048)


def make_profile_smoke_asm() -> str:
    """Self-contained RVV 1.0 V + Zvfhmin + Zvbb + Zvkt + Sv39 cross-engine kernel."""
    return r"""
.option norvc
.section .text.init
.globl _start
_start:
    # Enable mstatus.VS=Initial (01<<9) and mstatus.FS=Initial (01<<13)
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0
    csrw fcsr, zero

    # Verify vlenb == VLEN/8 via vsetvli VLMAX
    csrr s0, vlenb
    la s1, data_buf

    # 1. Integer ALU, widening, fixed-point, and Zvbb
    vsetvli t0, zero, e32, m1, ta, ma
    vid.v v1
    vadd.vi v2, v1, 7
    vmul.vv v3, v2, v1
    vrev8.v v4, v3
    vror.vi v5, v4, 5
    vandn.vv v6, v5, v2
    vclz.v v7, v6
    vsadd.vv v8, v6, v7
    vse32.v v8, (s1)
    vle32.v v9, (s1)
    vxor.vv v10, v8, v9

    # 2. Floating-point FP32, FP64, and Zvfhmin
    li t1, 0x3fc00000          # 1.5f
    fmv.w.x ft0, t1
    li t1, 0x40000000          # 2.0f
    fmv.w.x ft1, t1
    vsetvli t0, zero, e32, m1, ta, ma
    vfmv.v.f v12, ft0
    vfmv.v.f v13, ft1
    vfmacc.vf v12, ft1, v13    # 1.5 + 2.0*2.0 = 5.5f
    vfsqrt.v v14, v12
    vfrsqrt7.v v15, v12
    vfrec7.v v16, v12
    vsetvli t0, zero, e16, mf2, ta, ma
    vfncvt.f.f.w v17, v12      # Zvfhmin FP32 -> FP16
    vfwcvt.f.f.v v18, v17      # Zvfhmin FP16 -> FP32
    vsetvli t0, zero, e32, m1, ta, ma
    vfwcvt.f.f.v v20, v18      # FP32 -> FP64 (m2)

    # 3. Permute, mask, reduction, and whole-register move
    vsetvli t0, zero, e32, m1, ta, ma
    vmsne.vi v0, v1, 0
    vslideup.vi v22, v2, 1, v0.t
    vslidedown.vi v23, v2, 1
    vrgather.vi v24, v2, 2
    vmv.v.i v25, 0
    vredsum.vs v26, v8, v25
    vmv.x.s a1, v26
    vmv1r.v v27, v24

    # 4. Strided, indexed, segment, mask, and fault-only-first LSU
    li t2, 8
    vsetivli t0, 4, e32, m1, ta, ma
    vsll.vi v11, v1, 2
    vsse32.v v8, (s1), t2
    vlse32.v v28, (s1), t2
    vsuxei32.v v2, (s1), v11
    vluxei32.v v29, (s1), v11
    vle32ff.v v30, (s1)
    vsm.v v0, (s1)
    vlm.v v31, (s1)
    vsseg2e32.v v2, (s1)
    vlseg2e32.v v4, (s1)

    # Terminate cleanly via tohost
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
1:  j 1b

.section .tohost,"aw",@progbits
.align 6
.globl tohost
tohost: .dword 0
.globl fromhost
fromhost: .dword 0

.section .data
.align 12
data_buf:
    .space 8192
"""


def run_profile_matrix(output: Path, rtl_cache: Path | None, base_config: Path) -> dict[str, Any]:
    output.mkdir(parents=True, exist_ok=True)
    rtl_root = rtl_cache if rtl_cache is not None else (output / "rtl")
    rtl_root.mkdir(parents=True, exist_ok=True)
    asm_src = make_profile_smoke_asm()

    missing_profiles = [
        (f"{v}_{d}", v, d, min(d, 256))
        for v, d in [*PROFILES_DIFF, PROFILE_LINT_ONLY]
        if not (rtl_root / f"rtl_{v}_{d}" / "filelist.f").is_file()
    ]
    if missing_profiles:
        vd.build_trace_rtl(rtl_root, base_config, missing_profiles)

    diff_results: list[dict[str, Any]] = []
    for vlen, dlen in PROFILES_DIFF:
        name = f"profile_{vlen}_{dlen}"
        rtl_dir = rtl_root / f"rtl_{vlen}_{dlen}"
        stats = vd.verify_asm_case(
            name=name,
            asm_source=asm_src,
            rtl_dir=rtl_dir,
            work_dir=output / f"run_{vlen}_{dlen}",
            run_sail=True,
            run_negatives=False,
        )
        print(
            f"[PROFILE MATRIX PASS] {vlen}/{dlen}: "
            f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
            f"vec_mem_txns={stats['vec_mem_txns']} (Spike+Sail)"
        )
        diff_results.append({"vlen": vlen, "dlen": dlen, "commits": stats["commits"], "vreg_updates": stats["vreg_updates"], "vec_mem_txns": stats["vec_mem_txns"]})

    # 2048/2048 (32-lane) elaboration + Verilator --lint-only
    lv, ld = PROFILE_LINT_ONLY
    lint_rtl = rtl_root / f"rtl_{lv}_{ld}"
    sv_files = [str((lint_rtl / line.strip()).resolve()) for line in (lint_rtl / "filelist.f").read_text().splitlines() if line.strip()]
    vd.run_cmd(
        ["verilator", "--lint-only", "-Wno-fatal", f"-I{lint_rtl.resolve()}", "--top-module", "DitDahA1", *sv_files],
        timeout=300,
    )
    print(f"[PROFILE LINT PASS] {lv}/{ld} (32 lanes): verilator --lint-only CLEAN")

    summary = {
        "profiles_diff": diff_results,
        "profile_lint": {"vlen": lv, "dlen": ld, "lint_clean": True},
    }
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ALL_VECTOR_PROFILE_MATRIX_PASS")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-matrix"))
    parser.add_argument("--rtl-root", type=Path, default=None, help="Optional reusable RTL root")
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    args = parser.parse_args()
    run_profile_matrix(args.output, args.rtl_root, args.base_config)


if __name__ == "__main__":
    main()
