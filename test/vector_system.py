# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""System-level RVV 1.0 verification: illegal decode matrix, context switch, H-ext, GCC C/intrinsics, external suites."""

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

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dag_runner import worker_limit  # noqa: E402
from simulator_cache import compile_sim, rtl_dv_sources  # noqa: E402
import vector_diff as vd  # noqa: E402
from vector_rva23_profile import compare_rva23_traces  # noqa: E402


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


ILLEGAL_MATRIX_ASM = r"""
.section .text.init
.globl _start
_start:
    la t0, trap_handler
    csrw mtvec, t0
    li a0, 0x80004000
    li a1, 0x80004100

    # Seed memory for whole-reg / valid loads
    li t0, 0x11223344
    sw t0, 0(a0)
    sw t0, 4(a0)
    sw t0, 8(a0)
    sw t0, 12(a0)

    # ------------------------------------------------------------------
    # 1. mstatus.VS == 0: ALL vector ops and ALL 7 vector CSRs trap cause=2
    # ------------------------------------------------------------------
    li s0, 0; vsetivli t0, 4, e32, m1, ta, ma;      li t1, 2; bne s0, t1, fail
    li s0, 0; vadd.vv v4, v2, v1;                   li t1, 2; bne s0, t1, fail
    li s0, 0; vle32.v v4, (a0);                     li t1, 2; bne s0, t1, fail
    li s0, 0; csrr t0, vstart;                      li t1, 2; bne s0, t1, fail
    li s0, 0; csrr t0, vxsat;                       li t1, 2; bne s0, t1, fail
    li s0, 0; csrr t0, vxrm;                        li t1, 2; bne s0, t1, fail
    li s0, 0; csrr t0, vcsr;                        li t1, 2; bne s0, t1, fail
    li s0, 0; csrr t0, vl;                          li t1, 2; bne s0, t1, fail
    li s0, 0; csrr t0, vtype;                       li t1, 2; bne s0, t1, fail
    li s0, 0; csrr t0, vlenb;                       li t1, 2; bne s0, t1, fail
    li s0, 0; csrw vstart, zero;                    li t1, 2; bne s0, t1, fail

    # ------------------------------------------------------------------
    # 2. Enable VS=Initial (01), keep FS=Off (00): FP traps, Int/LSU pass
    # ------------------------------------------------------------------
    li t0, (1 << 9)
    csrs mstatus, t0
    vsetivli t0, 4, e32, m1, ta, ma
    li s0, 0; vle32.v v2, (a0);                     bnez s0, fail
    li s0, 0; vadd.vv v4, v2, v2;                   bnez s0, fail
    li s0, 0; vfadd.vv v4, v2, v1;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vfadd.vf v4, v2, f0;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vfmv.f.s f0, v2;                      li t1, 2; bne s0, t1, fail
    li s0, 0; vfmv.s.f v4, f0;                      li t1, 2; bne s0, t1, fail
    li s0, 0; vfmerge.vfm v4, v2, f0, v0;           li t1, 2; bne s0, t1, fail
    li s0, 0; vfslide1up.vf v4, v2, f0;             li t1, 2; bne s0, t1, fail
    li s0, 0; vfredosum.vs v4, v2, v1;              li t1, 2; bne s0, t1, fail
    li s0, 0; vfncvt.f.f.w v4, v2;                  li t1, 2; bne s0, t1, fail
    vsetivli t0, 4, e16, m1, ta, ma
    li s0, 0; vfwcvt.f.f.v v4, v2;                  li t1, 2; bne s0, t1, fail

    # Now enable FS=Initial (01)
    li t0, (1 << 13)
    csrs mstatus, t0

    # ------------------------------------------------------------------
    # 3. Read-only vector CSR writes trap cause=2
    # ------------------------------------------------------------------
    li s0, 0; csrw vl, zero;                        li t1, 2; bne s0, t1, fail
    li s0, 0; csrw vtype, zero;                     li t1, 2; bne s0, t1, fail
    li s0, 0; csrw vlenb, zero;                     li t1, 2; bne s0, t1, fail
    li s0, 0; li t2, 1; csrs vl, t2;                li t1, 2; bne s0, t1, fail

    # ------------------------------------------------------------------
    # 4. vill == 1: vtype-dependent ops trap, whole-reg load/store/move pass
    # ------------------------------------------------------------------
    vsetivli t0, 4, e64, mf2, ta, ma
    bnez t0, fail
    csrr t0, vtype
    bgez t0, fail
    li s0, 0; vadd.vv v4, v2, v1;                   li t1, 2; bne s0, t1, fail
    li s0, 0; vfadd.vv v4, v2, v1;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vmand.mm v4, v2, v1;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vslideup.vi v4, v2, 1;                li t1, 2; bne s0, t1, fail
    li s0, 0; vle32.v v4, (a0);                     li t1, 2; bne s0, t1, fail
    li s0, 0; vse32.v v4, (a1);                     li t1, 2; bne s0, t1, fail
    # Whole-register loads/stores ignore vtype.vill; vmv1r.v traps on vill=1 (Spike+Sail)
    li s0, 0; vl1re32.v v6, (a0);                   bnez s0, fail
    li s0, 0; vmv1r.v v7, v6;                       li t1, 2; bne s0, t1, fail
    li s0, 0; vs1r.v v6, (a1);                      bnez s0, fail

    # Also reserved vtype bit (bit 8 set via vsetvl) -> vill=1, vl=0
    li t2, (1 << 8)
    vsetvl t0, a0, t2
    bnez t0, fail
    csrr t0, vtype
    bgez t0, fail

    # ------------------------------------------------------------------
    # 5. Reserved encodings (OP-V reserved funct6/funct3, LSU mew=1/mop)
    # ------------------------------------------------------------------
    vsetivli t0, 4, e32, m1, ta, ma
    # OP-V reserved funct6=0x1e, funct3=0 (OPIVV)
    li s0, 0; .word 0x7a110257;                     li t1, 2; bne s0, t1, fail
    # OP-V reserved funct6=0x22, funct3=1 (OPFVV)
    li s0, 0; .word 0x8a111257;                     li t1, 2; bne s0, t1, fail
    # OP-V reserved funct6=0x0f, funct3=2 (OPMVV)
    li s0, 0; .word 0x3e112257;                     li t1, 2; bne s0, t1, fail
    # LOAD-FP with mew=1 (bit 28 = 1)
    li s0, 0; .word 0x12056207;                     li t1, 2; bne s0, t1, fail
    # STORE-FP with mew=1 (bit 28 = 1)
    li s0, 0; .word 0x12056227;                     li t1, 2; bne s0, t1, fail
    # LOAD-FP with reserved lumop=0x01
    li s0, 0; .word 0x02156207;                     li t1, 2; bne s0, t1, fail
    # STORE-FP with reserved sumop=0x01
    li s0, 0; .word 0x02156227;                     li t1, 2; bne s0, t1, fail

    # ------------------------------------------------------------------
    # 6. Register-group alignment violations (m2/m4/m8, widening m8)
    # ------------------------------------------------------------------
    vsetivli t0, 4, e32, m2, ta, ma
    li s0, 0; vadd.vv v3, v4, v6;                   li t1, 2; bne s0, t1, fail
    li s0, 0; vadd.vv v4, v5, v6;                   li t1, 2; bne s0, t1, fail
    li s0, 0; vadd.vv v4, v6, v7;                   li t1, 2; bne s0, t1, fail
    li s0, 0; vwadd.vv v6, v2, v4;                  li t1, 2; bne s0, t1, fail
    vsetivli t0, 4, e32, m4, ta, ma
    li s0, 0; vadd.vv v2, v4, v8;                   li t1, 2; bne s0, t1, fail
    vsetivli t0, 4, e32, m8, ta, ma
    li s0, 0; vadd.vv v4, v8, v16;                  li t1, 2; bne s0, t1, fail
    # Widening at LMUL=m8 is illegal (2*EMUL > 8)
    li s0, 0; vwadd.vv v0, v8, v16;                 li t1, 2; bne s0, t1, fail
    li s0, 0; vfwadd.vv v0, v8, v16;                li t1, 2; bne s0, t1, fail

    # ------------------------------------------------------------------
    # 7. Section 5.2 operand overlap matrix (widening/narrowing/perm/mask/seg)
    # ------------------------------------------------------------------
    vsetivli t0, 2, e32, m1, ta, ma
    # Widening: low-half overlap traps, high-half overlap succeeds
    li s0, 0; vwadd.vv v2, v2, v4;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vwadd.vv v2, v4, v2;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vwadd.vv v2, v3, v4;                  bnez s0, fail
    li s0, 0; vfwadd.vv v2, v2, v4;                 li t1, 2; bne s0, t1, fail
    li s0, 0; vfwadd.vv v2, v3, v4;                 bnez s0, fail
    # Widening MAC (RVV 1.0 Section 5.2): upper-half overlap (vs==vd+LMUL) is legal,
    # lower-half overlap (vs==vd) traps; verified bit-exact against Spike and Sail.
    vsetivli t0, 4, e16, m1, tu, ma
    vid.v v8
    vadd.vi v8, v8, 3
    vadd.vi v9, v8, 5
    vadd.vi v10, v8, 9
    li s0, 0; vwmacc.vv v8, v8, v10;                li t1, 2; bne s0, t1, fail
    li s0, 0; vwmacc.vv v8, v10, v8;                li t1, 2; bne s0, t1, fail
    li s0, 0; vwmacc.vv v8, v9, v10;                bnez s0, fail
    li s0, 0; vwmaccu.vv v8, v10, v9;               bnez s0, fail
    li s0, 0; vwmaccsu.vv v8, v9, v9;               bnez s0, fail
    li t3, 7
    li s0, 0; vwmaccus.vx v8, t3, v9;               bnez s0, fail
    vsetivli t0, 8, e8, m1, tu, ma
    vid.v v8
    vadd.vi v9, v8, 11
    vadd.vi v10, v8, 13
    li s0, 0; vwmacc.vv v8, v9, v10;                bnez s0, fail
    li s0, 0; vwmacc.vv v8, v10, v9;                bnez s0, fail
    li s0, 0; vwmacc.vv v8, v9, v9;                 bnez s0, fail
    vsetivli t0, 8, e16, m2, tu, ma
    vid.v v8
    vadd.vi v10, v8, 7
    vadd.vi v12, v8, 15
    li s0, 0; vwmacc.vv v8, v8, v12;                li t1, 2; bne s0, t1, fail
    li s0, 0; vwmacc.vv v8, v12, v8;                li t1, 2; bne s0, t1, fail
    li s0, 0; vwmacc.vv v8, v10, v12;               bnez s0, fail
    li s0, 0; vwmacc.vv v8, v12, v10;               bnez s0, fail
    li s0, 0; vwmacc.vv v8, v10, v10;               bnez s0, fail
    vsetivli t0, 16, e16, m4, tu, ma
    vid.v v8
    vadd.vi v12, v8, 5
    vadd.vi v16, v8, 11
    li s0, 0; vwmacc.vv v8, v12, v16;               bnez s0, fail
    li s0, 0; vwmacc.vv v8, v16, v12;               bnez s0, fail
    li s0, 0; vwmacc.vv v8, v12, v12;               bnez s0, fail
    # FP widening MAC (e32 -> e64) across m1, m2, m4
    vsetivli t0, 4, e32, m1, tu, ma
    vid.v v12
    vadd.vi v12, v12, 1
    vfcvt.f.x.v v9, v12
    vadd.vi v12, v12, 3
    vfcvt.f.x.v v10, v12
    vsetivli t0, 4, e64, m2, tu, ma
    vid.v v12
    vadd.vi v12, v12, 2
    vfcvt.f.x.v v8, v12
    vsetivli t0, 4, e32, m1, tu, ma
    li s0, 0; vfwmacc.vv v8, v8, v10;               li t1, 2; bne s0, t1, fail
    li s0, 0; vfwmacc.vv v8, v10, v8;               li t1, 2; bne s0, t1, fail
    li s0, 0; vfwmacc.vv v8, v9, v10;               bnez s0, fail
    li s0, 0; vfwnmacc.vv v8, v10, v9;              bnez s0, fail
    li s0, 0; vfwmsac.vv v8, v9, v9;                bnez s0, fail
    li s0, 0; vfwnmsac.vv v8, v9, v9;               bnez s0, fail
    vsetivli t0, 8, e32, m2, tu, ma
    vid.v v16
    vadd.vi v16, v16, 1
    vfcvt.f.x.v v10, v16
    vadd.vi v16, v16, 4
    vfcvt.f.x.v v12, v16
    vsetivli t0, 8, e64, m4, tu, ma
    vid.v v16
    vadd.vi v16, v16, 3
    vfcvt.f.x.v v8, v16
    vsetivli t0, 8, e32, m2, tu, ma
    li s0, 0; vfwmacc.vv v8, v8, v12;               li t1, 2; bne s0, t1, fail
    li s0, 0; vfwmacc.vv v8, v12, v8;               li t1, 2; bne s0, t1, fail
    li s0, 0; vfwmacc.vv v8, v10, v12;              bnez s0, fail
    li s0, 0; vfwmacc.vv v8, v12, v10;              bnez s0, fail
    li s0, 0; vfwmacc.vv v8, v10, v10;              bnez s0, fail
    vsetivli t0, 16, e32, m4, tu, ma
    vid.v v20
    vadd.vi v20, v20, 1
    vfcvt.f.x.v v12, v20
    vadd.vi v20, v20, 5
    vfcvt.f.x.v v16, v20
    vsetivli t0, 16, e64, m8, tu, ma
    vid.v v24
    vadd.vi v24, v24, 2
    vfcvt.f.x.v v8, v24
    vsetivli t0, 16, e32, m4, tu, ma
    li s0, 0; vfwmacc.vv v8, v12, v16;              bnez s0, fail
    li s0, 0; vfwmacc.vv v8, v16, v12;              bnez s0, fail
    li s0, 0; vfwmacc.vv v8, v12, v12;              bnez s0, fail
    # Restore e32, m1
    vsetivli t0, 2, e32, m1, ta, ma
    # Widening at fractional LMUL (mf2): any overlap traps
    vsetivli t0, 2, e32, mf2, ta, ma
    li s0, 0; vwadd.vv v2, v2, v4;                  li t1, 2; bne s0, t1, fail
    # Narrowing: low-half overlap succeeds, high-half overlap traps
    vsetivli t0, 2, e32, m1, ta, ma
    li s0, 0; vnsrl.wv v2, v2, v4;                  bnez s0, fail
    li s0, 0; vnsrl.wv v3, v2, v4;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vfncvt.f.f.w v2, v2;                  bnez s0, fail
    li s0, 0; vfncvt.f.f.w v3, v2;                  li t1, 2; bne s0, t1, fail
    # Slideup / gather / compress overlaps
    li s0, 0; vslideup.vi v4, v4, 1;                li t1, 2; bne s0, t1, fail
    li s0, 0; vslide1up.vx v4, v4, t0;              li t1, 2; bne s0, t1, fail
    li s0, 0; vfslide1up.vf v4, v4, f0;             li t1, 2; bne s0, t1, fail
    li s0, 0; vrgather.vv v4, v4, v6;               li t1, 2; bne s0, t1, fail
    li s0, 0; vrgather.vv v4, v6, v4;               li t1, 2; bne s0, t1, fail
    li s0, 0; vrgatherei16.vv v4, v4, v6;           li t1, 2; bne s0, t1, fail
    li s0, 0; vcompress.vm v4, v4, v1;              li t1, 2; bne s0, t1, fail
    li s0, 0; vcompress.vm v4, v2, v4;              li t1, 2; bne s0, t1, fail
    # Same-EEW source-source overlap (SEW=16 -> index EEW=16 == data EEW=16) succeeds
    vsetivli t0, 4, e16, m2, tu, ma
    li s0, 0; vrgatherei16.vv v8, v16, v16;         bnez s0, fail
    vsetivli t0, 2, e32, m1, ta, ma
    # Masked vd==v0 traps on normal/carry-in ops, succeeds on mask-producing ops
    li s0, 0; vadd.vv v0, v2, v4, v0.t;             li t1, 2; bne s0, t1, fail
    li s0, 0; vadc.vvm v0, v2, v4, v0;              li t1, 2; bne s0, t1, fail
    li s0, 0; vfadd.vv v0, v2, v4, v0.t;            li t1, 2; bne s0, t1, fail
    li s0, 0; vmseq.vv v0, v2, v4, v0.t;            bnez s0, fail
    li s0, 0; vmadc.vvm v0, v2, v4, v0;             bnez s0, fail
    # RVV 1.0 Section 5.3: masked vector stores with vs3=v0 succeed and write exact memory;
    # masked vector loads into vd=v0 trap mcause=2 (verified against Spike and Sail).
    vsetivli t0, 8, e8, m1, ta, ma
    li t3, 0x5a
    vmv.v.x v0, t3
    li t3, 0x3c
    vmv.v.x v1, t3
    sd zero, 0(a0)
    sd zero, 8(a0)
    li s0, 0; vle8.v v0, (a0), v0.t;                li t1, 2; bne s0, t1, fail
    li s0, 0; vle32.v v0, (a0), v0.t;               li t1, 2; bne s0, t1, fail
    li s0, 0; vlseg2e8.v v0, (a0), v0.t;            li t1, 2; bne s0, t1, fail
    li s0, 0; vse8.v v0, (a0), v0.t;                bnez s0, fail
    ld t2, 0(a0)
    li t3, 0x005a005a5a005a00
    bne t2, t3, fail
    sd zero, 0(a0)
    sd zero, 8(a0)
    li s0, 0; vsseg2e8.v v0, (a0), v0.t;            bnez s0, fail
    vsetivli t0, 2, e32, m1, ta, ma
    li s0, 0; vse32.v v0, (a0), v0.t;               bnez s0, fail
    # Segment emul * nf > 8 and unaligned segment vd
    vsetivli t0, 2, e32, m4, ta, ma
    li s0, 0; vlseg3e32.v v4, (a0);                 li t1, 2; bne s0, t1, fail
    vsetivli t0, 2, e32, m2, ta, ma
    li s0, 0; vlseg2e32.v v3, (a0);                 li t1, 2; bne s0, t1, fail

    # ------------------------------------------------------------------
    # 8. Non-zero vstart traps on non-memory ops without clearing vstart
    # ------------------------------------------------------------------
    vsetivli t0, 4, e32, m1, ta, ma
    li t2, 1
    csrw vstart, t2
    li s0, 0; vadd.vv v4, v2, v1;                   li t1, 2; bne s0, t1, fail
    csrr t0, vstart; li t1, 1; bne t0, t1, fail
    li s0, 0; vfadd.vv v4, v2, v1;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vredsum.vs v4, v2, v1;                li t1, 2; bne s0, t1, fail
    li s0, 0; vcompress.vm v4, v2, v1;              li t1, 2; bne s0, t1, fail
    li s0, 0; vcpop.m t0, v2;                       li t1, 2; bne s0, t1, fail
    li s0, 0; vmv.x.s t0, v2;                       li t1, 2; bne s0, t1, fail
    li s0, 0; vfmv.f.s f0, v2;                      li t1, 2; bne s0, t1, fail
    li s0, 0; vslideup.vi v4, v2, 1;                li t1, 2; bne s0, t1, fail
    li s0, 0; vrgather.vi v4, v2, 0;                li t1, 2; bne s0, t1, fail
    li s0, 0; vmv1r.v v4, v2;                       li t1, 2; bne s0, t1, fail
    # Memory op with vl=0, vstart=1 executes and clears vstart=0
    vsetivli t0, 0, e32, m1, ta, ma
    li t2, 1
    csrw vstart, t2
    li s0, 0; vle32.v v4, (a0);                     bnez s0, fail
    csrr t0, vstart; bnez t0, fail

    # ------------------------------------------------------------------
    # 9. Reserved frm (5, 6, 7) traps on vector FP ops
    # ------------------------------------------------------------------
    vsetivli t0, 2, e32, m1, ta, ma
    li t2, 5; csrw frm, t2
    li s0, 0; vfadd.vv v4, v2, v1;                  li t1, 2; bne s0, t1, fail
    li s0, 0; vfsgnj.vv v4, v2, v1;                 li t1, 2; bne s0, t1, fail
    li s0, 0; vfmv.f.s f0, v2;                      li t1, 2; bne s0, t1, fail
    li t2, 6; csrw frm, t2
    li s0, 0; vfmin.vv v4, v2, v1;                  li t1, 2; bne s0, t1, fail
    li t2, 7; csrw frm, t2
    li s0, 0; vmfeq.vv v4, v2, v1;                  li t1, 2; bne s0, t1, fail
    csrw frm, zero

    j pass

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
    csrr s0, mcause
    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4
    mret
"""


# RVV 1.0 Section 5.2: reading one vector register with two different EEWs is reserved.
# Sail 0.12 enforces illegal-instruction traps on these encodings while Spike 1.1.0 skips them.
MIXED_EEW_SOURCE_OVERLAP_ASM = r"""
.section .text.init
.globl _start
_start:
    la t0, trap_handler
    csrw mtvec, t0
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0
    csrw fcsr, zero

    # Initialize non-zero source data
    vsetivli t0, 8, e16, m2, tu, ma
    vid.v v16
    vand.vi v16, v16, 7
    vsetivli t0, 4, e32, m2, tu, ma
    vid.v v8

    # Different-EEW source-source overlaps must raise mcause=2 (RVV 1.0 Section 5.2)
    vsetivli t0, 8, e8, m1, tu, ma
    li s0, 0; vnsrl.wv v2, v16, v16;                li t1, 2; bne s0, t1, fail
    vsetivli t0, 8, e8, m2, tu, ma
    li s0, 0; vnclip.wv v2, v16, v18;               li t1, 2; bne s0, t1, fail
    li s0, 0; vwadd.wv v4, v16, v16;                li t1, 2; bne s0, t1, fail
    vsetivli t0, 4, e32, m2, tu, ma
    li s0, 0; vfwadd.wv v16, v8, v8;                li t1, 2; bne s0, t1, fail
    li s0, 0; vcompress.vm v16, v8, v9;             li t1, 2; bne s0, t1, fail
    vsetivli t0, 4, e64, m8, tu, ma
    li s0, 0; vrgatherei16.vv v8, v24, v24;         li t1, 2; bne s0, t1, fail

    # Positive control: same-EEW vrgatherei16.vv at SEW=16 succeeds
    vsetivli t0, 8, e16, m2, tu, ma
    li s0, 0; vrgatherei16.vv v8, v16, v16;         bnez s0, fail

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
    csrr s0, mcause
    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4
    mret
"""


CTXSWITCH_STATE_ASM = r"""
.section .text.init
.globl _start
_start:
    la t0, trap_handler
    csrw mtvec, t0

    # 1. Verify VS state machine & mstatus.SD: Off(0) -> Initial(1) -> Clean(2) -> Dirty(3)
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0
    csrr t1, mstatus
    bltz t1, fail                       # SD must be 0 when VS=1, FS=1

    # Set VS=Clean (10)
    li t0, (3 << 9)
    csrc mstatus, t0
    li t0, (2 << 9)
    csrs mstatus, t0
    csrr t1, mstatus
    bltz t1, fail                       # SD still 0 when VS=2, FS=1

    # Reading vlenb does NOT dirty VS
    csrr s1, vlenb                      # s1 = VLEN/8
    csrr t1, mstatus
    srli t2, t1, 9
    andi t2, t2, 3
    li t3, 2
    bne t2, t3, fail

    # Writing vector state via vsetivli + vid.v dirties VS=3 and sets SD=1
    vsetivli t0, 4, e32, m1, ta, ma
    vid.v v0
    csrr t1, mstatus
    bgez t1, fail                       # SD must be 1
    srli t2, t1, 9
    andi t2, t2, 3
    li t3, 3
    bne t2, t3, fail

    # Populate all 32 vector registers with distinct patterns
    vsetvli t0, zero, e8, m8, ta, ma
    vid.v v0
    vadd.vi v8, v0, 7
    vxor.vi v16, v0, 15
    vsub.vv v24, v16, v8

    # Set specific vector CSR context before trap
    vsetivli t0, 3, e16, m2, ta, ma
    li t0, 3
    csrw vxrm, t0
    li t0, 1
    csrw vxsat, t0
    li t0, 2
    csrw vstart, t0

    # Trigger ecall -> trap_handler saves full v0..v31 + CSRs, clobbers all, restores all!
    ecall

    # Verify CSR context restored bit-exact
    csrr t0, vl;     li t1, 3; bne t0, t1, fail
    csrr t0, vxrm;   li t1, 3; bne t0, t1, fail
    csrr t0, vxsat;  li t1, 1; bne t0, t1, fail
    csrr t0, vstart; li t1, 2; bne t0, t1, fail
    csrw vstart, zero

    # Verify all 32 vector registers restored bit-exact via reduction checksum
    vsetvli t0, zero, e8, m8, ta, ma
    vxor.vv v0, v0, v8
    vxor.vv v0, v0, v16
    vxor.vv v0, v0, v24
    vsetivli t0, 4, e32, m1, ta, ma
    vredxor.vs v1, v0, v1

    j pass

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
    li t6, 11
    bne t5, t6, fail

    # Save vector CSRs in s-regs
    csrr s2, vstart
    csrr s3, vcsr
    csrr s4, vl
    csrr s5, vtype
    csrw vstart, zero

    # Save all 32 vector registers to 0x80008000 using vs8r.v
    li a0, 0x80008000
    slli t0, s1, 3                      # 8 * vlenb
    vs8r.v v0, (a0);  add a0, a0, t0
    vs8r.v v8, (a0);  add a0, a0, t0
    vs8r.v v16, (a0); add a0, a0, t0
    vs8r.v v24, (a0)

    # Clobber all 32 vector registers and vector CSRs in handler
    vsetvli t1, zero, e8, m8, ta, ma
    vmv.v.i v0, -1
    vmv.v.i v8, -2
    vmv.v.i v16, -3
    vmv.v.i v24, -4
    csrw vcsr, zero

    # Restore all 32 vector registers from 0x80008000 using vl8r.v
    li a0, 0x80008000
    vl8r.v v0, (a0);  add a0, a0, t0
    vl8r.v v8, (a0);  add a0, a0, t0
    vl8r.v v16, (a0); add a0, a0, t0
    vl8r.v v24, (a0)

    # Restore vector CSRs
    vsetvl zero, s4, s5
    csrw vcsr, s3
    csrw vstart, s2

    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4
    mret
"""


GCC_C_INTRINSICS_CRT = r"""
.section .text.init
.globl _start
_start:
    li sp, 0x8001f000
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0
    call run_kernels
    la t0, tohost
    bnez a0, 1f
    li t1, 1
    sd t1, 0(t0)
2:  j 2b
1:  li t1, 3
    sd t1, 0(t0)
3:  j 3b
"""


GCC_C_INTRINSICS_SRC = r"""
/* SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com> */
/* SPDX-License-Identifier: MIT */
#include <stdint.h>
#include <stddef.h>
#include <riscv_vector.h>

static uint8_t buf_a[256] __attribute__((aligned(64)));
static uint8_t buf_b[256] __attribute__((aligned(64)));
static float f32_x[64] __attribute__((aligned(64)));
static float f32_y[64] __attribute__((aligned(64)));
static _Float16 f16_buf[64] __attribute__((aligned(64)));
static double f64_out[32] __attribute__((aligned(64)));
static uint32_t u32_in[64] __attribute__((aligned(64)));
static uint32_t u32_out[64] __attribute__((aligned(64)));

static void vla_memcpy(uint8_t *dst, const uint8_t *src, size_t n) {
    while (n > 0) {
        size_t vl = __riscv_vsetvl_e8m4(n);
        vuint8m4_t v = __riscv_vle8_v_u8m4(src, vl);
        __riscv_vse8_v_u8m4(dst, v, vl);
        src += vl;
        dst += vl;
        n -= vl;
    }
}

static size_t vla_utf8_count(const int8_t *s, size_t n) {
    size_t count = 0;
    while (n > 0) {
        size_t vl = __riscv_vsetvl_e8m4(n);
        vint8m4_t v = __riscv_vle8_v_i8m4(s, vl);
        vbool2_t m = __riscv_vmsgt_vx_i8m4_b2(v, -65, vl);
        count += __riscv_vcpop_m_b2(m, vl);
        s += vl;
        n -= vl;
    }
    return count;
}

static float vla_saxpy_and_dot(float a, const float *x, float *y, size_t n) {
    vfloat32m1_t acc = __riscv_vfmv_v_f_f32m1(0.0f, 1);
    while (n > 0) {
        size_t vl = __riscv_vsetvl_e32m2(n);
        vfloat32m2_t vx = __riscv_vle32_v_f32m2(x, vl);
        vfloat32m2_t vy = __riscv_vle32_v_f32m2(y, vl);
        vfloat32m2_t res = __riscv_vfmacc_vf_f32m2(vy, a, vx, vl);
        __riscv_vse32_v_f32m2(y, res, vl);
        acc = __riscv_vfredosum_vs_f32m2_f32m1(res, acc, vl);
        x += vl;
        y += vl;
        n -= vl;
    }
    return __riscv_vfmv_f_s_f32m1_f32(acc);
}

static void vla_zvfhmin_roundtrip(const float *in, _Float16 *half, double *out, size_t n) {
    size_t i = 0;
    while (i < n) {
        size_t vl = __riscv_vsetvl_e16m1(n - i);
        vfloat32m2_t vf32 = __riscv_vle32_v_f32m2(in + i, vl);
        vfloat16m1_t vf16 = __riscv_vfncvt_f_f_w_f16m1(vf32, vl);
        __riscv_vse16_v_f16m1(half + i, vf16, vl);
        vfloat16m1_t reloaded = __riscv_vle16_v_f16m1(half + i, vl);
        vfloat32m2_t back32 = __riscv_vfwcvt_f_f_v_f32m2(reloaded, vl);
        vfloat64m4_t wide64 = __riscv_vfwcvt_f_f_v_f64m4(back32, vl);
        __riscv_vse64_v_f64m4(out + i, wide64, vl);
        i += vl;
    }
}

static uint32_t vla_zvbb_kernel(const uint32_t *in, uint32_t *out, size_t n) {
    uint32_t acc = 0;
    while (n > 0) {
        size_t vl = __riscv_vsetvl_e32m2(n);
        vuint32m2_t v = __riscv_vle32_v_u32m2(in, vl);
        vuint32m2_t rev = __riscv_vrev8_v_u32m2(v, vl);
        vuint32m2_t rot = __riscv_vrol_vx_u32m2(rev, 7, vl);
        vuint32m2_t ctz = __riscv_vctz_v_u32m2(rot, vl);
        vuint32m2_t clz = __riscv_vclz_v_u32m2(rev, vl);
        vuint32m2_t res = __riscv_vandn_vv_u32m2(__riscv_vbrev8_v_u32m2(rot, vl), __riscv_vadd_vv_u32m2(ctz, clz, vl), vl);
        __riscv_vse32_v_u32m2(out, res, vl);
        vuint32m1_t zero = __riscv_vmv_v_x_u32m1(0, 1);
        vuint32m1_t red = __riscv_vredxor_vs_u32m2_u32m1(res, zero, vl);
        acc ^= __riscv_vmv_x_s_u32m1_u32(red);
        in += vl;
        out += vl;
        n -= vl;
    }
    return acc;
}

int run_kernels(void) {
    for (size_t i = 0; i < 200; ++i) {
        buf_a[i] = (uint8_t)((i * 37u + 13u) & 0xFFu);
    }
    vla_memcpy(buf_b, buf_a, 197);
    for (size_t i = 0; i < 197; ++i) {
        if (buf_b[i] != buf_a[i]) return 1;
    }

    size_t utf8_ref = 0;
    for (size_t i = 0; i < 197; ++i) {
        if ((int8_t)buf_b[i] > -65) utf8_ref++;
    }
    if (vla_utf8_count((const int8_t *)buf_b, 197) != utf8_ref) return 2;

    for (size_t i = 0; i < 45; ++i) {
        f32_x[i] = (float)((int)i - 20) * 0.5f;
        f32_y[i] = (float)i * 0.25f;
    }
    volatile float dot = vla_saxpy_and_dot(1.5f, f32_x, f32_y, 45);
    if (dot != dot) return 3;

    vla_zvfhmin_roundtrip(f32_y, f16_buf, f64_out, 27);
    for (size_t i = 0; i < 27; ++i) {
        if (f64_out[i] != (double)f32_y[i]) return 4;
    }

    for (size_t i = 0; i < 41; ++i) {
        u32_in[i] = 0x12345678u ^ (uint32_t)(i * 0x01010101u);
    }
    volatile uint32_t xr = vla_zvbb_kernel(u32_in, u32_out, 41);
    if (xr == 0) return 5;
    return 0;
}
"""


HYPERVISOR_VECTOR_ASM = r"""
.option arch, +h
.section .text.init
.globl _start
_start:
    # Setup M-mode trap handler (handles all guest traps, no delegation so M-mode sees everything)
    la t0, m_trap_handler
    csrw mtvec, t0
    csrw medeleg, zero
    csrw mideleg, zero
    csrw hedeleg, zero
    csrw hideleg, zero

    # Configure PMP entry 0: TOR cover all 64-bit physical address space, RWX
    li t0, -1
    csrw pmpaddr0, t0
    li t0, 0x0F
    csrw pmpcfg0, t0

    # Zero page tables at:
    #   G-stage root (Sv39x4, 16 KiB aligned): 0x80020000
    #   G-stage L1:                             0x80024000
    #   G-stage L0:                             0x80025000
    #   VS-stage root (Sv39, 4 KiB aligned):    0x80026000
    #   VS-stage L1:                            0x80027000
    #   VS-stage L0:                            0x80028000
    li t0, 0x80020000
    li t1, 0x80029000
1:
    sd zero, 0(t0)
    addi t0, t0, 8
    bltu t0, t1, 1b

    # Identity-map 0x80000000..0x8003ffff in VS-stage (Sv39):
    # VPN[2]=2 -> L1 (0x80027000), VPN[1]=0 -> L0 (0x80028000), pages 0..63
    li t0, 0x80026000 + (2 * 8)
    li t1, ((0x80027000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    li t0, 0x80027000
    li t1, ((0x80028000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    li t2, 0
    li t3, 64
2:
    li t0, 0x80028000
    slli t4, t2, 3
    add t0, t0, t4
    li t1, 0x80000000
    slli t4, t2, 12
    add t1, t1, t4
    srli t1, t1, 2
    ori t1, t1, 0xCF                    # D=1 A=1 U=0 X=1 W=1 R=1 V=1
    sd t1, 0(t0)
    addi t2, t2, 1
    bltu t2, t3, 2b

    # Identity-map 0x80000000..0x8003ffff in G-stage (Sv39x4), EXCEPT Page 5 (0x80005000) UNMAPPED!
    # G-stage leaves MUST have U=1 (bit 4 = 0x10 -> 0xDF)!
    li t0, 0x80020000 + (2 * 8)
    li t1, ((0x80024000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    li t0, 0x80024000
    li t1, ((0x80025000 >> 12) << 10) | 0x01
    sd t1, 0(t0)
    li t2, 0
    li t3, 64
3:
    li t4, 5
    beq t2, t4, 4f                      # Leave GPA 0x80005000 unmapped in G-stage!
    li t0, 0x80025000
    slli t4, t2, 3
    add t0, t0, t4
    li t1, 0x80000000
    slli t4, t2, 12
    add t1, t1, t4
    srli t1, t1, 2
    ori t1, t1, 0xDF                    # D=1 A=1 U=1 X=1 W=1 R=1 V=1
    sd t1, 0(t0)
4:
    addi t2, t2, 1
    bltu t2, t3, 3b

    # Seed cross-page vector buffer at 0x80004ff0..0x8000500f (8 x 32-bit ints)
    li t0, 0x80004ff0
    li t1, 0x101; sw t1, 0(t0)
    li t1, 0x102; sw t1, 4(t0)
    li t1, 0x103; sw t1, 8(t0)
    li t1, 0x104; sw t1, 12(t0)
    li t0, 0x80005000
    li t1, 0x205; sw t1, 0(t0)
    li t1, 0x206; sw t1, 4(t0)
    li t1, 0x207; sw t1, 8(t0)
    li t1, 0x208; sw t1, 12(t0)

    # Program hgatp = Sv39x4 (mode=8) | (0x80020000 >> 12)
    li t0, (8 << 60) | (0x80020000 >> 12)
    csrw hgatp, t0
    # Program vsatp = Sv39 (mode=8) | (0x80026000 >> 12)
    li t0, (8 << 60) | (0x80026000 >> 12)
    csrw vsatp, t0
    hfence.gvma
    hfence.vvma

    # ------------------------------------------------------------------
    # VS-mode dual-gating: enter VS-mode with mstatus.VS=0, vsstatus.VS=Initial(1)
    # ------------------------------------------------------------------
    li t0, (1 << 9) | (1 << 13)
    csrw vsstatus, t0
    # mstatus: MPP=S (01 << 11), MPV=1 (1 << 39), VS=0, FS=1
    li t0, (1 << 11) | (1 << 39) | (1 << 13)
    csrw mstatus, t0
    la t0, vs_entry
    csrw mepc, t0
    mret

vs_entry:
    # A1: mstatus.VS == 0, vsstatus.VS == 1 -> vector op & vector CSR MUST trap cause=2!
    li s0, 0
    vsetivli t0, 4, e32, m1, ta, ma
    li t1, 2
    bne s0, t1, vs_fail
    li s0, 0
    csrr t0, vlenb
    li t1, 2
    bne s0, t1, vs_fail

    # Ask M-mode (ecall a7=10): set mstatus.VS=1, vsstatus.VS=0
    li a7, 10
    ecall

    # A2: mstatus.VS == 1, vsstatus.VS == 0 -> vector op & vector CSR MUST trap cause=2!
    li s0, 0
    vsetivli t0, 4, e32, m1, ta, ma
    li t1, 2
    bne s0, t1, vs_fail
    li s0, 0
    csrr t0, vlenb
    li t1, 2
    bne s0, t1, vs_fail

    # Ask M-mode (ecall a7=11): set mstatus.VS=1, vsstatus.VS=1, vsstatus.FS=0
    li a7, 11
    ecall

    # A3: Both VS=1, vsstatus.FS=0 -> Int/LSU pass & dirty BOTH mstatus.VS and vsstatus.VS; FP traps!
    li s0, 0
    vsetivli t0, 4, e32, m1, ta, ma
    bnez s0, vs_fail
    vid.v v2
    bnez s0, vs_fail
    # Verify vsstatus.VS became Dirty(3) and vsstatus.SD == 1
    csrr t0, sstatus
    bgez t0, vs_fail
    srli t1, t0, 9
    andi t1, t1, 3
    li t2, 3
    bne t1, t2, vs_fail
    # Verify FP traps when vsstatus.FS == 0
    li s0, 0
    vfadd.vv v4, v2, v2
    li t1, 2
    bne s0, t1, vs_fail

    # Ask M-mode (ecall a7=12): check mstatus.VS==3 too, then enable vsstatus.FS=1 & mstatus.FS=1
    li a7, 12
    ecall

    # A4: Now FP succeeds in VS-mode and updates v4
    li s0, 0
    vfadd.vv v4, v2, v2
    bnez s0, vs_fail

    # ------------------------------------------------------------------
    # Two-stage Sv39x4 cross-page vector load & store G-stage fault + vstart resume
    # ------------------------------------------------------------------
    li a0, 0x80004ff0
    vsetivli t0, 8, e32, m1, ta, ma
    li s0, 0
    li s1, 0
    li s2, 0
    li s3, 0
    vle32.v v8, (a0)                    # Faults at elem 4 on G-stage Page 5 (cause=21)!
    li t0, 21
    bne s0, t0, vs_fail                 # Must be Load Guest-Page Fault (21)
    li t0, 0x80005000
    bne s1, t0, vs_fail                 # mtval == GVA 0x80005000
    li t0, (0x80005000 >> 2)
    bne s2, t0, vs_fail                 # mtval2 == GPA >> 2
    li t0, 4
    bne s3, t0, vs_fail                 # vstart == 4 at trap
    csrr t0, vstart
    bnez t0, vs_fail                    # vstart cleared to 0 after completion

    # Add 15 to v8 -> v10, unmap Page 5 in G-stage (a7=13), then cross-page vse32.v!
    vadd.vi v10, v8, 15
    li a7, 13
    ecall

    li s0, 0
    li s1, 0
    li s2, 0
    li s3, 0
    vse32.v v10, (a0)                   # Faults at elem 4 on G-stage Page 5 (cause=23)!
    li t0, 23
    bne s0, t0, vs_fail                 # Must be Store Guest-Page Fault (23)
    li t0, 0x80005000
    bne s1, t0, vs_fail
    li t0, (0x80005000 >> 2)
    bne s2, t0, vs_fail
    li t0, 4
    bne s3, t0, vs_fail
    csrr t0, vstart
    bnez t0, vs_fail

    # Unmap Page 5 in G-stage again (a7=13), masked load with v0=0x0f -> ZERO guest-page fault!
    li a7, 13
    ecall
    li t0, 0x0f
    li a4, 0x80004000
    sb t0, 0(a4)
    vsetivli t0, 8, e8, m1, ta, ma
    vle8.v v0, (a4)
    vsetivli t0, 8, e32, m1, ta, ma
    li s0, 0
    vle32.v v12, (a0), v0.t
    bnez s0, vs_fail

    # Success ecall (a7=99)
    li a7, 99
    ecall

vs_fail:
    li a7, 98
    ecall

.align 4
m_trap_handler:
    csrr t5, mcause
    li t6, 10                           # VS-mode ecall
    beq t5, t6, handle_vs_ecall

    # Record cause, mtval, mtval2
    mv s0, t5
    csrr s1, mtval
    csrr s2, mtval2

    li t6, 21
    beq t5, t6, map_gstage_page5
    li t6, 23
    beq t5, t6, map_gstage_page5

    # Illegal instruction (cause=2): skip insn and mret
    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4
    mret

map_gstage_page5:
    # Verify mstatus.GVA == 1 (bit 38)
    csrr t0, mstatus
    srli t0, t0, 38
    andi t0, t0, 1
    beqz t0, m_fail
    csrr s3, vstart
    # Map GPA 0x80005000 in G-stage L0 (0x80025000 + 5*8) with U=1 (0xDF)
    li t0, 0x80025000 + (5 * 8)
    li t1, ((0x80005000 >> 12) << 10) | 0xDF
    sd t1, 0(t0)
    hfence.gvma
    mret

handle_vs_ecall:
    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4

    li t6, 99
    beq a7, t6, m_pass
    li t6, 98
    beq a7, t6, m_fail

    li t6, 10
    beq a7, t6, svc_10
    li t6, 11
    beq a7, t6, svc_11
    li t6, 12
    beq a7, t6, svc_12
    li t6, 13
    beq a7, t6, svc_13
    j m_fail

svc_10:
    # Set mstatus.VS=1, vsstatus.VS=0
    li t0, (3 << 9)
    csrc mstatus, t0
    li t0, (1 << 9)
    csrs mstatus, t0
    li t0, (3 << 9)
    csrc vsstatus, t0
    mret

svc_11:
    # Set mstatus.VS=1, vsstatus.VS=1, vsstatus.FS=0
    li t0, (3 << 9)
    csrc mstatus, t0
    li t0, (1 << 9)
    csrs mstatus, t0
    li t0, (3 << 9) | (3 << 13)
    csrc vsstatus, t0
    li t0, (1 << 9)
    csrs vsstatus, t0
    mret

svc_12:
    # Verify mstatus.VS became Dirty (3) from VS-mode vector execution!
    csrr t0, mstatus
    bgez t0, m_fail
    srli t1, t0, 9
    andi t1, t1, 3
    li t2, 3
    bne t1, t2, m_fail
    # Enable mstatus.FS=1 and vsstatus.FS=1
    li t0, (1 << 13)
    csrs mstatus, t0
    csrs vsstatus, t0
    mret

svc_13:
    # Unmap GPA 0x80005000 in G-stage L0
    li t0, 0x80025000 + (5 * 8)
    sd zero, 0(t0)
    hfence.gvma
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
"""


PMP_CONTAINMENT_SPIKE_ASM = r"""
.section .text.init
.option norvc
.globl _start
_start:
    la t0, m_trap_handler
    csrw mtvec, t0
    csrw mstatus, zero
    # Clear PMP entries so Spike/Sail/DUT start identically.
    csrw pmpcfg0, zero
    csrw pmpcfg2, zero
    csrw pmpaddr0, zero

    # Seed RAM regions before enabling PMP.
    li t0, 0x80042000
    li t1, 0x1122334455667788
    sd t1, 0(t0)
    li t1, 0x99aabbccddeeff00
    sd t1, 8(t0)
    li t0, 0x80044000
    li t1, 0x0102030405060708
    sd t1, 0(t0)
    li t1, 0x090a0b0c0d0e0f10
    sd t1, 8(t0)
    li t0, 0x80044ff8
    li t1, 0x1112131415161718
    sd t1, 0(t0)
    li t0, 0x80046000
    li t1, 0x2122232425262728
    sd t1, 0(t0)

    # Build Sv39 tables at 0x80010000 (L2), 0x80011000 (L1), 0x80012000 (L0).
    li t0, 0x80010010
    li t1, ((0x80011000 >> 12) << 10) | 1
    sd t1, 0(t0)
    li t0, 0x80011000
    li t1, ((0x80012000 >> 12) << 10) | 1
    sd t1, 0(t0)
    # Identity map code/tohost [0x80000000, 0x80004000) as RWXAD.
    li t0, 0x80012000
    li t1, ((0x80000000 >> 12) << 10) | 0xEF
    sd t1, 0(t0)
    li t1, ((0x80001000 >> 12) << 10) | 0xEF
    sd t1, 8(t0)
    li t1, ((0x80002000 >> 12) << 10) | 0xEF
    sd t1, 16(t0)
    li t1, ((0x80003000 >> 12) << 10) | 0xEF
    sd t1, 24(t0)
    # Map VA 0x80042000 -> PA 0x80044000 (RWAD), VA 0x80043000 -> PA 0x80046000 (RWAD).
    li t0, 0x80012000 + (0x42 * 8)
    li t1, ((0x80044000 >> 12) << 10) | 0xCF
    sd t1, 0(t0)
    li t0, 0x80012000 + (0x43 * 8)
    li t1, ((0x80046000 >> 12) << 10) | 0xCF
    sd t1, 0(t0)

    # Common catch-all entries: entry14 = 128KiB [0x80000000, 0x80020000) RWX, entry15 = 2MiB deny.
    li t0, 0x20003fff
    csrw pmpaddr14, t0
    li t0, 0x2003ffff
    csrw pmpaddr15, t0
    li t0, 0x181f000000000000
    csrw pmpcfg2, t0

    # --- Case 1: Adjacent NA4 RW entries [0x80042004, 0x80042008) & [0x80042008, 0x8004200C) ---
    li t0, 0x20010801
    csrw pmpaddr1, t0
    li t0, 0x20010802
    csrw pmpaddr2, t0
    li t0, 0x00131300
    csrw pmpcfg0, t0

    la a0, s_case1
    jal ra, run_in_s

    # Verify 0x80042000..0x8004200F untouched after faulted vse64.v and sd.
    csrw pmpcfg0, zero
    li t0, 0x80042000
    ld t1, 0(t0)
    li t2, 0x1122334455667788
    bne t1, t2, m_fail
    ld t1, 8(t0)
    li t2, 0x99aabbccddeeff00
    bne t1, t2, m_fail

    # --- Case 2: E1 = NA4 RW [0x80042004, 0x80042008), E2 = NA4 DENY [0x80042008, 0x8004200C) ---
    li t0, 0x00101300
    csrw pmpcfg0, t0
    la a0, s_case1
    jal ra, run_in_s
    csrw pmpcfg0, zero
    li t0, 0x80042000
    ld t1, 0(t0)
    li t2, 0x1122334455667788
    bne t1, t2, m_fail

    # --- Case 3: Adjacent TOR RW [0x80042000, 0x80042008) & [0x80042008, 0x80042010) ---
    li t0, 0x20010800
    csrw pmpaddr0, t0
    li t0, 0x20010802
    csrw pmpaddr1, t0
    li t0, 0x20010804
    csrw pmpaddr2, t0
    li t0, 0x000b0b00
    csrw pmpcfg0, t0
    la a0, s_case1
    jal ra, run_in_s
    csrw pmpcfg0, zero
    li t0, 0x80042000
    ld t1, 0(t0)
    li t2, 0x1122334455667788
    bne t1, t2, m_fail

    # --- Case 4: Adjacent NAPOT 8B RW [0x80042000, 0x80042008) & [0x80042008, 0x80042010) ---
    li t0, 0x20010800
    csrw pmpaddr1, t0
    li t0, 0x20010802
    csrw pmpaddr2, t0
    li t0, 0x001b1b00
    csrw pmpcfg0, t0
    la a0, s_case1
    jal ra, run_in_s
    csrw pmpcfg0, zero
    li t0, 0x80042000
    ld t1, 0(t0)
    li t2, 0x1122334455667788
    bne t1, t2, m_fail

    # --- Case 5: Single NAPOT 16B RW [0x80042000, 0x80042010) -> positive control ---
    li t0, 0x20010801
    csrw pmpaddr1, t0
    li t0, 0x00001b00
    csrw pmpcfg0, t0
    la a0, s_case_allow
    jal ra, run_in_s
    csrw pmpcfg0, zero

    # --- Case 6: Sv39 same-page PA NA4 split + cross-page RW/RW + cross-page RW/DENY ---
    li t0, (8 << 60) | (0x80010000 >> 12)
    csrw satp, t0
    sfence.vma

    # 6a: PA 0x80044004 & 0x80044008 adjacent NA4 RW -> fault at VA 0x80042004
    li t0, 0x20011001
    csrw pmpaddr1, t0
    li t0, 0x20011002
    csrw pmpaddr2, t0
    li t0, 0x00131300
    csrw pmpcfg0, t0
    la a0, s_case1
    jal ra, run_in_s

    # 6b: Cross-page VA 0x80042FFC -> PA 0x80044FFC (4K RW) + PA 0x80046000 (4K RW) -> succeeds
    li t0, 0x200111ff
    csrw pmpaddr1, t0
    li t0, 0x200119ff
    csrw pmpaddr2, t0
    li t0, 0x001b1b00
    csrw pmpcfg0, t0
    la a0, s_case_xpage_allow
    jal ra, run_in_s

    # 6c: Cross-page VA 0x80042FFC -> PA 0x80044FFC (4K RW) + PA 0x80046000 (4K DENY) -> fault tval=0x80043000
    li t0, 0x00181b00
    csrw pmpcfg0, t0
    la a0, s_case_xpage_deny
    jal ra, run_in_s

    csrw satp, zero
    sfence.vma
    csrw pmpcfg0, zero
    csrw pmpcfg2, zero
    j m_pass

run_in_s:
    mv s9, ra
    li t0, 0x0a00                       # MPP=S, VS=Initial
    csrw mstatus, t0
    csrw mepc, a0
    mret

# Expects all four accesses at 0x80042004 (vle64, vse64, ld, sd) to fault with tval=0x80042004.
s_case1:
    li a1, 0x80042004
    vsetivli t0, 1, e64, m1, ta, ma
    vmv.v.i v2, 7
    li s0, 0; li s1, 0
    vle64.v v1, (a1)
    li t0, 5; bne s0, t0, s_fail
    bne s1, a1, s_fail
    li s0, 0; li s1, 0
    vse64.v v2, (a1)
    li t0, 7; bne s0, t0, s_fail
    bne s1, a1, s_fail
    li s0, 0; li s1, 0
    ld t1, 0(a1)
    li t0, 5; bne s0, t0, s_fail
    bne s1, a1, s_fail
    li s0, 0; li s1, 0
    li t1, 0x5a5a5a5a5a5a5a5a
    sd t1, 0(a1)
    li t0, 7; bne s0, t0, s_fail
    bne s1, a1, s_fail
    li a7, 1
    ecall

s_case_allow:
    li a1, 0x80042004
    vsetivli t0, 1, e64, m1, ta, ma
    li s0, 0
    vle64.v v1, (a1)
    bnez s0, s_fail
    vmv.x.s t1, v1
    li t2, 0xddeeff0011223344
    bne t1, t2, s_fail
    li t3, 0x33445566778899aa
    vmv.v.x v2, t3
    vse64.v v2, (a1)
    bnez s0, s_fail
    ld t1, 0(a1)
    bnez s0, s_fail
    bne t1, t3, s_fail
    li t4, 0x123456789abcdef0
    sd t4, 0(a1)
    bnez s0, s_fail
    vle64.v v3, (a1)
    bnez s0, s_fail
    vmv.x.s t1, v3
    bne t1, t4, s_fail
    li a7, 1
    ecall

s_case_xpage_allow:
    li a1, 0x80042ffc
    vsetivli t0, 1, e64, m1, ta, ma
    li s0, 0
    vle64.v v4, (a1)
    bnez s0, s_fail
    vmv.x.s t1, v4
    li t2, 0x2526272811121314
    bne t1, t2, s_fail
    ld t3, 0(a1)
    bnez s0, s_fail
    bne t3, t2, s_fail
    li t4, 0xa1a2a3a4b1b2b3b4
    vmv.v.x v5, t4
    vse64.v v5, (a1)
    bnez s0, s_fail
    ld t3, 0(a1)
    bnez s0, s_fail
    bne t3, t4, s_fail
    li a7, 1
    ecall

s_case_xpage_deny:
    li a1, 0x80042ffc
    li a2, 0x80043000
    vsetivli t0, 1, e64, m1, ta, ma
    vmv.v.i v6, 5
    li s0, 0; li s1, 0
    vle64.v v7, (a1)
    li t0, 5; bne s0, t0, s_fail
    bne s1, a2, s_fail
    li s0, 0; li s1, 0
    vse64.v v6, (a1)
    li t0, 7; bne s0, t0, s_fail
    bne s1, a2, s_fail
    li s0, 0; li s1, 0
    ld t1, 0(a1)
    li t0, 5; bne s0, t0, s_fail
    bne s1, a2, s_fail
    li a7, 1
    ecall

s_fail:
    li a7, 2
    ecall

.align 4
m_trap_handler:
    csrr t5, mcause
    li t6, 9                            # S-mode ecall
    beq t5, t6, handle_s_ecall
    mv s0, t5
    csrr s1, mtval
    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4
    mret

handle_s_ecall:
    li t6, 1
    bne a7, t6, m_fail
    li t0, 0x1800
    csrs mstatus, t0                    # Return to M-mode caller
    csrw mepc, s9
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
"""


PMP_CONTAINMENT_SAIL_ASM = r"""
.section .text.init
.option norvc
.globl _start
_start:
    la t0, m_trap_handler
    csrw mtvec, t0
    csrw mstatus, zero
    csrw pmpcfg0, zero
    csrw pmpcfg2, zero
    csrw pmpaddr0, zero

    # Seed RAM before PMP.
    li t0, 0x80042000
    li t1, 0x1122334455667788
    sd t1, 0(t0)
    li t1, 0x99aabbccddeeff00
    sd t1, 8(t0)

    # entry1 = NA4 [0x80042004, 0x80042008) RW, entry2 = NA4 [0x80042008, 0x8004200C) RW
    # entry14 = 128KiB code RWX, entry15 = 2MiB deny.
    li t0, 0x20010801; csrw pmpaddr1, t0
    li t0, 0x20010802; csrw pmpaddr2, t0
    li t0, 0x20003fff; csrw pmpaddr14, t0
    li t0, 0x2003ffff; csrw pmpaddr15, t0
    li t0, 0x00131300; csrw pmpcfg0, t0
    li t0, 0x181f000000000000; csrw pmpcfg2, t0

    li t0, 0x0a00
    csrw mstatus, t0
    la t0, s_entry
    csrw mepc, t0
    mret

s_entry:
    # EEW=32 and lw/sw at 0x80042006 spanning NA4 entries 1 & 2.
    li a1, 0x80042006
    vsetivli t0, 1, e32, m1, ta, ma
    vmv.v.i v2, 3
    li s0, 0; li s1, 0; vle32.v v1, (a1); li t0, 5; bne s0, t0, s_fail; bne s1, a1, s_fail
    li s0, 0; li s1, 0; vse32.v v2, (a1); li t0, 7; bne s0, t0, s_fail; bne s1, a1, s_fail
    li s0, 0; li s1, 0; lw t1, 0(a1);     li t0, 5; bne s0, t0, s_fail; bne s1, a1, s_fail
    li s0, 0; li s1, 0; sw t0, 0(a1);     li t0, 7; bne s0, t0, s_fail; bne s1, a1, s_fail

    # EEW=16 and lh/sh at 0x80042007 spanning NA4 entries 1 & 2.
    li a1, 0x80042007
    vsetivli t0, 1, e16, m1, ta, ma
    li s0, 0; li s1, 0; vle16.v v1, (a1); li t0, 5; bne s0, t0, s_fail; bne s1, a1, s_fail
    li s0, 0; li s1, 0; vse16.v v2, (a1); li t0, 7; bne s0, t0, s_fail; bne s1, a1, s_fail
    li s0, 0; li s1, 0; lh t1, 0(a1);     li t0, 5; bne s0, t0, s_fail; bne s1, a1, s_fail
    li s0, 0; li s1, 0; sh t0, 0(a1);     li t0, 7; bne s0, t0, s_fail; bne s1, a1, s_fail

    # EEW=16 inside single NA4 entry 1 at 0x80042005 -> succeeds!
    li a1, 0x80042005
    li s0, 0; vle16.v v3, (a1); bnez s0, s_fail
    vmv.x.s t1, v3
    li t2, 0x2233
    bne t1, t2, s_fail
    li s0, 0; lh t1, 0(a1); bnez s0, s_fail
    bne t1, t2, s_fail

    li a7, 1
    ecall

s_fail:
    li a7, 2
    ecall

.align 4
m_trap_handler:
    csrr t5, mcause
    li t6, 9
    beq t5, t6, handle_s_ecall
    mv s0, t5
    csrr s1, mtval
    csrr t4, mepc
    addi t4, t4, 4
    csrw mepc, t4
    mret

handle_s_ecall:
    li t6, 1
    bne a7, t6, m_fail
    li t0, 0x1800
    csrs mstatus, t0
    la t0, m_verify
    csrw mepc, t0
    mret

m_verify:
    csrw pmpcfg0, zero
    li t0, 0x80042000
    ld t1, 0(t0)
    li t2, 0x1122334455667788
    bne t1, t2, m_fail
    ld t1, 8(t0)
    li t2, 0x99aabbccddeeff00
    bne t1, t2, m_fail
    la t0, tohost
    li t1, 1
    sd t1, 0(t0)
1:  j 1b

m_fail:
    la t0, tohost
    li t1, 3
    sd t1, 0(t0)
2:  j 2b
"""


def run_spike_trace_isa(
    elf_path: Path, vlen: int, log_path: Path, extra_isa: str = "", misaligned: bool = False
) -> list[dict[str, Any]]:
    spike = vd.find_tool("spike", "SPIKE", "/nix/store/*-spike-*/bin/spike")
    isa = f"rv64imafdv{extra_isa}_zba_zbb_zbs_zicond_zvl{vlen}b_zvfhmin_zvbb_zvkt"
    cmd = [
        spike,
        *(["--misaligned"] if misaligned else []),
        f"--isa={isa}",
        f"--pc=0x{vd.RAM_BASE:x}",
        f"-m0x{vd.RAM_BASE:x}:0x{vd.RAM_SIZE:x}",
        "-l",
        "--log-commits",
        f"--log={log_path}",
        str(elf_path),
    ]
    vd.run_cmd(cmd, timeout=180)
    return vd.parse_spike_log(log_path, vlen)


def compile_c_elf(crt_s: str, c_src: str, work_dir: Path, extra_flags: list[str] | None = None) -> tuple[Path, Path]:
    work_dir.mkdir(parents=True, exist_ok=True)
    crt_path = work_dir / "crt.S"
    c_path = work_dir / "main.c"
    ld_path = work_dir / "link.ld"
    elf_path = work_dir / "test.elf"
    bin_path = work_dir / "test.bin"
    crt_path.write_text(crt_s)
    c_path.write_text(c_src)
    ld_path.write_text(vd.LINKER_LD)
    gcc = vd.find_tool("riscv64-unknown-elf-gcc", "RISCV_GCC", "/usr/bin/riscv64-unknown-elf-gcc")
    objcopy = vd.find_tool("riscv64-unknown-elf-objcopy", "RISCV_OBJCOPY", "/usr/bin/riscv64-unknown-elf-objcopy")
    cmd = [
        gcc,
        "-O2",
        "-march=rv64imafdv_zvfhmin_zvbb_zvkt",
        "-mabi=lp64d",
        "-mcmodel=medany",
        "-nostdlib",
        "-nostartfiles",
        "-fno-builtin",
        *(extra_flags or []),
        f"-T{ld_path}",
        str(crt_path),
        str(c_path),
        "-o",
        str(elf_path),
    ]
    vd.run_cmd(cmd)
    vd.elf_to_bin(elf_path, bin_path)
    return elf_path, bin_path


def run_elf_diff(
    name: str,
    elf_path: Path,
    bin_path: Path,
    sim_bin: Path,
    meta: dict[str, Any],
    work_dir: Path,
    run_sail: bool = True,
    extra_isa: str = "",
    max_cycles: int = 800000,
    misaligned: bool = False,
    sail_extra_cfg: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]:
    t_case = monotonic()
    vlen = meta["vlen"]
    dlen = meta["dlen"]
    timing: dict[str, float] = {}

    t0 = monotonic()
    dut_events = vd.run_dut_trace(sim_bin, bin_path, work_dir / "dut_trace.jsonl", max_cycles=max_cycles)
    timing["sim"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    ref_events = run_spike_trace_isa(
        elf_path, vlen, work_dir / "spike.log", extra_isa=extra_isa, misaligned=misaligned
    )
    timing["spike"] = round(monotonic() - t0, 3)

    t0 = monotonic()
    if misaligned:
        stats = compare_rva23_traces(dut_events, ref_events, vlen=vlen)
        vlenb = vlen // 8
        final_vrf = {f"v{r}": "00" * vlenb for r in range(32)}
        for ev in dut_events:
            for vr, hexv in ev.get("vregs", {}).items():
                final_vrf[vr] = hexv
        stats["final_vrf"] = final_vrf
    else:
        stats = vd.compare_traces(dut_events, ref_events, vlen=vlen, agnostic_policy="undisturbed")
    timing["diff_check"] = round(monotonic() - t0, 3)

    if run_sail:
        t0 = monotonic()
        vd.run_sail_check(
            elf_path, vlen, work_dir / "sail", expected_final_vrf=stats["final_vrf"], extra_cfg=sail_extra_cfg
        )
        timing["sail"] = round(monotonic() - t0, 3)

    sec = round(monotonic() - t_case, 3)
    stats["seconds"] = sec
    stats["timing"] = timing
    oracle_label = "Spike+Sail" if run_sail else "Spike"
    print(
        f"[SYS DIFF PASS] {name} VLEN={vlen}/DLEN={dlen}: "
        f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
        f"vec_mem_txns={stats['vec_mem_txns']} ({oracle_label}, {sec:.2f}s)"
    )
    return stats, dut_events, ref_events


def run_asm_sail_only(
    name: str,
    asm_source: str,
    sim_bin: Path,
    meta: dict[str, Any],
    work_dir: Path,
    run_sail: bool = True,
    sail_extra_cfg: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]:
    t_case = monotonic()
    vlen = meta["vlen"]
    dlen = meta["dlen"]
    vlenb = vlen // 8
    t0 = monotonic()
    elf_path, bin_path = vd.assemble_elf(asm_source, work_dir)
    asm_sec = round(monotonic() - t0, 3)
    t0 = monotonic()
    dut_ev = vd.run_dut_trace(sim_bin, bin_path, work_dir / "dut_trace.jsonl", max_cycles=400000)
    sim_sec = round(monotonic() - t0, 3)
    final_vrf = {f"v{r}": "00" * vlenb for r in range(32)}
    for ev in dut_ev:
        for vr, hexv in ev.get("vregs", {}).items():
            final_vrf[vr] = hexv
    timing: dict[str, float] = {"assemble": asm_sec, "sim": sim_sec}
    if run_sail:
        t0 = monotonic()
        vd.run_sail_check(elf_path, vlen, work_dir / "sail", expected_final_vrf=final_vrf, extra_cfg=sail_extra_cfg)
        timing["sail"] = round(monotonic() - t0, 3)
    sec = round(monotonic() - t_case, 3)
    stats = {"commits": len(dut_ev), "seconds": sec, "timing": timing}
    oracle_label = "Sail" if run_sail else "self-check"
    print(f"[SYS SAIL PASS] {name} VLEN={vlen}/DLEN={dlen}: commits={len(dut_ev)} ({oracle_label}, {sec:.2f}s)")
    return stats, dut_ev, []


def run_asm_diff(
    name: str,
    asm_source: str,
    sim_bin: Path,
    meta: dict[str, Any],
    work_dir: Path,
    run_sail: bool = True,
    extra_isa: str = "",
    misaligned: bool = False,
    sail_extra_cfg: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]:
    t0 = monotonic()
    elf_path, bin_path = vd.assemble_elf(asm_source, work_dir)
    asm_sec = round(monotonic() - t0, 3)
    stats, dut_ev, ref_ev = run_elf_diff(
        name, elf_path, bin_path, sim_bin, meta, work_dir,
        run_sail=run_sail, extra_isa=extra_isa, misaligned=misaligned, sail_extra_cfg=sail_extra_cfg,
    )
    stats["timing"]["assemble"] = asm_sec
    stats["seconds"] = round(stats["seconds"] + asm_sec, 3)
    return stats, dut_ev, ref_ev


def run_external_suites(
    external_root: Path,
    sim_map: dict[str, tuple[Path, dict[str, Any]]],
    work_dir: Path,
    run_sail: bool,
    jobs: int = 1,
) -> dict[str, Any]:
    """Run upstream chipsalliance/riscv-vector-tests and camel-cdr/rvv-bench kernels."""
    summary: dict[str, Any] = {"riscv_vector_tests": {}, "rvv_bench": {}}
    gcc = vd.find_tool("riscv64-unknown-elf-gcc", "RISCV_GCC", "/usr/bin/riscv64-unknown-elf-gcc")

    # 1. Upstream camel-cdr/rvv-bench assembly kernels (memcpy, utf8_count, byteswap)
    bench_dir = external_root / "rvv-bench" / "bench"
    if bench_dir.is_dir():
        wrapper_s = r"""
.section .text.init
.globl _start
_start:
    li sp, 0x8001f000
    li t0, (1 << 9) | (1 << 13)
    csrs mstatus, t0

    # Seed src buffer at 0x80006000 (128 bytes)
    li t0, 0x80006000
    li t1, 0
    li t2, 128
1:
    mul t3, t1, t1
    addi t3, t3, 29
    sb t3, 0(t0)
    addi t0, t0, 1
    addi t1, t1, 1
    bltu t1, t2, 1b

    # 1. memcpy_rvv_m2(dst=0x80007000, src=0x80006000, len=117)
    li a0, 0x80007000
    li a1, 0x80006000
    li a2, 117
    call memcpy_rvv_m2

    # 2. utf8_count_rvv_m2(buf=0x80007000, len=117)
    li a0, 0x80007000
    li a1, 117
    call utf8_count_rvv_m2
    mv s0, a0

    # 3. byteswap32_rvv_vrev8_m2(ptr=0x80007000, len=28)
    li a0, 0x80007000
    li a1, 28
    call byteswap32_rvv_vrev8_m2

    # 4. byteswap32_rvv_seg4_m2(ptr=0x80007000, len=28) -> restores original!
    li a0, 0x80007000
    li a1, 28
    call byteswap32_rvv_seg4_m2

    # 5. byteswap32_rvv_vrgatherei16_m2(ptr=0x80007000, len=28)
    li a0, 0x80007000
    li a1, 28
    call byteswap32_rvv_vrgatherei16_m2

    la t0, tohost
    li t1, 1
    sd t1, 0(t0)
2:  j 2b
"""
        def _run_bench(item: tuple[str, tuple[Path, dict[str, Any]]]) -> tuple[str, int]:
            pname, (sim_bin, meta) = item
            case_dir = work_dir / f"rvv_bench_{pname}"
            case_dir.mkdir(parents=True, exist_ok=True)
            ld_path = case_dir / "link.ld"
            ld_path.write_text(vd.LINKER_LD)
            drv = case_dir / "driver.S"
            drv.write_text(wrapper_s)
            combined = case_dir / "kernels.S"
            text = (
                "#define CONCAT2(a, b) a##b\n"
                "#define MX(...) CONCAT2(__VA_ARGS__, m2)\n"
                "#define MX2(...) CONCAT2(__VA_ARGS__, m4)\n"
                "#define MX_N 2\n"
                f'#include "{bench_dir / "memcpy.S"}"\n'
                f'#include "{bench_dir / "utf8_count.S"}"\n'
                f'#include "{bench_dir / "byteswap.S"}"\n'
            )
            combined.write_text(text)
            elf = case_dir / "rvv_bench.elf"
            bin_p = case_dir / "rvv_bench.bin"
            vd.run_cmd([
                gcc,
                "-march=rv64imafdv_zvfhmin_zvbb_zvkt",
                "-mabi=lp64d",
                "-mcmodel=medany",
                "-nostdlib",
                "-nostartfiles",
                f"-T{ld_path}",
                str(drv),
                str(combined),
                "-o",
                str(elf),
            ])
            vd.elf_to_bin(elf, bin_p)
            stats, _, _ = run_elf_diff(f"rvv_bench_{pname}", elf, bin_p, sim_bin, meta, case_dir, run_sail=run_sail)
            return pname, stats["commits"]

        with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(sim_map)))) as pool:
            for pname, commits in pool.map(_run_bench, sim_map.items()):
                summary["rvv_bench"][pname] = commits

    # 2. Upstream chipsalliance/riscv-vector-tests across all 4 engines (v + zvbb + zvfhmin)
    rvt_dir = external_root / "riscv-vector-tests"
    gen_bin = rvt_dir / "build" / "generator"
    if gen_bin.is_file():
        patterns = [
            "vadd.vv", "vmul.vv", "vdiv.vv", "vsadd.vv", "vnclip.wi",
            "vandn.vv", "vbrev8.v", "vrol.vv",
            "vfadd.vv", "vfmacc.vv", "vfwcvt.f.f.v", "vfncvt.f.f.w", "vfrsqrt7.v", "vfredosum.vs",
            "vmand.mm", "vcpop.m", "vslideup.vi", "vrgather.vv", "vcompress.vm",
            "vle32.v", "vlse32.v", "vluxei32.v", "vlseg2e32.v",
        ]
        pat_re = "^(" + "|".join(re.escape(p) for p in patterns) + ")$"
        for pname, (sim_bin, meta) in sim_map.items():
            vlen = meta["vlen"]
            gen_out = (work_dir / f"rvt_gen_{pname}").resolve()
            gen_out.mkdir(parents=True, exist_ok=True)
            vd.run_cmd(
                [
                    str(gen_bin.resolve()),
                    f"-VLEN={vlen}",
                    "-XLEN=64",
                    "-march=rv64gv_zvbb_zvfhmin",
                    "-testfloat3level=1",
                    f"-stage1output={gen_out}",
                    f"-pattern={pat_re}",
                ],
                cwd=rvt_dir,
                timeout=120,
            )
            by_op: dict[str, list[Path]] = {}
            for sfile in sorted(gen_out.glob("*.S")):
                op_key = sfile.stem.rsplit("-", 1)[0]
                by_op.setdefault(op_key, []).append(sfile)

            def _run_rvt_op(item: tuple[str, list[Path]]) -> int:
                op_key, shards = item
                shard = min(shards, key=lambda p: p.stat().st_size)
                case_dir = work_dir / f"rvt_{pname}" / op_key
                case_dir.mkdir(parents=True, exist_ok=True)
                raw = shard.read_text()
                clean = re.sub(r"^\s*\.word\s+0x[0-9a-fA-F]+00b\s*$", "nop", raw, flags=re.M)
                clean_s = case_dir / f"{op_key}.S"
                clean_s.write_text(clean)
                entry_s = case_dir / "entry.S"
                entry_s.write_text(".section .text.entry\n.globl _entry\n_entry:\n  j _start\n")
                rvt_ld = case_dir / "rvt.ld"
                rvt_ld.write_text(
                    'OUTPUT_ARCH("riscv")\nENTRY(_entry)\nSECTIONS {\n'
                    "  . = 0x80000000;\n  .text.entry : { *(.text.entry) }\n"
                    "  . = 0x80001000;\n  .tohost : { *(.tohost) }\n"
                    "  . = 0x80002000;\n  .text.init : { *(.text.init) }\n"
                    "  . = ALIGN(0x1000);\n  .text : { *(.text*) }\n"
                    "  . = ALIGN(0x1000);\n  .data : { *(.data*) *(.rodata*) }\n"
                    "  .bss : { *(.bss*) }\n  _end = .;\n}\n"
                )
                elf = case_dir / f"{op_key}.elf"
                bin_p = case_dir / f"{op_key}.bin"
                vd.run_cmd([
                    gcc,
                    "-march=rv64gv_zvbb_zvfhmin",
                    "-mabi=lp64d",
                    "-static",
                    "-mcmodel=medany",
                    "-fvisibility=hidden",
                    "-nostdlib",
                    "-nostartfiles",
                    "-DENTROPY=0xdeadbeef",
                    "-DLFSR_BITS=9",
                    "-fno-tree-loop-distribute-patterns",
                    "-DCOSIM_TEST_CASE",
                    f"-I{rvt_dir}/env/riscv-test-env/p",
                    f"-I{rvt_dir}/macros/general",
                    f"-I{rvt_dir}/env/riscv-test-env",
                    f"-T{rvt_ld}",
                    str(entry_s),
                    str(clean_s),
                    "-o",
                    str(elf),
                ])
                vd.elf_to_bin(elf, bin_p)
                stats, _, _ = run_elf_diff(
                    f"rvt_{pname}/{op_key}",
                    elf,
                    bin_p,
                    sim_bin,
                    meta,
                    case_dir,
                    run_sail=run_sail,
                    max_cycles=4000000,
                )
                return stats["commits"]

            with ThreadPoolExecutor(max_workers=max(1, min(jobs, len(by_op)))) as pool:
                commits_list = list(pool.map(_run_rvt_op, sorted(by_op.items())))
            passed = len(commits_list)
            total_commits = sum(commits_list)
            assert passed == len(patterns), (
                f"Expected {len(patterns)} upstream riscv-vector-tests opcodes for {pname}, got {passed}"
            )
            summary["riscv_vector_tests"][pname] = {"opcodes_passed": passed, "commits": total_commits}
            print(f"[EXTERNAL RVT PASS] {pname}: {passed}/{len(patterns)} opcodes, {total_commits} commits (Spike+Sail)")

    return summary


def run_system_negatives(
    illegal_dut: list[dict[str, Any]],
    illegal_ref: list[dict[str, Any]],
    h_dut: list[dict[str, Any]] | None,
    h_ref: list[dict[str, Any]] | None,
    vlen: int,
) -> None:
    # 1. Dropped illegal trap (cause=2 mutated to no-trap)
    ill_idx = next(i for i, e in enumerate(illegal_dut) if e["trap"] and e["cause"] == 2)
    m1 = copy.deepcopy(illegal_dut)
    m1[ill_idx]["trap"] = False
    m1[ill_idx]["cause"] = 0
    try:
        vd.compare_traces(m1, illegal_ref, vlen)
    except AssertionError as exc:
        print(f"  [SYS NEG PASS] neg_missed_illegal_trap rejected: {str(exc).splitlines()[0]}")
    else:
        raise RuntimeError("Negative control neg_missed_illegal_trap was NOT rejected!")

    # 2. vstart wrongly cleared on non-zero vstart illegal trap
    vstart_trap_idx = next(i for i, e in enumerate(illegal_dut) if e["trap"] and e["cause"] == 2 and e["vstart"] == 1)
    m2 = copy.deepcopy(illegal_dut)
    m2[vstart_trap_idx]["vstart"] = 0
    try:
        vd.compare_traces(m2, illegal_ref, vlen)
    except AssertionError as exc:
        print(f"  [SYS NEG PASS] neg_vstart_cleared_on_trap rejected: {str(exc).splitlines()[0]}")
    else:
        raise RuntimeError("Negative control neg_vstart_cleared_on_trap was NOT rejected!")

    # 3. H-ext guest-page fault cause mismatch (21 -> 13)
    if h_dut is not None and h_ref is not None:
        gpf_idx = next(i for i, e in enumerate(h_dut) if e["trap"] and e["cause"] == 21)
        m3 = copy.deepcopy(h_dut)
        m3[gpf_idx]["cause"] = 13
        try:
            vd.compare_traces(m3, h_ref, vlen)
        except AssertionError as exc:
            print(f"  [SYS NEG PASS] neg_h_gpf_wrong_cause rejected: {str(exc).splitlines()[0]}")
        else:
            raise RuntimeError("Negative control neg_h_gpf_wrong_cause was NOT rejected!")


def main() -> None:
    t_total = monotonic()
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-system"))
    parser.add_argument("--rtl-root", type=Path, default=None)
    parser.add_argument("--rtl-h-dir", type=Path, default=None)
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--external-root", type=Path, default=None)
    parser.add_argument("--skip-sail", action="store_true")
    parser.add_argument("--skip-hypervisor", action="store_true")
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()

    workers = _resolve_jobs(args.jobs)
    build_jobs = min(4, workers)

    profiles = [("128_64", 128, 64, 64), ("512_512", 512, 512, 256)]
    rtl_root = args.rtl_root
    need_base_rtl = rtl_root is None
    if rtl_root is None:
        rtl_root = args.output / "rtl"

    rtl_h = args.rtl_h_dir
    need_h_rtl = (not args.skip_hypervisor) and (rtl_h is None)
    if need_h_rtl:
        rtl_h = args.output / "rtl_h" / "rtl_512_512_h"

    rtl_timing: dict[str, float] = {}

    def _build_h_rtl() -> float:
        t0 = monotonic()
        rtl_h_root = args.output / "rtl_h"
        rtl_h_root.mkdir(parents=True, exist_ok=True)
        base = json.loads(args.base_config.read_text())
        params = dict(base.get("parameters", base))
        params.update({
            "hartCount": 1, "issueWidth": 1, "iCacheBytes": 0, "dCacheBytes": 0, "l2CacheBytes": 0,
            "axiDataBits": 64, "pmpEntries": 16, "enableM": True, "enableA": True, "enableC": False,
            "enableZba": True, "enableZbb": True, "enableZbs": True, "enableZicond": True,
            "enableZimop": False, "enableZcb": False, "enableZcmop": False, "enableZfa": False,
            "enableZfhmin": True, "floatingPointBits": 64, "enableUserMode": True,
            "enableSupervisorMode": True, "enableHypervisorMode": True, "enableInterrupts": True,
            "enableMisaligned": True, "enableCounters": False, "virtualAddressBits": 39, "tlbEntries": 4,
            "iTlbEntries": 4, "dTlbEntries": 4, "asidBits": 4,
            "enableVector": True, "vectorVlen": 512, "vectorDlen": 512,
            "vectorQueueEntries": 8, "vectorMemBits": 256,
            "enableZvfhmin": True, "enableZvbb": True, "enableTrace": True,
        })
        cfg_h = rtl_h_root / "cfg_512_512_h.json"
        cfg_h.write_text(json.dumps(params, indent=2) + "\n")
        assert rtl_h is not None
        vd.run_cmd(["build-ditdah-a1", "--trace", "--config", str(cfg_h), "--output", str(rtl_h)], timeout=600)
        return round(monotonic() - t0, 3)

    rtl_tasks = (len(profiles) if need_base_rtl else 0) + (1 if need_h_rtl else 0)
    if rtl_tasks:
        with ThreadPoolExecutor(max_workers=min(workers, rtl_tasks)) as pool:
            base_futs = {}
            if need_base_rtl:
                for p in profiles:
                    def _run_base(spec=p) -> float:
                        t0 = monotonic()
                        vd.build_trace_rtl(rtl_root, args.base_config, [spec])
                        return round(monotonic() - t0, 3)
                    base_futs[pool.submit(_run_base)] = p[0]
            h_fut = pool.submit(_build_h_rtl) if need_h_rtl else None
            for fut, pname in base_futs.items():
                rtl_timing[pname] = fut.result()
            if h_fut is not None:
                rtl_timing["512_512_h"] = h_fut.result()

    sim_map: dict[str, tuple[Path, dict[str, Any]]] = {}
    compile_timing: dict[str, float] = {}
    for pname, _, _, _ in profiles:
        t0 = monotonic()
        sim_bin, meta = _compile_diff_sim(rtl_root / f"rtl_{pname}", args.output / f"sim_{pname}", build_jobs)
        compile_timing[pname] = round(monotonic() - t0, 3)
        sim_map[pname] = (sim_bin, meta)

    sim_h_pair: tuple[Path, dict[str, Any]] | None = None
    if not args.skip_hypervisor:
        assert rtl_h is not None
        t0 = monotonic()
        sim_h_pair = _compile_diff_sim(rtl_h, args.output / "sim_512_512_h", build_jobs)
        compile_timing["512_512_h"] = round(monotonic() - t0, 3)

    def _run_gcc_c(pname: str) -> tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]:
        sim_bin, meta = sim_map[pname]
        cdir = args.output / f"run_{pname}" / "gcc_c"
        t0 = monotonic()
        elf_c, bin_c = compile_c_elf(GCC_C_INTRINSICS_CRT, GCC_C_INTRINSICS_SRC, cdir)
        sw_sec = round(monotonic() - t0, 3)
        stats, dut_ev, ref_ev = run_elf_diff(
            f"gcc_c_intrinsics_{pname}", elf_c, bin_c, sim_bin, meta, cdir, run_sail=not args.skip_sail,
        )
        stats["timing"]["sw_compile"] = sw_sec
        stats["seconds"] = round(stats["seconds"] + sw_sec, 3)
        return stats, dut_ev, ref_ev

    # Schedule heaviest cases first across one shared pool.
    case_jobs: list[tuple[str, Any]] = []
    if sim_h_pair is not None:
        sail_pmp_cfg = {"memory": {"misaligned": {"allowed_within_exp": 12}}}
        case_jobs.extend([
            (
                "hypervisor_vector_512_512",
                lambda: run_asm_diff(
                    "hypervisor_vector_512_512", HYPERVISOR_VECTOR_ASM, sim_h_pair[0], sim_h_pair[1],
                    args.output / "run_512_512_h", run_sail=False, extra_isa="h",
                ),
            ),
            (
                "pmp_containment_spike_512_512",
                lambda: run_asm_diff(
                    "pmp_containment_spike_512_512", PMP_CONTAINMENT_SPIKE_ASM, sim_h_pair[0], sim_h_pair[1],
                    args.output / "run_512_512_h" / "pmp_containment_spike",
                    run_sail=not args.skip_sail, extra_isa="h", misaligned=True, sail_extra_cfg=sail_pmp_cfg,
                ),
            ),
            (
                "pmp_containment_sail_512_512",
                lambda: run_asm_sail_only(
                    "pmp_containment_sail_512_512", PMP_CONTAINMENT_SAIL_ASM, sim_h_pair[0], sim_h_pair[1],
                    args.output / "run_512_512_h" / "pmp_containment_sail",
                    run_sail=not args.skip_sail, sail_extra_cfg=sail_pmp_cfg,
                ),
            ),
        ])
    for pname in ("512_512", "128_64"):
        sim_bin, meta = sim_map[pname]
        case_jobs.extend([
            (
                f"ctxswitch_state_{pname}",
                lambda p=pname, sb=sim_bin, m=meta: run_asm_diff(
                    f"ctxswitch_state_{p}", CTXSWITCH_STATE_ASM, sb, m,
                    args.output / f"run_{p}" / "ctxswitch_state", run_sail=not args.skip_sail,
                ),
            ),
            (f"gcc_c_intrinsics_{pname}", lambda p=pname: _run_gcc_c(p)),
            (
                f"illegal_matrix_{pname}",
                lambda p=pname, sb=sim_bin, m=meta: run_asm_diff(
                    f"illegal_matrix_{p}", ILLEGAL_MATRIX_ASM, sb, m,
                    args.output / f"run_{p}" / "illegal_matrix", run_sail=not args.skip_sail,
                ),
            ),
            (
                f"mixed_eew_overlap_{pname}",
                lambda p=pname, sb=sim_bin, m=meta: run_asm_sail_only(
                    f"mixed_eew_overlap_{p}", MIXED_EEW_SOURCE_OVERLAP_ASM, sb, m,
                    args.output / f"run_{p}" / "mixed_eew_overlap", run_sail=not args.skip_sail,
                ),
            ),
        ])

    case_out: dict[str, tuple[dict[str, Any], list[dict[str, Any]], list[dict[str, Any]]]] = {}
    with ThreadPoolExecutor(max_workers=min(workers, len(case_jobs))) as pool:
        futs = {pool.submit(fn): cname for cname, fn in case_jobs}
        for fut, cname in futs.items():
            case_out[cname] = fut.result()

    summary: dict[str, Any] = {}
    case_timing: dict[str, dict[str, Any]] = {}
    for pname, _, _, _ in profiles:
        s_ill = case_out[f"illegal_matrix_{pname}"][0]
        s_ov = case_out[f"mixed_eew_overlap_{pname}"][0]
        s_ctx = case_out[f"ctxswitch_state_{pname}"][0]
        s_c = case_out[f"gcc_c_intrinsics_{pname}"][0]
        summary[pname] = {
            "illegal_matrix": s_ill["commits"],
            "mixed_eew_overlap": s_ov["commits"],
            "ctxswitch_state": s_ctx["commits"],
            "gcc_c_intrinsics": s_c["commits"],
        }
        for cname, st in (
            (f"illegal_matrix_{pname}", s_ill),
            (f"mixed_eew_overlap_{pname}", s_ov),
            (f"ctxswitch_state_{pname}", s_ctx),
            (f"gcc_c_intrinsics_{pname}", s_c),
        ):
            case_timing[cname] = {"commits": st["commits"], "seconds": st["seconds"], "timing": st["timing"]}

    h_dut: list[dict[str, Any]] | None = None
    h_ref: list[dict[str, Any]] | None = None
    if sim_h_pair is not None:
        s_h, h_dut, h_ref = case_out["hypervisor_vector_512_512"]
        s_pmp_sp = case_out["pmp_containment_spike_512_512"][0]
        s_pmp_sa = case_out["pmp_containment_sail_512_512"][0]
        summary["hypervisor_512_512"] = s_h["commits"]
        summary["pmp_containment_spike_512_512"] = s_pmp_sp["commits"]
        summary["pmp_containment_sail_512_512"] = s_pmp_sa["commits"]
        for cname, st in (
            ("hypervisor_vector_512_512", s_h),
            ("pmp_containment_spike_512_512", s_pmp_sp),
            ("pmp_containment_sail_512_512", s_pmp_sa),
        ):
            case_timing[cname] = {"commits": st["commits"], "seconds": st["seconds"], "timing": st["timing"]}

    _, dut_ill_512, ref_ill_512 = case_out["illegal_matrix_512_512"]
    t0 = monotonic()
    run_system_negatives(dut_ill_512, ref_ill_512, h_dut, h_ref, sim_map["512_512"][1]["vlen"])
    neg_sec = round(monotonic() - t0, 3)

    if args.external_root is not None:
        summary["external"] = run_external_suites(
            args.external_root, sim_map, args.output / "external", run_sail=not args.skip_sail, jobs=workers,
        )

    summary["timing"] = {
        "total_seconds": round(monotonic() - t_total, 3),
        "rtl_gen": rtl_timing,
        "compile": compile_timing,
        "negatives": neg_sec,
        "cases": case_timing,
    }
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ALL_VECTOR_SYSTEM_TESTS_PASS")


if __name__ == "__main__":
    main()
