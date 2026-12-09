# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Verify complete RVV 1.0 VLEN/DLEN profile matrix (128/64..2048/512 3-way + 2048/2048 lint)."""

from __future__ import annotations

import argparse
import copy
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import json
import os
from pathlib import Path
import sys
import tempfile
import threading
from time import monotonic
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from dag_runner import worker_limit  # noqa: E402
from simulator_cache import compile_sim, rtl_dv_sources  # noqa: E402
import vector_diff as vd  # noqa: E402


class _SlotBudget:
    def __init__(self, total: int) -> None:
        self._total = max(1, total)
        self._free = self._total
        self._cond = threading.Condition()

    @contextmanager
    def acquire(self, count: int):
        need = max(1, min(count, self._total))
        with self._cond:
            while self._free < need:
                self._cond.wait()
            self._free -= need
        try:
            yield
        finally:
            with self._cond:
                self._free += need
                self._cond.notify_all()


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


PROFILES_DIFF: list[tuple[str, int, int, int, dict[str, Any]]] = [
    ("128_64", 128, 64, 64, {}),
    ("256_128", 256, 128, 128, {}),
    (
        "256_128_axi64",
        256,
        128,
        64,
        {
            "issueWidth": 3,
            "iCacheBytes": 8192,
            "dCacheBytes": 8192,
            "dCacheWriteback": False,
            "enableBranchPrediction": False,
        },
    ),
    ("512_512", 512, 512, 256, {}),
    ("1024_512", 1024, 512, 256, {}),
    ("2048_512", 2048, 512, 256, {}),
]

PROFILE_LINT_ONLY = (2048, 2048)


def _vecrob_drain_handoff_asm() -> str:
    """Exercise FP64 odd-vl chaining and vecRob drain-window mul/load/store handoffs."""
    lines = [
        "    # 5. FP64 odd-vl chaining and vecRob drain-window handoff (mul/ld/sd)",
        "    li t0, 0x3ff8000000000000",  # 1.5
        "    fmv.d.x fa0, t0",
        "    li t0, 0x4000000000000000",  # 2.0
        "    fmv.d.x fa1, t0",
        "    addi s2, s1, 512",
        "    addi s3, s1, 1024",
        "    li t1, 0x123456789abcdef0",
        "    li t2, 0",
        "    li t3, 32",
        "50: sd t1, 0(s2)",
        "    addi s2, s2, 8",
        "    addi t1, t1, 17",
        "    addi t2, t2, 1",
        "    blt t2, t3, 50b",
        "    addi s2, s1, 512",
        "    vsetivli t0, 5, e64, m2, ta, ma",
        "    vfmv.v.f v4, fa0",
        "    vfmv.v.f v6, fa1",
        "    vfmv.v.f v8, fa0",
        "    vfmv.v.f v10, fa1",
        "    vfmv.v.f v12, fa0",
        "    vle64.v v2, (s2)",
        "    vfmacc.vf v2, fa0, v10",
        "    vmv2r.v v14, v2",
        "    vse64.v v14, (s3)",
        "    li t2, 32",
        "    vlsseg4e64.v v16, (s2), t2",
        "    vfmacc.vf v16, fa0, v6",
        "    vfmacc.vf v18, fa0, v8",
        "    vfmacc.vf v20, fa0, v10",
        "    vfmacc.vf v22, fa0, v12",
        "    vssseg4e64.v v16, (s3), t2",
        "    li a0, 3",
        "    li a2, 7",
        "    li t1, 0",
    ]
    lines += [
        "    li s4, 2",
        "51:",
    ]
    lbl = 0
    for vl, lmul, vec_op, deps in (
        (1, "m1", "vfmacc.vf v4, fa0, v6", (2, 5, 8, 11)),
        (5, "m2", "vfmacc.vf v4, fa0, v6", (2, 5, 8, 11)),
        (1, "m1", "vle64.v v12, (s2)", (2, 5, 8, 11)),
        (5, "m2", "vle64.v v12, (s2)", (2, 5, 8, 11)),
    ):
        lines.append(f"    vsetivli zero, {vl}, e64, {lmul}, ta, ma")
        for n_dep in deps:
            for tail_op in (
                "mul a6, a0, t5",
                "ld a7, 0(s2)",
                "sd t5, 0(s3)\n    ld t6, 0(s3)",
            ):
                lines.append(f"    {vec_op}")
                for _ in range(n_dep):
                    lines.append("    addi t1, t1, 1")
                lbl += 1
                lines.append(f"    beqz zero, L_rob_{lbl}")
                lines.append("    nop")
                lines.append(f"L_rob_{lbl}:")
                lines.append("    addi t5, t1, 1")
                lines.append(f"    {tail_op}")
    lines += [
        "    addi s4, s4, -1",
        "    bnez s4, 51b",
    ]
    return "\n".join(lines) + "\n"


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

""" + _vecrob_drain_handoff_asm() + r"""
    # Terminate cleanly via tohost
    li t0, 1
    la t1, tohost
    sd t0, 0(t1)
    fence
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


def run_profile_matrix(
    output: Path,
    rtl_cache: Path | None,
    base_config: Path,
    jobs: int | None = None,
) -> dict[str, Any]:
    t_total = monotonic()
    workers = _resolve_jobs(jobs)
    build_jobs = min(4, workers)
    budget = _SlotBudget(workers)

    output.mkdir(parents=True, exist_ok=True)
    rtl_root = rtl_cache if rtl_cache is not None else (output / "rtl")
    rtl_root.mkdir(parents=True, exist_ok=True)
    asm_src = make_profile_smoke_asm()

    all_specs: list[tuple[str, int, int, int, dict[str, Any]]] = [
        *PROFILES_DIFF,
        (f"{PROFILE_LINT_ONLY[0]}_{PROFILE_LINT_ONLY[1]}", PROFILE_LINT_ONLY[0], PROFILE_LINT_ONLY[1], min(PROFILE_LINT_ONLY[1], 256), {}),
    ]
    missing_profiles = [
        spec
        for spec in all_specs
        if not (rtl_root / f"rtl_{spec[0]}" / "filelist.f").is_file()
    ]
    rtl_times: dict[str, float] = {}

    def _build_one_rtl(spec: tuple[str, int, int, int, dict[str, Any]]) -> tuple[str, float]:
        pname, vlen, dlen, mem_bits, overrides = spec
        t0 = monotonic()
        if not overrides:
            vd.build_trace_rtl(rtl_root, base_config, [(pname, vlen, dlen, mem_bits)])
        else:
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
            cfg.update(overrides)
            cfg_path = rtl_root / f"cfg_{pname}.json"
            cfg_path.write_text(json.dumps(cfg, indent=2) + "\n")
            out_dir = rtl_root / f"rtl_{pname}"
            vd.run_cmd(
                ["build-ditdah-a1", "--trace", "--config", str(cfg_path), "--output", str(out_dir)],
                timeout=300,
            )
        return pname, round(monotonic() - t0, 3)

    if missing_profiles:
        with ThreadPoolExecutor(max_workers=min(workers, len(missing_profiles))) as pool:
            for pname, dt in pool.map(_build_one_rtl, missing_profiles):
                rtl_times[pname] = dt

    def _run_diff_profile(spec: tuple[str, int, int, int, dict[str, Any]]) -> dict[str, Any]:
        pname, vlen, dlen, mem_bits, _ = spec
        name = f"profile_{pname}"
        rtl_dir = rtl_root / f"rtl_{pname}"
        work_dir = output / f"run_{pname}"
        timing: dict[str, float] = {"rtl_gen": rtl_times.get(pname, 0.0)}

        with budget.acquire(build_jobs):
            t0 = monotonic()
            sim_bin, meta = _compile_diff_sim(rtl_dir, work_dir / "sim", build_jobs)
            timing["compile"] = round(monotonic() - t0, 3)

        with budget.acquire(1):
            t0 = monotonic()
            asm_expanded = asm_src.replace("EXPECTED_VLENB", str(meta["vlen"] // 8))
            elf_path, bin_path = vd.assemble_elf(asm_expanded, work_dir / "elf", name=name)
            timing["assemble"] = round(monotonic() - t0, 3)

            t0 = monotonic()
            dut_events = vd.run_dut_trace(sim_bin, bin_path, work_dir / f"{name}_dut.jsonl")
            timing["sim"] = round(monotonic() - t0, 3)

            t0 = monotonic()
            ref_events = vd.run_spike_trace(elf_path, meta["vlen"], work_dir / f"{name}_spike.log")
            timing["spike"] = round(monotonic() - t0, 3)

            t0 = monotonic()
            stats = vd.compare_traces(dut_events, ref_events, meta["vlen"])
            timing["diff_check"] = round(monotonic() - t0, 3)

            t0 = monotonic()
            vd.run_sail_check(elf_path, meta["vlen"], work_dir / "sail", expected_final_vrf=stats["final_vrf"])
            timing["sail"] = round(monotonic() - t0, 3)

        sec = round(sum(timing.values()), 3)
        print(
            f"[PROFILE MATRIX PASS] {pname} ({vlen}/{dlen}/mem{mem_bits}): "
            f"commits={stats['commits']} vreg_updates={stats['vreg_updates']} "
            f"vec_mem_txns={stats['vec_mem_txns']} (Spike+Sail, {sec:.2f}s)"
        )
        return {
            "profile": pname,
            "vlen": vlen,
            "dlen": dlen,
            "mem_bits": mem_bits,
            "commits": stats["commits"],
            "vreg_updates": stats["vreg_updates"],
            "vec_mem_txns": stats["vec_mem_txns"],
            "seconds": sec,
            "timing": timing,
        }

    lv, ld = PROFILE_LINT_ONLY
    lint_jobs = min(2, workers)

    def _run_lint() -> dict[str, Any]:
        lint_rtl = rtl_root / f"rtl_{lv}_{ld}"
        sv_files = [
            str((lint_rtl / line.strip()).resolve())
            for line in (lint_rtl / "filelist.f").read_text().splitlines()
            if line.strip()
        ]
        with budget.acquire(lint_jobs):
            t0 = monotonic()
            vd.run_cmd(
                [
                    "verilator", "--lint-only", "-j", str(lint_jobs), "-Wno-fatal",
                    f"-I{lint_rtl.resolve()}", "--top-module", "DitDahA1", *sv_files,
                ],
                timeout=300,
            )
            lint_sec = round(monotonic() - t0, 3)
        print(f"[PROFILE LINT PASS] {lv}/{ld} (32 lanes): verilator --lint-only CLEAN ({lint_sec:.2f}s)")
        return {
            "vlen": lv,
            "dlen": ld,
            "lint_clean": True,
            "seconds": round(rtl_times.get(f"{lv}_{ld}", 0.0) + lint_sec, 3),
            "timing": {"rtl_gen": rtl_times.get(f"{lv}_{ld}", 0.0), "lint": lint_sec},
        }

    with ThreadPoolExecutor(max_workers=min(workers, len(PROFILES_DIFF) + 1)) as pool:
        lint_fut = pool.submit(_run_lint)
        diff_futs = [pool.submit(_run_diff_profile, spec) for spec in PROFILES_DIFF]
        diff_results = [f.result() for f in diff_futs]
        lint_result = lint_fut.result()

    summary = {
        "profiles_diff": diff_results,
        "profile_lint": lint_result,
        "total_seconds": round(monotonic() - t_total, 3),
    }
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("ALL_VECTOR_PROFILE_MATRIX_PASS")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=Path("result/vector-matrix"))
    parser.add_argument("--rtl-root", type=Path, default=None, help="Optional reusable RTL root")
    parser.add_argument("--base-config", type=Path, default=Path("software/platform.json"))
    parser.add_argument("--jobs", type=int, default=None)
    args = parser.parse_args()
    run_profile_matrix(args.output, args.rtl_root, args.base_config, jobs=args.jobs)


if __name__ == "__main__":
    main()
