#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source SBY (yosys-slang) unbounded formal verification for AMBA 5 CHI Issue E link units."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO_ROOT / "test"))
from formal_slang import run_slang_sby_parallel  # noqa: E402


def elaborate_zaozi_unit(
    *,
    generator: str,
    param_dict: dict,
    out_dir: Path,
    formal_layers: bool = True,
) -> Path:
    """Elaborate a standalone Zaozi @generator into split SystemVerilog + formal/ layers."""
    out_dir = out_dir.resolve()
    work_dir = out_dir / "work"
    sv_dir = out_dir / "sv"
    for d in (work_dir, sv_dir):
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True, exist_ok=True)

    param_path = work_dir / "parameter.json"
    param_path.write_text(json.dumps(param_dict, indent=2) + "\n")

    env = dict(
        os.environ,
        DITDAH_A1_SOURCE=str((REPO_ROOT / "ditdah_a1/src").resolve()),
        DITDAH_A1_GENERATOR=generator,
    )
    subprocess.run(
        ["elaborate-ditdah-a1", "design", str(param_path)],
        cwd=work_dir,
        env=env,
        check=True,
    )

    mlir_files = sorted(str(p.resolve()) for p in work_dir.glob("*.mlirbc"))
    if not mlir_files:
        raise RuntimeError(f"No .mlirbc files emitted for {generator} in {work_dir}")
    linked = work_dir / f"{generator}.linked.mlirbc"
    subprocess.run(
        ["firld", *mlir_files, "--base-circuit", generator, "--no-mangle", "--emit-bytecode", "-o", str(linked)],
        check=True,
    )

    lowering_opts = "noAlwaysComb,disallowLocalVariables,locationInfoStyle=none"
    firtool_cmd = [
        "firtool",
        str(linked),
        "--split-verilog",
        "-disable-all-randomization",
    ]
    if formal_layers:
        lowering_opts = "verifLabels," + lowering_opts
        firtool_cmd.append("--verification-flavor=sva")
    firtool_cmd += [f"--lowering-options={lowering_opts}", "-o", str(sv_dir)]
    subprocess.run(firtool_cmd, check=True)

    formal_dir = sv_dir / "formal"
    if formal_layers:
        formal_dir.mkdir(parents=True, exist_ok=True)
    formal_files: list[str] = []
    for path in list(sv_dir.iterdir()):
        if not path.is_file():
            continue
        is_formal = ("Formal" in path.name) and (path.name.startswith("layers-") or path.name.endswith(".sv"))
        if is_formal and formal_layers:
            shutil.move(str(path), str(formal_dir / path.name))
            formal_files.append(path.name)
        elif path.name.startswith(("layers-", "ref_")) or path.name.endswith("_DV.sv") or "_Formal" in path.name:
            path.unlink()

    if formal_layers:
        formal_files.sort()
        (formal_dir / "filelist.f").write_text("\n".join(formal_files) + ("\n" if formal_files else ""))
        for sub, suffix in (("safety.f", "Safety"), ("assume.f", "Assume"), ("cover.f", "Cover"), ("liveness.f", "Liveness")):
            matched = [n for n in formal_files if f"Formal-{suffix}" in n or f"Formal_{suffix}" in n]
            (formal_dir / sub).write_text("\n".join(matched) + ("\n" if matched else ""))

    sv_files = sorted(p.name for p in sv_dir.glob("*.sv"))
    if f"{generator}.sv" not in sv_files:
        raise RuntimeError(f"Expected {generator}.sv in {sv_dir}, got {sv_files}")
    (sv_dir / "filelist.f").write_text("\n".join(sv_files) + "\n")
    return sv_dir


def verilator_lint_rtl(sv_dir: Path, top: str, *, allow_unused_signal: bool = False) -> None:
    """Run Verilator --lint-only -Wall strictly on pure RTL (excluding formal/ layers)."""
    filelist = [line.strip() for line in (sv_dir / "filelist.f").read_text().splitlines() if line.strip()]
    sv_paths = [str(sv_dir / name) for name in filelist]
    cmd = ["verilator", "--lint-only", "-Wall"]
    if allow_unused_signal:
        cmd.append("-Wno-UNUSEDSIGNAL")
    cmd += ["--top-module", top, *sv_paths]
    subprocess.run(cmd, check=True)


def mutate_slice_lcredit_underflow(sv_text: str) -> str:
    """Inject a spurious flitV into stage-0 pipe (non-reset branch) so lcredit_no_underflow catches it."""
    pat = re.compile(r"(vPipe(?:_0)?\s*<=\s*)((?!1'h0)[^;]+)(;)")
    m = pat.search(sv_text)
    if m is not None:
        return pat.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)
    pat2 = re.compile(r"(assign\s+out_flitV\s*=\s*)([^;]+)(;)")
    assert pat2.search(sv_text), "Could not locate vPipe or out_flitV for underflow mutation"
    return pat2.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)


def mutate_fsm_lcrdv_outside_run(sv_text: str) -> str:
    """Force rxLcrdvReg high on non-reset branch so chi_fsm_rx_no_lcrdv_outside_run catches it."""
    pat = re.compile(r"(rxLcrdvReg\s*<=\s*)((?!1'h0)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate rxLcrdvReg assignment for negative mutation"
    return pat.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)


def run_chi_link_sby(work_dir: Path, prove_depth: int = 12, cover_depth: int = 28) -> dict:
    """Elaborate, Verilator-lint, and run SBY prove/cover/negative-mutation tasks."""
    work_dir = work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    fsm_sv_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiLinkFsm",
        param_dict={
            "nodeIdBits": 7,
            "txnIdBits": 12,
            "addrBits": 48,
            "dataBits": 256,
            "lCreditDepth": 4,
            "pipelineStages": 1,
            "enableDct": True,
            "enableDmt": True,
            "enableFormalLayers": True,
        },
        out_dir=work_dir / "fsm",
        formal_layers=True,
    )
    slice_s1_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiLinkSlice",
        param_dict={
            "flitBits": 65,
            "lCreditDepth": 4,
            "pipelineStages": 1,
            "enableFormalLayers": True,
        },
        out_dir=work_dir / "slice_s1",
        formal_layers=True,
    )
    slice_s2_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiLinkSlice",
        param_dict={
            "flitBits": 135,
            "lCreditDepth": 6,
            "pipelineStages": 2,
            "enableFormalLayers": True,
        },
        out_dir=work_dir / "slice_s2",
        formal_layers=True,
    )
    slice_s0_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiLinkSlice",
        param_dict={
            "flitBits": 96,
            "lCreditDepth": 4,
            "pipelineStages": 0,
            "enableFormalLayers": True,
        },
        out_dir=work_dir / "slice_s0",
        formal_layers=True,
    )

    # Pure-RTL Verilator -Wall lint checks
    verilator_lint_rtl(fsm_sv_dir, "DitDahA1ChiLinkFsm")
    verilator_lint_rtl(slice_s1_dir, "DitDahA1ChiLinkSlice")
    verilator_lint_rtl(slice_s2_dir, "DitDahA1ChiLinkSlice")
    verilator_lint_rtl(slice_s0_dir, "DitDahA1ChiLinkSlice", allow_unused_signal=True)

    slice_s1_mut = mutate_slice_lcredit_underflow((slice_s1_dir / "DitDahA1ChiLinkSlice.sv").read_text())
    fsm_mut = mutate_fsm_lcrdv_outside_run((fsm_sv_dir / "DitDahA1ChiLinkFsm.sv").read_text())

    def _formal_extras(sv_dir: Path, top: str) -> tuple[list[Path], list[str]]:
        parent_mod = sv_dir / "formal" / f"{top}_Formal.sv"
        if parent_mod.is_file():
            return [parent_mod], ["--single-unit"]
        return [], []

    fsm_extra_sv, fsm_extra_flags = _formal_extras(fsm_sv_dir, "DitDahA1ChiLinkFsm")
    s1_extra_sv, s1_extra_flags = _formal_extras(slice_s1_dir, "DitDahA1ChiLinkSlice")
    s2_extra_sv, s2_extra_flags = _formal_extras(slice_s2_dir, "DitDahA1ChiLinkSlice")
    s0_extra_sv, s0_extra_flags = _formal_extras(slice_s0_dir, "DitDahA1ChiLinkSlice")

    sby_work = work_dir / "sby"
    tasks = [
        # Unbounded k-induction proofs
        dict(
            work_dir=sby_work, rtl_dir=fsm_sv_dir, top="DitDahA1ChiLinkFsm",
            tag="chi_fsm_prove", mode="prove", depth=prove_depth,
            include_safety=True, include_assume=True, include_cover=False,
            extra_sv_files=fsm_extra_sv, extra_slang_flags=fsm_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=slice_s1_dir, top="DitDahA1ChiLinkSlice",
            tag="chi_slice_s1_prove", mode="prove", depth=prove_depth,
            include_safety=True, include_assume=True, include_cover=False,
            extra_sv_files=s1_extra_sv, extra_slang_flags=s1_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=slice_s2_dir, top="DitDahA1ChiLinkSlice",
            tag="chi_slice_s2_prove", mode="prove", depth=prove_depth,
            include_safety=True, include_assume=True, include_cover=False,
            extra_sv_files=s2_extra_sv, extra_slang_flags=s2_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=slice_s0_dir, top="DitDahA1ChiLinkSlice",
            tag="chi_slice_s0_prove", mode="prove", depth=prove_depth,
            include_safety=True, include_assume=True, include_cover=False,
            extra_sv_files=s0_extra_sv, extra_slang_flags=s0_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        # Non-vacuous reachability covers
        dict(
            work_dir=sby_work, rtl_dir=fsm_sv_dir, top="DitDahA1ChiLinkFsm",
            tag="chi_fsm_cover", mode="cover", depth=cover_depth,
            include_safety=False, include_assume=True, include_cover=True,
            extra_sv_files=fsm_extra_sv, extra_slang_flags=fsm_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=slice_s1_dir, top="DitDahA1ChiLinkSlice",
            tag="chi_slice_s1_cover", mode="cover", depth=cover_depth,
            include_safety=False, include_assume=True, include_cover=True,
            extra_sv_files=s1_extra_sv, extra_slang_flags=s1_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=slice_s2_dir, top="DitDahA1ChiLinkSlice",
            tag="chi_slice_s2_cover", mode="cover", depth=cover_depth + 8,
            include_safety=False, include_assume=True, include_cover=True,
            extra_sv_files=s2_extra_sv, extra_slang_flags=s2_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        # Negative mutations (must fail with counterexample)
        dict(
            work_dir=sby_work, rtl_dir=slice_s1_dir, top="DitDahA1ChiLinkSlice",
            tag="chi_slice_neg_lcredit_underflow", mode="bmc", depth=8,
            include_safety=True, include_assume=True, include_cover=False,
            mutated_files={"DitDahA1ChiLinkSlice.sv": slice_s1_mut},
            extra_sv_files=s1_extra_sv, extra_slang_flags=s1_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=False,
        ),
        dict(
            work_dir=sby_work, rtl_dir=fsm_sv_dir, top="DitDahA1ChiLinkFsm",
            tag="chi_fsm_neg_lcrdv_outside_run", mode="bmc", depth=8,
            include_safety=True, include_assume=True, include_cover=False,
            mutated_files={"DitDahA1ChiLinkFsm.sv": fsm_mut},
            extra_sv_files=fsm_extra_sv, extra_slang_flags=fsm_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=False,
        ),
    ]

    results = run_slang_sby_parallel(tasks, max_workers=4)
    return {
        "workDir": str(work_dir),
        "verilatorLint": "PASS",
        "tasks": results,
    }


def main() -> int:
    default_work = Path(tempfile.gettempdir()) / "ditdah-chi-link-sby"
    parser = argparse.ArgumentParser(description="Run SBY (yosys-slang) formal proofs for CHI-E link units.")
    parser.add_argument("--work-dir", type=Path, default=default_work)
    parser.add_argument("--prove-depth", type=int, default=12)
    parser.add_argument("--cover-depth", type=int, default=28)
    args = parser.parse_args()

    res = run_chi_link_sby(args.work_dir, prove_depth=args.prove_depth, cover_depth=args.cover_depth)
    report_path = args.work_dir.resolve() / "sby_chi_link_report.json"
    report_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print(f"PASS CHI-E link formal suite -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
