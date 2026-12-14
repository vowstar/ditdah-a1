#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source SBY (yosys-slang) unbounded formal verification for AMBA 5 CHI Issue E RN-F."""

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


DEFAULT_RNF_PARAM: dict = {
    "chi": {
        "nodeIdBits": 7,
        "txnIdBits": 12,
        "addrBits": 48,
        "dataBits": 256,
        "lCreditDepth": 4,
        "pipelineStages": 1,
        "enableDct": True,
        "enableDmt": True,
        "enableFormalLayers": False,
    },
    "mshrCount": 4,
    "nodeId": 1,
    "defaultHomeNodeId": 2,
    "enableFormalLayers": True,
}


def elaborate_chi_rnf(
    out_dir: Path,
    *,
    param_dict: dict | None = None,
    formal_layers: bool = True,
    source_dir: Path | None = None,
) -> Path:
    """Elaborate DitDahA1ChiRnf into split pure RTL + separated formal/ layers."""
    out_dir = out_dir.resolve()
    work_dir = out_dir / "work"
    sv_dir = out_dir / "sv"
    for d in (work_dir, sv_dir):
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True, exist_ok=True)

    param = dict(DEFAULT_RNF_PARAM) if param_dict is None else dict(param_dict)
    param["enableFormalLayers"] = formal_layers
    param_path = work_dir / "parameter.json"
    param_path.write_text(json.dumps(param, indent=2) + "\n")

    src = (source_dir or (REPO_ROOT / "ditdah_a1" / "src")).resolve()
    env = dict(
        os.environ,
        DITDAH_A1_SOURCE=str(src),
        DITDAH_A1_GENERATOR="DitDahA1ChiRnf",
    )
    subprocess.run(
        ["elaborate-ditdah-a1", "design", str(param_path)],
        cwd=work_dir,
        env=env,
        check=True,
    )

    mlir_files = sorted(str(p.resolve()) for p in work_dir.glob("*.mlirbc"))
    if not mlir_files:
        raise RuntimeError(f"No .mlirbc files emitted for DitDahA1ChiRnf in {work_dir}")
    linked = work_dir / "DitDahA1ChiRnf.linked.mlirbc"
    subprocess.run(
        ["firld", *mlir_files, "--base-circuit", "DitDahA1ChiRnf", "--no-mangle", "--emit-bytecode", "-o", str(linked)],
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
    if "DitDahA1ChiRnf.sv" not in sv_files:
        raise RuntimeError(f"Expected DitDahA1ChiRnf.sv in {sv_dir}, got {sv_files}")
    (sv_dir / "filelist.f").write_text("\n".join(sv_files) + "\n")
    return sv_dir


def verilator_lint_rnf(sv_dir: Path) -> None:
    """Run Verilator --lint-only -Wall strictly on pure RTL (zero warnings)."""
    filelist = [line.strip() for line in (sv_dir / "filelist.f").read_text().splitlines() if line.strip()]
    sv_paths = [str(sv_dir / name) for name in filelist]
    subprocess.run(
        ["verilator", "--lint-only", "-Wall", "--top-module", "DitDahA1ChiRnf", *sv_paths],
        check=True,
    )


def mutate_txreq_credit_underflow(sv_text: str) -> str:
    """Force reqVReg high on non-reset branch so chi_rnf_txreq_credit_no_underflow catches it."""
    pat = re.compile(r"(reqVReg\s*<=\s*)((?!1'h0)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate reqVReg assignment for negative mutation"
    return pat.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)


def run_chi_rnf_sby(
    work_dir: Path,
    *,
    prove_depth: int = 10,
    cover_depth: int = 24,
    sv_dir: Path | None = None,
    source_dir: Path | None = None,
) -> dict:
    """Elaborate (if needed), Verilator-lint, and run SBY prove/cover/negative-mutant tasks."""
    work_dir = work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    if sv_dir is None:
        sv_dir = elaborate_chi_rnf(work_dir / "rnf", formal_layers=True, source_dir=source_dir)
    else:
        sv_dir = sv_dir.resolve()

    verilator_lint_rnf(sv_dir)

    formal_dir = sv_dir / "formal"
    extra_sv = [
        formal_dir / "DitDahA1ChiRnf_Formal.sv",
        formal_dir / "layers-DitDahA1ChiRnf-Formal.sv",
    ]
    mut_sv = mutate_txreq_credit_underflow((sv_dir / "DitDahA1ChiRnf.sv").read_text())

    sby_work = work_dir / "sby"
    tasks = [
        dict(
            work_dir=sby_work,
            rtl_dir=sv_dir,
            top="DitDahA1ChiRnf",
            tag="chi_rnf_prove",
            mode="prove",
            depth=prove_depth,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            top_only=True,
            extra_sv_files=extra_sv,
            extra_slang_flags=["--single-unit"],
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=sv_dir,
            top="DitDahA1ChiRnf",
            tag="chi_rnf_cover",
            mode="cover",
            depth=cover_depth,
            include_safety=False,
            include_assume=True,
            include_cover=True,
            top_only=True,
            extra_sv_files=extra_sv,
            extra_slang_flags=["--single-unit"],
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=sv_dir,
            top="DitDahA1ChiRnf",
            tag="chi_rnf_neg_txreq_underflow",
            mode="bmc",
            depth=8,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            top_only=True,
            mutated_files={"DitDahA1ChiRnf.sv": mut_sv},
            extra_sv_files=extra_sv,
            extra_slang_flags=["--single-unit"],
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
    ]

    results = run_slang_sby_parallel(tasks, max_workers=3)
    return {
        "workDir": str(work_dir),
        "svDir": str(sv_dir),
        "verilatorLint": "PASS",
        "tasks": results,
    }


def main() -> int:
    default_work = Path(tempfile.gettempdir()) / "ditdah-chi-rnf-sby"
    parser = argparse.ArgumentParser(description="Run SBY (yosys-slang) formal proofs for CHI-E RN-F.")
    parser.add_argument("--work-dir", type=Path, default=default_work)
    parser.add_argument("--prove-depth", type=int, default=10)
    parser.add_argument("--cover-depth", type=int, default=24)
    args = parser.parse_args()

    res = run_chi_rnf_sby(args.work_dir, prove_depth=args.prove_depth, cover_depth=args.cover_depth)
    report_path = args.work_dir.resolve() / "sby_chi_rnf_report.json"
    report_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print(f"PASS CHI-E RN-F formal suite -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
