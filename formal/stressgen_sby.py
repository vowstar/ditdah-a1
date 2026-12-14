#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source SBY (yosys-slang) auxiliary formal verification for DitDahA1StressGen."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "test"))

from build_syntheke_fpga import build_syntheke_fpga  # noqa: E402
from formal_slang import run_slang_sby_task  # noqa: E402


def build_negative_mutation(sv_text: str) -> str:
    """Mutate the 4 KiB boundary length clamp to verify SBY catches a 4 KiB crossing."""
    # Look for the 4 KiB clamp expression comparing lenLimitByCfg against lim4k
    pat = re.compile(r"wire\s+\[7:0\]\s+clampedLen\s*=\s*[^;]+;")
    m = pat.search(sv_text)
    if m is not None:
        return pat.sub("wire [7:0] clampedLen = lenLimitByCfg;", sv_text, count=1)
    # Fallback: mutate AW 4K clamp via maxAllowedLen directly on awLenReg load
    pat2 = re.compile(r"awLenReg\s*<=\s*clampedLen\s*;")
    if pat2.search(sv_text):
        return pat2.sub("awLenReg <= 8'hFF;", sv_text, count=1)
    # Generic fallback: force awLenReg to 8'hFF when launching AW
    pat3 = re.compile(r"awLenReg\s*<=\s*[^;]+;")
    assert pat3.search(sv_text), "Could not locate awLenReg assignment for negative mutation"
    return pat3.sub("awLenReg <= 8'hFF;", sv_text, count=1)


def run_stressgen_sby(work_dir: Path, rtl_dir: Path | None = None, bmc_depth: int = 24, cover_depth: int = 68) -> dict:
    work_dir.mkdir(parents=True, exist_ok=True)
    if rtl_dir is None:
        rtl_dir = build_syntheke_fpga(
            output=work_dir / "elab-stress-formal",
            profile="1h-stress-sim",
            formal_layers=True,
        )

    stress_sv = rtl_dir / "DitDahA1StressGen.sv"
    assert stress_sv.is_file(), f"Missing {stress_sv}"

    results: dict = {}
    results["bmc_safety"] = run_slang_sby_task(
        work_dir=work_dir,
        rtl_dir=rtl_dir,
        top="DitDahA1StressGen",
        tag="stressgen_bmc",
        mode="bmc",
        depth=bmc_depth,
        expect_pass=True,
        include_safety=True,
        include_assume=True,
        include_cover=False,
        top_only=True,
        rtl_files_override=[stress_sv],
        clock_signal="clock_clock",
        reset_signal="reset_reset",
    )

    results["cover"] = run_slang_sby_task(
        work_dir=work_dir,
        rtl_dir=rtl_dir,
        top="DitDahA1StressGen",
        tag="stressgen_cover",
        mode="cover",
        depth=cover_depth,
        expect_pass=True,
        include_safety=False,
        include_assume=True,
        include_cover=True,
        top_only=True,
        rtl_files_override=[stress_sv],
        clock_signal="clock_clock",
        reset_signal="reset_reset",
    )

    mutated = build_negative_mutation(stress_sv.read_text())
    results["negative_4k_clamp"] = run_slang_sby_task(
        work_dir=work_dir,
        rtl_dir=rtl_dir,
        top="DitDahA1StressGen",
        tag="stressgen_neg_4k",
        mode="bmc",
        depth=16,
        expect_pass=False,
        include_safety=True,
        include_assume=True,
        include_cover=False,
        top_only=True,
        rtl_files_override=[stress_sv],
        mutated_files={"DitDahA1StressGen.sv": mutated},
        clock_signal="clock_clock",
        reset_signal="reset_reset",
    )
    return results


def main() -> int:
    default_work = Path(tempfile.gettempdir()) / "ditdah-stress-sby"
    parser = argparse.ArgumentParser(description="Run open-source SBY (yosys-slang) auxiliary formal check for DitDahA1StressGen.")
    parser.add_argument("--work-dir", type=Path, default=default_work)
    parser.add_argument("--rtl-dir", type=Path, default=None, help="Pre-elaborated sv/ directory with formal/ layers")
    parser.add_argument("--bmc-depth", type=int, default=24)
    parser.add_argument("--cover-depth", type=int, default=68)
    args = parser.parse_args()

    res = run_stressgen_sby(args.work_dir.resolve(), args.rtl_dir, args.bmc_depth, args.cover_depth)
    report_path = args.work_dir.resolve() / "sby_stressgen_report.json"
    report_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print(f"PASS SBY auxiliary checks -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
