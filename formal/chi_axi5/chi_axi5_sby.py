#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source SBY (yosys-slang) unbounded formal verification for CHI-E SN-F AXI5 L1 bridge."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_link"))
sys.path.insert(0, str(REPO_ROOT / "test"))
from chi_link_sby import elaborate_zaozi_unit, verilator_lint_rtl  # noqa: E402
from formal_slang import run_slang_sby_parallel  # noqa: E402


DEFAULT_SNF_AXI5_PARAM: dict = {
    "chi": {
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
    "axiAddressBits": 48,
    "axiDataBits": 128,
    "axiIdBits": 4,
    "axiRegionBits": 4,
    "slots": 4,
    "nodeId": 32,
    "enableEarlyWriteAck": False,
    "enableAxi5": True,
    "enableAxi5Atomic": True,
    "enableAxi5Wakeup": True,
    "enableAxi5Poison": True,
    "enableFormalLayers": True,
}


def pure_rtl_param(param: dict) -> dict:
    """Return a copy of param with all formal layers disabled for pure-RTL elaboration."""
    out = dict(param)
    out["chi"] = dict(param["chi"], enableFormalLayers=False)
    out["enableFormalLayers"] = False
    return out


def _formal_extras(sv_dir: Path, top: str) -> tuple[list[Path], list[str]]:
    parent_mod = sv_dir / "formal" / f"{top}_Formal.sv"
    if parent_mod.is_file():
        return [parent_mod], ["--single-unit"]
    return [], []


def mutate_bad_awatop(sv_text: str) -> str:
    """Corrupt slot AWATOP register updates to reserved encoding 6'h3f so snf_axi5_atomic_awatop_legal catches it."""
    pat = re.compile(r"(sAwAtop(?:_\d+)?\s*<=\s*)((?!6'h0)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate sAwAtop register assignment for mutation"
    return pat.sub(r"\g<1>6'h3f\g<3>", sv_text)


def mutate_bad_atomic_burst(sv_text: str) -> str:
    """Corrupt atomic AWBURST register updates to FIXED (2'h0) so snf_axi5_atomic_{stldsw,cmp}_rules catches it."""
    pat = re.compile(r"(sAtomicAwBurst(?:_\d+)?\s*<=\s*)((?!2'h1)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate sAtomicAwBurst register assignment for mutation"
    return pat.sub(r"\g<1>2'h0\g<3>", sv_text)


def mutate_narrow_wrap_multibeat(sv_text: str) -> str:
    """Force AWLEN=1 on upper-half AtomicCompare WRAP so snf_axi5_atomic_cmp_narrow_singlebeat catches it."""
    pat = re.compile(r"(sAtomicAwLen(?:_\d+)?\s*<=\s*)(atAwLen)(;)")
    assert pat.search(sv_text), "Could not locate sAtomicAwLen register assignment for mutation"
    return pat.sub(r"\g<1>(atAwBurst == 2'h2 ? 8'h1 : atAwLen)\g<3>", sv_text)


def mutate_awakeup_low(sv_text: str) -> str:
    """Force awakeupPrevReg high prematurely so snf_axi5_awakeup_rise_prewake catches it."""
    pat = re.compile(r"(awakeupPrevReg\s*<=\s*)((?!1'h0)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate awakeupPrevReg assignment for mutation"
    return pat.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)


def mutate_atomic_wstrb_zero(sv_text: str) -> str:
    """Zero out the RTL axi5_w_bits_strb driver so snf_axi5_atomic_wstrb_exact catches it."""
    m = re.search(r"assign\s+axi5_w_bits_strb\s*=\s*(\w+)\s*;", sv_text)
    assert m, "Could not locate assign axi5_w_bits_strb RTL driver"
    drv = m.group(1)
    pat = re.compile(rf"(wire\s+\[15:0\]\s+{re.escape(drv)}\s*=\s*)([^;]+)(;)")
    assert pat.search(sv_text), f"Could not locate RTL driver declaration for {drv}"
    return pat.sub(r"\g<1>16'h0\g<3>", sv_text, count=1)


def mutate_drop_rpoison(sv_text: str) -> str:
    """Drop RPOISON -> ErrDERR mapping in RTL txDatFlitReg driver so snf_axi5_rpoison_propagates_derr catches it."""
    pat = re.compile(r"(\{\s*dCurPoisonErr(?:_\w+)?\s*,\s*1'h0\s*\})")
    assert pat.search(sv_text), "Could not locate RTL dRespErr poison driver in txDatFlitReg"
    return pat.sub("2'h0", sv_text, count=1)


def run_chi_axi5_sby(
    work_dir: Path,
    prove_depth: int = 12,
    cover_depth: int = 32,
    max_workers: int = 4,
) -> dict:
    """Elaborate SN-F AXI5 L1 bridge (128b & 64b), Verilator-lint, and run SBY prove/cover/neg tasks."""
    work_dir = work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)
    formal_root = work_dir / "formal_elab"

    snf128_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiSnfAxiBridge",
        param_dict=DEFAULT_SNF_AXI5_PARAM,
        out_dir=formal_root / "snf_axi5_128",
        formal_layers=True,
    )
    snf64_param = dict(DEFAULT_SNF_AXI5_PARAM, axiDataBits=64)
    snf64_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiSnfAxiBridge",
        param_dict=snf64_param,
        out_dir=formal_root / "snf_axi5_64",
        formal_layers=True,
    )

    verilator_lint_rtl(snf128_dir, "DitDahA1ChiSnfAxiBridge", allow_unused_signal=True)
    verilator_lint_rtl(snf64_dir, "DitDahA1ChiSnfAxiBridge", allow_unused_signal=True)

    sv128_text = (snf128_dir / "DitDahA1ChiSnfAxiBridge.sv").read_text()
    mut_awatop = mutate_bad_awatop(sv128_text)
    mut_burst = mutate_bad_atomic_burst(sv128_text)
    mut_narrow_wrap = mutate_narrow_wrap_multibeat(sv128_text)
    mut_awakeup = mutate_awakeup_low(sv128_text)
    mut_wstrb = mutate_atomic_wstrb_zero(sv128_text)
    mut_rpoison = mutate_drop_rpoison(sv128_text)

    extra128_sv, extra128_flags = _formal_extras(snf128_dir, "DitDahA1ChiSnfAxiBridge")
    extra64_sv, extra64_flags = _formal_extras(snf64_dir, "DitDahA1ChiSnfAxiBridge")

    sby_work = work_dir / "sby"
    tasks = [
        # Unbounded k-induction proofs (128-bit and 64-bit AXI5 L1)
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_128_prove",
            mode="prove",
            depth=prove_depth,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf64_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_64_prove",
            mode="prove",
            depth=prove_depth,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            extra_sv_files=extra64_sv,
            extra_slang_flags=extra64_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        # Non-vacuous reachability covers
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_128_cover",
            mode="cover",
            depth=cover_depth,
            include_safety=False,
            include_assume=True,
            include_cover=True,
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        # Negative mutations (each must fail with counterexample)
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_neg_bad_awatop",
            mode="bmc",
            depth=14,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": mut_awatop},
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_neg_bad_atomic_burst",
            mode="bmc",
            depth=16,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": mut_burst},
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_neg_narrow_wrap_multibeat",
            mode="bmc",
            depth=16,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": mut_narrow_wrap},
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_neg_awakeup_prewake",
            mode="bmc",
            depth=14,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": mut_awakeup},
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_neg_atomic_wstrb_zero",
            mode="bmc",
            depth=16,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": mut_wstrb},
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf128_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_axi5_neg_rpoison_drop",
            mode="bmc",
            depth=16,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": mut_rpoison},
            extra_sv_files=extra128_sv,
            extra_slang_flags=extra128_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
    ]

    results = run_slang_sby_parallel(tasks, max_workers=max_workers)
    return {
        "workDir": str(work_dir),
        "snf128SvDir": str(snf128_dir),
        "snf64SvDir": str(snf64_dir),
        "verilatorLint": "PASS",
        "tasks": results,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run SBY (yosys-slang) formal proofs for CHI-E SN-F AXI5 L1 bridge."
    )
    parser.add_argument("--work-dir", type=Path, default=Path(tempfile.gettempdir()) / "ditdah-chi-axi5")
    parser.add_argument("--prove-depth", type=int, default=12)
    parser.add_argument("--cover-depth", type=int, default=32)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()

    res = run_chi_axi5_sby(
        args.work_dir,
        prove_depth=args.prove_depth,
        cover_depth=args.cover_depth,
        max_workers=args.jobs,
    )
    report_path = args.work_dir.resolve() / "sby_chi_axi5_report.json"
    report_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print(f"PASS CHI-E SN-F AXI5 L1 formal suite -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
