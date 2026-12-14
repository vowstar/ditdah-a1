#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source SBY (yosys-slang) unbounded formal verification for CHI-E RN-I DMA & SN-F AXI4 bridges."""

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


DEFAULT_RNI_PARAM: dict = {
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
    "maxOutstanding": 4,
    "srcNodeId": 8,
    "homeNodeId": 2,
    "homeNodeCount": 1,
    "homeNodeInterleaveBit": 8,
    "baseTxnId": 0,
    "memoryRegions": [
        {
            "base": "2147483648",
            "size": "1073741824",
            "readable": True,
            "writable": True,
            "executable": True,
            "device": False,
            "atomic": False,
            "dataCacheable": True,
        },
        {
            "base": "1073741824",
            "size": "268435456",
            "readable": True,
            "writable": True,
            "executable": False,
            "device": True,
            "atomic": False,
            "dataCacheable": False,
        },
    ],
    "enableFormalLayers": True,
}

DEFAULT_SNF_PARAM: dict = {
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
    "nodeId": 16,
    "enableEarlyWriteAck": False,
    "enableFormalLayers": True,
}


def mutate_rni_flit_outside_run(sv_text: str) -> str:
    """Force txReqFlitVReg high outside RUN so rni_no_flit_outside_run catches it."""
    pat = re.compile(r"(txReqFlitVReg\s*<=\s*)((?!1'h0)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate txReqFlitVReg assignment for RN-I mutation"
    return pat.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)


def mutate_rni_bad_dbid(sv_text: str) -> str:
    """Corrupt TxnID/DBID bit 0 (flit bit 18) on outgoing NonCopyBackWrData."""
    pat = re.compile(r"(wire\s+\[369:0\]\s+outDat\s*=\s*)(txDatFlitReg)(;)")
    assert pat.search(sv_text), "Could not locate outDat wire for RN-I DBID mutation"
    return pat.sub(r"\g<1>txDatFlitReg ^ 370'h40000\g<3>", sv_text, count=1)


def mutate_snf_dmt_wrong_tgt(sv_text: str) -> str:
    """Corrupt TgtID bit 0 (flit bit 4) on outgoing True DMT CompData."""
    pat = re.compile(r"(wire\s+\[369:0\]\s+outDat\s*=\s*)(txDatFlitReg)(;)")
    assert pat.search(sv_text), "Could not locate outDat wire for SN-F DMT mutation"
    return pat.sub(r"\g<1>txDatFlitReg ^ 370'h10\g<3>", sv_text, count=1)


def mutate_snf_rsp_outside_run(sv_text: str) -> str:
    """Force txRspFlitVReg high outside RUN so snf_no_flit_outside_run catches it."""
    pat = re.compile(r"(txRspFlitVReg\s*<=\s*)((?!1'h0)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate txRspFlitVReg assignment for SN-F mutation"
    return pat.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)


def _formal_extras(sv_dir: Path, top: str) -> tuple[list[Path], list[str]]:
    parent_mod = sv_dir / "formal" / f"{top}_Formal.sv"
    if parent_mod.is_file():
        return [parent_mod], ["--single-unit"]
    return [], []


def pure_rtl_param(param: dict) -> dict:
    """Return a copy of param with all formal layers disabled for pure-RTL elaboration."""
    out = dict(param)
    out["chi"] = dict(param["chi"], enableFormalLayers=False)
    out["enableFormalLayers"] = False
    return out


def run_chi_rni_snf_sby(
    work_dir: Path,
    prove_depth: int = 12,
    cover_depth: int = 28,
    max_workers: int = 4,
) -> dict:
    """Elaborate RN-I + SN-F, lint pure RTL with Verilator, and run SBY prove/cover/neg tasks."""
    work_dir = work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)
    formal_root = work_dir / "formal_elab"

    rni_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiRniDmaBridge",
        param_dict=DEFAULT_RNI_PARAM,
        out_dir=formal_root / "rni_default",
        formal_layers=True,
    )
    snf_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiSnfAxiBridge",
        param_dict=DEFAULT_SNF_PARAM,
        out_dir=formal_root / "snf_default",
        formal_layers=True,
    )
    snf_ewa_param = dict(DEFAULT_SNF_PARAM, enableEarlyWriteAck=True)
    snf_ewa_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiSnfAxiBridge",
        param_dict=snf_ewa_param,
        out_dir=formal_root / "snf_ewa",
        formal_layers=True,
    )

    # Verilator --lint-only -Wall on pure RTL (excluding formal/ layers; unused protocol input fields allowed)
    verilator_lint_rtl(rni_dir, "DitDahA1ChiRniDmaBridge", allow_unused_signal=True)
    verilator_lint_rtl(snf_dir, "DitDahA1ChiSnfAxiBridge", allow_unused_signal=True)
    verilator_lint_rtl(snf_ewa_dir, "DitDahA1ChiSnfAxiBridge", allow_unused_signal=True)

    rni_sv_text = (rni_dir / "DitDahA1ChiRniDmaBridge.sv").read_text()
    snf_sv_text = (snf_dir / "DitDahA1ChiSnfAxiBridge.sv").read_text()

    rni_mut_flit = mutate_rni_flit_outside_run(rni_sv_text)
    rni_mut_dbid = mutate_rni_bad_dbid(rni_sv_text)
    snf_mut_dmt = mutate_snf_dmt_wrong_tgt(snf_sv_text)
    snf_mut_rsp = mutate_snf_rsp_outside_run(snf_sv_text)

    rni_extra_sv, rni_extra_flags = _formal_extras(rni_dir, "DitDahA1ChiRniDmaBridge")
    snf_extra_sv, snf_extra_flags = _formal_extras(snf_dir, "DitDahA1ChiSnfAxiBridge")
    snf_ewa_extra_sv, snf_ewa_extra_flags = _formal_extras(snf_ewa_dir, "DitDahA1ChiSnfAxiBridge")

    sby_work = work_dir / "sby"
    tasks = [
        # Unbounded k-induction proofs
        dict(
            work_dir=sby_work,
            rtl_dir=rni_dir,
            top="DitDahA1ChiRniDmaBridge",
            tag="rni_prove",
            mode="prove",
            depth=prove_depth,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            extra_sv_files=rni_extra_sv,
            extra_slang_flags=rni_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_split_prove",
            mode="prove",
            depth=prove_depth,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            extra_sv_files=snf_extra_sv,
            extra_slang_flags=snf_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf_ewa_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_ewa_prove",
            mode="prove",
            depth=prove_depth,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            extra_sv_files=snf_ewa_extra_sv,
            extra_slang_flags=snf_ewa_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        # Non-vacuous reachability covers
        dict(
            work_dir=sby_work,
            rtl_dir=rni_dir,
            top="DitDahA1ChiRniDmaBridge",
            tag="rni_cover",
            mode="cover",
            depth=cover_depth,
            include_safety=False,
            include_assume=True,
            include_cover=True,
            extra_sv_files=rni_extra_sv,
            extra_slang_flags=rni_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_split_cover",
            mode="cover",
            depth=cover_depth,
            include_safety=False,
            include_assume=True,
            include_cover=True,
            extra_sv_files=snf_extra_sv,
            extra_slang_flags=snf_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=True,
        ),
        # Negative mutations (must fail with counterexample)
        dict(
            work_dir=sby_work,
            rtl_dir=rni_dir,
            top="DitDahA1ChiRniDmaBridge",
            tag="rni_neg_flit_outside_run",
            mode="bmc",
            depth=8,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiRniDmaBridge.sv": rni_mut_flit},
            extra_sv_files=rni_extra_sv,
            extra_slang_flags=rni_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=rni_dir,
            top="DitDahA1ChiRniDmaBridge",
            tag="rni_neg_bad_dbid",
            mode="bmc",
            depth=14,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiRniDmaBridge.sv": rni_mut_dbid},
            extra_sv_files=rni_extra_sv,
            extra_slang_flags=rni_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_neg_dmt_wrong_tgt",
            mode="bmc",
            depth=14,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": snf_mut_dmt},
            extra_sv_files=snf_extra_sv,
            extra_slang_flags=snf_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
        dict(
            work_dir=sby_work,
            rtl_dir=snf_dir,
            top="DitDahA1ChiSnfAxiBridge",
            tag="snf_neg_rsp_outside_run",
            mode="bmc",
            depth=8,
            include_safety=True,
            include_assume=True,
            include_cover=False,
            mutated_files={"DitDahA1ChiSnfAxiBridge.sv": snf_mut_rsp},
            extra_sv_files=snf_extra_sv,
            extra_slang_flags=snf_extra_flags,
            clock_signal="clock_clock",
            reset_signal="reset_reset",
            expect_pass=False,
        ),
    ]

    results = run_slang_sby_parallel(tasks, max_workers=max_workers)
    return {
        "workDir": str(work_dir),
        "rniSvDir": str(rni_dir),
        "snfSvDir": str(snf_dir),
        "snfEwaSvDir": str(snf_ewa_dir),
        "verilatorLint": "PASS",
        "tasks": results,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run SBY (yosys-slang) formal proofs for CHI-E RN-I DMA & SN-F AXI4 bridges."
    )
    parser.add_argument("--work-dir", type=Path, default=Path(tempfile.gettempdir()) / "ditdah-chi-rni-snf")
    parser.add_argument("--prove-depth", type=int, default=12)
    parser.add_argument("--cover-depth", type=int, default=28)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()

    res = run_chi_rni_snf_sby(
        args.work_dir,
        prove_depth=args.prove_depth,
        cover_depth=args.cover_depth,
        max_workers=args.jobs,
    )
    report_path = args.work_dir.resolve() / "sby_chi_rni_snf_report.json"
    report_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print(f"PASS CHI-E RN-I & SN-F formal suite -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
