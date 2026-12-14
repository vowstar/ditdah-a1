#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Open-source SBY (yosys-slang) unbounded formal verification for CHI-E HN-F and ICN."""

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


def elaborate_chi_unit(
    *,
    generator: str,
    param_dict: dict,
    out_dir: Path,
    formal_layers: bool = True,
    source_dir: Path | None = None,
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

    src = (source_dir or (REPO_ROOT / "ditdah_a1/src")).resolve()
    env = dict(
        os.environ,
        DITDAH_A1_SOURCE=str(src),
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


def verilator_lint_rtl(sv_dir: Path, top: str) -> None:
    """Run Verilator --lint-only -Wall strictly on pure RTL (excluding formal/ layers)."""
    filelist = [line.strip() for line in (sv_dir / "filelist.f").read_text().splitlines() if line.strip()]
    sv_paths = [str(sv_dir / name) for name in filelist]
    subprocess.run(["verilator", "--lint-only", "-Wall", "--top-module", top, *sv_paths], check=True)


def mutate_hnf_dir_owner_without_sharer(sv_text: str) -> str:
    """Force dirHasOwner high on non-reset branch so hnf_dir_owner_in_sharers_0 catches it."""
    pat = re.compile(r"(dirHasOwner\s*<=\s*)((?!1'h0)[^;]+)(;)")
    assert pat.search(sv_text), "Could not locate dirHasOwner register assignment for negative mutation"
    return pat.sub(r"\g<1>1'h1\g<3>", sv_text, count=1)


def mutate_icn_drop_dat_flit(sv_text: str) -> str:
    """Corrupt tgtId bit[4] on rnf0 DAT flit so icn_route_rnf_dat_tgt_0 catches it."""
    pat = re.compile(r"(wire\s+\[(\d+):0\]\s+rnfDatEnqFlit\s*=\s*)([^;]+)(;)")
    m = pat.search(sv_text)
    assert m is not None, "Could not locate rnfDatEnqFlit assignment for negative mutation"
    width = int(m.group(2)) + 1
    return pat.sub(rf"\g<1>(\g<3>) ^ {width}'h10\g<4>", sv_text, count=1)


def run_chi_hnf_icn_sby(
    work_dir: Path,
    prove_depth: int = 10,
    cover_depth: int = 24,
    source_dir: Path | None = None,
) -> dict:
    """Elaborate, Verilator-lint, and run SBY prove/cover/negative-mutation tasks."""
    work_dir = work_dir.resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    chi_formal = {
        "nodeIdBits": 7,
        "txnIdBits": 12,
        "addrBits": 48,
        "dataBits": 128,
        "lCreditDepth": 2,
        "pipelineStages": 1,
        "enableDct": True,
        "enableDmt": True,
        "enableFormalLayers": False,
    }

    hnf_sv_dir = elaborate_chi_unit(
        generator="DitDahA1ChiHnf",
        param_dict={
            "chi": chi_formal,
            "hnfNodeId": 16,
            "snfNodeId": 32,
            "rnfNodeIds": [0, 1],
            "rniNodeIds": [8],
            "pocEntries": 2,
            "dirEntries": 4,
            "enableFormalLayers": True,
        },
        out_dir=work_dir / "hnf",
        formal_layers=True,
        source_dir=source_dir,
    )
    xbar_sv_dir = elaborate_chi_unit(
        generator="DitDahA1ChiIcn",
        param_dict={
            "chi": chi_formal,
            "topology": "Crossbar",
            "rnfNodeIds": [0, 1],
            "rniNodeIds": [8],
            "hnfNodeIds": [16],
            "snfNodeIds": [32],
            "samRanges": [{"name": "dram0", "base": "0x80000000", "size": "0x80000000"}],
            "samHnfIndex": [0],
            "enableFormalLayers": True,
        },
        out_dir=work_dir / "icn_xbar",
        formal_layers=True,
        source_dir=source_dir,
    )
    ring_sv_dir = elaborate_chi_unit(
        generator="DitDahA1ChiIcn",
        param_dict={
            "chi": chi_formal,
            "topology": "Ring",
            "rnfNodeIds": [0, 1],
            "rniNodeIds": [],
            "hnfNodeIds": [16],
            "snfNodeIds": [32],
            "samRanges": [{"name": "dram0", "base": "0x80000000", "size": "0x80000000"}],
            "samHnfIndex": [0],
            "enableFormalLayers": True,
        },
        out_dir=work_dir / "icn_ring",
        formal_layers=True,
        source_dir=source_dir,
    )

    verilator_lint_rtl(hnf_sv_dir, "DitDahA1ChiHnf")
    verilator_lint_rtl(xbar_sv_dir, "DitDahA1ChiIcn")
    verilator_lint_rtl(ring_sv_dir, "DitDahA1ChiIcn")

    hnf_mut = mutate_hnf_dir_owner_without_sharer((hnf_sv_dir / "DitDahA1ChiHnf.sv").read_text())
    xbar_mut = mutate_icn_drop_dat_flit((xbar_sv_dir / "DitDahA1ChiIcn.sv").read_text())

    def _formal_extras(sv_dir: Path, top: str) -> tuple[list[Path], list[str]]:
        parent_mod = sv_dir / "formal" / f"{top}_Formal.sv"
        if parent_mod.is_file():
            return [parent_mod], ["--single-unit"]
        return [], []

    hnf_extra_sv, hnf_extra_flags = _formal_extras(hnf_sv_dir, "DitDahA1ChiHnf")
    xbar_extra_sv, xbar_extra_flags = _formal_extras(xbar_sv_dir, "DitDahA1ChiIcn")
    ring_extra_sv, ring_extra_flags = _formal_extras(ring_sv_dir, "DitDahA1ChiIcn")

    sby_work = work_dir / "sby"
    tasks = [
        # Unbounded k-induction proofs
        dict(
            work_dir=sby_work, rtl_dir=hnf_sv_dir, top="DitDahA1ChiHnf",
            tag="chi_hnf_prove", mode="prove", depth=prove_depth,
            include_safety=True, include_assume=True, include_cover=False,
            extra_sv_files=hnf_extra_sv, extra_slang_flags=hnf_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=xbar_sv_dir, top="DitDahA1ChiIcn",
            tag="chi_icn_xbar_prove", mode="prove", depth=prove_depth,
            include_safety=True, include_assume=True, include_cover=False,
            extra_sv_files=xbar_extra_sv, extra_slang_flags=xbar_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=ring_sv_dir, top="DitDahA1ChiIcn",
            tag="chi_icn_ring_prove", mode="prove", depth=prove_depth,
            include_safety=True, include_assume=True, include_cover=False,
            extra_sv_files=ring_extra_sv, extra_slang_flags=ring_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        # Non-vacuous reachability covers
        dict(
            work_dir=sby_work, rtl_dir=hnf_sv_dir, top="DitDahA1ChiHnf",
            tag="chi_hnf_cover", mode="cover", depth=cover_depth,
            include_safety=False, include_assume=True, include_cover=True,
            extra_sv_files=hnf_extra_sv, extra_slang_flags=hnf_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=xbar_sv_dir, top="DitDahA1ChiIcn",
            tag="chi_icn_xbar_cover", mode="cover", depth=cover_depth,
            include_safety=False, include_assume=True, include_cover=True,
            extra_sv_files=xbar_extra_sv, extra_slang_flags=xbar_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        dict(
            work_dir=sby_work, rtl_dir=ring_sv_dir, top="DitDahA1ChiIcn",
            tag="chi_icn_ring_cover", mode="cover", depth=cover_depth + 6,
            include_safety=False, include_assume=True, include_cover=True,
            extra_sv_files=ring_extra_sv, extra_slang_flags=ring_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=True,
        ),
        # Negative mutants (must FAIL with counterexample)
        dict(
            work_dir=sby_work, rtl_dir=hnf_sv_dir, top="DitDahA1ChiHnf",
            tag="chi_hnf_neg_dir_owner_without_sharer", mode="bmc", depth=8,
            include_safety=True, include_assume=True, include_cover=False,
            mutated_files={"DitDahA1ChiHnf.sv": hnf_mut},
            extra_sv_files=hnf_extra_sv, extra_slang_flags=hnf_extra_flags,
            clock_signal="clock_clock", reset_signal="reset_reset", expect_pass=False,
        ),
        dict(
            work_dir=sby_work, rtl_dir=xbar_sv_dir, top="DitDahA1ChiIcn",
            tag="chi_icn_xbar_neg_dat_drop", mode="bmc", depth=8,
            include_safety=True, include_assume=True, include_cover=False,
            mutated_files={"DitDahA1ChiIcn.sv": xbar_mut},
            extra_sv_files=xbar_extra_sv, extra_slang_flags=xbar_extra_flags,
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
    default_work = Path(tempfile.gettempdir()) / "ditdah-chi-hnf-icn-sby"
    parser = argparse.ArgumentParser(description="Run SBY (yosys-slang) formal proofs for CHI-E HN-F and ICN.")
    parser.add_argument("--work-dir", type=Path, default=default_work)
    parser.add_argument("--prove-depth", type=int, default=10)
    parser.add_argument("--cover-depth", type=int, default=24)
    parser.add_argument("--source-dir", type=Path, default=None)
    args = parser.parse_args()

    res = run_chi_hnf_icn_sby(
        args.work_dir,
        prove_depth=args.prove_depth,
        cover_depth=args.cover_depth,
        source_dir=args.source_dir,
    )
    report_path = args.work_dir.resolve() / "sby_chi_hnf_icn_report.json"
    report_path.write_text(json.dumps(res, indent=2) + "\n")
    print(json.dumps(res, indent=2))
    print(f"PASS CHI-E HN-F & ICN formal suite -> {report_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
