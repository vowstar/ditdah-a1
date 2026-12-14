#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Unit and formal tests for AMBA 5 CHI Issue E link layer and Syntheke ChiLinkProtocol."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_link"))
from chi_link_sby import elaborate_zaozi_unit, run_chi_link_sby, verilator_lint_rtl  # noqa: E402


def _run_chi_main(args: list[str], *, check: bool = True) -> subprocess.CompletedProcess[str]:
    env = dict(
        os.environ,
        DITDAH_A1_SOURCE=str((REPO_ROOT / "ditdah_a1/src").resolve()),
        DITDAH_A1_GENERATOR="DitDahA1ChiLinkMain",
    )
    return subprocess.run(
        ["elaborate-ditdah-a1", *args],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=check,
    )


def _assert_contiguous_layout(fields: list[dict], expected_total: int) -> None:
    cursor = 0
    for f in fields:
        assert f["lsb"] == cursor, f"Field {f['name']} expected lsb={cursor}, got {f['lsb']}"
        assert f["msb"] == cursor + f["width"] - 1
        cursor += f["width"]
    assert cursor == expected_total, f"Total width {cursor} != expected {expected_total}"
    assert fields[0]["name"] == "qos" and fields[0]["lsb"] == 0 and fields[0]["width"] == 4


@pytest.mark.parametrize(
    ("node_id_bits", "addr_bits", "data_bits", "exp_req", "exp_snp", "exp_rsp", "exp_dat", "exp_be_lsb", "exp_data_lsb"),
    [
        (7, 48, 256, 135, 96, 65, 370, 82, 114),
        (7, 44, 128, 131, 92, 65, 221, 77, 93),
        (11, 52, 512, 151, 108, 73, 680, 104, 168),
    ],
)
def test_chi_e_flit_widths_and_field_offsets(
    node_id_bits: int,
    addr_bits: int,
    data_bits: int,
    exp_req: int,
    exp_snp: int,
    exp_rsp: int,
    exp_dat: int,
    exp_be_lsb: int,
    exp_data_lsb: int,
) -> None:
    proc = _run_chi_main([
        "--mode", "flit-widths",
        "--node-id-bits", str(node_id_bits),
        "--addr-bits", str(addr_bits),
        "--data-bits", str(data_bits),
    ])
    meta = json.loads(proc.stdout)
    assert meta["specVersion"] == "CHI_E"
    assert meta["txnIdBits"] == 12
    assert meta["reqFlitBits"] == exp_req
    assert meta["snpFlitBits"] == exp_snp
    assert meta["rspFlitBits"] == exp_rsp
    assert meta["datFlitBits"] == exp_dat
    assert meta["datBeLsb"] == exp_be_lsb
    assert meta["datDataLsb"] == exp_data_lsb

    _assert_contiguous_layout(meta["reqFields"], exp_req)
    _assert_contiguous_layout(meta["snpFields"], exp_snp)
    _assert_contiguous_layout(meta["rspFields"], exp_rsp)
    _assert_contiguous_layout(meta["datFields"], exp_dat)

    dat_by_name = {f["name"]: f for f in meta["datFields"]}
    assert dat_by_name["be"]["lsb"] == exp_be_lsb
    assert dat_by_name["data"]["lsb"] == exp_data_lsb


def test_chi_e_flit_codec_roundtrip_and_lint(tmp_path: Path) -> None:
    sv_dir = elaborate_zaozi_unit(
        generator="DitDahA1ChiFlitCodecCheck",
        param_dict={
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
        out_dir=tmp_path / "codec",
        formal_layers=False,
    )
    verilator_lint_rtl(sv_dir, "DitDahA1ChiFlitCodecCheck")
    sv_text = (sv_dir / "DitDahA1ChiFlitCodecCheck.sv").read_text()
    assert re.search(r"\[134:0\]\s+reqIn", sv_text), "REQ flit port width must be 135 bits"
    assert re.search(r"\[95:0\]\s+snpIn", sv_text), "SNP flit port width must be 96 bits"
    assert re.search(r"\[64:0\]\s+rspIn", sv_text), "RSP flit port width must be 65 bits"
    assert re.search(r"\[369:0\]\s+datIn", sv_text), "DAT flit port width must be 370 bits"


def test_syntheke_chi_link_positive_elaboration_and_lint(tmp_path: Path) -> None:
    out_dir = tmp_path / "syntheke-chi-2node"
    _run_chi_main([
        "--mode", "elaborate",
        "--stages", "2",
        "--lcredit", "6",
        "--output", str(out_dir),
    ])

    spec = json.loads((out_dir / "syntheke_spec.json").read_text())
    assert spec["topModule"] == "DitDahA1ChiLinkHarness"
    assert spec["pipelineStages"] == 2
    assert spec["lCreditDepth"] == 6

    mlir_root = out_dir / "mlirbc"
    units = json.loads((mlir_root / "metadata.json").read_text())
    mlir_files: list[str] = []
    seen: set[Path] = set()
    for unit in units:
        circuit = unit["circuit"]
        for fname in unit["files"]:
            fpath = (mlir_root / circuit / fname).resolve()
            if fpath not in seen:
                seen.add(fpath)
                mlir_files.append(str(fpath))

    top_circuit = units[-1]["circuit"]
    linked = out_dir / f"{top_circuit}.linked.mlirbc"
    subprocess.run(
        ["firld", *mlir_files, "--base-circuit", top_circuit, "--no-mangle", "--emit-bytecode", "-o", str(linked)],
        check=True,
    )

    sv_dir = out_dir / "sv"
    if sv_dir.exists():
        shutil.rmtree(sv_dir)
    sv_dir.mkdir(parents=True)
    subprocess.run(
        [
            "firtool",
            str(linked),
            "--split-verilog",
            "-disable-all-randomization",
            "--lowering-options=noAlwaysComb,disallowLocalVariables,locationInfoStyle=none",
            "-o", str(sv_dir),
        ],
        check=True,
    )

    sv_files = sorted(p.name for p in sv_dir.glob("*.sv"))
    assert "DitDahA1ChiLinkHarness.sv" in sv_files
    assert "DitDahA1ChiLinkBundleSlice.sv" in sv_files
    assert any(f.startswith("DitDahA1ChiLinkSlice_w") for f in sv_files)
    assert "DitDahA1ChiLinkFsm.sv" in sv_files
    (sv_dir / "filelist.f").write_text("\n".join(sv_files) + "\n")
    verilator_lint_rtl(sv_dir, "DitDahA1ChiLinkHarness")


@pytest.mark.parametrize(
    ("neg_case", "expected_snippet"),
    [
        ("data-bits-mismatch", "dataBits mismatch"),
        ("addr-bits-mismatch", "addrBits mismatch"),
        ("duplicate-node-id", "duplicate CHI nodeId"),
        ("sam-overlap", "overlapping CHI SAM ranges"),
        ("lcredit-mismatch", "lCreditDepth mismatch"),
        ("lcredit-zero", "lCreditDepth"),
        ("clock-domain-mismatch", "clock domain mismatch"),
    ],
)
def test_syntheke_chi_link_negative_controls(tmp_path: Path, neg_case: str, expected_snippet: str) -> None:
    proc = _run_chi_main(
        [
            "--mode", "negotiate",
            "--negative-test", neg_case,
            "--output", str(tmp_path / neg_case),
        ],
        check=False,
    )
    combined = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode != 0, f"Negative control {neg_case} unexpectedly succeeded:\n{combined}"
    assert expected_snippet in combined, f"Expected '{expected_snippet}' in error for {neg_case}, got:\n{combined}"


def test_chi_link_sby_formal_and_negative_mutants(tmp_path: Path) -> None:
    res = run_chi_link_sby(tmp_path / "sby-run", prove_depth=12, cover_depth=28)
    assert res["verilatorLint"] == "PASS"
    by_tag = {t["tag"]: t for t in res["tasks"]}
    for tag in ("chi_fsm_prove", "chi_slice_s1_prove", "chi_slice_s2_prove", "chi_slice_s0_prove"):
        assert by_tag[tag]["status"] == "PASS"
        assert by_tag[tag]["solver_status"] == "PASS"
    for tag in ("chi_fsm_cover", "chi_slice_s1_cover", "chi_slice_s2_cover"):
        assert by_tag[tag]["status"] == "PASS"
        assert by_tag[tag]["solver_status"] == "PASS"
    for tag in ("chi_slice_neg_lcredit_underflow", "chi_fsm_neg_lcrdv_outside_run"):
        assert by_tag[tag]["status"] == "CAUGHT"
        assert by_tag[tag]["solver_status"] == "FAIL"
