#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Unit, Syntheke, SBY formal, and Verilator multi-node DCT/DMT tests for CHI-E HN-F and ICN."""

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
sys.path.insert(0, str(REPO_ROOT / "formal" / "chi_hnf_icn"))
from chi_hnf_icn_sby import elaborate_chi_unit, run_chi_hnf_icn_sby, verilator_lint_rtl  # noqa: E402


def _source_dir() -> Path:
    override = os.environ.get("DITDAH_CHI_SOURCE_OVERRIDE")
    if override:
        return Path(override).resolve()
    return (REPO_ROOT / "ditdah_a1/src").resolve()


def _run_icn_main(args: list[str], *, check: bool = True) -> subprocess.CompletedProcess[str]:
    env = dict(
        os.environ,
        DITDAH_A1_SOURCE=str(_source_dir()),
        DITDAH_A1_GENERATOR="DitDahA1ChiIcnMain",
    )
    return subprocess.run(
        ["elaborate-ditdah-a1", *args],
        cwd=REPO_ROOT,
        env=env,
        capture_output=True,
        text=True,
        check=check,
    )


def _link_and_emit_syntheke(out_dir: Path) -> tuple[Path, str]:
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
    (sv_dir / "filelist.f").write_text("\n".join(sv_files) + "\n")
    return sv_dir, top_circuit


def test_chi_hnf_and_icn_elaboration_and_lint(tmp_path: Path) -> None:
    chi_256 = {
        "nodeIdBits": 7,
        "txnIdBits": 12,
        "addrBits": 48,
        "dataBits": 256,
        "lCreditDepth": 4,
        "pipelineStages": 1,
        "enableDct": True,
        "enableDmt": True,
        "enableFormalLayers": False,
    }
    hnf_sv = elaborate_chi_unit(
        generator="DitDahA1ChiHnf",
        param_dict={
            "chi": chi_256,
            "hnfNodeId": 16,
            "snfNodeId": 32,
            "rnfNodeIds": [0, 1],
            "rniNodeIds": [8],
            "pocEntries": 4,
            "dirEntries": 16,
            "enableFormalLayers": True,
        },
        out_dir=tmp_path / "hnf",
        formal_layers=True,
        source_dir=_source_dir(),
    )
    verilator_lint_rtl(hnf_sv, "DitDahA1ChiHnf")
    hnf_text = (hnf_sv / "DitDahA1ChiHnf.sv").read_text()
    assert re.search(r"\[134:0\]\s+icn_txReq_flit", hnf_text)
    assert re.search(r"\[95:0\]\s+icn_rxSnp_flit", hnf_text)
    assert re.search(r"\[64:0\]\s+icn_rxRsp_flit", hnf_text)
    assert re.search(r"\[369:0\]\s+icn_rxDat_flit", hnf_text)
    assert (hnf_sv / "formal" / "safety.f").is_file()

    for topo in ("Crossbar", "Ring"):
        icn_sv = elaborate_chi_unit(
            generator="DitDahA1ChiIcn",
            param_dict={
                "chi": chi_256,
                "topology": topo,
                "rnfNodeIds": [0, 1],
                "rniNodeIds": [8],
                "hnfNodeIds": [16],
                "snfNodeIds": [32],
                "samRanges": [{"name": "dram0", "base": "0x80000000", "size": "0x80000000"}],
                "samHnfIndex": [0],
                "enableFormalLayers": True,
            },
            out_dir=tmp_path / f"icn_{topo.lower()}",
            formal_layers=True,
            source_dir=_source_dir(),
        )
        verilator_lint_rtl(icn_sv, "DitDahA1ChiIcn")
        assert (icn_sv / "formal" / "safety.f").is_file()


@pytest.mark.parametrize("topology", ["Crossbar", "Ring"])
def test_syntheke_chi_system_positive_elaboration_and_lint(tmp_path: Path, topology: str) -> None:
    out_dir = tmp_path / f"syntheke_{topology.lower()}"
    _run_icn_main([
        "--mode", "elaborate",
        "--topology", topology,
        "--stages", "1",
        "--lcredit", "4",
        "--output", str(out_dir),
    ])
    spec = json.loads((out_dir / "syntheke_spec.json").read_text())
    assert spec["topModule"] == f"DitDahA1ChiSystem_{topology}"
    assert spec["topology"] == topology
    sv_dir, top = _link_and_emit_syntheke(out_dir)
    sv_files = {p.name for p in sv_dir.glob("*.sv")}
    assert f"DitDahA1ChiSystem_{topology}.sv" in sv_files
    assert "DitDahA1ChiIcn.sv" in sv_files
    assert "DitDahA1ChiHnf.sv" in sv_files
    assert "DitDahA1ChiLinkFsm.sv" in sv_files
    assert any(f.startswith("DitDahA1ChiLinkSlice_w") for f in sv_files)
    verilator_lint_rtl(sv_dir, top)


@pytest.mark.parametrize(
    ("neg_case", "expected_snippet"),
    [
        ("duplicate-node-id", "duplicate CHI nodeId"),
        ("sam-overlap", "overlapping CHI SAM ranges"),
        ("data-bits-mismatch", "dataBits mismatch"),
        ("lcredit-mismatch", "lCreditDepth mismatch"),
        ("clock-domain-mismatch", "clock domain mismatch"),
    ],
)
def test_syntheke_chi_system_negative_controls(tmp_path: Path, neg_case: str, expected_snippet: str) -> None:
    proc = _run_icn_main(
        [
            "--mode", "negotiate",
            "--negative-test", neg_case,
            "--output", str(tmp_path / neg_case),
        ],
        check=False,
    )
    combined = f"{proc.stdout}\n{proc.stderr}"
    assert proc.returncode != 0, f"Negative control {neg_case} unexpectedly succeeded:\n{combined}"
    assert expected_snippet in combined, f"Expected '{expected_snippet}' for {neg_case}, got:\n{combined}"


def test_chi_hnf_icn_sby_formal_and_negative_mutants(tmp_path: Path) -> None:
    res = run_chi_hnf_icn_sby(
        tmp_path / "sby-run",
        prove_depth=10,
        cover_depth=24,
        source_dir=_source_dir(),
    )
    assert res["verilatorLint"] == "PASS"
    by_tag = {t["tag"]: t for t in res["tasks"]}
    for tag in ("chi_hnf_prove", "chi_icn_xbar_prove", "chi_icn_ring_prove"):
        assert by_tag[tag]["status"] == "PASS"
        assert by_tag[tag]["solver_status"] == "PASS"
    for tag in ("chi_hnf_cover", "chi_icn_xbar_cover", "chi_icn_ring_cover"):
        assert by_tag[tag]["status"] == "PASS"
        assert by_tag[tag]["solver_status"] == "PASS"
    for tag in ("chi_hnf_neg_dir_owner_without_sharer", "chi_icn_xbar_neg_dat_drop"):
        assert by_tag[tag]["status"] == "CAUGHT"
        assert by_tag[tag]["solver_status"] == "FAIL"


# -----------------------------------------------------------------------------
# Cycle-Accurate Multi-Node CHI-E Verilator Benchmark (2xRN-F + 1xRN-I + HN-F + SN-F)
# -----------------------------------------------------------------------------

CHI_SIM_TOP_SV = """\
// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module chi_sim_top(
  input          clock,
  input          reset,
  // RN-F 0 (NodeID 0)
  input          rnf0_txSActive,
  output         rnf0_rxSActive,
  input          rnf0_txLinkActiveReq,
  output         rnf0_txLinkActiveAck,
  output         rnf0_rxLinkActiveReq,
  input          rnf0_rxLinkActiveAck,
  input          rnf0_txReq_flitPend,
  input          rnf0_txReq_flitV,
  input  [134:0] rnf0_txReq_flit,
  output         rnf0_txReq_lcrdv,
  input          rnf0_txRsp_flitPend,
  input          rnf0_txRsp_flitV,
  input  [64:0]  rnf0_txRsp_flit,
  output         rnf0_txRsp_lcrdv,
  input          rnf0_txDat_flitPend,
  input          rnf0_txDat_flitV,
  input  [369:0] rnf0_txDat_flit,
  output         rnf0_txDat_lcrdv,
  output         rnf0_rxRsp_flitPend,
  output         rnf0_rxRsp_flitV,
  output [64:0]  rnf0_rxRsp_flit,
  input          rnf0_rxRsp_lcrdv,
  output         rnf0_rxDat_flitPend,
  output         rnf0_rxDat_flitV,
  output [369:0] rnf0_rxDat_flit,
  input          rnf0_rxDat_lcrdv,
  output         rnf0_rxSnp_flitPend,
  output         rnf0_rxSnp_flitV,
  output [95:0]  rnf0_rxSnp_flit,
  input          rnf0_rxSnp_lcrdv,
  // RN-F 1 (NodeID 1)
  input          rnf1_txSActive,
  output         rnf1_rxSActive,
  input          rnf1_txLinkActiveReq,
  output         rnf1_txLinkActiveAck,
  output         rnf1_rxLinkActiveReq,
  input          rnf1_rxLinkActiveAck,
  input          rnf1_txReq_flitPend,
  input          rnf1_txReq_flitV,
  input  [134:0] rnf1_txReq_flit,
  output         rnf1_txReq_lcrdv,
  input          rnf1_txRsp_flitPend,
  input          rnf1_txRsp_flitV,
  input  [64:0]  rnf1_txRsp_flit,
  output         rnf1_txRsp_lcrdv,
  input          rnf1_txDat_flitPend,
  input          rnf1_txDat_flitV,
  input  [369:0] rnf1_txDat_flit,
  output         rnf1_txDat_lcrdv,
  output         rnf1_rxRsp_flitPend,
  output         rnf1_rxRsp_flitV,
  output [64:0]  rnf1_rxRsp_flit,
  input          rnf1_rxRsp_lcrdv,
  output         rnf1_rxDat_flitPend,
  output         rnf1_rxDat_flitV,
  output [369:0] rnf1_rxDat_flit,
  input          rnf1_rxDat_lcrdv,
  output         rnf1_rxSnp_flitPend,
  output         rnf1_rxSnp_flitV,
  output [95:0]  rnf1_rxSnp_flit,
  input          rnf1_rxSnp_lcrdv,
  // RN-I 0 (NodeID 8)
  input          rni0_txSActive,
  output         rni0_rxSActive,
  input          rni0_txLinkActiveReq,
  output         rni0_txLinkActiveAck,
  output         rni0_rxLinkActiveReq,
  input          rni0_rxLinkActiveAck,
  input          rni0_txReq_flitPend,
  input          rni0_txReq_flitV,
  input  [134:0] rni0_txReq_flit,
  output         rni0_txReq_lcrdv,
  input          rni0_txRsp_flitPend,
  input          rni0_txRsp_flitV,
  input  [64:0]  rni0_txRsp_flit,
  output         rni0_txRsp_lcrdv,
  input          rni0_txDat_flitPend,
  input          rni0_txDat_flitV,
  input  [369:0] rni0_txDat_flit,
  output         rni0_txDat_lcrdv,
  output         rni0_rxRsp_flitPend,
  output         rni0_rxRsp_flitV,
  output [64:0]  rni0_rxRsp_flit,
  input          rni0_rxRsp_lcrdv,
  output         rni0_rxDat_flitPend,
  output         rni0_rxDat_flitV,
  output [369:0] rni0_rxDat_flit,
  input          rni0_rxDat_lcrdv,
  // SN-F 0 (NodeID 32)
  output         snf0_txSActive,
  input          snf0_rxSActive,
  output         snf0_txLinkActiveReq,
  input          snf0_txLinkActiveAck,
  input          snf0_rxLinkActiveReq,
  output         snf0_rxLinkActiveAck,
  output         snf0_txReq_flitPend,
  output         snf0_txReq_flitV,
  output [134:0] snf0_txReq_flit,
  input          snf0_txReq_lcrdv,
  output         snf0_txRsp_flitPend,
  output         snf0_txRsp_flitV,
  output [64:0]  snf0_txRsp_flit,
  input          snf0_txRsp_lcrdv,
  output         snf0_txDat_flitPend,
  output         snf0_txDat_flitV,
  output [369:0] snf0_txDat_flit,
  input          snf0_txDat_lcrdv,
  input          snf0_rxRsp_flitPend,
  input          snf0_rxRsp_flitV,
  input  [64:0]  snf0_rxRsp_flit,
  output         snf0_rxRsp_lcrdv,
  input          snf0_rxDat_flitPend,
  input          snf0_rxDat_flitV,
  input  [369:0] snf0_rxDat_flit,
  output         snf0_rxDat_lcrdv,
  // Observability probes on HN-F internal DAT/SNP/MEM-REQ ports
  output         obs_hnf_icn_rxDat_flitV,
  output         obs_hnf_icn_txDat_flitV,
  output         obs_hnf_mem_rxDat_flitV,
  output         obs_hnf_icn_rxSnp_flitV,
  output [4:0]   obs_hnf_icn_rxSnp_op,
  output         obs_hnf_mem_txReq_flitV
);
  wire         hnf_txSActive, hnf_rxSActive;
  wire         hnf_txLinkActiveReq, hnf_txLinkActiveAck, hnf_rxLinkActiveReq, hnf_rxLinkActiveAck;
  wire         hnf_txReq_flitPend, hnf_txReq_flitV, hnf_txReq_lcrdv;
  wire [134:0] hnf_txReq_flit;
  wire         hnf_txRsp_flitPend, hnf_txRsp_flitV, hnf_txRsp_lcrdv;
  wire [64:0]  hnf_txRsp_flit;
  wire         hnf_txDat_flitPend, hnf_txDat_flitV, hnf_txDat_lcrdv;
  wire [369:0] hnf_txDat_flit;
  wire         hnf_rxRsp_flitPend, hnf_rxRsp_flitV, hnf_rxRsp_lcrdv;
  wire [64:0]  hnf_rxRsp_flit;
  wire         hnf_rxDat_flitPend, hnf_rxDat_flitV, hnf_rxDat_lcrdv;
  wire [369:0] hnf_rxDat_flit;
  wire         hnf_rxSnp_flitPend, hnf_rxSnp_flitV, hnf_rxSnp_lcrdv;
  wire [95:0]  hnf_rxSnp_flit;
  wire [6:0]   hnf_snpTgt_nodeId;

  wire         hm_txSActive, hm_rxSActive;
  wire         hm_txLinkActiveReq, hm_txLinkActiveAck, hm_rxLinkActiveReq, hm_rxLinkActiveAck;
  wire         hm_txReq_flitPend, hm_txReq_flitV, hm_txReq_lcrdv;
  wire [134:0] hm_txReq_flit;
  wire         hm_txRsp_flitPend, hm_txRsp_flitV, hm_txRsp_lcrdv;
  wire [64:0]  hm_txRsp_flit;
  wire         hm_txDat_flitPend, hm_txDat_flitV, hm_txDat_lcrdv;
  wire [369:0] hm_txDat_flit;
  wire         hm_rxRsp_flitPend, hm_rxRsp_flitV, hm_rxRsp_lcrdv;
  wire [64:0]  hm_rxRsp_flit;
  wire         hm_rxDat_flitPend, hm_rxDat_flitV, hm_rxDat_lcrdv;
  wire [369:0] hm_rxDat_flit;

  wire         icn_status_unused, hnf_status_unused;

  assign obs_hnf_icn_rxDat_flitV = hnf_rxDat_flitV;
  assign obs_hnf_icn_txDat_flitV = hnf_txDat_flitV;
  assign obs_hnf_mem_rxDat_flitV = hm_rxDat_flitV;
  assign obs_hnf_icn_rxSnp_flitV = hnf_rxSnp_flitV;
  assign obs_hnf_icn_rxSnp_op    = hnf_rxSnp_flit[46:42];
  assign obs_hnf_mem_txReq_flitV = hm_txReq_flitV;

  DitDahA1ChiIcn u_icn (
    .clock_clock            (clock),
    .reset_reset            (reset),
    .rnf0_txSActive         (rnf0_txSActive),
    .rnf0_rxSActive         (rnf0_rxSActive),
    .rnf0_txLinkActiveReq   (rnf0_txLinkActiveReq),
    .rnf0_txLinkActiveAck   (rnf0_txLinkActiveAck),
    .rnf0_rxLinkActiveReq   (rnf0_rxLinkActiveReq),
    .rnf0_rxLinkActiveAck   (rnf0_rxLinkActiveAck),
    .rnf0_txReq_flitPend    (rnf0_txReq_flitPend),
    .rnf0_txReq_flitV       (rnf0_txReq_flitV),
    .rnf0_txReq_flit        (rnf0_txReq_flit),
    .rnf0_txReq_lcrdv       (rnf0_txReq_lcrdv),
    .rnf0_txRsp_flitPend    (rnf0_txRsp_flitPend),
    .rnf0_txRsp_flitV       (rnf0_txRsp_flitV),
    .rnf0_txRsp_flit        (rnf0_txRsp_flit),
    .rnf0_txRsp_lcrdv       (rnf0_txRsp_lcrdv),
    .rnf0_txDat_flitPend    (rnf0_txDat_flitPend),
    .rnf0_txDat_flitV       (rnf0_txDat_flitV),
    .rnf0_txDat_flit        (rnf0_txDat_flit),
    .rnf0_txDat_lcrdv       (rnf0_txDat_lcrdv),
    .rnf0_rxRsp_flitPend    (rnf0_rxRsp_flitPend),
    .rnf0_rxRsp_flitV       (rnf0_rxRsp_flitV),
    .rnf0_rxRsp_flit        (rnf0_rxRsp_flit),
    .rnf0_rxRsp_lcrdv       (rnf0_rxRsp_lcrdv),
    .rnf0_rxDat_flitPend    (rnf0_rxDat_flitPend),
    .rnf0_rxDat_flitV       (rnf0_rxDat_flitV),
    .rnf0_rxDat_flit        (rnf0_rxDat_flit),
    .rnf0_rxDat_lcrdv       (rnf0_rxDat_lcrdv),
    .rnf0_rxSnp_flitPend    (rnf0_rxSnp_flitPend),
    .rnf0_rxSnp_flitV       (rnf0_rxSnp_flitV),
    .rnf0_rxSnp_flit        (rnf0_rxSnp_flit),
    .rnf0_rxSnp_lcrdv       (rnf0_rxSnp_lcrdv),
    .rnf1_txSActive         (rnf1_txSActive),
    .rnf1_rxSActive         (rnf1_rxSActive),
    .rnf1_txLinkActiveReq   (rnf1_txLinkActiveReq),
    .rnf1_txLinkActiveAck   (rnf1_txLinkActiveAck),
    .rnf1_rxLinkActiveReq   (rnf1_rxLinkActiveReq),
    .rnf1_rxLinkActiveAck   (rnf1_rxLinkActiveAck),
    .rnf1_txReq_flitPend    (rnf1_txReq_flitPend),
    .rnf1_txReq_flitV       (rnf1_txReq_flitV),
    .rnf1_txReq_flit        (rnf1_txReq_flit),
    .rnf1_txReq_lcrdv       (rnf1_txReq_lcrdv),
    .rnf1_txRsp_flitPend    (rnf1_txRsp_flitPend),
    .rnf1_txRsp_flitV       (rnf1_txRsp_flitV),
    .rnf1_txRsp_flit        (rnf1_txRsp_flit),
    .rnf1_txRsp_lcrdv       (rnf1_txRsp_lcrdv),
    .rnf1_txDat_flitPend    (rnf1_txDat_flitPend),
    .rnf1_txDat_flitV       (rnf1_txDat_flitV),
    .rnf1_txDat_flit        (rnf1_txDat_flit),
    .rnf1_txDat_lcrdv       (rnf1_txDat_lcrdv),
    .rnf1_rxRsp_flitPend    (rnf1_rxRsp_flitPend),
    .rnf1_rxRsp_flitV       (rnf1_rxRsp_flitV),
    .rnf1_rxRsp_flit        (rnf1_rxRsp_flit),
    .rnf1_rxRsp_lcrdv       (rnf1_rxRsp_lcrdv),
    .rnf1_rxDat_flitPend    (rnf1_rxDat_flitPend),
    .rnf1_rxDat_flitV       (rnf1_rxDat_flitV),
    .rnf1_rxDat_flit        (rnf1_rxDat_flit),
    .rnf1_rxDat_lcrdv       (rnf1_rxDat_lcrdv),
    .rnf1_rxSnp_flitPend    (rnf1_rxSnp_flitPend),
    .rnf1_rxSnp_flitV       (rnf1_rxSnp_flitV),
    .rnf1_rxSnp_flit        (rnf1_rxSnp_flit),
    .rnf1_rxSnp_lcrdv       (rnf1_rxSnp_lcrdv),
    .rni0_txSActive         (rni0_txSActive),
    .rni0_rxSActive         (rni0_rxSActive),
    .rni0_txLinkActiveReq   (rni0_txLinkActiveReq),
    .rni0_txLinkActiveAck   (rni0_txLinkActiveAck),
    .rni0_rxLinkActiveReq   (rni0_rxLinkActiveReq),
    .rni0_rxLinkActiveAck   (rni0_rxLinkActiveAck),
    .rni0_txReq_flitPend    (rni0_txReq_flitPend),
    .rni0_txReq_flitV       (rni0_txReq_flitV),
    .rni0_txReq_flit        (rni0_txReq_flit),
    .rni0_txReq_lcrdv       (rni0_txReq_lcrdv),
    .rni0_txRsp_flitPend    (rni0_txRsp_flitPend),
    .rni0_txRsp_flitV       (rni0_txRsp_flitV),
    .rni0_txRsp_flit        (rni0_txRsp_flit),
    .rni0_txRsp_lcrdv       (rni0_txRsp_lcrdv),
    .rni0_txDat_flitPend    (rni0_txDat_flitPend),
    .rni0_txDat_flitV       (rni0_txDat_flitV),
    .rni0_txDat_flit        (rni0_txDat_flit),
    .rni0_txDat_lcrdv       (rni0_txDat_lcrdv),
    .rni0_rxRsp_flitPend    (rni0_rxRsp_flitPend),
    .rni0_rxRsp_flitV       (rni0_rxRsp_flitV),
    .rni0_rxRsp_flit        (rni0_rxRsp_flit),
    .rni0_rxRsp_lcrdv       (rni0_rxRsp_lcrdv),
    .rni0_rxDat_flitPend    (rni0_rxDat_flitPend),
    .rni0_rxDat_flitV       (rni0_rxDat_flitV),
    .rni0_rxDat_flit        (rni0_rxDat_flit),
    .rni0_rxDat_lcrdv       (rni0_rxDat_lcrdv),
    .hnf0_txSActive         (hnf_txSActive),
    .hnf0_rxSActive         (hnf_rxSActive),
    .hnf0_txLinkActiveReq   (hnf_txLinkActiveReq),
    .hnf0_txLinkActiveAck   (hnf_txLinkActiveAck),
    .hnf0_rxLinkActiveReq   (hnf_rxLinkActiveReq),
    .hnf0_rxLinkActiveAck   (hnf_rxLinkActiveAck),
    .hnf0_txReq_flitPend    (hnf_txReq_flitPend),
    .hnf0_txReq_flitV       (hnf_txReq_flitV),
    .hnf0_txReq_flit        (hnf_txReq_flit),
    .hnf0_txReq_lcrdv       (hnf_txReq_lcrdv),
    .hnf0_txRsp_flitPend    (hnf_txRsp_flitPend),
    .hnf0_txRsp_flitV       (hnf_txRsp_flitV),
    .hnf0_txRsp_flit        (hnf_txRsp_flit),
    .hnf0_txRsp_lcrdv       (hnf_txRsp_lcrdv),
    .hnf0_txDat_flitPend    (hnf_txDat_flitPend),
    .hnf0_txDat_flitV       (hnf_txDat_flitV),
    .hnf0_txDat_flit        (hnf_txDat_flit),
    .hnf0_txDat_lcrdv       (hnf_txDat_lcrdv),
    .hnf0_rxRsp_flitPend    (hnf_rxRsp_flitPend),
    .hnf0_rxRsp_flitV       (hnf_rxRsp_flitV),
    .hnf0_rxRsp_flit        (hnf_rxRsp_flit),
    .hnf0_rxRsp_lcrdv       (hnf_rxRsp_lcrdv),
    .hnf0_rxDat_flitPend    (hnf_rxDat_flitPend),
    .hnf0_rxDat_flitV       (hnf_rxDat_flitV),
    .hnf0_rxDat_flit        (hnf_rxDat_flit),
    .hnf0_rxDat_lcrdv       (hnf_rxDat_lcrdv),
    .hnf0_rxSnp_flitPend    (hnf_rxSnp_flitPend),
    .hnf0_rxSnp_flitV       (hnf_rxSnp_flitV),
    .hnf0_rxSnp_flit        (hnf_rxSnp_flit),
    .hnf0_rxSnp_lcrdv       (hnf_rxSnp_lcrdv),
    .hnfSnpTgt0_nodeId      (hnf_snpTgt_nodeId),
    .hnfMem0_txSActive      (hm_txSActive),
    .hnfMem0_rxSActive      (hm_rxSActive),
    .hnfMem0_txLinkActiveReq(hm_txLinkActiveReq),
    .hnfMem0_txLinkActiveAck(hm_txLinkActiveAck),
    .hnfMem0_rxLinkActiveReq(hm_rxLinkActiveReq),
    .hnfMem0_rxLinkActiveAck(hm_rxLinkActiveAck),
    .hnfMem0_txReq_flitPend (hm_txReq_flitPend),
    .hnfMem0_txReq_flitV    (hm_txReq_flitV),
    .hnfMem0_txReq_flit     (hm_txReq_flit),
    .hnfMem0_txReq_lcrdv    (hm_txReq_lcrdv),
    .hnfMem0_txRsp_flitPend (hm_txRsp_flitPend),
    .hnfMem0_txRsp_flitV    (hm_txRsp_flitV),
    .hnfMem0_txRsp_flit     (hm_txRsp_flit),
    .hnfMem0_txRsp_lcrdv    (hm_txRsp_lcrdv),
    .hnfMem0_txDat_flitPend (hm_txDat_flitPend),
    .hnfMem0_txDat_flitV    (hm_txDat_flitV),
    .hnfMem0_txDat_flit     (hm_txDat_flit),
    .hnfMem0_txDat_lcrdv    (hm_txDat_lcrdv),
    .hnfMem0_rxRsp_flitPend (hm_rxRsp_flitPend),
    .hnfMem0_rxRsp_flitV    (hm_rxRsp_flitV),
    .hnfMem0_rxRsp_flit     (hm_rxRsp_flit),
    .hnfMem0_rxRsp_lcrdv    (hm_rxRsp_lcrdv),
    .hnfMem0_rxDat_flitPend (hm_rxDat_flitPend),
    .hnfMem0_rxDat_flitV    (hm_rxDat_flitV),
    .hnfMem0_rxDat_flit     (hm_rxDat_flit),
    .hnfMem0_rxDat_lcrdv    (hm_rxDat_lcrdv),
    .snf0_txSActive         (snf0_txSActive),
    .snf0_rxSActive         (snf0_rxSActive),
    .snf0_txLinkActiveReq   (snf0_txLinkActiveReq),
    .snf0_txLinkActiveAck   (snf0_txLinkActiveAck),
    .snf0_rxLinkActiveReq   (snf0_rxLinkActiveReq),
    .snf0_rxLinkActiveAck   (snf0_rxLinkActiveAck),
    .snf0_txReq_flitPend    (snf0_txReq_flitPend),
    .snf0_txReq_flitV       (snf0_txReq_flitV),
    .snf0_txReq_flit        (snf0_txReq_flit),
    .snf0_txReq_lcrdv       (snf0_txReq_lcrdv),
    .snf0_txRsp_flitPend    (snf0_txRsp_flitPend),
    .snf0_txRsp_flitV       (snf0_txRsp_flitV),
    .snf0_txRsp_flit        (snf0_txRsp_flit),
    .snf0_txRsp_lcrdv       (snf0_txRsp_lcrdv),
    .snf0_txDat_flitPend    (snf0_txDat_flitPend),
    .snf0_txDat_flitV       (snf0_txDat_flitV),
    .snf0_txDat_flit        (snf0_txDat_flit),
    .snf0_txDat_lcrdv       (snf0_txDat_lcrdv),
    .snf0_rxRsp_flitPend    (snf0_rxRsp_flitPend),
    .snf0_rxRsp_flitV       (snf0_rxRsp_flitV),
    .snf0_rxRsp_flit        (snf0_rxRsp_flit),
    .snf0_rxRsp_lcrdv       (snf0_rxRsp_lcrdv),
    .snf0_rxDat_flitPend    (snf0_rxDat_flitPend),
    .snf0_rxDat_flitV       (snf0_rxDat_flitV),
    .snf0_rxDat_flit        (snf0_rxDat_flit),
    .snf0_rxDat_lcrdv       (snf0_rxDat_lcrdv),
    .status_tick            (icn_status_unused)
  );

  DitDahA1ChiHnf u_hnf (
    .clock_clock            (clock),
    .reset_reset            (reset),
    .icn_txSActive          (hnf_txSActive),
    .icn_rxSActive          (hnf_rxSActive),
    .icn_txLinkActiveReq    (hnf_txLinkActiveReq),
    .icn_txLinkActiveAck    (hnf_txLinkActiveAck),
    .icn_rxLinkActiveReq    (hnf_rxLinkActiveReq),
    .icn_rxLinkActiveAck    (hnf_rxLinkActiveAck),
    .icn_txReq_flitPend     (hnf_txReq_flitPend),
    .icn_txReq_flitV        (hnf_txReq_flitV),
    .icn_txReq_flit         (hnf_txReq_flit),
    .icn_txReq_lcrdv        (hnf_txReq_lcrdv),
    .icn_txRsp_flitPend     (hnf_txRsp_flitPend),
    .icn_txRsp_flitV        (hnf_txRsp_flitV),
    .icn_txRsp_flit         (hnf_txRsp_flit),
    .icn_txRsp_lcrdv        (hnf_txRsp_lcrdv),
    .icn_txDat_flitPend     (hnf_txDat_flitPend),
    .icn_txDat_flitV        (hnf_txDat_flitV),
    .icn_txDat_flit         (hnf_txDat_flit),
    .icn_txDat_lcrdv        (hnf_txDat_lcrdv),
    .icn_rxRsp_flitPend     (hnf_rxRsp_flitPend),
    .icn_rxRsp_flitV        (hnf_rxRsp_flitV),
    .icn_rxRsp_flit         (hnf_rxRsp_flit),
    .icn_rxRsp_lcrdv        (hnf_rxRsp_lcrdv),
    .icn_rxDat_flitPend     (hnf_rxDat_flitPend),
    .icn_rxDat_flitV        (hnf_rxDat_flitV),
    .icn_rxDat_flit         (hnf_rxDat_flit),
    .icn_rxDat_lcrdv        (hnf_rxDat_lcrdv),
    .icn_rxSnp_flitPend     (hnf_rxSnp_flitPend),
    .icn_rxSnp_flitV        (hnf_rxSnp_flitV),
    .icn_rxSnp_flit         (hnf_rxSnp_flit),
    .icn_rxSnp_lcrdv        (hnf_rxSnp_lcrdv),
    .snpTgt_nodeId          (hnf_snpTgt_nodeId),
    .mem_txSActive          (hm_txSActive),
    .mem_rxSActive          (hm_rxSActive),
    .mem_txLinkActiveReq    (hm_txLinkActiveReq),
    .mem_txLinkActiveAck    (hm_txLinkActiveAck),
    .mem_rxLinkActiveReq    (hm_rxLinkActiveReq),
    .mem_rxLinkActiveAck    (hm_rxLinkActiveAck),
    .mem_txReq_flitPend     (hm_txReq_flitPend),
    .mem_txReq_flitV        (hm_txReq_flitV),
    .mem_txReq_flit         (hm_txReq_flit),
    .mem_txReq_lcrdv        (hm_txReq_lcrdv),
    .mem_txRsp_flitPend     (hm_txRsp_flitPend),
    .mem_txRsp_flitV        (hm_txRsp_flitV),
    .mem_txRsp_flit         (hm_txRsp_flit),
    .mem_txRsp_lcrdv        (hm_txRsp_lcrdv),
    .mem_txDat_flitPend     (hm_txDat_flitPend),
    .mem_txDat_flitV        (hm_txDat_flitV),
    .mem_txDat_flit         (hm_txDat_flit),
    .mem_txDat_lcrdv        (hm_txDat_lcrdv),
    .mem_rxRsp_flitPend     (hm_rxRsp_flitPend),
    .mem_rxRsp_flitV        (hm_rxRsp_flitV),
    .mem_rxRsp_flit         (hm_rxRsp_flit),
    .mem_rxRsp_lcrdv        (hm_rxRsp_lcrdv),
    .mem_rxDat_flitPend     (hm_rxDat_flitPend),
    .mem_rxDat_flitV        (hm_rxDat_flitV),
    .mem_rxDat_flit         (hm_rxDat_flit),
    .mem_rxDat_lcrdv        (hm_rxDat_lcrdv),
    .status_tick            (hnf_status_unused)
  );
endmodule
"""

CHI_MULTI_NODE_CPP = r"""
// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <map>
#include <string>
#include <vector>

#include "Vchi_sim_top.h"
#include "verilated.h"

namespace {

constexpr uint32_t NID_RNF0 = 0;
constexpr uint32_t NID_RNF1 = 1;
constexpr uint32_t NID_RNI0 = 8;
constexpr uint32_t NID_HNF0 = 16;
constexpr uint32_t NID_SNF0 = 32;

constexpr uint32_t REQ_ReadShared      = 0x01;
constexpr uint32_t REQ_ReadOnce        = 0x03;
constexpr uint32_t REQ_ReadNoSnp       = 0x04;
constexpr uint32_t REQ_ReadUnique      = 0x07;
constexpr uint32_t REQ_CleanShared     = 0x08;
constexpr uint32_t REQ_CleanInvalid    = 0x09;
constexpr uint32_t REQ_MakeInvalid     = 0x0a;
constexpr uint32_t REQ_WriteUniquePtl  = 0x18;
constexpr uint32_t REQ_WriteUniqueFull = 0x19;
constexpr uint32_t REQ_WriteBackFull   = 0x1b;
constexpr uint32_t REQ_WriteNoSnpPtl   = 0x1c;
constexpr uint32_t REQ_WriteNoSnpFull  = 0x1d;

constexpr uint32_t SNP_SnpShared       = 0x01;
constexpr uint32_t SNP_SnpOnce         = 0x03;
constexpr uint32_t SNP_SnpUnique       = 0x07;
constexpr uint32_t SNP_SnpCleanInvalid = 0x09;
constexpr uint32_t SNP_SnpMakeInvalid  = 0x0a;
constexpr uint32_t SNP_SnpSharedFwd    = 0x11;
constexpr uint32_t SNP_SnpOnceFwd      = 0x13;
constexpr uint32_t SNP_SnpUniqueFwd    = 0x17;

constexpr uint32_t RSP_SnpResp         = 0x01;
constexpr uint32_t RSP_CompAck         = 0x02;
constexpr uint32_t RSP_RetryAck        = 0x03;
constexpr uint32_t RSP_Comp            = 0x04;
constexpr uint32_t RSP_CompDBIDResp    = 0x05;
constexpr uint32_t RSP_DBIDResp        = 0x06;
constexpr uint32_t RSP_PCrdGrant       = 0x07;
constexpr uint32_t RSP_ReadReceipt     = 0x08;
constexpr uint32_t RSP_SnpRespFwded    = 0x09;

constexpr uint32_t DAT_SnpRespData     = 0x1;
constexpr uint32_t DAT_CopyBackWrData  = 0x2;
constexpr uint32_t DAT_NonCopyBackWr   = 0x3;
constexpr uint32_t DAT_CompData        = 0x4;

constexpr uint32_t RESP_CompI          = 0x0;
constexpr uint32_t RESP_CompSC         = 0x1;
constexpr uint32_t RESP_CompUC         = 0x2;
constexpr uint32_t RESP_CompUD_PD      = 0x6;
constexpr uint32_t RESP_CompSD_PD      = 0x7;
constexpr uint32_t RESP_SnpI           = 0x0;
constexpr uint32_t RESP_SnpSC          = 0x1;
constexpr uint32_t RESP_SnpSD          = 0x3;
constexpr uint32_t RESP_SnpI_PD        = 0x4;
constexpr uint32_t RESP_SnpSC_PD       = 0x5;

using Line64 = std::array<uint8_t, 64>;

template <size_t N>
void clear_w(VlWide<N>& w) {
  for (size_t i = 0; i < N; ++i) w[i] = 0;
}

template <size_t N>
void set_bits(VlWide<N>& w, int lsb, int width, uint64_t val) {
  for (int i = 0; i < width; ++i) {
    int bit = lsb + i;
    uint32_t b = (val >> i) & 1ULL;
    if (b) w[bit / 32] |= (1U << (bit % 32));
    else   w[bit / 32] &= ~(1U << (bit % 32));
  }
}

template <size_t N>
uint64_t get_bits(const VlWide<N>& w, int lsb, int width) {
  uint64_t out = 0;
  for (int i = 0; i < width; ++i) {
    int bit = lsb + i;
    if ((w[bit / 32] >> (bit % 32)) & 1U) out |= (1ULL << i);
  }
  return out;
}

VlWide<5> pack_req(uint32_t tgt, uint32_t src, uint32_t txn, uint32_t op, uint64_t addr,
                   uint32_t size, bool exp_ack, uint32_t ret_nid = 0, uint32_t ret_txn = 0,
                   uint32_t order = 0, bool trace_tag = false, uint32_t mem_attr = 0x5) {
  VlWide<5> w; clear_w(w);
  set_bits(w, 4, 7, tgt);
  set_bits(w, 11, 7, src);
  set_bits(w, 18, 12, txn);
  set_bits(w, 30, 7, ret_nid);
  set_bits(w, 38, 12, ret_txn);
  set_bits(w, 50, 7, op);
  set_bits(w, 57, 3, size);
  set_bits(w, 60, 48, addr);
  set_bits(w, 110, 1, 1); // allowRetry=1
  set_bits(w, 111, 2, order);
  set_bits(w, 117, 4, mem_attr);
  set_bits(w, 121, 1, (op == REQ_ReadNoSnp || op == REQ_WriteNoSnpPtl || op == REQ_WriteNoSnpFull) ? 0 : 1);
  set_bits(w, 131, 1, exp_ack ? 1 : 0);
  set_bits(w, 134, 1, trace_tag ? 1 : 0);
  return w;
}

VlWide<3> pack_rsp(uint32_t tgt, uint32_t src, uint32_t txn, uint32_t op,
                   uint32_t resp = 0, uint32_t fwd_state = 0, uint32_t dbid = 0,
                   uint32_t pcrd_type = 0, bool trace_tag = false) {
  VlWide<3> w; clear_w(w);
  set_bits(w, 4, 7, tgt);
  set_bits(w, 11, 7, src);
  set_bits(w, 18, 12, txn);
  set_bits(w, 30, 5, op);
  set_bits(w, 37, 3, resp);
  set_bits(w, 40, 3, fwd_state);
  set_bits(w, 46, 12, dbid);
  set_bits(w, 58, 4, pcrd_type);
  set_bits(w, 64, 1, trace_tag ? 1 : 0);
  return w;
}

VlWide<12> pack_dat(uint32_t tgt, uint32_t src, uint32_t txn, uint32_t home_nid,
                    uint32_t op, uint32_t resp, uint32_t dbid, uint32_t data_id,
                    uint32_t be, const uint8_t* bytes32, uint32_t data_src = 0) {
  VlWide<12> w; clear_w(w);
  set_bits(w, 4, 7, tgt);
  set_bits(w, 11, 7, src);
  set_bits(w, 18, 12, txn);
  set_bits(w, 30, 7, home_nid);
  set_bits(w, 37, 4, op);
  set_bits(w, 43, 3, resp);
  set_bits(w, 46, 4, data_src);
  set_bits(w, 53, 12, dbid);
  set_bits(w, 67, 2, data_id);
  set_bits(w, 82, 32, be);
  for (int b = 0; b < 32; ++b) {
    set_bits(w, 114 + b * 8, 8, bytes32[b]);
  }
  return w;
}

void unpack_dat_bytes(const VlWide<12>& w, uint8_t* out32) {
  for (int b = 0; b < 32; ++b) out32[b] = static_cast<uint8_t>(get_bits(w, 114 + b * 8, 8));
}

template <size_t N>
struct TxCh {
  int credits = 0;
  std::deque<VlWide<N>> q;
};

struct CacheLine {
  enum State { I, SC, UC, SD, UD } state = I;
  Line64 data{};
};

struct PendingRead {
  uint64_t addr = 0;
  uint64_t start_cyc = 0;
  uint64_t done_cyc = 0;
  int beats = 0;
  int exp_beats = 2;
  bool got_read_rcpt = false;
  bool need_read_rcpt = false;
  uint32_t first_src = 0;
  uint32_t last_resp = 0;
  uint32_t home_nid = 0;
  uint32_t dbid = 0;
  bool exp_ack = true;
  bool done = false;
  Line64 data{};
};

struct PendingWrite {
  uint64_t addr = 0;
  uint32_t op = 0;
  uint32_t size = 6;
  uint32_t be0 = 0xffffffffU;
  uint32_t be1 = 0xffffffffU;
  Line64 data{};
  bool got_dbid = false;
  bool sent_dat = false;
  bool got_comp = false;
  bool comp_trace = false;
  uint32_t dbid = 0;
};

struct RnfAgent {
  uint32_t nid = 0;
  bool is_rnf = true;
  TxCh<5> tx_req;
  TxCh<3> tx_rsp;
  TxCh<12> tx_dat;
  int rx_rsp_cred_sent = 0;
  int rx_dat_cred_sent = 0;
  int rx_snp_cred_sent = 0;
  int rx_rsp_pend_grant = 0;
  int rx_dat_pend_grant = 0;
  int rx_snp_pend_grant = 0;
  std::map<uint64_t, CacheLine> cache;
  std::map<uint32_t, PendingRead> reads;
  std::map<uint32_t, PendingWrite> writes;
  uint32_t next_txn = 1;
  int snp_fwd_count = 0;
  int snp_relay_count = 0;
  int snp_inv_count = 0;

  uint32_t issue_read(uint64_t addr, uint32_t op, bool exp_ack, uint64_t cyc, bool trace_tag = false,
                      uint32_t size = 6, uint32_t order = 0, uint32_t mem_attr = 0x5) {
    uint32_t txn = next_txn++;
    PendingRead pr;
    pr.addr = addr & ~63ULL;
    pr.start_cyc = cyc;
    pr.exp_ack = exp_ack;
    pr.exp_beats = (op == REQ_ReadNoSnp && size <= 5) ? 1 : 2;
    pr.need_read_rcpt = (op == REQ_ReadNoSnp && order != 0);
    reads[txn] = pr;
    tx_req.q.push_back(pack_req(NID_HNF0, nid, txn, op, addr, size, exp_ack, 0, 0, order, trace_tag, mem_attr));
    return txn;
  }

  uint32_t issue_cmo(uint64_t addr, uint32_t op, bool trace_tag = false) {
    uint32_t txn = next_txn++;
    PendingWrite pw;
    pw.addr = addr & ~63ULL;
    pw.op = op;
    pw.size = 6;
    pw.got_dbid = true;
    pw.sent_dat = true;
    writes[txn] = pw;
    tx_req.q.push_back(pack_req(NID_HNF0, nid, txn, op, addr & ~63ULL, 6, false, 0, 0, 0, trace_tag, 0xd));
    return txn;
  }

  uint32_t issue_write(uint64_t addr, uint32_t op, uint32_t size, const Line64& line,
                       uint32_t be0 = 0xffffffffU, uint32_t be1 = 0xffffffffU,
                       uint32_t order = 0, uint32_t mem_attr = 0x5) {
    uint32_t txn = next_txn++;
    PendingWrite pw;
    pw.addr = addr;
    pw.op = op;
    pw.size = size;
    pw.be0 = be0;
    pw.be1 = be1;
    pw.data = line;
    writes[txn] = pw;
    tx_req.q.push_back(pack_req(NID_HNF0, nid, txn, op, addr, size, false, 0, 0, order, false, mem_attr));
    return txn;
  }

  void on_rx_snp(const VlWide<3>& w) {
    uint32_t src = get_bits(w, 4, 7);
    uint32_t txn = get_bits(w, 11, 12);
    uint32_t fwd_nid = get_bits(w, 23, 7);
    uint32_t fwd_txn = get_bits(w, 30, 12);
    uint32_t op = get_bits(w, 42, 5);
    uint64_t addr = (get_bits(w, 47, 45) << 3) & ~63ULL;
    bool do_not_go_to_sd = get_bits(w, 93, 1) != 0;
    bool ret_to_src = get_bits(w, 94, 1) != 0;
    if (op != 0) {
      assert(do_not_go_to_sd && "CHI-E SNP.DoNotGoToSD must be 1");
      if (op == SNP_SnpCleanInvalid || op == SNP_SnpMakeInvalid) {
        assert(!ret_to_src && "CHI-E SnpCleanInvalid/SnpMakeInvalid must have RetToSrc=0");
      }
    }

    auto it = cache.find(addr);
    bool hit = (it != cache.end() && it->second.state != CacheLine::I);
    bool dirty = hit && (it->second.state == CacheLine::UD || it->second.state == CacheLine::SD);

    if (op == SNP_SnpSharedFwd || op == SNP_SnpUniqueFwd || op == SNP_SnpOnceFwd) {
      snp_fwd_count++;
      if (!hit) {
        // Silent clean eviction miss -> SnpResp(I) triggers HN-F DMT fallback
        tx_rsp.q.push_back(pack_rsp(src, nid, txn, RSP_SnpResp, RESP_SnpI));
        return;
      }
      uint32_t fwd_resp = RESP_CompSC;
      uint32_t snp_resp = RESP_SnpSC;
      if (op == SNP_SnpUniqueFwd) {
        fwd_resp = dirty ? RESP_CompUD_PD : RESP_CompUC;
        snp_resp = RESP_SnpI;
        it->second.state = CacheLine::I;
      } else if (op == SNP_SnpOnceFwd) {
        fwd_resp = RESP_CompI;
        snp_resp = dirty ? RESP_SnpSD : RESP_SnpSC;
      } else { // SnpSharedFwd
        fwd_resp = RESP_CompSC;
        snp_resp = dirty ? RESP_SnpSD : RESP_SnpSC;
        it->second.state = dirty ? CacheLine::SD : CacheLine::SC;
      }
      // Send 2-beat CompData DIRECTLY to requester (fwd_nid) bypassing HN-F!
      tx_dat.q.push_back(pack_dat(fwd_nid, nid, fwd_txn, src, DAT_CompData, fwd_resp, txn, 0, 0xffffffffU, it->second.data.data()));
      tx_dat.q.push_back(pack_dat(fwd_nid, nid, fwd_txn, src, DAT_CompData, fwd_resp, txn, 2, 0xffffffffU, it->second.data.data() + 32));
      tx_rsp.q.push_back(pack_rsp(src, nid, txn, RSP_SnpRespFwded, snp_resp, fwd_resp));
    } else if (op == SNP_SnpShared || op == SNP_SnpUnique || op == SNP_SnpOnce) {
      snp_relay_count++;
      if (!hit) {
        tx_rsp.q.push_back(pack_rsp(src, nid, txn, RSP_SnpResp, RESP_SnpI));
        return;
      }
      uint32_t snp_resp = (op == SNP_SnpUnique) ? (dirty ? RESP_SnpI_PD : RESP_SnpI)
                                                : (dirty ? RESP_SnpSC_PD : RESP_SnpSC);
      if (op == SNP_SnpUnique) it->second.state = CacheLine::I;
      else if (op == SNP_SnpShared) it->second.state = CacheLine::SC;
      if (ret_to_src || dirty) {
        tx_dat.q.push_back(pack_dat(src, nid, txn, src, DAT_SnpRespData, snp_resp, 0, 0, 0xffffffffU, it->second.data.data()));
        tx_dat.q.push_back(pack_dat(src, nid, txn, src, DAT_SnpRespData, snp_resp, 0, 2, 0xffffffffU, it->second.data.data() + 32));
      } else {
        tx_rsp.q.push_back(pack_rsp(src, nid, txn, RSP_SnpResp, snp_resp));
      }
    } else if (op == SNP_SnpCleanInvalid || op == SNP_SnpMakeInvalid) {
      snp_inv_count++;
      if (hit && dirty && op == SNP_SnpCleanInvalid) {
        tx_dat.q.push_back(pack_dat(src, nid, txn, src, DAT_SnpRespData, RESP_SnpI_PD, 0, 0, 0xffffffffU, it->second.data.data()));
        tx_dat.q.push_back(pack_dat(src, nid, txn, src, DAT_SnpRespData, RESP_SnpI_PD, 0, 2, 0xffffffffU, it->second.data.data() + 32));
      } else {
        tx_rsp.q.push_back(pack_rsp(src, nid, txn, RSP_SnpResp, RESP_SnpI));
      }
      if (hit) it->second.state = CacheLine::I;
    }
  }

  void on_rx_rsp(const VlWide<3>& w) {
    uint32_t src = get_bits(w, 11, 7);
    uint32_t txn = get_bits(w, 18, 12);
    uint32_t op = get_bits(w, 30, 5);
    uint32_t dbid = get_bits(w, 46, 12);
    bool trace = get_bits(w, 64, 1) != 0;
    if (op == RSP_ReadReceipt) {
      auto rit = reads.find(txn);
      if (rit != reads.end()) rit->second.got_read_rcpt = true;
      return;
    }
    auto it = writes.find(txn);
    if (it == writes.end()) return;
    auto& pw = it->second;
    if (op == RSP_CompDBIDResp || op == RSP_DBIDResp) {
      pw.got_dbid = true;
      pw.dbid = dbid;
      if (op == RSP_CompDBIDResp) { pw.got_comp = true; pw.comp_trace = trace; }
      if (!pw.sent_dat) {
        pw.sent_dat = true;
        uint32_t dat_op = (pw.op == REQ_WriteBackFull) ? DAT_CopyBackWrData : DAT_NonCopyBackWr;
        uint32_t dat_resp = (pw.op == REQ_WriteBackFull) ? RESP_CompUD_PD : RESP_CompI;
        if ((pw.op == REQ_WriteUniquePtl || pw.op == REQ_WriteNoSnpPtl) && pw.size <= 5) {
          uint32_t beat = (pw.addr >> 5) & 1U;
          uint32_t be = beat ? pw.be1 : pw.be0;
          tx_dat.q.push_back(pack_dat(src, nid, dbid, src, dat_op, dat_resp, 0, beat ? 2 : 0, be, pw.data.data() + beat * 32));
        } else {
          tx_dat.q.push_back(pack_dat(src, nid, dbid, src, dat_op, dat_resp, 0, 0, pw.be0, pw.data.data()));
          tx_dat.q.push_back(pack_dat(src, nid, dbid, src, dat_op, dat_resp, 0, 2, pw.be1, pw.data.data() + 32));
        }
      }
    } else if (op == RSP_Comp) {
      pw.got_comp = true;
      pw.comp_trace = trace;
    }
  }

  void on_rx_dat(const VlWide<12>& w, uint64_t cyc) {
    uint32_t src = get_bits(w, 11, 7);
    uint32_t txn = get_bits(w, 18, 12);
    uint32_t home = get_bits(w, 30, 7);
    uint32_t op = get_bits(w, 37, 4);
    uint32_t resp = get_bits(w, 43, 3);
    uint32_t dbid = get_bits(w, 53, 12);
    uint32_t data_id = get_bits(w, 67, 2);
    if (op != DAT_CompData) return;
    auto it = reads.find(txn);
    if (it == reads.end()) return;
    auto& pr = it->second;
    if (pr.beats == 0) pr.first_src = src;
    int beat_idx = (data_id == 2) ? 1 : 0;
    unpack_dat_bytes(w, pr.data.data() + beat_idx * 32);
    pr.beats++;
    pr.last_resp = resp;
    pr.home_nid = home;
    pr.dbid = dbid;
    if (pr.beats == pr.exp_beats) {
      pr.done = true;
      pr.done_cyc = cyc;
      if (is_rnf && pr.exp_beats == 2) {
        CacheLine cl;
        cl.data = pr.data;
        if (resp == RESP_CompUD_PD) cl.state = CacheLine::UD;
        else if (resp == RESP_CompUC) cl.state = CacheLine::UC;
        else if (resp == RESP_CompSD_PD) cl.state = CacheLine::SD;
        else if (resp == RESP_CompSC) cl.state = CacheLine::SC;
        else cl.state = CacheLine::I;
        cache[pr.addr] = cl;
      }
      if (pr.exp_ack) {
        tx_rsp.q.push_back(pack_rsp(home, nid, dbid, RSP_CompAck));
      }
    }
  }
};

struct SnfPendingWr {
  uint64_t addr = 0;
  uint32_t src = 0;
  uint32_t txn = 0;
  uint32_t op = 0;
  uint32_t size = 6;
  int exp_beats = 2;
  int got_beats = 0;
};

struct SnfAgent {
  TxCh<3> tx_rsp;
  TxCh<12> tx_dat;
  int rx_req_cred_sent = 0;
  int rx_rsp_cred_sent = 0;
  int rx_dat_cred_sent = 0;
  int rx_req_pend_grant = 0;
  int rx_rsp_pend_grant = 0;
  int rx_dat_pend_grant = 0;
  std::map<uint64_t, Line64> dram;
  std::map<uint32_t, SnfPendingWr> writes;
  uint32_t next_dbid = 1;
  int dmt_direct_reads = 0;
  int relay_reads = 0;
  bool inject_retry_next = false;
  uint32_t inject_retry_pcrd = 5;
  int retries_injected = 0;
  int retries_observed = 0;
  int tracetag_observed = 0;
  int ordered_reads_seen = 0;
  bool ordered_rcpt_pending = false;
  uint64_t last_sub_rd_addr = 0;
  uint32_t last_sub_rd_size = 0;
  uint32_t last_sub_rd_memattr = 0;
  uint32_t last_sub_rd_order = 0;
  uint64_t last_sub_wr_addr = 0;
  uint32_t last_sub_wr_size = 0;
  uint32_t last_sub_wr_memattr = 0;
  uint32_t last_sub_wr_order = 0;
  uint32_t last_sub_wr_ccid = 0;

  Line64& line_at(uint64_t addr) {
    uint64_t base = addr & ~63ULL;
    auto it = dram.find(base);
    if (it == dram.end()) {
      Line64 init{};
      for (int i = 0; i < 64; ++i) init[i] = static_cast<uint8_t>(((base >> 6) * 17 + i * 3 + 0x5a) & 0xff);
      dram[base] = init;
    }
    return dram[base];
  }

  void on_rx_req(const VlWide<5>& w) {
    uint32_t src = get_bits(w, 11, 7);
    uint32_t txn = get_bits(w, 18, 12);
    uint32_t ret_nid = get_bits(w, 30, 7);
    uint32_t ret_txn = get_bits(w, 38, 12);
    uint32_t op = get_bits(w, 50, 7);
    uint32_t size = get_bits(w, 57, 3);
    uint64_t addr = get_bits(w, 60, 48);
    bool allow_retry = get_bits(w, 110, 1) != 0;
    uint32_t order = get_bits(w, 111, 2);
    uint32_t pcrd_type = get_bits(w, 113, 4);
    uint32_t mem_attr = get_bits(w, 117, 4);
    bool trace_tag = get_bits(w, 134, 1) != 0;
    if (op == 0) return;

    if (trace_tag) tracetag_observed++;
    if (inject_retry_next && op == REQ_ReadNoSnp) {
      assert(allow_retry && "Initial ReadNoSnp must have AllowRetry=1");
      inject_retry_next = false;
      retries_injected++;
      tx_rsp.q.push_back(pack_rsp(src, NID_SNF0, txn, RSP_RetryAck, 0, 0, 0, inject_retry_pcrd, trace_tag));
      tx_rsp.q.push_back(pack_rsp(src, NID_SNF0, txn, RSP_PCrdGrant, 0, 0, 0, inject_retry_pcrd, trace_tag));
      return;
    }
    if (!allow_retry) {
      assert(pcrd_type == inject_retry_pcrd && "Retried MEM-REQ must carry granted PCrdType");
      retries_observed++;
    }

    if (op == REQ_ReadNoSnp) {
      if (order != 0) {
        assert(!ordered_rcpt_pending && "Ordered ReadNoSnp must not launch before prior ReadReceipt!");
        ordered_reads_seen++;
        ordered_rcpt_pending = true;
      }
      if (ret_nid != src) dmt_direct_reads++; else relay_reads++;
      const Line64& line = line_at(addr);
      if (order != 0) {
        tx_rsp.q.push_back(pack_rsp(src, NID_SNF0, txn, RSP_ReadReceipt));
      }
      if (size <= 5) {
        last_sub_rd_addr = addr;
        last_sub_rd_size = size;
        last_sub_rd_memattr = mem_attr;
        last_sub_rd_order = order;
        uint32_t beat = (addr >> 5) & 1U;
        uint32_t resp = (ret_nid != src) ? RESP_CompUC : RESP_CompI;
        tx_dat.q.push_back(pack_dat(ret_nid, NID_SNF0, ret_txn, src, DAT_CompData, resp, txn, beat ? 2 : 0, 0U, line.data() + beat * 32));
      } else {
        // Send CompData DIRECTLY to returnNid (True DMT when returnNid == requester RN!)
        tx_dat.q.push_back(pack_dat(ret_nid, NID_SNF0, ret_txn, src, DAT_CompData, RESP_CompUC, txn, 0, 0xffffffffU, line.data()));
        tx_dat.q.push_back(pack_dat(ret_nid, NID_SNF0, ret_txn, src, DAT_CompData, RESP_CompUC, txn, 2, 0xffffffffU, line.data() + 32));
      }
    } else if (op == REQ_WriteNoSnpFull || op == REQ_WriteNoSnpPtl) {
      if (op == REQ_WriteNoSnpPtl && size <= 5) {
        last_sub_wr_addr = addr;
        last_sub_wr_size = size;
        last_sub_wr_memattr = mem_attr;
        last_sub_wr_order = order;
      }
      uint32_t dbid = next_dbid++;
      SnfPendingWr pw;
      pw.addr = addr;
      pw.src = src;
      pw.txn = txn;
      pw.op = op;
      pw.size = size;
      pw.exp_beats = (op == REQ_WriteNoSnpPtl && size <= 5) ? 1 : 2;
      writes[dbid] = pw;
      tx_rsp.q.push_back(pack_rsp(src, NID_SNF0, txn, RSP_DBIDResp, RESP_CompI, 0, dbid));
    }
  }

  void on_rx_dat(const VlWide<12>& w) {
    uint32_t dbid = get_bits(w, 18, 12);
    uint32_t home_nid = get_bits(w, 30, 7);
    uint32_t op = get_bits(w, 37, 4);
    uint32_t ccid = get_bits(w, 65, 2);
    uint32_t data_id = get_bits(w, 67, 2);
    uint32_t be = get_bits(w, 82, 32);
    if (op == 0) return;
    if (op == DAT_NonCopyBackWr) {
      assert(home_nid == 0 && "CHI-E NonCopyBackWrData DAT.HomeNID must be 0 (SBZ)");
    }
    auto it = writes.find(dbid);
    if (it == writes.end()) return;
    auto& pw = it->second;
    if (pw.op == REQ_WriteNoSnpPtl && pw.size <= 5) last_sub_wr_ccid = ccid;
    Line64& line = line_at(pw.addr);
    int beat = (data_id == 2) ? 1 : 0;
    uint8_t bytes[32];
    unpack_dat_bytes(w, bytes);
    for (int b = 0; b < 32; ++b) {
      if ((be >> b) & 1U) line[beat * 32 + b] = bytes[b];
    }
    pw.got_beats++;
    if (pw.got_beats >= pw.exp_beats) {
      tx_rsp.q.push_back(pack_rsp(pw.src, NID_SNF0, pw.txn, RSP_Comp, RESP_CompI, 0, dbid));
      writes.erase(it);
    }
  }
};

struct Harness {
  Vchi_sim_top dut;
  RnfAgent rnf0, rnf1, rni0;
  SnfAgent snf0;
  uint64_t cyc = 0;
  uint64_t hnf_icn_rx_dat_flits = 0;
  uint64_t hnf_mem_rx_dat_flits = 0;
  uint64_t hnf_snp_fwd_flits = 0;

  Harness() {
    rnf0.nid = NID_RNF0; rnf0.is_rnf = true;
    rnf1.nid = NID_RNF1; rnf1.is_rnf = true;
    rni0.nid = NID_RNI0; rni0.is_rnf = false;
  }

  void reset_and_activate() {
    dut.reset = 1;
    dut.rnf0_txSActive = 0; dut.rnf0_txLinkActiveReq = 0; dut.rnf0_rxLinkActiveAck = 0;
    dut.rnf1_txSActive = 0; dut.rnf1_txLinkActiveReq = 0; dut.rnf1_rxLinkActiveAck = 0;
    dut.rni0_txSActive = 0; dut.rni0_txLinkActiveReq = 0; dut.rni0_rxLinkActiveAck = 0;
    dut.snf0_rxSActive = 0; dut.snf0_txLinkActiveAck = 0; dut.snf0_rxLinkActiveReq = 0;
    for (int i = 0; i < 6; ++i) tick_raw();
    dut.reset = 0;
    // Bring all 4 CHI links into RUN and grant initial 4 L-credits on every RX channel
    for (int i = 0; i < 20; ++i) step();
    assert(rnf0.tx_req.credits > 0 && rnf1.tx_req.credits > 0 && rni0.tx_req.credits > 0 && snf0.tx_dat.credits > 0);
  }

  void tick_raw() {
    dut.clock = 0; dut.eval();
    dut.clock = 1; dut.eval();
    cyc++;
  }

  template <size_t N>
  void drive_tx(TxCh<N>& ch, uint8_t& flit_pend, uint8_t& flit_v, VlWide<N>& flit, bool can_run) {
    flit_pend = can_run ? 1 : 0;
    if (can_run && !ch.q.empty() && ch.credits > 0) {
      flit_v = 1;
      flit = ch.q.front();
      ch.q.pop_front();
      ch.credits--;
    } else {
      flit_v = 0;
      clear_w(flit);
    }
  }

  void step() {
    // 1. Sample outputs produced by previous posedge
    if (dut.rnf0_txReq_lcrdv) rnf0.tx_req.credits++;
    if (dut.rnf0_txRsp_lcrdv) rnf0.tx_rsp.credits++;
    if (dut.rnf0_txDat_lcrdv) rnf0.tx_dat.credits++;
    if (dut.rnf1_txReq_lcrdv) rnf1.tx_req.credits++;
    if (dut.rnf1_txRsp_lcrdv) rnf1.tx_rsp.credits++;
    if (dut.rnf1_txDat_lcrdv) rnf1.tx_dat.credits++;
    if (dut.rni0_txReq_lcrdv) rni0.tx_req.credits++;
    if (dut.rni0_txRsp_lcrdv) rni0.tx_rsp.credits++;
    if (dut.rni0_txDat_lcrdv) rni0.tx_dat.credits++;
    if (dut.snf0_rxRsp_lcrdv) snf0.tx_rsp.credits++;
    if (dut.snf0_rxDat_lcrdv) snf0.tx_dat.credits++;

    if (dut.rnf0_rxSnp_flitV) { rnf0.rx_snp_pend_grant++; rnf0.on_rx_snp(dut.rnf0_rxSnp_flit); }
    if (dut.rnf0_rxRsp_flitV) { rnf0.rx_rsp_pend_grant++; rnf0.on_rx_rsp(dut.rnf0_rxRsp_flit); }
    if (dut.rnf0_rxDat_flitV) { rnf0.rx_dat_pend_grant++; rnf0.on_rx_dat(dut.rnf0_rxDat_flit, cyc); }

    if (dut.rnf1_rxSnp_flitV) { rnf1.rx_snp_pend_grant++; rnf1.on_rx_snp(dut.rnf1_rxSnp_flit); }
    if (dut.rnf1_rxRsp_flitV) { rnf1.rx_rsp_pend_grant++; rnf1.on_rx_rsp(dut.rnf1_rxRsp_flit); }
    if (dut.rnf1_rxDat_flitV) { rnf1.rx_dat_pend_grant++; rnf1.on_rx_dat(dut.rnf1_rxDat_flit, cyc); }

    if (dut.rni0_rxRsp_flitV) { rni0.rx_rsp_pend_grant++; rni0.on_rx_rsp(dut.rni0_rxRsp_flit); }
    if (dut.rni0_rxDat_flitV) { rni0.rx_dat_pend_grant++; rni0.on_rx_dat(dut.rni0_rxDat_flit, cyc); }

    if (dut.snf0_txReq_flitV) { snf0.rx_req_pend_grant++; snf0.on_rx_req(dut.snf0_txReq_flit); }
    if (dut.snf0_txRsp_flitV) { snf0.rx_rsp_pend_grant++; }
    if (dut.snf0_txDat_flitV) { snf0.rx_dat_pend_grant++; snf0.on_rx_dat(dut.snf0_txDat_flit); }

    if (dut.obs_hnf_icn_rxDat_flitV) hnf_icn_rx_dat_flits++;
    if (dut.obs_hnf_mem_rxDat_flitV) hnf_mem_rx_dat_flits++;
    if (dut.obs_hnf_icn_rxSnp_flitV &&
        (dut.obs_hnf_icn_rxSnp_op == SNP_SnpSharedFwd ||
         dut.obs_hnf_icn_rxSnp_op == SNP_SnpUniqueFwd ||
         dut.obs_hnf_icn_rxSnp_op == SNP_SnpOnceFwd)) {
      hnf_snp_fwd_flits++;
    }

    // 2. Drive link activation handshakes
    dut.rnf0_txSActive = 1; dut.rnf0_txLinkActiveReq = 1; dut.rnf0_rxLinkActiveAck = dut.rnf0_rxLinkActiveReq;
    dut.rnf1_txSActive = 1; dut.rnf1_txLinkActiveReq = 1; dut.rnf1_rxLinkActiveAck = dut.rnf1_rxLinkActiveReq;
    dut.rni0_txSActive = 1; dut.rni0_txLinkActiveReq = 1; dut.rni0_rxLinkActiveAck = dut.rni0_rxLinkActiveReq;
    dut.snf0_rxSActive = 1; dut.snf0_rxLinkActiveReq = 1; dut.snf0_txLinkActiveAck = dut.snf0_txLinkActiveReq;

    auto grant_one = [](int& sent, int& pend, bool rx_run) -> uint8_t {
      if (!rx_run) return 0;
      if (sent < 4) { sent++; return 1; }
      if (pend > 0) { pend--; return 1; }
      return 0;
    };

    bool rnf0_rx_run = dut.rnf0_rxLinkActiveReq && dut.rnf0_rxLinkActiveAck;
    bool rnf1_rx_run = dut.rnf1_rxLinkActiveReq && dut.rnf1_rxLinkActiveAck;
    bool rni0_rx_run = dut.rni0_rxLinkActiveReq && dut.rni0_rxLinkActiveAck;
    bool snf0_rx_run = dut.snf0_txLinkActiveReq && dut.snf0_txLinkActiveAck;

    dut.rnf0_rxSnp_lcrdv = grant_one(rnf0.rx_snp_cred_sent, rnf0.rx_snp_pend_grant, rnf0_rx_run);
    dut.rnf0_rxRsp_lcrdv = grant_one(rnf0.rx_rsp_cred_sent, rnf0.rx_rsp_pend_grant, rnf0_rx_run);
    dut.rnf0_rxDat_lcrdv = grant_one(rnf0.rx_dat_cred_sent, rnf0.rx_dat_pend_grant, rnf0_rx_run);

    dut.rnf1_rxSnp_lcrdv = grant_one(rnf1.rx_snp_cred_sent, rnf1.rx_snp_pend_grant, rnf1_rx_run);
    dut.rnf1_rxRsp_lcrdv = grant_one(rnf1.rx_rsp_cred_sent, rnf1.rx_rsp_pend_grant, rnf1_rx_run);
    dut.rnf1_rxDat_lcrdv = grant_one(rnf1.rx_dat_cred_sent, rnf1.rx_dat_pend_grant, rnf1_rx_run);

    dut.rni0_rxRsp_lcrdv = grant_one(rni0.rx_rsp_cred_sent, rni0.rx_rsp_pend_grant, rni0_rx_run);
    dut.rni0_rxDat_lcrdv = grant_one(rni0.rx_dat_cred_sent, rni0.rx_dat_pend_grant, rni0_rx_run);

    dut.snf0_txReq_lcrdv = grant_one(snf0.rx_req_cred_sent, snf0.rx_req_pend_grant, snf0_rx_run);
    dut.snf0_txRsp_lcrdv = grant_one(snf0.rx_rsp_cred_sent, snf0.rx_rsp_pend_grant, snf0_rx_run);
    dut.snf0_txDat_lcrdv = grant_one(snf0.rx_dat_cred_sent, snf0.rx_dat_pend_grant, snf0_rx_run);

    bool rnf0_tx_run = dut.rnf0_txLinkActiveReq && dut.rnf0_txLinkActiveAck;
    bool rnf1_tx_run = dut.rnf1_txLinkActiveReq && dut.rnf1_txLinkActiveAck;
    bool rni0_tx_run = dut.rni0_txLinkActiveReq && dut.rni0_txLinkActiveAck;
    bool snf0_tx_run = dut.snf0_rxLinkActiveReq && dut.snf0_rxLinkActiveAck;

    drive_tx(rnf0.tx_req, dut.rnf0_txReq_flitPend, dut.rnf0_txReq_flitV, dut.rnf0_txReq_flit, rnf0_tx_run);
    drive_tx(rnf0.tx_rsp, dut.rnf0_txRsp_flitPend, dut.rnf0_txRsp_flitV, dut.rnf0_txRsp_flit, rnf0_tx_run);
    drive_tx(rnf0.tx_dat, dut.rnf0_txDat_flitPend, dut.rnf0_txDat_flitV, dut.rnf0_txDat_flit, rnf0_tx_run);

    drive_tx(rnf1.tx_req, dut.rnf1_txReq_flitPend, dut.rnf1_txReq_flitV, dut.rnf1_txReq_flit, rnf1_tx_run);
    drive_tx(rnf1.tx_rsp, dut.rnf1_txRsp_flitPend, dut.rnf1_txRsp_flitV, dut.rnf1_txRsp_flit, rnf1_tx_run);
    drive_tx(rnf1.tx_dat, dut.rnf1_txDat_flitPend, dut.rnf1_txDat_flitV, dut.rnf1_txDat_flit, rnf1_tx_run);

    drive_tx(rni0.tx_req, dut.rni0_txReq_flitPend, dut.rni0_txReq_flitV, dut.rni0_txReq_flit, rni0_tx_run);
    drive_tx(rni0.tx_rsp, dut.rni0_txRsp_flitPend, dut.rni0_txRsp_flitV, dut.rni0_txRsp_flit, rni0_tx_run);
    drive_tx(rni0.tx_dat, dut.rni0_txDat_flitPend, dut.rni0_txDat_flitV, dut.rni0_txDat_flit, rni0_tx_run);

    drive_tx(snf0.tx_rsp, dut.snf0_rxRsp_flitPend, dut.snf0_rxRsp_flitV, dut.snf0_rxRsp_flit, snf0_tx_run);
    if (dut.snf0_rxRsp_flitV && get_bits(dut.snf0_rxRsp_flit, 30, 5) == RSP_ReadReceipt) {
      snf0.ordered_rcpt_pending = false;
    }
    drive_tx(snf0.tx_dat, dut.snf0_rxDat_flitPend, dut.snf0_rxDat_flitV, dut.snf0_rxDat_flit, snf0_tx_run);

    tick_raw();
  }

  void wait_read(RnfAgent& ag, uint32_t txn, int max_cycs = 400) {
    for (int i = 0; i < max_cycs; ++i) {
      if (ag.reads[txn].done) return;
      step();
    }
    fprintf(stderr, "TIMEOUT waiting for read txn=%u on nid=%u\n", txn, ag.nid);
    std::exit(2);
  }

  void wait_write(RnfAgent& ag, uint32_t txn, int max_cycs = 400) {
    for (int i = 0; i < max_cycs; ++i) {
      if (ag.writes[txn].got_comp && ag.writes[txn].sent_dat) return;
      step();
    }
    fprintf(stderr, "TIMEOUT waiting for write txn=%u on nid=%u\n", txn, ag.nid);
    std::exit(3);
  }

  void drain(int cycs = 20) {
    for (int i = 0; i < cycs; ++i) step();
  }
};

} // namespace

int main(int argc, char** argv) {
  Verilated::commandArgs(argc, argv);
  bool expect_dct = true;
  bool expect_dmt = true;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "--no-dct") == 0) expect_dct = false;
    if (std::strcmp(argv[i], "--no-dmt") == 0) expect_dmt = false;
  }

  Harness h;
  h.reset_and_activate();

  // 1. Cold ReadShared (DMT path when expect_dmt=true, Relay when expect_dmt=false)
  uint64_t addr_dmt = 0x80000000ULL;
  uint64_t hnf_dat_before = h.hnf_icn_rx_dat_flits + h.hnf_mem_rx_dat_flits;
  uint32_t t_dmt = h.rnf0.issue_read(addr_dmt, REQ_ReadShared, true, h.cyc);
  h.wait_read(h.rnf0, t_dmt);
  uint64_t dmt_lat = h.rnf0.reads[t_dmt].done_cyc - h.rnf0.reads[t_dmt].start_cyc;
  uint64_t hnf_dat_during_dmt = (h.hnf_icn_rx_dat_flits + h.hnf_mem_rx_dat_flits) - hnf_dat_before;
  assert(h.rnf0.reads[t_dmt].data == h.snf0.line_at(addr_dmt));
  if (expect_dmt) {
    assert(h.rnf0.reads[t_dmt].first_src == NID_SNF0);
    assert(hnf_dat_during_dmt == 0);
  } else {
    assert(h.rnf0.reads[t_dmt].first_src == NID_HNF0);
    assert(hnf_dat_during_dmt >= 4);
  }
  h.drain(12);

  // 2. Dirty C2C ReadShared (True DCT vs Relay)
  uint64_t addr_dct_sh = 0x80000040ULL;
  uint32_t t_seed1 = h.rnf0.issue_read(addr_dct_sh, REQ_ReadUnique, true, h.cyc);
  h.wait_read(h.rnf0, t_seed1);
  h.drain(10);
  Line64 dirty1{};
  for (int i = 0; i < 64; ++i) dirty1[i] = static_cast<uint8_t>(0xa0 + i);
  h.rnf0.cache[addr_dct_sh].data = dirty1;
  h.rnf0.cache[addr_dct_sh].state = CacheLine::UD;

  uint64_t hnf_dat_before_dct = h.hnf_icn_rx_dat_flits + h.hnf_mem_rx_dat_flits;
  uint32_t t_dct_sh = h.rnf1.issue_read(addr_dct_sh, REQ_ReadShared, true, h.cyc);
  h.wait_read(h.rnf1, t_dct_sh);
  uint64_t dct_sh_lat = h.rnf1.reads[t_dct_sh].done_cyc - h.rnf1.reads[t_dct_sh].start_cyc;
  uint64_t hnf_dat_during_dct = (h.hnf_icn_rx_dat_flits + h.hnf_mem_rx_dat_flits) - hnf_dat_before_dct;
  assert(h.rnf1.reads[t_dct_sh].data == dirty1);
  if (expect_dct) {
    assert(h.rnf1.reads[t_dct_sh].first_src == NID_RNF0);
    assert(hnf_dat_during_dct == 0);
  } else {
    assert(h.rnf1.reads[t_dct_sh].first_src == NID_HNF0);
  }
  h.drain(12);

  // 3. Dirty C2C ReadUnique (SnpUniqueFwd direct ownership transfer vs Relay)
  uint64_t addr_dct_uq = 0x80000080ULL;
  uint32_t t_seed2 = h.rnf0.issue_read(addr_dct_uq, REQ_ReadUnique, true, h.cyc);
  h.wait_read(h.rnf0, t_seed2);
  h.drain(10);
  Line64 dirty2{};
  for (int i = 0; i < 64; ++i) dirty2[i] = static_cast<uint8_t>(0x30 + i);
  h.rnf0.cache[addr_dct_uq].data = dirty2;
  h.rnf0.cache[addr_dct_uq].state = CacheLine::UD;

  uint32_t t_dct_uq = h.rnf1.issue_read(addr_dct_uq, REQ_ReadUnique, true, h.cyc);
  h.wait_read(h.rnf1, t_dct_uq);
  uint64_t dct_uq_lat = h.rnf1.reads[t_dct_uq].done_cyc - h.rnf1.reads[t_dct_uq].start_cyc;
  assert(h.rnf1.reads[t_dct_uq].data == dirty2);
  assert(h.rnf0.cache[addr_dct_uq].state == CacheLine::I);
  if (expect_dct) assert(h.rnf1.reads[t_dct_uq].first_src == NID_RNF0);
  h.drain(12);

  // 4. DCT silent clean eviction miss -> automatic True DMT fallback!
  uint64_t addr_evict = 0x800000c0ULL;
  uint32_t t_ev0 = h.rnf0.issue_read(addr_evict, REQ_ReadShared, true, h.cyc);
  h.wait_read(h.rnf0, t_ev0);
  h.drain(10);
  h.rnf0.cache[addr_evict].state = CacheLine::I; // silent clean drop
  uint32_t t_ev1 = h.rnf1.issue_read(addr_evict, REQ_ReadShared, true, h.cyc);
  h.wait_read(h.rnf1, t_ev1);
  assert(h.rnf1.reads[t_ev1].data == h.snf0.line_at(addr_evict));
  if (expect_dmt) assert(h.rnf1.reads[t_ev1].first_src == NID_SNF0);
  h.drain(12);

  // 5. Parallel Non-Blocking 4-PoC Reads (4 distinct lines back-to-back)
  uint64_t par_start = h.cyc;
  uint32_t tp[4];
  for (int k = 0; k < 4; ++k) {
    tp[k] = h.rnf0.issue_read(0x80000100ULL + k * 64ULL, REQ_ReadShared, true, h.cyc);
  }
  for (int k = 0; k < 4; ++k) {
    h.wait_read(h.rnf0, tp[k]);
    assert(h.rnf0.reads[tp[k]].data == h.snf0.line_at(0x80000100ULL + k * 64ULL));
  }
  uint64_t par_total = h.cyc - par_start;
  assert(par_total < dmt_lat * 3); // Strictly overlapped across 4 PoC entries!
  h.drain(12);

  // 6. CopyBack WriteBackFull -> SN-F DRAM update -> RN-F1 reads updated line
  uint64_t addr_wb = 0x80000240ULL;
  uint32_t t_wb_rd = h.rnf0.issue_read(addr_wb, REQ_ReadUnique, true, h.cyc);
  h.wait_read(h.rnf0, t_wb_rd);
  h.drain(10);
  Line64 wb_line{};
  for (int i = 0; i < 64; ++i) wb_line[i] = static_cast<uint8_t>(0xe0 ^ i);
  uint32_t t_wb = h.rnf0.issue_write(addr_wb, REQ_WriteBackFull, 6, wb_line);
  h.wait_write(h.rnf0, t_wb);
  h.rnf0.cache[addr_wb].state = CacheLine::I;
  // WriteBackFull returns early CompDBIDResp; allow HN-F -> SN-F writeback to drain asynchronously
  h.drain(60);
  assert(h.snf0.line_at(addr_wb) == wb_line);
  uint32_t t_wb_chk = h.rnf1.issue_read(addr_wb, REQ_ReadShared, true, h.cyc);
  h.wait_read(h.rnf1, t_wb_chk);
  assert(h.rnf1.reads[t_wb_chk].data == wb_line);
  h.drain(12);

  // 7. RN-I Coherent DMA: ReadOnce (no sharer bit!) + WriteUniquePtl (dirty merge!) + WriteUniqueFull
  uint64_t addr_dma = 0x80000280ULL;
  uint32_t t_d0 = h.rnf0.issue_read(addr_dma, REQ_ReadUnique, true, h.cyc);
  h.wait_read(h.rnf0, t_d0);
  h.drain(10);
  Line64 cpu_dirty{};
  for (int i = 0; i < 64; ++i) cpu_dirty[i] = static_cast<uint8_t>(0x40 + i);
  h.rnf0.cache[addr_dma].data = cpu_dirty;
  h.rnf0.cache[addr_dma].state = CacheLine::UD;

  // 7a. RN-I ReadOnce (expCompAck=0) hits RN-F0 via DCT SnpOnceFwd (or relay) without allocating sharer!
  uint32_t t_ro = h.rni0.issue_read(addr_dma, REQ_ReadOnce, false, h.cyc);
  h.wait_read(h.rni0, t_ro);
  assert(h.rni0.reads[t_ro].data == cpu_dirty);
  h.drain(12);

  // 7b. RN-I WriteUniquePtl modifies ONLY bytes [0..15] -> HN-F snoops RN-F0, merges dirty [16..63]!
  Line64 dma_ptl{};
  for (int i = 0; i < 16; ++i) dma_ptl[i] = static_cast<uint8_t>(0x90 + i);
  uint32_t t_wup = h.rni0.issue_write(addr_dma, REQ_WriteUniquePtl, 5, dma_ptl, 0x0000ffffU, 0x00000000U);
  h.wait_write(h.rni0, t_wup);
  h.drain(12);
  assert(h.rnf0.cache[addr_dma].state == CacheLine::I);
  Line64 expected_merged = cpu_dirty;
  for (int i = 0; i < 16; ++i) expected_merged[i] = dma_ptl[i];
  assert(h.snf0.line_at(addr_dma) == expected_merged);
  uint32_t t_mchk = h.rnf1.issue_read(addr_dma, REQ_ReadShared, true, h.cyc);
  h.wait_read(h.rnf1, t_mchk);
  assert(h.rnf1.reads[t_mchk].data == expected_merged);
  h.drain(12);

  // 7c. RN-I WriteUniqueFull overwrites entire 64B line & invalidates RN-F1
  Line64 dma_full{};
  for (int i = 0; i < 64; ++i) dma_full[i] = static_cast<uint8_t>(0xc0 ^ (i * 5));
  uint32_t t_wuf = h.rni0.issue_write(addr_dma, REQ_WriteUniqueFull, 6, dma_full);
  h.wait_write(h.rni0, t_wuf);
  h.drain(12);
  assert(h.rnf1.cache[addr_dma].state == CacheLine::I);
  assert(h.snf0.line_at(addr_dma) == dma_full);

  // 7d. CMO CleanInvalid (TraceTag=1) & CleanShared & MakeInvalid across dirty/clean peers
  uint64_t addr_cmo = 0x80000240ULL;
  uint32_t t_cmo_r0 = h.rnf0.issue_read(addr_cmo, REQ_ReadUnique, true, h.cyc);
  h.wait_read(h.rnf0, t_cmo_r0);
  h.drain(10);
  Line64 cmo_dirty{};
  for (int i = 0; i < 64; ++i) cmo_dirty[i] = static_cast<uint8_t>(0x33 ^ (i * 7));
  h.rnf0.cache[addr_cmo].data = cmo_dirty;
  h.rnf0.cache[addr_cmo].state = CacheLine::UD;
  uint32_t t_ci = h.rnf1.issue_cmo(addr_cmo, REQ_CleanInvalid, /*trace_tag=*/true);
  h.wait_write(h.rnf1, t_ci);
  h.drain(10);
  assert(h.rnf0.cache[addr_cmo].state == CacheLine::I && "CleanInvalid must invalidate dirty peer");
  assert(h.snf0.line_at(addr_cmo) == cmo_dirty && "CleanInvalid must write back dirty peer to SN-F");
  assert(h.rnf1.writes[t_ci].comp_trace && "CleanInvalid Comp must preserve TraceTag=1");

  // CleanShared on dirty peer RN-F0 -> flushes dirty data to SN-F and clears peer
  uint32_t t_cmo_r1 = h.rnf0.issue_read(addr_cmo, REQ_ReadUnique, true, h.cyc);
  h.wait_read(h.rnf0, t_cmo_r1);
  h.drain(10);
  Line64 cmo_dirty2{};
  for (int i = 0; i < 64; ++i) cmo_dirty2[i] = static_cast<uint8_t>(0x77 ^ (i * 3));
  h.rnf0.cache[addr_cmo].data = cmo_dirty2;
  h.rnf0.cache[addr_cmo].state = CacheLine::UD;
  uint32_t t_cs = h.rnf1.issue_cmo(addr_cmo, REQ_CleanShared, /*trace_tag=*/true);
  h.wait_write(h.rnf1, t_cs);
  h.drain(10);
  assert(h.snf0.line_at(addr_cmo) == cmo_dirty2 && "CleanShared must write back dirty peer to SN-F");
  assert(h.rnf1.writes[t_cs].comp_trace && "CleanShared Comp must preserve TraceTag=1");

  // MakeInvalid on peer RN-F1 -> invalidates peer without overwriting memory
  uint32_t t_cmo_r2 = h.rnf1.issue_read(addr_cmo, REQ_ReadShared, true, h.cyc);
  h.wait_read(h.rnf1, t_cmo_r2);
  h.drain(10);
  uint32_t t_mi = h.rnf0.issue_cmo(addr_cmo, REQ_MakeInvalid, false);
  h.wait_write(h.rnf0, t_mi);
  h.drain(10);
  assert(h.rnf1.cache[addr_cmo].state == CacheLine::I && "MakeInvalid must invalidate peer");

  // 7e. Sub-line 4B Device WriteNoSnpPtl & ordered ReadNoSnp pass-through (exact addr[5:0], size, MemAttr, Order, CCID)
  uint64_t addr_dev = 0x80000294ULL; // byte offset 0x14 (beat 0, ccid=1, bytes 20..23)
  Line64 dev_wr{};
  dev_wr[20] = 0xde; dev_wr[21] = 0xad; dev_wr[22] = 0xbe; dev_wr[23] = 0xef;
  uint32_t t_dw = h.rni0.issue_write(addr_dev, REQ_WriteNoSnpPtl, /*size=*/2, dev_wr, /*be0=*/0x00f00000U, 0U, /*order=*/3, /*mem_attr=*/0x2);
  h.wait_write(h.rni0, t_dw);
  h.drain(10);
  assert(h.snf0.last_sub_wr_addr == addr_dev && "WriteNoSnpPtl must preserve exact addr[5:0]");
  assert(h.snf0.last_sub_wr_size == 2 && "WriteNoSnpPtl must preserve Size=2");
  assert(h.snf0.last_sub_wr_memattr == 0x0 && "WriteNoSnpPtl must normalize DeviceNonBufferable to ICN_SNF NormalNcNoEwa=0x0");
  assert(h.snf0.last_sub_wr_order == 0 && "WriteNoSnpPtl on ICN_SNF must use Order=NoOrder(0)");
  assert(h.snf0.last_sub_wr_ccid == 1 && "WriteNoSnpPtl WDAT must carry CCID=addr[5:4]=1");
  assert(h.snf0.line_at(addr_dev)[20] == 0xde && h.snf0.line_at(addr_dev)[23] == 0xef);

  uint32_t t_dr = h.rni0.issue_read(addr_dev, REQ_ReadNoSnp, false, h.cyc, false, /*size=*/2, /*order=*/3, /*mem_attr=*/0x2);
  h.wait_read(h.rni0, t_dr);
  for (int w = 0; w < 40 && !h.rni0.reads[t_dr].got_read_rcpt; ++w) h.step();
  h.drain(10);
  assert(h.snf0.last_sub_rd_addr == addr_dev && "ReadNoSnp must preserve exact addr[5:0]");
  assert(h.snf0.last_sub_rd_size == 2 && "ReadNoSnp must preserve Size=2");
  assert(h.snf0.last_sub_rd_memattr == 0x0 && "ReadNoSnp must normalize DeviceNonBufferable to ICN_SNF NormalNcNoEwa=0x0");
  assert(h.snf0.last_sub_rd_order == 1 && "ReadNoSnp on ICN_SNF must use legal Order=RequestAccepted(1)");
  assert(h.rni0.reads[t_dr].got_read_rcpt && "Ordered ReadNoSnp must deliver ReadReceipt to RN-I");
  assert(h.rni0.reads[t_dr].data[20] == 0xde && h.rni0.reads[t_dr].data[23] == 0xef);

  // 8. SN-F RetryAck + PCrdGrant retry flow with AllowRetry=1->0 and TraceTag=1 propagation
  uint64_t addr_retry = 0x80000300ULL;
  h.snf0.inject_retry_next = true;
  uint32_t t_rt = h.rnf0.issue_read(addr_retry, REQ_ReadShared, true, h.cyc, /*trace_tag=*/true);
  h.wait_read(h.rnf0, t_rt);
  assert(h.rnf0.reads[t_rt].data == h.snf0.line_at(addr_retry));
  assert(h.snf0.retries_injected == 1 && h.snf0.retries_observed == 1);
  assert(h.snf0.tracetag_observed >= 2);
  h.drain(12);

  // 8b. Back-to-back ordered ReadOnce (expCompAck=0, Order=RequestAccepted) strictly serialized until ReadReceipt
  uint64_t addr_ord0 = 0x80000340ULL;
  uint64_t addr_ord1 = 0x80000380ULL;
  uint32_t t_ord0 = h.rni0.issue_read(addr_ord0, REQ_ReadOnce, false, h.cyc);
  uint32_t t_ord1 = h.rni0.issue_read(addr_ord1, REQ_ReadOnce, false, h.cyc);
  h.wait_read(h.rni0, t_ord0);
  h.wait_read(h.rni0, t_ord1);
  assert(h.rni0.reads[t_ord0].data == h.snf0.line_at(addr_ord0));
  assert(h.rni0.reads[t_ord1].data == h.snf0.line_at(addr_ord1));
  assert(h.snf0.ordered_reads_seen >= 2);
  h.drain(12);

  // 8c. 12-request concurrent flood (4x RN-F0 + 4x RN-F1 + 4x RN-I0 simultaneously)
  // Saturates all 4 HN-F PoC entries + rnReqRx FIFO + Ring slots while forcing HN-F_MEM -> SN-F fetches:
  // proves zero circular Ring deadlock under heavy concurrent load!
  uint32_t flood_rnf0[4], flood_rnf1[4], flood_rni0[4];
  for (int k = 0; k < 4; ++k) {
    flood_rnf0[k] = h.rnf0.issue_read(0x80000400ULL + k * 64ULL, REQ_ReadShared, true, h.cyc);
    flood_rnf1[k] = h.rnf1.issue_read(0x80000500ULL + k * 64ULL, REQ_ReadUnique, true, h.cyc);
    flood_rni0[k] = h.rni0.issue_read(0x80000600ULL + k * 64ULL, REQ_ReadOnce, false, h.cyc);
  }
  for (int k = 0; k < 4; ++k) {
    h.wait_read(h.rnf0, flood_rnf0[k], 800);
    h.wait_read(h.rnf1, flood_rnf1[k], 800);
    h.wait_read(h.rni0, flood_rni0[k], 800);
    assert(h.rnf0.reads[flood_rnf0[k]].data == h.snf0.line_at(0x80000400ULL + k * 64ULL));
    assert(h.rnf1.reads[flood_rnf1[k]].data == h.snf0.line_at(0x80000500ULL + k * 64ULL));
    assert(h.rni0.reads[flood_rni0[k]].data == h.snf0.line_at(0x80000600ULL + k * 64ULL));
  }
  h.drain(16);

  // 9. Symmetric Link Deactivation on rnf0: RUN -> DEACTIVATE -> STOP with ZERO LCRDV in STOP
  bool rnf0_stopped = false;
  for (int c = 0; c < 64; ++c) {
    if (h.dut.rnf0_txReq_lcrdv) h.rnf0.tx_req.credits++;
    if (h.dut.rnf0_txRsp_lcrdv) h.rnf0.tx_rsp.credits++;
    if (h.dut.rnf0_txDat_lcrdv) h.rnf0.tx_dat.credits++;
    if (h.dut.rnf0_txLinkActiveAck == 0 && c > 4) {
      assert(!h.dut.rnf0_txReq_lcrdv && !h.dut.rnf0_txRsp_lcrdv && !h.dut.rnf0_txDat_lcrdv &&
             "ICN must NEVER emit LCRDV in STOP!");
      if (h.dut.rnf0_rxLinkActiveReq == 0) rnf0_stopped = true;
    }
    // Deassert rnf0 TX link request and return all TX credits via LCrdReturn (all-zero flit)
    h.dut.rnf0_txLinkActiveReq = 0;
    h.dut.rnf0_txSActive = (h.dut.rnf0_txLinkActiveAck || h.rnf0.tx_req.credits > 0 ||
                            h.rnf0.tx_rsp.credits > 0 || h.rnf0.tx_dat.credits > 0) ? 1 : 0;
    // Drain ICN -> rnf0 RX channel (accept LCrdReturn in DEACTIVATE)
    if (h.dut.rnf0_rxLinkActiveReq == 0 && !h.dut.rnf0_rxSnp_flitV && !h.dut.rnf0_rxRsp_flitV && !h.dut.rnf0_rxDat_flitV) {
      h.dut.rnf0_rxLinkActiveAck = 0;
    }
    h.dut.rnf0_rxSnp_lcrdv = 0; h.dut.rnf0_rxRsp_lcrdv = 0; h.dut.rnf0_rxDat_lcrdv = 0;
    auto ret_one = [](int& creds, uint8_t& pend, uint8_t& v, auto& flit) {
      clear_w(flit);
      if (creds > 0) { pend = 1; v = 1; creds--; }
      else { pend = 0; v = 0; }
    };
    ret_one(h.rnf0.tx_req.credits, h.dut.rnf0_txReq_flitPend, h.dut.rnf0_txReq_flitV, h.dut.rnf0_txReq_flit);
    ret_one(h.rnf0.tx_rsp.credits, h.dut.rnf0_txRsp_flitPend, h.dut.rnf0_txRsp_flitV, h.dut.rnf0_txRsp_flit);
    ret_one(h.rnf0.tx_dat.credits, h.dut.rnf0_txDat_flitPend, h.dut.rnf0_txDat_flitV, h.dut.rnf0_txDat_flit);
    h.tick_raw();
  }
  assert(rnf0_stopped && "ICN rnf0 port must cleanly reach symmetric STOP after peer deactivates!");

  printf(
    "{\"dmt_lat\": %llu, \"hnf_dat_during_dmt\": %llu, "
    "\"dct_sh_lat\": %llu, \"hnf_dat_during_dct\": %llu, "
    "\"dct_uq_lat\": %llu, \"par4_total\": %llu, "
    "\"hnf_snp_fwd_flits\": %llu, \"snf_dmt_reads\": %d}\n",
    static_cast<unsigned long long>(dmt_lat),
    static_cast<unsigned long long>(hnf_dat_during_dmt),
    static_cast<unsigned long long>(dct_sh_lat),
    static_cast<unsigned long long>(hnf_dat_during_dct),
    static_cast<unsigned long long>(dct_uq_lat),
    static_cast<unsigned long long>(par_total),
    static_cast<unsigned long long>(h.hnf_snp_fwd_flits),
    h.snf0.dmt_direct_reads
  );
  return 0;
}
"""


def _build_and_run_sim(
    work_dir: Path,
    *,
    topology: str,
    enable_dct: bool,
    enable_dmt: bool,
    pipeline_stages: int = 1,
) -> dict:
    chi = {
        "nodeIdBits": 7,
        "txnIdBits": 12,
        "addrBits": 48,
        "dataBits": 256,
        "lCreditDepth": 4,
        "pipelineStages": pipeline_stages,
        "enableDct": enable_dct,
        "enableDmt": enable_dmt,
        "enableFormalLayers": False,
    }
    hnf_sv = elaborate_chi_unit(
        generator="DitDahA1ChiHnf",
        param_dict={
            "chi": chi,
            "hnfNodeId": 16,
            "snfNodeId": 32,
            "rnfNodeIds": [0, 1],
            "rniNodeIds": [8],
            "pocEntries": 4,
            "dirEntries": 16,
            "enableFormalLayers": False,
        },
        out_dir=work_dir / "hnf",
        formal_layers=False,
        source_dir=_source_dir(),
    )
    icn_sv = elaborate_chi_unit(
        generator="DitDahA1ChiIcn",
        param_dict={
            "chi": chi,
            "topology": topology,
            "rnfNodeIds": [0, 1],
            "rniNodeIds": [8],
            "hnfNodeIds": [16],
            "snfNodeIds": [32],
            "samRanges": [{"name": "dram0", "base": "0x80000000", "size": "0x80000000"}],
            "samHnfIndex": [0],
            "enableFormalLayers": False,
        },
        out_dir=work_dir / "icn",
        formal_layers=False,
        source_dir=_source_dir(),
    )

    sim_dir = work_dir / "sim"
    sim_dir.mkdir(parents=True, exist_ok=True)
    sv_by_name: dict[str, Path] = {}
    for d in (hnf_sv, icn_sv):
        for p in sorted(d.glob("*.sv")):
            sv_by_name[p.name] = p

    top_sv = sim_dir / "chi_sim_top.sv"
    top_sv.write_text(CHI_SIM_TOP_SV)
    tb_cpp = sim_dir / "chi_multi_node_tb.cpp"
    tb_cpp.write_text(CHI_MULTI_NODE_CPP)

    obj_dir = sim_dir / "obj_dir"
    subprocess.run(
        [
            "verilator",
            "--cc",
            "--exe",
            "--build",
            "-j", "4",
            "-Wall",
            "-Wno-UNUSEDSIGNAL",
            "--top-module", "chi_sim_top",
            "--Mdir", str(obj_dir),
            str(top_sv),
            *[str(p) for _, p in sorted(sv_by_name.items())],
            str(tb_cpp),
        ],
        check=True,
    )

    run_args = [str(obj_dir / "Vchi_sim_top")]
    if not enable_dct:
        run_args.append("--no-dct")
    if not enable_dmt:
        run_args.append("--no-dmt")
    proc = subprocess.run(run_args, capture_output=True, text=True, check=True)
    return json.loads(proc.stdout.strip().splitlines()[-1])


@pytest.mark.parametrize("topology", ["Crossbar", "Ring"])
def test_chi_multi_node_dct_dmt_latency_benchmark_and_coherence(tmp_path: Path, topology: str) -> None:
    fast = _build_and_run_sim(
        tmp_path / f"{topology.lower()}_dct_dmt",
        topology=topology,
        enable_dct=True,
        enable_dmt=True,
        pipeline_stages=1,
    )
    relay = _build_and_run_sim(
        tmp_path / f"{topology.lower()}_relay",
        topology=topology,
        enable_dct=False,
        enable_dmt=False,
        pipeline_stages=1,
    )

    print(f"\n[{topology}] DCT+DMT={fast}\n[{topology}] RELAY  ={relay}")

    # True DMT must bypass HN-F DAT completely (0 flits) and beat non-DMT relay!
    assert fast["hnf_dat_during_dmt"] == 0, f"{topology}: DMT touched HN-F DAT: {fast}"
    assert relay["hnf_dat_during_dmt"] >= 4, f"{topology}: Relay did not traverse HN-F DAT: {relay}"
    assert fast["dmt_lat"] + 4 <= relay["dmt_lat"], (
        f"{topology}: DMT latency {fast['dmt_lat']} must beat non-DMT relay {relay['dmt_lat']} by >=4 cycles"
    )

    # True DCT must bypass HN-F DAT completely (0 flits) and beat relay by >=4 cycles!
    assert fast["hnf_dat_during_dct"] == 0, f"{topology}: DCT touched HN-F DAT: {fast}"
    assert fast["hnf_snp_fwd_flits"] >= 3, f"{topology}: Expected SnpSharedFwd/SnpUniqueFwd/SnpOnceFwd: {fast}"
    assert fast["dct_sh_lat"] + 4 <= relay["dct_sh_lat"], (
        f"{topology}: DCT ReadShared latency {fast['dct_sh_lat']} must beat relay {relay['dct_sh_lat']} by >=4 cycles"
    )
    assert fast["dct_uq_lat"] + 4 <= relay["dct_uq_lat"], (
        f"{topology}: DCT ReadUnique latency {fast['dct_uq_lat']} must beat relay {relay['dct_uq_lat']} by >=4 cycles"
    )
