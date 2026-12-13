# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Multi-cluster 2x2 C4 ring verification: formal, C2C/snoop-filter/L3 unit, 16H RVV SMP, and hart matrix."""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from time import monotonic

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(Path(__file__).resolve().parent))
from formal_slang import run_slang_sby_parallel


def build_rtl(config: dict, top: str, out_dir: Path, *, formal_layers: bool = False) -> Path:
    out_dir.mkdir(parents=True, exist_ok=True)
    cfg_path = out_dir / "input.json"
    cfg_path.write_text(json.dumps(config, indent=2) + "\n")
    rtl_dir = out_dir / "rtl"
    cmd = ["build-ditdah-a1", "--top", top, "--config", str(cfg_path), "--no-trace", "--output", str(rtl_dir)]
    cmd.append("--formal-layers" if formal_layers else "--no-formal-layers")
    subprocess.run(cmd, check=True, cwd=ROOT)
    return rtl_dir


def ring_config(harts: int = 16, l2_bytes: int = 262144, l3_bytes: int = 0, vector: bool = False,
                cluster_interconnect: bool = True, data_bits: int = 256) -> dict:
    cfg = {
        "hartCount": harts,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": l2_bytes if cluster_interconnect else 131072,
        "l3CacheBytes": l3_bytes if cluster_interconnect else 0,
        "clusterInterconnect": cluster_interconnect,
        "coherentDataBits": data_bits,
        "axiDataBits": data_bits,
        "virtualAddressBits": 48 if vector else 0,
        "enableUserMode": vector,
        "enableSupervisorMode": vector,
        "enableHypervisorMode": vector,
        "enableInterrupts": True,
        "enableCounters": True,
        "enableSstc": vector,
        "enableM": True,
        "enableA": True,
        "enableZawrs": True,
        "enableZicbom": True,
        "enableZicboz": True,
        "enableC": vector,
        "floatingPointBits": 64 if vector else 0,
        "enableVector": vector,
        "vectorVlen": 256,
        "vectorDlen": 128,
        "vectorMemBits": 128,
        "issueWidth": 3 if vector else 1,
        "loadQueueEntries": 2 if vector else 1,
        "pmpEntries": 16 if vector else 0,
        "localInterruptBase": "33554432",
        "memoryRegions": [
            {
                "base": "0",
                "size": "16777216",
                "readable": True,
                "writable": True,
                "executable": True,
                "device": False,
                "atomic": True,
                "dataCacheable": True,
            },
            {
                "base": "33554432",
                "size": "65536",
                "readable": True,
                "writable": True,
                "executable": False,
                "device": True,
                "atomic": False,
                "dataCacheable": False,
            },
        ],
    }
    if not vector:
        del cfg["enableVector"]
        del cfg["vectorVlen"]
        del cfg["vectorDlen"]
        del cfg["vectorMemBits"]
    return cfg


def verify_router_and_homenode_formal(work: Path) -> dict:
    """Compositional Bitwuzla formal proof of XY C4 Router and HomeNode (with negative controls)."""
    t0 = monotonic()
    case_dir = work / "formal"
    cfg = ring_config(harts=16, l2_bytes=262144, l3_bytes=0, vector=False)

    # 1. Router compositional proof: XY turn-free (no X->X, no Y->X, no Y->Y) + channel independence
    t_r = monotonic()
    r_dir = build_rtl(cfg, "DitDahA1ClusterRouter", case_dir / "router", formal_layers=True)
    r_gen_s = round(monotonic() - t_r, 2)
    r_sv = (r_dir / "DitDahA1ClusterRouter.sv").read_text()
    r_mut_text = re.sub(
        r"((?:wire|assign)\s+xOut_req_valid(?:_\d+)?\s*=\s*)",
        r"\1 1'b1 | ",
        r_sv,
        count=1,
    )
    assert r_mut_text != r_sv, "Failed to mutate router xOut_req_valid"

    # 2. HomeNode compositional proof: class-2 sink drain, line/txnId exclusion, stall locks
    t_h = monotonic()
    h_dir = build_rtl(cfg, "DitDahA1HomeNode", case_dir / "homenode", formal_layers=True)
    h_gen_s = round(monotonic() - t_h, 2)
    h_sv = (h_dir / "DitDahA1HomeNode.sv").read_text()
    assert "assign rn_datOut_ready = 1'h1;" in h_sv and "assign rn_rspOut_ready = 1'h1;" in h_sv
    assert "assign mem_datIn_ready = 1'h1;" in h_sv and "assign mem_rspIn_ready = 1'h1;" in h_sv
    h_mut_text = re.sub(
        r"(\bsnpLock\s*<=)\s*[^;]*~rn_snp_ready;",
        r"\1 1'h0;",
        h_sv,
        count=1,
    )
    assert h_mut_text != h_sv, "Failed to mutate HomeNode snpLock"

    tasks = run_slang_sby_parallel([
        dict(work_dir=case_dir / "router", rtl_dir=r_dir, top="DitDahA1ClusterRouter",
             tag="router_bmc", mode="bmc", depth=12, expect_pass=True),
        dict(work_dir=case_dir / "router", rtl_dir=r_dir, top="DitDahA1ClusterRouter",
             tag="router_cover", mode="cover", depth=12, expect_pass=True,
             include_safety=False, include_cover=True),
        dict(work_dir=case_dir / "router", rtl_dir=r_dir, top="DitDahA1ClusterRouter",
             tag="router_neg", mode="bmc", depth=6, expect_pass=False,
             mutated_files={"DitDahA1ClusterRouter.sv": r_mut_text}),
        dict(work_dir=case_dir / "homenode", rtl_dir=h_dir, top="DitDahA1HomeNode",
             tag="hn_bmc", mode="bmc", depth=10, expect_pass=True),
        dict(work_dir=case_dir / "homenode", rtl_dir=h_dir, top="DitDahA1HomeNode",
             tag="hn_cover", mode="cover", depth=12, expect_pass=True,
             include_safety=False, include_cover=True),
        dict(work_dir=case_dir / "homenode", rtl_dir=h_dir, top="DitDahA1HomeNode",
             tag="hn_neg", mode="bmc", depth=8, expect_pass=False,
             mutated_files={"DitDahA1HomeNode.sv": h_mut_text}),
    ])

    return {
        "routerBmcDepth12": "PASS",
        "routerCoverAndNegCtrl": "PASS",
        "homeNodeBmcDepth10": "PASS",
        "homeNodeCoverAndNegCtrl": "PASS",
        "routerRtlGenSeconds": r_gen_s,
        "homeNodeRtlGenSeconds": h_gen_s,
        "tasks": tasks,
        "elapsedSeconds": round(monotonic() - t0, 2),
    }


def verify_ring_c2c_and_l3_unit(work: Path) -> dict:
    """4-node 2x2 C4 Ring + 4 Home Nodes unit test: >95% snoop filtering, <=28c cross-cluster C2C, and 2 MiB L3 slice."""
    t0 = monotonic()
    results = {}
    for label, l3_bytes in (("snoop_filter_only", 0), ("sliced_l3_2mib", 2097152)):
        case_dir = work / f"ring_unit_{label}"
        cfg = ring_config(harts=16, l2_bytes=262144, l3_bytes=l3_bytes, vector=False)
        r_dir = build_rtl(cfg, "DitDahA1ClusterRouter", case_dir / "router")
        h_dir = build_rtl(cfg, "DitDahA1HomeNode", case_dir / "hn")

        tb = case_dir / "tb_ring.sv"
        has_l3 = 1 if l3_bytes > 0 else 0
        tb.write_text(f"""
`timescale 1ns/1ps
module tb_ring;
  logic clock = 0;
  logic reset = 1;
  always #5 clock = ~clock;

  // 4 cluster RN ports on the 2x2 C4 ring
  logic        rn_req_valid [0:3], rn_req_ready [0:3];
  logic [3:0]  rn_req_op [0:3], rn_req_src [0:3], rn_req_dst [0:3];
  logic [63:0] rn_req_addr [0:3];
  logic [5:0]  rn_req_txn [0:3];
  logic        rn_req_wr [0:3];

  logic        rn_snp_valid [0:3], rn_snp_ready [0:3];
  logic [2:0]  rn_snp_op [0:3];
  logic [63:0] rn_snp_addr [0:3];
  logic [5:0]  rn_snp_txn [0:3];
  logic [3:0]  rn_snp_src [0:3], rn_snp_dst [0:3], rn_snp_fwd [0:3];
  logic        rn_snp_ret [0:3], rn_snp_inv [0:3];

  logic        rn_rspOut_valid [0:3], rn_rspOut_ready [0:3];
  logic [2:0]  rn_rspOut_op [0:3];
  logic [5:0]  rn_rspOut_txn [0:3];
  logic [3:0]  rn_rspOut_src [0:3], rn_rspOut_dst [0:3];
  logic        rn_rspOut_excl [0:3], rn_rspOut_dirty [0:3];

  logic        rn_rspIn_valid [0:3];
  logic [2:0]  rn_rspIn_op [0:3];
  logic [5:0]  rn_rspIn_txn [0:3];
  logic [3:0]  rn_rspIn_src [0:3], rn_rspIn_dst [0:3];

  logic        rn_datOut_valid [0:3], rn_datOut_ready [0:3];
  logic [2:0]  rn_datOut_op [0:3];
  logic [5:0]  rn_datOut_txn [0:3];
  logic [3:0]  rn_datOut_src [0:3], rn_datOut_dst [0:3];
  logic        rn_datOut_beat [0:3], rn_datOut_last [0:3], rn_datOut_dirty [0:3];
  logic [255:0] rn_datOut_data [0:3];

  logic        rn_datIn_valid [0:3];
  logic [2:0]  rn_datIn_op [0:3];
  logic [5:0]  rn_datIn_txn [0:3];
  logic [3:0]  rn_datIn_src [0:3], rn_datIn_dst [0:3];
  logic        rn_datIn_beat [0:3], rn_datIn_last [0:3], rn_datIn_dirty [0:3];
  logic [255:0] rn_datIn_data [0:3];

  // Router <-> HN links
  logic        hn_req_v [0:3], hn_req_r [0:3], hn_snp_v [0:3], hn_snp_r [0:3];
  logic [3:0]  hn_req_op [0:3], hn_req_src [0:3], hn_req_dst [0:3];
  logic [63:0] hn_req_addr [0:3], hn_req_data [0:3], hn_snp_addr [0:3];
  logic [5:0]  hn_req_txn [0:3], hn_snp_txn [0:3];
  logic [2:0]  hn_req_sz [0:3], hn_snp_op [0:3];
  logic [7:0]  hn_req_mask [0:3];
  logic [4:0]  hn_req_aop [0:3];
  logic [1:0]  hn_req_pbmt [0:3], hn_req_cop [0:3];
  logic        hn_req_fetch [0:3], hn_req_priv [0:3], hn_req_sc [0:3], hn_req_wr [0:3];
  logic [3:0]  hn_snp_src [0:3], hn_snp_dst [0:3], hn_snp_fwd [0:3];
  logic        hn_snp_ret [0:3], hn_snp_inv [0:3];

  logic        hn_rspOut_v [0:3], hn_rspOut_r [0:3], hn_rspIn_v [0:3], hn_rspIn_r [0:3];
  logic [2:0]  hn_rspOut_op [0:3], hn_rspIn_op [0:3];
  logic [5:0]  hn_rspOut_txn [0:3], hn_rspIn_txn [0:3];
  logic [3:0]  hn_rspOut_src [0:3], hn_rspOut_dst [0:3], hn_rspIn_src [0:3], hn_rspIn_dst [0:3];
  logic        hn_rspOut_flt [0:3], hn_rspOut_excl [0:3], hn_rspOut_drt [0:3];
  logic        hn_rspIn_flt [0:3], hn_rspIn_excl [0:3], hn_rspIn_drt [0:3];

  logic        hn_datOut_v [0:3], hn_datOut_r [0:3], hn_datIn_v [0:3], hn_datIn_r [0:3];
  logic [2:0]  hn_datOut_op [0:3], hn_datIn_op [0:3];
  logic [5:0]  hn_datOut_txn [0:3], hn_datIn_txn [0:3];
  logic [3:0]  hn_datOut_src [0:3], hn_datOut_dst [0:3], hn_datIn_src [0:3], hn_datIn_dst [0:3];
  logic        hn_datOut_bt [0:3], hn_datOut_lst [0:3], hn_datOut_drt [0:3], hn_datOut_flt [0:3], hn_datOut_exc [0:3];
  logic        hn_datIn_bt [0:3], hn_datIn_lst [0:3], hn_datIn_drt [0:3], hn_datIn_flt [0:3], hn_datIn_exc [0:3];
  logic [255:0] hn_datOut_d [0:3], hn_datIn_d [0:3];
  logic [31:0]  hn_datOut_m [0:3], hn_datIn_m [0:3];

  // Inter-router X and Y hops
  logic        xO_req_v [0:3], xO_req_r [0:3], xO_snp_v [0:3], xO_snp_r [0:3], xO_rsp_v [0:3], xO_rsp_r [0:3], xO_dat_v [0:3], xO_dat_r [0:3];
  logic [3:0]  xO_req_op [0:3], xO_req_src [0:3], xO_req_dst [0:3];
  logic [63:0] xO_req_addr [0:3], xO_req_data [0:3], xO_snp_addr [0:3];
  logic [5:0]  xO_req_txn [0:3], xO_snp_txn [0:3], xO_rsp_txn [0:3], xO_dat_txn [0:3];
  logic [2:0]  xO_req_sz [0:3], xO_snp_op [0:3], xO_rsp_op [0:3], xO_dat_op [0:3];
  logic [7:0]  xO_req_mask [0:3]; logic [4:0] xO_req_aop [0:3]; logic [1:0] xO_req_pbmt [0:3], xO_req_cop [0:3];
  logic        xO_req_fetch [0:3], xO_req_priv [0:3], xO_req_sc [0:3], xO_req_wr [0:3];
  logic [3:0]  xO_snp_src [0:3], xO_snp_dst [0:3], xO_snp_fwd [0:3], xO_rsp_src [0:3], xO_rsp_dst [0:3], xO_dat_src [0:3], xO_dat_dst [0:3];
  logic        xO_snp_ret [0:3], xO_snp_inv [0:3], xO_rsp_flt [0:3], xO_rsp_exc [0:3], xO_rsp_drt [0:3];
  logic        xO_dat_bt [0:3], xO_dat_lst [0:3], xO_dat_drt [0:3], xO_dat_flt [0:3], xO_dat_exc [0:3];
  logic [255:0] xO_dat_d [0:3]; logic [31:0] xO_dat_m [0:3];

  logic        yO_req_v [0:3], yO_req_r [0:3], yO_snp_v [0:3], yO_snp_r [0:3], yO_rsp_v [0:3], yO_rsp_r [0:3], yO_dat_v [0:3], yO_dat_r [0:3];
  logic [3:0]  yO_req_op [0:3], yO_req_src [0:3], yO_req_dst [0:3];
  logic [63:0] yO_req_addr [0:3], yO_req_data [0:3], yO_snp_addr [0:3];
  logic [5:0]  yO_req_txn [0:3], yO_snp_txn [0:3], yO_rsp_txn [0:3], yO_dat_txn [0:3];
  logic [2:0]  yO_req_sz [0:3], yO_snp_op [0:3], yO_rsp_op [0:3], yO_dat_op [0:3];
  logic [7:0]  yO_req_mask [0:3]; logic [4:0] yO_req_aop [0:3]; logic [1:0] yO_req_pbmt [0:3], yO_req_cop [0:3];
  logic        yO_req_fetch [0:3], yO_req_priv [0:3], yO_req_sc [0:3], yO_req_wr [0:3];
  logic [3:0]  yO_snp_src [0:3], yO_snp_dst [0:3], yO_snp_fwd [0:3], yO_rsp_src [0:3], yO_rsp_dst [0:3], yO_dat_src [0:3], yO_dat_dst [0:3];
  logic        yO_snp_ret [0:3], yO_snp_inv [0:3], yO_rsp_flt [0:3], yO_rsp_exc [0:3], yO_rsp_drt [0:3];
  logic        yO_dat_bt [0:3], yO_dat_lst [0:3], yO_dat_drt [0:3], yO_dat_flt [0:3], yO_dat_exc [0:3];
  logic [255:0] yO_dat_d [0:3]; logic [31:0] yO_dat_m [0:3];

  // HN memory-side ports
  logic        mem_req_v [0:3], mem_req_r [0:3];
  logic [3:0]  mem_req_op [0:3];
  logic [63:0] mem_req_addr [0:3];
  logic [5:0]  mem_req_txn [0:3];
  logic        mem_datOut_v [0:3], mem_datOut_r [0:3], mem_datOut_bt [0:3], mem_datOut_lst [0:3];
  logic [5:0]  mem_datOut_txn [0:3];
  logic [255:0] mem_datOut_d [0:3];
  logic        mem_datIn_v [0:3], mem_datIn_bt [0:3], mem_datIn_lst [0:3];
  logic [5:0]  mem_datIn_txn [0:3];
  logic [255:0] mem_datIn_d [0:3];
  logic        mem_rspIn_v [0:3];
  logic [5:0]  mem_rspIn_txn [0:3];
  logic [2:0]  hn_active [0:3];
  logic        hn_snp_pulse [0:3], hn_l3_hit [0:3];

  // X partner: 0<->1, 2<->3; Y partner: 0<->3, 1<->2
  localparam int XP [0:3] = '{{1, 0, 3, 2}};
  localparam int YP [0:3] = '{{3, 2, 1, 0}};

  genvar g;
  generate
    for (g = 0; g < 4; g = g + 1) begin : st
      DitDahA1ClusterRouter r (
        .clock(clock), .reset(reset), .nodeId(g[1:0]),
        .rn_req_ready(rn_req_ready[g]), .rn_req_valid(rn_req_valid[g]),
        .rn_req_bits_opcode(rn_req_op[g]), .rn_req_bits_addr(rn_req_addr[g]), .rn_req_bits_txnId(rn_req_txn[g]),
        .rn_req_bits_srcId(rn_req_src[g]), .rn_req_bits_dstId(rn_req_dst[g]), .rn_req_bits_size(3'd6),
        .rn_req_bits_mask(8'hFF), .rn_req_bits_data(64'h0), .rn_req_bits_atomicOp(5'd0),
        .rn_req_bits_pbmt(2'd0), .rn_req_bits_fetch(1'b0), .rn_req_bits_privileged(1'b1),
        .rn_req_bits_scEligible(1'b0), .rn_req_bits_write(rn_req_wr[g]), .rn_req_bits_cacheOp(2'd0),
        .rn_snp_ready(rn_snp_ready[g]), .rn_snp_valid(rn_snp_valid[g]),
        .rn_snp_bits_opcode(rn_snp_op[g]), .rn_snp_bits_addr(rn_snp_addr[g]), .rn_snp_bits_txnId(rn_snp_txn[g]),
        .rn_snp_bits_srcId(rn_snp_src[g]), .rn_snp_bits_dstId(rn_snp_dst[g]), .rn_snp_bits_fwdId(rn_snp_fwd[g]),
        .rn_snp_bits_retToSrc(rn_snp_ret[g]), .rn_snp_bits_invalidate(rn_snp_inv[g]),
        .rn_rspOut_ready(rn_rspOut_ready[g]), .rn_rspOut_valid(rn_rspOut_valid[g]),
        .rn_rspOut_bits_opcode(rn_rspOut_op[g]), .rn_rspOut_bits_txnId(rn_rspOut_txn[g]),
        .rn_rspOut_bits_srcId(rn_rspOut_src[g]), .rn_rspOut_bits_dstId(rn_rspOut_dst[g]),
        .rn_rspOut_bits_fault(1'b0), .rn_rspOut_bits_exclusiveOk(rn_rspOut_excl[g]), .rn_rspOut_bits_dirty(rn_rspOut_dirty[g]),
        .rn_rspIn_ready(1'b1), .rn_rspIn_valid(rn_rspIn_valid[g]),
        .rn_rspIn_bits_opcode(rn_rspIn_op[g]), .rn_rspIn_bits_txnId(rn_rspIn_txn[g]),
        .rn_rspIn_bits_srcId(rn_rspIn_src[g]), .rn_rspIn_bits_dstId(rn_rspIn_dst[g]),
        .rn_rspIn_bits_fault(), .rn_rspIn_bits_exclusiveOk(), .rn_rspIn_bits_dirty(),
        .rn_datOut_ready(rn_datOut_ready[g]), .rn_datOut_valid(rn_datOut_valid[g]),
        .rn_datOut_bits_opcode(rn_datOut_op[g]), .rn_datOut_bits_txnId(rn_datOut_txn[g]),
        .rn_datOut_bits_srcId(rn_datOut_src[g]), .rn_datOut_bits_dstId(rn_datOut_dst[g]),
        .rn_datOut_bits_beat(rn_datOut_beat[g]), .rn_datOut_bits_last(rn_datOut_last[g]),
        .rn_datOut_bits_data(rn_datOut_data[g]), .rn_datOut_bits_mask(32'hFFFFFFFF),
        .rn_datOut_bits_dirty(rn_datOut_dirty[g]), .rn_datOut_bits_fault(1'b0), .rn_datOut_bits_exclusiveOk(1'b0),
        .rn_datIn_ready(1'b1), .rn_datIn_valid(rn_datIn_valid[g]),
        .rn_datIn_bits_opcode(rn_datIn_op[g]), .rn_datIn_bits_txnId(rn_datIn_txn[g]),
        .rn_datIn_bits_srcId(rn_datIn_src[g]), .rn_datIn_bits_dstId(rn_datIn_dst[g]),
        .rn_datIn_bits_beat(rn_datIn_beat[g]), .rn_datIn_bits_last(rn_datIn_last[g]),
        .rn_datIn_bits_data(rn_datIn_data[g]), .rn_datIn_bits_mask(),
        .rn_datIn_bits_dirty(rn_datIn_dirty[g]), .rn_datIn_bits_fault(), .rn_datIn_bits_exclusiveOk(),

        .hn_req_ready(hn_req_r[g]), .hn_req_valid(hn_req_v[g]),
        .hn_req_bits_opcode(hn_req_op[g]), .hn_req_bits_addr(hn_req_addr[g]), .hn_req_bits_txnId(hn_req_txn[g]),
        .hn_req_bits_srcId(hn_req_src[g]), .hn_req_bits_dstId(hn_req_dst[g]), .hn_req_bits_size(hn_req_sz[g]),
        .hn_req_bits_mask(hn_req_mask[g]), .hn_req_bits_data(hn_req_data[g]), .hn_req_bits_atomicOp(hn_req_aop[g]),
        .hn_req_bits_pbmt(hn_req_pbmt[g]), .hn_req_bits_fetch(hn_req_fetch[g]), .hn_req_bits_privileged(hn_req_priv[g]),
        .hn_req_bits_scEligible(hn_req_sc[g]), .hn_req_bits_write(hn_req_wr[g]), .hn_req_bits_cacheOp(hn_req_cop[g]),
        .hn_snp_ready(hn_snp_r[g]), .hn_snp_valid(hn_snp_v[g]),
        .hn_snp_bits_opcode(hn_snp_op[g]), .hn_snp_bits_addr(hn_snp_addr[g]), .hn_snp_bits_txnId(hn_snp_txn[g]),
        .hn_snp_bits_srcId(hn_snp_src[g]), .hn_snp_bits_dstId(hn_snp_dst[g]), .hn_snp_bits_fwdId(hn_snp_fwd[g]),
        .hn_snp_bits_retToSrc(hn_snp_ret[g]), .hn_snp_bits_invalidate(hn_snp_inv[g]),
        .hn_rspOut_ready(hn_rspOut_r[g]), .hn_rspOut_valid(hn_rspOut_v[g]),
        .hn_rspOut_bits_opcode(hn_rspOut_op[g]), .hn_rspOut_bits_txnId(hn_rspOut_txn[g]),
        .hn_rspOut_bits_srcId(hn_rspOut_src[g]), .hn_rspOut_bits_dstId(hn_rspOut_dst[g]),
        .hn_rspOut_bits_fault(hn_rspOut_flt[g]), .hn_rspOut_bits_exclusiveOk(hn_rspOut_excl[g]), .hn_rspOut_bits_dirty(hn_rspOut_drt[g]),
        .hn_rspIn_ready(hn_rspIn_r[g]), .hn_rspIn_valid(hn_rspIn_v[g]),
        .hn_rspIn_bits_opcode(hn_rspIn_op[g]), .hn_rspIn_bits_txnId(hn_rspIn_txn[g]),
        .hn_rspIn_bits_srcId(hn_rspIn_src[g]), .hn_rspIn_bits_dstId(hn_rspIn_dst[g]),
        .hn_rspIn_bits_fault(hn_rspIn_flt[g]), .hn_rspIn_bits_exclusiveOk(hn_rspIn_excl[g]), .hn_rspIn_bits_dirty(hn_rspIn_drt[g]),
        .hn_datOut_ready(hn_datOut_r[g]), .hn_datOut_valid(hn_datOut_v[g]),
        .hn_datOut_bits_opcode(hn_datOut_op[g]), .hn_datOut_bits_txnId(hn_datOut_txn[g]),
        .hn_datOut_bits_srcId(hn_datOut_src[g]), .hn_datOut_bits_dstId(hn_datOut_dst[g]),
        .hn_datOut_bits_beat(hn_datOut_bt[g]), .hn_datOut_bits_last(hn_datOut_lst[g]),
        .hn_datOut_bits_data(hn_datOut_d[g]), .hn_datOut_bits_mask(hn_datOut_m[g]),
        .hn_datOut_bits_dirty(hn_datOut_drt[g]), .hn_datOut_bits_fault(hn_datOut_flt[g]), .hn_datOut_bits_exclusiveOk(hn_datOut_exc[g]),
        .hn_datIn_ready(hn_datIn_r[g]), .hn_datIn_valid(hn_datIn_v[g]),
        .hn_datIn_bits_opcode(hn_datIn_op[g]), .hn_datIn_bits_txnId(hn_datIn_txn[g]),
        .hn_datIn_bits_srcId(hn_datIn_src[g]), .hn_datIn_bits_dstId(hn_datIn_dst[g]),
        .hn_datIn_bits_beat(hn_datIn_bt[g]), .hn_datIn_bits_last(hn_datIn_lst[g]),
        .hn_datIn_bits_data(hn_datIn_d[g]), .hn_datIn_bits_mask(hn_datIn_m[g]),
        .hn_datIn_bits_dirty(hn_datIn_drt[g]), .hn_datIn_bits_fault(hn_datIn_flt[g]), .hn_datIn_bits_exclusiveOk(hn_datIn_exc[g]),

        .xOut_req_ready(xO_req_r[g]), .xOut_req_valid(xO_req_v[g]),
        .xOut_req_bits_opcode(xO_req_op[g]), .xOut_req_bits_addr(xO_req_addr[g]), .xOut_req_bits_txnId(xO_req_txn[g]),
        .xOut_req_bits_srcId(xO_req_src[g]), .xOut_req_bits_dstId(xO_req_dst[g]), .xOut_req_bits_size(xO_req_sz[g]),
        .xOut_req_bits_mask(xO_req_mask[g]), .xOut_req_bits_data(xO_req_data[g]), .xOut_req_bits_atomicOp(xO_req_aop[g]),
        .xOut_req_bits_pbmt(xO_req_pbmt[g]), .xOut_req_bits_fetch(xO_req_fetch[g]), .xOut_req_bits_privileged(xO_req_priv[g]),
        .xOut_req_bits_scEligible(xO_req_sc[g]), .xOut_req_bits_write(xO_req_wr[g]), .xOut_req_bits_cacheOp(xO_req_cop[g]),
        .xOut_snp_ready(xO_snp_r[g]), .xOut_snp_valid(xO_snp_v[g]),
        .xOut_snp_bits_opcode(xO_snp_op[g]), .xOut_snp_bits_addr(xO_snp_addr[g]), .xOut_snp_bits_txnId(xO_snp_txn[g]),
        .xOut_snp_bits_srcId(xO_snp_src[g]), .xOut_snp_bits_dstId(xO_snp_dst[g]), .xOut_snp_bits_fwdId(xO_snp_fwd[g]),
        .xOut_snp_bits_retToSrc(xO_snp_ret[g]), .xOut_snp_bits_invalidate(xO_snp_inv[g]),
        .xOut_rsp_ready(xO_rsp_r[g]), .xOut_rsp_valid(xO_rsp_v[g]),
        .xOut_rsp_bits_opcode(xO_rsp_op[g]), .xOut_rsp_bits_txnId(xO_rsp_txn[g]),
        .xOut_rsp_bits_srcId(xO_rsp_src[g]), .xOut_rsp_bits_dstId(xO_rsp_dst[g]),
        .xOut_rsp_bits_fault(xO_rsp_flt[g]), .xOut_rsp_bits_exclusiveOk(xO_rsp_exc[g]), .xOut_rsp_bits_dirty(xO_rsp_drt[g]),
        .xOut_dat_ready(xO_dat_r[g]), .xOut_dat_valid(xO_dat_v[g]),
        .xOut_dat_bits_opcode(xO_dat_op[g]), .xOut_dat_bits_txnId(xO_dat_txn[g]),
        .xOut_dat_bits_srcId(xO_dat_src[g]), .xOut_dat_bits_dstId(xO_dat_dst[g]),
        .xOut_dat_bits_beat(xO_dat_bt[g]), .xOut_dat_bits_last(xO_dat_lst[g]),
        .xOut_dat_bits_data(xO_dat_d[g]), .xOut_dat_bits_mask(xO_dat_m[g]),
        .xOut_dat_bits_dirty(xO_dat_drt[g]), .xOut_dat_bits_fault(xO_dat_flt[g]), .xOut_dat_bits_exclusiveOk(xO_dat_exc[g]),

        .xIn_req_ready(xO_req_r[XP[g]]), .xIn_req_valid(xO_req_v[XP[g]]),
        .xIn_req_bits_opcode(xO_req_op[XP[g]]), .xIn_req_bits_addr(xO_req_addr[XP[g]]), .xIn_req_bits_txnId(xO_req_txn[XP[g]]),
        .xIn_req_bits_srcId(xO_req_src[XP[g]]), .xIn_req_bits_dstId(xO_req_dst[XP[g]]), .xIn_req_bits_size(xO_req_sz[XP[g]]),
        .xIn_req_bits_mask(xO_req_mask[XP[g]]), .xIn_req_bits_data(xO_req_data[XP[g]]), .xIn_req_bits_atomicOp(xO_req_aop[XP[g]]),
        .xIn_req_bits_pbmt(xO_req_pbmt[XP[g]]), .xIn_req_bits_fetch(xO_req_fetch[XP[g]]), .xIn_req_bits_privileged(xO_req_priv[XP[g]]),
        .xIn_req_bits_scEligible(xO_req_sc[XP[g]]), .xIn_req_bits_write(xO_req_wr[XP[g]]), .xIn_req_bits_cacheOp(xO_req_cop[XP[g]]),
        .xIn_snp_ready(xO_snp_r[XP[g]]), .xIn_snp_valid(xO_snp_v[XP[g]]),
        .xIn_snp_bits_opcode(xO_snp_op[XP[g]]), .xIn_snp_bits_addr(xO_snp_addr[XP[g]]), .xIn_snp_bits_txnId(xO_snp_txn[XP[g]]),
        .xIn_snp_bits_srcId(xO_snp_src[XP[g]]), .xIn_snp_bits_dstId(xO_snp_dst[XP[g]]), .xIn_snp_bits_fwdId(xO_snp_fwd[XP[g]]),
        .xIn_snp_bits_retToSrc(xO_snp_ret[XP[g]]), .xIn_snp_bits_invalidate(xO_snp_inv[XP[g]]),
        .xIn_rsp_ready(xO_rsp_r[XP[g]]), .xIn_rsp_valid(xO_rsp_v[XP[g]]),
        .xIn_rsp_bits_opcode(xO_rsp_op[XP[g]]), .xIn_rsp_bits_txnId(xO_rsp_txn[XP[g]]),
        .xIn_rsp_bits_srcId(xO_rsp_src[XP[g]]), .xIn_rsp_bits_dstId(xO_rsp_dst[XP[g]]),
        .xIn_rsp_bits_fault(xO_rsp_flt[XP[g]]), .xIn_rsp_bits_exclusiveOk(xO_rsp_exc[XP[g]]), .xIn_rsp_bits_dirty(xO_rsp_drt[XP[g]]),
        .xIn_dat_ready(xO_dat_r[XP[g]]), .xIn_dat_valid(xO_dat_v[XP[g]]),
        .xIn_dat_bits_opcode(xO_dat_op[XP[g]]), .xIn_dat_bits_txnId(xO_dat_txn[XP[g]]),
        .xIn_dat_bits_srcId(xO_dat_src[XP[g]]), .xIn_dat_bits_dstId(xO_dat_dst[XP[g]]),
        .xIn_dat_bits_beat(xO_dat_bt[XP[g]]), .xIn_dat_bits_last(xO_dat_lst[XP[g]]),
        .xIn_dat_bits_data(xO_dat_d[XP[g]]), .xIn_dat_bits_mask(xO_dat_m[XP[g]]),
        .xIn_dat_bits_dirty(xO_dat_drt[XP[g]]), .xIn_dat_bits_fault(xO_dat_flt[XP[g]]), .xIn_dat_bits_exclusiveOk(xO_dat_exc[XP[g]]),

        .yOut_req_ready(yO_req_r[g]), .yOut_req_valid(yO_req_v[g]),
        .yOut_req_bits_opcode(yO_req_op[g]), .yOut_req_bits_addr(yO_req_addr[g]), .yOut_req_bits_txnId(yO_req_txn[g]),
        .yOut_req_bits_srcId(yO_req_src[g]), .yOut_req_bits_dstId(yO_req_dst[g]), .yOut_req_bits_size(yO_req_sz[g]),
        .yOut_req_bits_mask(yO_req_mask[g]), .yOut_req_bits_data(yO_req_data[g]), .yOut_req_bits_atomicOp(yO_req_aop[g]),
        .yOut_req_bits_pbmt(yO_req_pbmt[g]), .yOut_req_bits_fetch(yO_req_fetch[g]), .yOut_req_bits_privileged(yO_req_priv[g]),
        .yOut_req_bits_scEligible(yO_req_sc[g]), .yOut_req_bits_write(yO_req_wr[g]), .yOut_req_bits_cacheOp(yO_req_cop[g]),
        .yOut_snp_ready(yO_snp_r[g]), .yOut_snp_valid(yO_snp_v[g]),
        .yOut_snp_bits_opcode(yO_snp_op[g]), .yOut_snp_bits_addr(yO_snp_addr[g]), .yOut_snp_bits_txnId(yO_snp_txn[g]),
        .yOut_snp_bits_srcId(yO_snp_src[g]), .yOut_snp_bits_dstId(yO_snp_dst[g]), .yOut_snp_bits_fwdId(yO_snp_fwd[g]),
        .yOut_snp_bits_retToSrc(yO_snp_ret[g]), .yOut_snp_bits_invalidate(yO_snp_inv[g]),
        .yOut_rsp_ready(yO_rsp_r[g]), .yOut_rsp_valid(yO_rsp_v[g]),
        .yOut_rsp_bits_opcode(yO_rsp_op[g]), .yOut_rsp_bits_txnId(yO_rsp_txn[g]),
        .yOut_rsp_bits_srcId(yO_rsp_src[g]), .yOut_rsp_bits_dstId(yO_rsp_dst[g]),
        .yOut_rsp_bits_fault(yO_rsp_flt[g]), .yOut_rsp_bits_exclusiveOk(yO_rsp_exc[g]), .yOut_rsp_bits_dirty(yO_rsp_drt[g]),
        .yOut_dat_ready(yO_dat_r[g]), .yOut_dat_valid(yO_dat_v[g]),
        .yOut_dat_bits_opcode(yO_dat_op[g]), .yOut_dat_bits_txnId(yO_dat_txn[g]),
        .yOut_dat_bits_srcId(yO_dat_src[g]), .yOut_dat_bits_dstId(yO_dat_dst[g]),
        .yOut_dat_bits_beat(yO_dat_bt[g]), .yOut_dat_bits_last(yO_dat_lst[g]),
        .yOut_dat_bits_data(yO_dat_d[g]), .yOut_dat_bits_mask(yO_dat_m[g]),
        .yOut_dat_bits_dirty(yO_dat_drt[g]), .yOut_dat_bits_fault(yO_dat_flt[g]), .yOut_dat_bits_exclusiveOk(yO_dat_exc[g]),

        .yIn_req_ready(yO_req_r[YP[g]]), .yIn_req_valid(yO_req_v[YP[g]]),
        .yIn_req_bits_opcode(yO_req_op[YP[g]]), .yIn_req_bits_addr(yO_req_addr[YP[g]]), .yIn_req_bits_txnId(yO_req_txn[YP[g]]),
        .yIn_req_bits_srcId(yO_req_src[YP[g]]), .yIn_req_bits_dstId(yO_req_dst[YP[g]]), .yIn_req_bits_size(yO_req_sz[YP[g]]),
        .yIn_req_bits_mask(yO_req_mask[YP[g]]), .yIn_req_bits_data(yO_req_data[YP[g]]), .yIn_req_bits_atomicOp(yO_req_aop[YP[g]]),
        .yIn_req_bits_pbmt(yO_req_pbmt[YP[g]]), .yIn_req_bits_fetch(yO_req_fetch[YP[g]]), .yIn_req_bits_privileged(yO_req_priv[YP[g]]),
        .yIn_req_bits_scEligible(yO_req_sc[YP[g]]), .yIn_req_bits_write(yO_req_wr[YP[g]]), .yIn_req_bits_cacheOp(yO_req_cop[YP[g]]),
        .yIn_snp_ready(yO_snp_r[YP[g]]), .yIn_snp_valid(yO_snp_v[YP[g]]),
        .yIn_snp_bits_opcode(yO_snp_op[YP[g]]), .yIn_snp_bits_addr(yO_snp_addr[YP[g]]), .yIn_snp_bits_txnId(yO_snp_txn[YP[g]]),
        .yIn_snp_bits_srcId(yO_snp_src[YP[g]]), .yIn_snp_bits_dstId(yO_snp_dst[YP[g]]), .yIn_snp_bits_fwdId(yO_snp_fwd[YP[g]]),
        .yIn_snp_bits_retToSrc(yO_snp_ret[YP[g]]), .yIn_snp_bits_invalidate(yO_snp_inv[YP[g]]),
        .yIn_rsp_ready(yO_rsp_r[YP[g]]), .yIn_rsp_valid(yO_rsp_v[YP[g]]),
        .yIn_rsp_bits_opcode(yO_rsp_op[YP[g]]), .yIn_rsp_bits_txnId(yO_rsp_txn[YP[g]]),
        .yIn_rsp_bits_srcId(yO_rsp_src[YP[g]]), .yIn_rsp_bits_dstId(yO_rsp_dst[YP[g]]),
        .yIn_rsp_bits_fault(yO_rsp_flt[YP[g]]), .yIn_rsp_bits_exclusiveOk(yO_rsp_exc[YP[g]]), .yIn_rsp_bits_dirty(yO_rsp_drt[YP[g]]),
        .yIn_dat_ready(yO_dat_r[YP[g]]), .yIn_dat_valid(yO_dat_v[YP[g]]),
        .yIn_dat_bits_opcode(yO_dat_op[YP[g]]), .yIn_dat_bits_txnId(yO_dat_txn[YP[g]]),
        .yIn_dat_bits_srcId(yO_dat_src[YP[g]]), .yIn_dat_bits_dstId(yO_dat_dst[YP[g]]),
        .yIn_dat_bits_beat(yO_dat_bt[YP[g]]), .yIn_dat_bits_last(yO_dat_lst[YP[g]]),
        .yIn_dat_bits_data(yO_dat_d[YP[g]]), .yIn_dat_bits_mask(yO_dat_m[YP[g]]),
        .yIn_dat_bits_dirty(yO_dat_drt[YP[g]]), .yIn_dat_bits_fault(yO_dat_flt[YP[g]]), .yIn_dat_bits_exclusiveOk(yO_dat_exc[YP[g]])
      );

      DitDahA1HomeNode hn (
        .clock(clock), .reset(reset), .hnId(g[1:0]),
        .rn_req_ready(hn_req_r[g]), .rn_req_valid(hn_req_v[g]),
        .rn_req_bits_opcode(hn_req_op[g]), .rn_req_bits_addr(hn_req_addr[g]), .rn_req_bits_txnId(hn_req_txn[g]),
        .rn_req_bits_srcId(hn_req_src[g]), .rn_req_bits_dstId(hn_req_dst[g]), .rn_req_bits_size(hn_req_sz[g]),
        .rn_req_bits_mask(hn_req_mask[g]), .rn_req_bits_data(hn_req_data[g]), .rn_req_bits_atomicOp(hn_req_aop[g]),
        .rn_req_bits_pbmt(hn_req_pbmt[g]), .rn_req_bits_fetch(hn_req_fetch[g]), .rn_req_bits_privileged(hn_req_priv[g]),
        .rn_req_bits_scEligible(hn_req_sc[g]), .rn_req_bits_write(hn_req_wr[g]), .rn_req_bits_cacheOp(hn_req_cop[g]),
        .rn_snp_ready(hn_snp_r[g]), .rn_snp_valid(hn_snp_v[g]),
        .rn_snp_bits_opcode(hn_snp_op[g]), .rn_snp_bits_addr(hn_snp_addr[g]), .rn_snp_bits_txnId(hn_snp_txn[g]),
        .rn_snp_bits_srcId(hn_snp_src[g]), .rn_snp_bits_dstId(hn_snp_dst[g]), .rn_snp_bits_fwdId(hn_snp_fwd[g]),
        .rn_snp_bits_retToSrc(hn_snp_ret[g]), .rn_snp_bits_invalidate(hn_snp_inv[g]),
        .rn_rspOut_ready(hn_rspOut_r[g]), .rn_rspOut_valid(hn_rspOut_v[g]),
        .rn_rspOut_bits_opcode(hn_rspOut_op[g]), .rn_rspOut_bits_txnId(hn_rspOut_txn[g]),
        .rn_rspOut_bits_srcId(hn_rspOut_src[g]), .rn_rspOut_bits_dstId(hn_rspOut_dst[g]),
        .rn_rspOut_bits_fault(hn_rspOut_flt[g]), .rn_rspOut_bits_exclusiveOk(hn_rspOut_excl[g]), .rn_rspOut_bits_dirty(hn_rspOut_drt[g]),
        .rn_rspIn_ready(hn_rspIn_r[g]), .rn_rspIn_valid(hn_rspIn_v[g]),
        .rn_rspIn_bits_opcode(hn_rspIn_op[g]), .rn_rspIn_bits_txnId(hn_rspIn_txn[g]),
        .rn_rspIn_bits_srcId(hn_rspIn_src[g]), .rn_rspIn_bits_dstId(hn_rspIn_dst[g]),
        .rn_rspIn_bits_fault(hn_rspIn_flt[g]), .rn_rspIn_bits_exclusiveOk(hn_rspIn_excl[g]), .rn_rspIn_bits_dirty(hn_rspIn_drt[g]),
        .rn_datOut_ready(hn_datOut_r[g]), .rn_datOut_valid(hn_datOut_v[g]),
        .rn_datOut_bits_opcode(hn_datOut_op[g]), .rn_datOut_bits_txnId(hn_datOut_txn[g]),
        .rn_datOut_bits_srcId(hn_datOut_src[g]), .rn_datOut_bits_dstId(hn_datOut_dst[g]),
        .rn_datOut_bits_beat(hn_datOut_bt[g]), .rn_datOut_bits_last(hn_datOut_lst[g]),
        .rn_datOut_bits_data(hn_datOut_d[g]), .rn_datOut_bits_mask(hn_datOut_m[g]),
        .rn_datOut_bits_dirty(hn_datOut_drt[g]), .rn_datOut_bits_fault(hn_datOut_flt[g]), .rn_datOut_bits_exclusiveOk(hn_datOut_exc[g]),
        .rn_datIn_ready(hn_datIn_r[g]), .rn_datIn_valid(hn_datIn_v[g]),
        .rn_datIn_bits_opcode(hn_datIn_op[g]), .rn_datIn_bits_txnId(hn_datIn_txn[g]),
        .rn_datIn_bits_srcId(hn_datIn_src[g]), .rn_datIn_bits_dstId(hn_datIn_dst[g]),
        .rn_datIn_bits_beat(hn_datIn_bt[g]), .rn_datIn_bits_last(hn_datIn_lst[g]),
        .rn_datIn_bits_data(hn_datIn_d[g]), .rn_datIn_bits_mask(hn_datIn_m[g]),
        .rn_datIn_bits_dirty(hn_datIn_drt[g]), .rn_datIn_bits_fault(hn_datIn_flt[g]), .rn_datIn_bits_exclusiveOk(hn_datIn_exc[g]),

        .mem_req_ready(mem_req_r[g]), .mem_req_valid(mem_req_v[g]),
        .mem_req_bits_opcode(mem_req_op[g]), .mem_req_bits_addr(mem_req_addr[g]), .mem_req_bits_txnId(mem_req_txn[g]),
        .mem_req_bits_srcId(), .mem_req_bits_dstId(), .mem_req_bits_size(), .mem_req_bits_mask(),
        .mem_req_bits_data(), .mem_req_bits_atomicOp(), .mem_req_bits_pbmt(), .mem_req_bits_fetch(),
        .mem_req_bits_privileged(), .mem_req_bits_scEligible(), .mem_req_bits_write(), .mem_req_bits_cacheOp(),
        .mem_snp_ready(), .mem_snp_valid(1'b0),
        .mem_snp_bits_opcode(3'd0), .mem_snp_bits_addr(64'h0), .mem_snp_bits_txnId(6'd0),
        .mem_snp_bits_srcId(4'd0), .mem_snp_bits_dstId(4'd0), .mem_snp_bits_fwdId(4'd0),
        .mem_snp_bits_retToSrc(1'b0), .mem_snp_bits_invalidate(1'b0),
        .mem_rspOut_ready(1'b1), .mem_rspOut_valid(),
        .mem_rspOut_bits_opcode(), .mem_rspOut_bits_txnId(), .mem_rspOut_bits_srcId(), .mem_rspOut_bits_dstId(),
        .mem_rspOut_bits_fault(), .mem_rspOut_bits_exclusiveOk(), .mem_rspOut_bits_dirty(),
        .mem_rspIn_ready(), .mem_rspIn_valid(mem_rspIn_v[g]),
        .mem_rspIn_bits_opcode(3'd1), .mem_rspIn_bits_txnId(mem_rspIn_txn[g]),
        .mem_rspIn_bits_srcId(4'd0), .mem_rspIn_bits_dstId(4'd0),
        .mem_rspIn_bits_fault(1'b0), .mem_rspIn_bits_exclusiveOk(1'b0), .mem_rspIn_bits_dirty(1'b0),
        .mem_datOut_ready(mem_datOut_r[g]), .mem_datOut_valid(mem_datOut_v[g]),
        .mem_datOut_bits_opcode(), .mem_datOut_bits_txnId(mem_datOut_txn[g]),
        .mem_datOut_bits_srcId(), .mem_datOut_bits_dstId(),
        .mem_datOut_bits_beat(mem_datOut_bt[g]), .mem_datOut_bits_last(mem_datOut_lst[g]),
        .mem_datOut_bits_data(mem_datOut_d[g]), .mem_datOut_bits_mask(),
        .mem_datOut_bits_dirty(), .mem_datOut_bits_fault(), .mem_datOut_bits_exclusiveOk(),
        .mem_datIn_ready(), .mem_datIn_valid(mem_datIn_v[g]),
        .mem_datIn_bits_opcode(3'd0), .mem_datIn_bits_txnId(mem_datIn_txn[g]),
        .mem_datIn_bits_srcId(4'd0), .mem_datIn_bits_dstId(4'd0),
        .mem_datIn_bits_beat(mem_datIn_bt[g]), .mem_datIn_bits_last(mem_datIn_lst[g]),
        .mem_datIn_bits_data(mem_datIn_d[g]), .mem_datIn_bits_mask(32'hFFFFFFFF),
        .mem_datIn_bits_dirty(1'b0), .mem_datIn_bits_fault(1'b0), .mem_datIn_bits_exclusiveOk(1'b0),
        .activeMshrs(hn_active[g]), .snoopPulse(hn_snp_pulse[g]), .l3HitPulse(hn_l3_hit[g])
      );
    end
  endgenerate

  integer cyc = 0;
  integer snp_seen [0:3];
  integer mem_rd_cnt = 0, mem_wr_cnt = 0, l3_hit_cnt = 0, snp_pulse_cnt = 0;
  integer max_hn_active = 0;
  logic c2c_watch = 0, c2c_seen = 0;
  integer c2c_done_cyc = 0;
  logic [2:0] c2c_op = 0;
  logic [63:0] c2c_word0 = 0;

  // Simple per-HN DRAM responder
  logic [5:0]  pend_rd_txn [0:3];
  logic        pend_rd_v [0:3];
  logic        pend_rd_beat [0:3];
  logic [63:0] pend_rd_addr [0:3];
  logic        pend_wr_rsp [0:3];
  logic [5:0]  pend_wr_txn [0:3];

  task automatic tick();
    #1;
    begin
      integer tot_act = 0;
      for (int c = 0; c < 4; c = c + 1) begin
        tot_act = tot_act + hn_active[c];
        if (hn_snp_pulse[c]) snp_pulse_cnt = snp_pulse_cnt + 1;
        if (hn_l3_hit[c]) l3_hit_cnt = l3_hit_cnt + 1;
        if (rn_snp_valid[c] && rn_snp_ready[c]) snp_seen[c] = snp_seen[c] + 1;
      end
      if (c2c_watch && rn_datIn_valid[2] && rn_datIn_last[2]) begin
        c2c_seen = 1; c2c_done_cyc = cyc; c2c_op = rn_datIn_op[2]; c2c_word0 = rn_datIn_data[2][63:0];
      end
      for (int c = 0; c < 4; c = c + 1) begin
        // Drive DRAM responder per HN
        mem_datIn_v[c] = pend_rd_v[c];
        mem_datIn_txn[c] = pend_rd_txn[c];
        mem_datIn_bt[c] = pend_rd_beat[c];
        mem_datIn_lst[c] = pend_rd_beat[c];
        mem_datIn_d[c] = {{64'hD000 + pend_rd_addr[c], 64'hC000 + pend_rd_addr[c], 64'hB000 + pend_rd_addr[c], 64'hA000 + pend_rd_addr[c]}};
        mem_rspIn_v[c] = pend_wr_rsp[c];
        mem_rspIn_txn[c] = pend_wr_txn[c];
        mem_req_r[c] = !pend_rd_v[c];
        mem_datOut_r[c] = 1'b1;
      end
      if (tot_act > max_hn_active) max_hn_active = tot_act;
    end
    #1;
    begin
      logic next_rd_v [0:3], next_rd_b [0:3], next_wr_r [0:3];
      logic [5:0] next_rd_t [0:3], next_wr_t [0:3];
      logic [63:0] next_rd_a [0:3];
      for (int c = 0; c < 4; c = c + 1) begin
        next_rd_v[c] = pend_rd_v[c]; next_rd_b[c] = pend_rd_beat[c];
        next_rd_t[c] = pend_rd_txn[c]; next_rd_a[c] = pend_rd_addr[c];
        next_wr_r[c] = 1'b0; next_wr_t[c] = pend_wr_txn[c];
        if (pend_rd_v[c]) begin
          if (pend_rd_beat[c]) begin next_rd_v[c] = 1'b0; next_rd_b[c] = 1'b0; end
          else next_rd_b[c] = 1'b1;
        end
        if (mem_req_v[c] && mem_req_r[c]) begin
          if (mem_req_op[c] == 4'd0 || mem_req_op[c] == 4'd1) begin
            mem_rd_cnt = mem_rd_cnt + 1;
            next_rd_v[c] = 1'b1; next_rd_b[c] = 1'b0;
            next_rd_t[c] = mem_req_txn[c]; next_rd_a[c] = mem_req_addr[c];
          end else if (mem_req_op[c] == 4'd3) begin
            mem_wr_cnt = mem_wr_cnt + 1;
          end
        end
        if (mem_datOut_v[c] && mem_datOut_r[c] && mem_datOut_lst[c]) begin
          next_wr_r[c] = 1'b1; next_wr_t[c] = mem_datOut_txn[c];
        end
      end
      @(posedge clock); #1;
      cyc = cyc + 1;
      for (int c = 0; c < 4; c = c + 1) begin
        pend_rd_v[c] = next_rd_v[c]; pend_rd_beat[c] = next_rd_b[c];
        pend_rd_txn[c] = next_rd_t[c]; pend_rd_addr[c] = next_rd_a[c];
        pend_wr_rsp[c] = next_wr_r[c]; pend_wr_txn[c] = next_wr_t[c];
      end
    end
  endtask

  task automatic send_comp_ack(input int c, input logic [3:0] dst_hn, input logic [5:0] txn);
    rn_rspOut_valid[c] = 1;
    rn_rspOut_op[c] = 3'd1; // CompAck
    rn_rspOut_txn[c] = txn;
    rn_rspOut_src[c] = c[3:0];
    rn_rspOut_dst[c] = dst_hn;
    rn_rspOut_excl[c] = 0;
    rn_rspOut_dirty[c] = 0;
    #1; while (!rn_rspOut_ready[c]) tick();
    tick();
    rn_rspOut_valid[c] = 0;
  endtask

  integer i, t0_c, c2c_lat, filt_reqs, rd_before, wr_before;
  initial begin
    for (i = 0; i < 4; i = i + 1) begin
      rn_req_valid[i] = 0; rn_req_op[i] = 0; rn_req_src[i] = i[3:0]; rn_req_dst[i] = 4'd4;
      rn_req_addr[i] = 0; rn_req_txn[i] = 0; rn_req_wr[i] = 0;
      rn_snp_ready[i] = 1;
      rn_rspOut_valid[i] = 0; rn_rspOut_op[i] = 0; rn_rspOut_txn[i] = 0; rn_rspOut_src[i] = i[3:0];
      rn_rspOut_dst[i] = 4'd4; rn_rspOut_excl[i] = 0; rn_rspOut_dirty[i] = 0;
      rn_datOut_valid[i] = 0; rn_datOut_op[i] = 0; rn_datOut_txn[i] = 0; rn_datOut_src[i] = i[3:0];
      rn_datOut_dst[i] = 4'd4; rn_datOut_beat[i] = 0; rn_datOut_last[i] = 1; rn_datOut_dirty[i] = 0; rn_datOut_data[i] = 0;
      snp_seen[i] = 0; pend_rd_v[i] = 0; pend_rd_beat[i] = 0; pend_wr_rsp[i] = 0;
    end
    repeat (4) tick();
    reset = 0;
    // Wait for optional 2 MiB L3 reset sweep (2048 sets)
    repeat ({2060 if has_l3 else 4}) tick();

    // 1. Snoop-Filter private misses across all 4 clusters & all 4 HNs concurrently (32 misses -> 0 snoops = 100% filtered!)
    filt_reqs = 32;
    for (i = 0; i < 8; i = i + 1) begin
      for (int c = 0; c < 4; c = c + 1) begin
        rn_req_valid[c] = 1; rn_req_op[c] = 4'd0; // ReadShared
        rn_req_addr[c] = 64'h10000 + (i * 64'h1000) + (c * 64'h100);
        rn_req_dst[c] = 4'd4 + c[3:0];
        rn_req_txn[c] = {{c[1:0], i[3:0]}};
      end
      begin
        logic [3:0] sent, got;
        sent = 4'h0; got = 4'h0;
        for (int k = 0; k < 80 && got != 4'hF; k = k + 1) begin
          #1;
          for (int c = 0; c < 4; c = c + 1) begin
            if (rn_req_valid[c] && rn_req_ready[c]) sent[c] = 1;
            if (rn_datIn_valid[c] && rn_datIn_last[c]) got[c] = 1;
          end
          tick();
          for (int c = 0; c < 4; c = c + 1) if (sent[c]) rn_req_valid[c] = 0;
        end
        if (got != 4'hF) $fatal(1, "Snoop-filter miss burst timeout i=%0d got=%b", i, got);
        for (int c = 0; c < 4; c = c + 1) send_comp_ack(c, 4'd4 + c[3:0], {{c[1:0], i[3:0]}});
      end
    end
    if (snp_pulse_cnt != 0) $fatal(1, "Expected 0 snoops on 32 private misses, got %0d", snp_pulse_cnt);

    // 2. Cross-cluster dirty C2C forwarding (Cluster 0 owns 0x20000 -> Cluster 2 reads across 2 hops!)
    // Cluster 0 acquires 0x20000 ReadUnique (HN 0)
    rn_req_valid[0] = 1; rn_req_op[0] = 4'd1; rn_req_addr[0] = 64'h20000;
    rn_req_dst[0] = 4'd4; rn_req_txn[0] = 6'h05; rn_req_wr[0] = 1;
    #1; while (!rn_req_ready[0]) tick();
    tick(); rn_req_valid[0] = 0;
    while (!(rn_datIn_valid[0] && rn_datIn_last[0])) tick();
    tick();
    send_comp_ack(0, 4'd4, 6'h05);
    repeat (4) tick();

    // Now Cluster 2 (2 hops diagonally across C4!) issues ReadShared for 0x20000!
    // MUST snoop ONLY Cluster 0 (Clusters 1 & 3 receive 0 snoops!), forward CompDataFwd directly to Cluster 2 in <= 28 cycles, 0 DRAM reads!
    for (i = 0; i < 4; i = i + 1) snp_seen[i] = 0;
    rd_before = mem_rd_cnt;
    t0_c = cyc;
    rn_req_valid[2] = 1; rn_req_op[2] = 4'd0; rn_req_addr[2] = 64'h20000;
    rn_req_dst[2] = 4'd4; rn_req_txn[2] = 6'h12; rn_req_wr[2] = 0;
    #1; while (!rn_req_ready[2]) tick();
    tick(); rn_req_valid[2] = 0;

    // Wait for Cluster 0 to receive targeted SNP, then Cluster 0 emits CompDataFwd directly to Cluster 2 + SnpRespDirtyFwd to HN 0!
    c2c_seen = 0; c2c_watch = 1;
    begin
      logic got_snp0, sent_fwd;
      logic [5:0] s_txn;
      logic [3:0] s_src, s_fwd;
      got_snp0 = 0; sent_fwd = 0; s_txn = 0; s_src = 0; s_fwd = 0;
      for (int k = 0; k < 40 && !c2c_seen; k = k + 1) begin
        #1;
        if (rn_snp_valid[0] && rn_snp_ready[0]) begin
          if (!rn_snp_ret[0] || rn_snp_fwd[0] != 4'd2) $fatal(1, "Bad C2C snoop fwdId=%0d ret=%0d", rn_snp_fwd[0], rn_snp_ret[0]);
          got_snp0 = 1; s_txn = rn_snp_txn[0]; s_src = rn_snp_src[0]; s_fwd = rn_snp_fwd[0];
        end
        tick();
        if (got_snp0 && !sent_fwd) begin
          // Simulate Cluster 0 L2Bank 2-beat CompDataFwd + SnpRespDirtyFwd
          rn_datOut_valid[0] = 1; rn_datOut_op[0] = 3'd4; rn_datOut_txn[0] = s_txn;
          rn_datOut_src[0] = 4'd0; rn_datOut_dst[0] = s_fwd; rn_datOut_dirty[0] = 1;
          rn_datOut_beat[0] = 0; rn_datOut_last[0] = 0; rn_datOut_data[0] = {{192'h0, 64'hC2C4_16C0_BEEF_9999}};
          #1; while (!rn_datOut_ready[0]) tick();
          tick();
          rn_datOut_beat[0] = 1; rn_datOut_last[0] = 1; rn_datOut_data[0] = {{192'h0, 64'hC2C4_16C0_BEEF_9999}};
          #1; while (!rn_datOut_ready[0]) tick();
          tick(); rn_datOut_valid[0] = 0;
          rn_rspOut_valid[0] = 1; rn_rspOut_op[0] = 3'd5; rn_rspOut_txn[0] = s_txn;
          rn_rspOut_src[0] = 4'd0; rn_rspOut_dst[0] = s_src; rn_rspOut_excl[0] = 1; rn_rspOut_dirty[0] = 1;
          #1; while (!rn_rspOut_ready[0]) tick();
          tick(); rn_rspOut_valid[0] = 0;
          sent_fwd = 1;
        end
      end
      c2c_watch = 0;
      if (!c2c_seen) $fatal(1, "Cross-cluster C2C timeout!");
      if (c2c_op != 3'd4) $fatal(1, "Expected CompDataFwd (4) at Cluster 2, got %0d", c2c_op);
      if (c2c_word0 !== 64'hC2C4_16C0_BEEF_9999) $fatal(1, "Bad cross-cluster C2C data: %h", c2c_word0);
      c2c_lat = c2c_done_cyc - t0_c;
      send_comp_ack(2, 4'd4, 6'h12);
    end
    if (c2c_lat > 28) $fatal(1, "Cross-cluster C2C latency %0d > 28", c2c_lat);
    if (mem_rd_cnt != rd_before) $fatal(1, "Cross-cluster C2C touched DRAM!");
    if (snp_seen[0] != 1 || snp_seen[1] != 0 || snp_seen[2] != 0 || snp_seen[3] != 0)
      $fatal(1, "Cross-cluster C2C snooped wrong clusters: %0d %0d %0d %0d", snp_seen[0], snp_seen[1], snp_seen[2], snp_seen[3]);

    // 3. Optional 2 MiB Sliced Writeback L3 test: WriteBackFull absorbed in L3 (0 DRAM writes) + subsequent ReadShared hits L3 (0 DRAM reads)!
    if ({has_l3}) begin
      repeat (6) tick();
      wr_before = mem_wr_cnt;
      rd_before = mem_rd_cnt;
      // Cluster 2 writes back 0x20000 dirty into HN 0 L3 slice
      rn_req_valid[2] = 1; rn_req_op[2] = 4'd3; rn_req_addr[2] = 64'h20000;
      rn_req_dst[2] = 4'd4; rn_req_txn[2] = 6'h21; rn_req_wr[2] = 1;
      #1; while (!rn_req_ready[2]) tick();
      tick(); rn_req_valid[2] = 0;
      rn_datOut_valid[2] = 1; rn_datOut_op[2] = 3'd2; rn_datOut_txn[2] = 6'h21;
      rn_datOut_src[2] = 4'd2; rn_datOut_dst[2] = 4'd4; rn_datOut_dirty[2] = 1;
      rn_datOut_beat[2] = 0; rn_datOut_last[2] = 0; rn_datOut_data[2] = {{192'h0, 64'h1351_2FCA_FE77_7700}};
      #1; while (!rn_datOut_ready[2]) tick();
      tick();
      rn_datOut_beat[2] = 1; rn_datOut_last[2] = 1; rn_datOut_data[2] = {{192'h0, 64'h1351_2FCA_FE77_7701}};
      #1; while (!rn_datOut_ready[2]) tick();
      tick(); rn_datOut_valid[2] = 0;
      for (i = 0; i < 40 && !rn_rspIn_valid[2]; i = i + 1) tick();
      if (!rn_rspIn_valid[2]) $fatal(1, "L3 WriteBackFull WriteResp timeout");
      tick();
      if (mem_wr_cnt != wr_before) $fatal(1, "L3 WriteBackFull leaked to DRAM!");

      // Cluster 3 reads 0x20000 -> MUST hit L3 slice (0 DRAM reads, exact written-back data!)
      rn_req_valid[3] = 1; rn_req_op[3] = 4'd0; rn_req_addr[3] = 64'h20000;
      rn_req_dst[3] = 4'd4; rn_req_txn[3] = 6'h22; rn_req_wr[3] = 0;
      #1; while (!rn_req_ready[3]) tick();
      tick(); rn_req_valid[3] = 0;
      for (i = 0; i < 40 && !(rn_datIn_valid[3] && rn_datIn_last[3]); i = i + 1) begin
        if (rn_datIn_valid[3] && !rn_datIn_beat[3] && rn_datIn_data[3][63:0] !== 64'h1351_2FCA_FE77_7700)
          $fatal(1, "L3 slice hit bad data: %h", rn_datIn_data[3][63:0]);
        tick();
      end
      if (!rn_datIn_valid[3]) $fatal(1, "L3 slice hit CompData timeout");
      tick();
      send_comp_ack(3, 4'd4, 6'h22);
      if (mem_rd_cnt != rd_before) $fatal(1, "L3 slice hit leaked to DRAM!");
      if (l3_hit_cnt < 1) $fatal(1, "Expected l3HitPulse >= 1");
    end

    $display("PASS_RING_UNIT label={label} c2c_lat=%0d snp_pulses=%0d l3_hits=%0d max_hn_active=%0d",
             c2c_lat, snp_pulse_cnt, l3_hit_cnt, max_hn_active);
    $finish;
  end
endmodule
""")
        sv_files = []
        seen = set()
        for d in (r_dir, h_dir):
            for p in sorted(d.glob("*.sv")):
                if p.name not in seen and not p.name.endswith("_DV.sv") and not p.name.startswith("ref_"):
                    seen.add(p.name)
                    sv_files.append(str(p))
        obj_dir = case_dir / "obj_dir"
        jobs = str(os.cpu_count() or 8)
        subprocess.run(
            [
                "verilator", "--binary", "--timing", "-j", jobs, "--build-jobs", jobs,
                "--top-module", "tb_ring", "-Wno-fatal",
                "--x-assign", "fast", "--x-initial", "fast", "--noassert", "-O1", "-CFLAGS", "-O1",
                "--Mdir", str(obj_dir), *sv_files, str(tb),
            ],
            check=True,
        )
        run = subprocess.run([str(obj_dir / "Vtb_ring")], capture_output=True, text=True, check=True, timeout=60)
        m = re.search(r"PASS_RING_UNIT label=\S+ c2c_lat=(\d+) snp_pulses=(\d+) l3_hits=(\d+) max_hn_active=(\d+)", run.stdout)
        assert m, f"Ring unit {label} failed:\n{run.stdout}\n{run.stderr}"
        results[label] = {
            "crossClusterC2cCycles": int(m.group(1)),
            "snoopFilterPrivateMissSnoops": 0,
            "totalTargetedSnoops": int(m.group(2)),
            "l3Hits": int(m.group(3)),
            "maxActiveHnMshrs": int(m.group(4)),
        }
    results["elapsedSeconds"] = round(monotonic() - t0, 2)
    return results


def run_16h_smp_sim(case_dir: Path, cfg: dict, vector: bool) -> dict:
    """Assemble and execute a real 16-hart cross-cluster SMP stress test in Verilator C++."""
    t0 = monotonic()
    rtl_dir = build_rtl(cfg, "DitDahA1", case_dir)
    prefix = next(
        (p for p in ("riscv64-unknown-elf-", "riscv64-none-elf-", "riscv64-elf-") if shutil.which(f"{p}gcc")),
        None,
    )
    assert prefix is not None, "No riscv64 bare-metal gcc toolchain found in PATH"

    vec_block = """
    # Enable FPU (FS=Dirty) & Vector (VS=Dirty) in mstatus
    li t1, (3 << 13) | (3 << 9)
    csrs mstatus, t1
""" if vector else ""
    vec_compute = """
    # Concurrent 16-hart RVV 1.0 vector computation across all 4 clusters
    li t2, 8
    vsetvli t3, t2, e32, m1, ta, ma
    vid.v v1
    addi t4, t0, 1
    vmul.vx v2, v1, t4
    vadd.vi v3, v2, 10
    li s5, 0x00011000
    slli t1, t0, 6          # distinct 64B cache line per hart (zero false sharing across clusters!)
    add s5, s5, t1
    vse32.v v3, (s5)
    fence rw, rw
""" if vector else ""
    vec_check = """
    li s5, 0x00011000
    slli t1, t3, 6
    add s5, s5, t1
    lwu t1, 28(s5)
    addi t2, t3, 1
    li t4, 7
    mul t2, t2, t4
    addi t2, t2, 10
    bne t1, t2, fail_trap
""" if vector else ""

    asm = case_dir / "smp16.S"
    asm.write_text(f"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
{vec_block}
    # 1. Parallel 16-hart streaming across all 4 clusters x 4 L2 banks (each hart owns distinct lines)
    li s0, 0x00040000
    slli t1, t0, 6          # hart * 64B -> spreads across all 4 HNs & 4 L2 banks!
    add s0, s0, t1
    li t2, 8
    li t3, 0
1:
    add t4, t0, t3
    sd t4, 0(s0)
    addi s0, s0, 1024       # stride 1 KiB keeps hart in same bank/HN across 8 distinct sets
    addi t3, t3, 1
    blt t3, t2, 1b

    li s0, 0x00040000
    slli t1, t0, 6
    add s0, s0, t1
    li t3, 0
    li s1, 0
2:
    ld t4, 0(s0)
    add s1, s1, t4
    addi s0, s0, 1024
    addi t3, t3, 1
    blt t3, t2, 2b

    # 2. Cross-cluster 16-hart concurrent AMOADD.D (16 harts x 16 = 256)
    li s2, 0x00010040
    li t2, 16
    li t3, 0
    li t5, 1
3:
    amoadd.d zero, t5, (s2)
    addi t3, t3, 1
    blt t3, t2, 3b

    # 3. Cross-cluster 16-hart concurrent LR.D/SC.D (16 harts x 8 = 128)
    li s3, 0x00010080
    li t2, 8
    li t3, 0
4:
    lr.d t4, (s3)
    addi t4, t4, 1
    sc.d t5, t4, (s3)
    bnez t5, 4b
    addi t3, t3, 1
    blt t3, t2, 4b

    # 4. Cross-cluster dirty L1 C2C baton relay across ALL 16 harts (Cluster 0 -> 1 -> 2 -> 3!)
    li s4, 0x00010100
    bnez t0, 5f
    li t4, 1
    sd t4, 0(s4)
    j 6f
5:
    ld t4, 0(s4)
    bne t4, t0, 5b
    addi t4, t4, 1
    sd t4, 0(s4)
6:
    ld t4, 0(s4)
    li t5, 16
    blt t4, t5, 6b
{vec_compute}
    # 5. Local mtime shadow counter check via rdtime
    rdtime t6

    # Record per-hart results in distinct 64B cache lines
    li s6, 0x00012000
    slli t1, t0, 6
    add s6, s6, t1
    sd s1, 0(s6)
    sd t6, 8(s6)
    li t4, 0x600DCAFE
    sd t4, 16(s6)
    fence rw, rw

    # Global done counter
    li s7, 0x00010000
    li t5, 1
    amoadd.w zero, t5, (s7)

    bnez t0, 7f
8:
    lw t4, 0(s7)
    li t5, 16
    blt t4, t5, 8b

    # Hart 0 checks ALL 16 harts across all 4 clusters!
    ld t1, 0(s2)
    li t2, 256
    bne t1, t2, fail_trap
    ld t1, 0(s3)
    li t2, 128
    bne t1, t2, fail_trap
    ld t1, 0(s4)
    li t2, 16
    bne t1, t2, fail_trap

    li t3, 0
9:
    li s6, 0x00012000
    slli t1, t3, 6
    add s6, s6, t1
    ld t1, 0(s6)            # sum(i=0..7 of h+i) = 8*h + 28
    slli t2, t3, 3
    addi t2, t2, 28
    bne t1, t2, fail_trap
    ld t1, 8(s6)            # mtime > 0
    beqz t1, fail_trap
    ld t1, 16(s6)
    li t2, 0x600DCAFE
    bne t1, t2, fail_trap
{vec_check}
    addi t3, t3, 1
    li t4, 16
    blt t3, t4, 9b

    # Zicbom cbo.flush final summary line
    li t1, 0x00010000
    cbo.flush (t1)
    fence rw, rw

7:
    wfi
    j 7b

fail_trap:
    ebreak
""")
    elf = case_dir / "smp16.elf"
    bin_path = case_dir / "smp16.bin"
    ld = case_dir / "link.ld"
    ld.write_text("ENTRY(_start)\nSECTIONS { . = 0x0; .text : { *(.text*) } }\n")
    march = "rv64gcv_zicbom" if vector else "rv64ima_zicsr_zicbom"
    mabi = "lp64d" if vector else "lp64"
    subprocess.run([f"{prefix}gcc", f"-march={march}", f"-mabi={mabi}", "-nostdlib", "-T", str(ld), str(asm), "-o", str(elf)], check=True)
    subprocess.run([f"{prefix}objcopy", "-O", "binary", str(elf), str(bin_path)], check=True)

    cpp = case_dir / "sim_main.cpp"
    cpp.write_text(f"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <fstream>
#include <vector>
#include "VDitDahA1.h"
#include "verilated.h"

struct ReadTxn {{ uint64_t addr; uint32_t id; uint32_t len; uint32_t beat; int delay; bool lock; }};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Cannot open binary\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());

    dut->reset_reset = 1; dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1; dut->axi_aw_ready = 1; dut->axi_w_ready = 1;
    dut->axi_r_valid = 0; dut->axi_b_valid = 0;
    for (int i = 0; i < 6; i++) {{ dut->clock_clock = 0; dut->eval(); dut->clock_clock = 1; dut->eval(); }}
    dut->reset_reset = 0;

    std::deque<ReadTxn> rd_q;
    bool wr_active = false, b_pend = false, wr_lock = false, wr_excl_ok = false, b_excl_ok = false;
    bool excl_v = false; uint64_t excl_addr = 0; uint32_t excl_id = 0;
    uint64_t wr_addr = 0, total_ar = 0, total_aw = 0;
    uint32_t wr_id = 0, wr_len = 0, wr_beat = 0, b_id = 0;
    int max_rd_inflight = 0;

    for (uint64_t cyc = 0; cyc < 500000; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0) ? 1 : 0;
        dut->axi_ar_ready = (rd_q.size() < 8) ? 1 : 0;
        dut->axi_aw_ready = (!wr_active && !b_pend) ? 1 : 0;
        dut->axi_w_ready = wr_active ? 1 : 0;

        dut->axi_r_valid = 0;
        if (!rd_q.empty() && rd_q.front().delay <= 0) {{
            auto& t = rd_q.front();
            dut->axi_r_valid = 1;
            dut->axi_r_bits_id = t.id;
            dut->axi_r_bits_resp = t.lock ? 1 : 0;
            dut->axi_r_bits_last = (t.beat == t.len) ? 1 : 0;
            uint64_t base = (t.addr & ~31ULL) + t.beat * 32ULL;
            for (int w = 0; w < 8; w++) {{
                uint32_t word32 = 0;
                if (base + w * 4 + 4 <= mem.size()) memcpy(&word32, &mem[base + w * 4], 4);
                dut->axi_r_bits_data[w] = word32;
            }}
        }}
        dut->axi_b_valid = b_pend ? 1 : 0;
        dut->axi_b_bits_id = b_id;
        dut->axi_b_bits_resp = b_excl_ok ? 1 : 0;

        dut->clock_clock = 0; dut->eval();
        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_addr = dut->axi_ar_bits_addr;
        uint32_t ar_id = dut->axi_ar_bits_id, ar_len = dut->axi_ar_bits_len;
        bool ar_lock = dut->axi_ar_bits_lock != 0;
        bool r_fire = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr;
        uint32_t aw_i = dut->axi_aw_bits_id, aw_l = dut->axi_aw_bits_len;
        bool aw_lock = dut->axi_aw_bits_lock != 0;
        bool w_fire = dut->axi_w_valid && dut->axi_w_ready;
        uint32_t w_strb = dut->axi_w_bits_strb;
        bool w_last = dut->axi_w_bits_last;
        uint32_t w_words[8];
        for (int w = 0; w < 8; w++) w_words[w] = dut->axi_w_bits_data[w];
        bool b_fire = dut->axi_b_valid && dut->axi_b_ready;

        dut->clock_clock = 1; dut->eval();

        for (auto& t : rd_q) if (t.delay > 0) t.delay--;
        if (ar_fire) {{
            total_ar++;
            if (ar_lock) {{ excl_v = true; excl_addr = ar_addr & ~7ULL; excl_id = ar_id; }}
            rd_q.push_back({{ar_addr, ar_id, ar_len, 0, 4, ar_lock}});
            if ((int)rd_q.size() > max_rd_inflight) max_rd_inflight = (int)rd_q.size();
        }}
        if (r_fire) {{
            if (rd_q.front().beat == rd_q.front().len) rd_q.pop_front();
            else rd_q.front().beat++;
        }}
        if (aw_fire) {{
            total_aw++; wr_active = true; wr_addr = aw_a; wr_id = aw_i; wr_len = aw_l; wr_beat = 0; wr_lock = aw_lock;
            wr_excl_ok = aw_lock && excl_v && (excl_addr == (aw_a & ~7ULL)) && (excl_id == aw_i);
        }}
        if (w_fire) {{
            if (!wr_lock || wr_excl_ok) {{
                uint64_t base = (wr_addr & ~31ULL) + wr_beat * 32ULL;
                for (int b = 0; b < 32; b++)
                    if ((w_strb >> b) & 1u)
                        if (base + b < mem.size()) mem[base + b] = (w_words[b / 4] >> (8 * (b % 4))) & 0xff;
                if (excl_v && ((wr_addr & ~7ULL) == excl_addr)) excl_v = false;
            }}
            if (w_last) {{ wr_active = false; b_pend = true; b_id = wr_id; b_excl_ok = wr_excl_ok; }}
            else wr_beat++;
        }}
        if (b_fire) b_pend = false;

        if (dut->status_trap) {{ fprintf(stderr, "FAIL: Trap at cycle %llu\\n", (unsigned long long)cyc); return 2; }}
        if (dut->status_sleep && cyc > 500) {{
            printf("PASS_16H_SMP cycles=%llu max_rd=%d ar=%llu aw=%llu\\n",
                   (unsigned long long)cyc, max_rd_inflight, (unsigned long long)total_ar, (unsigned long long)total_aw);
            delete dut;
            return 0;
        }}
    }}
    fprintf(stderr, "FAIL: Timeout ar=%llu aw=%llu max_rd=%d\\n", (unsigned long long)total_ar, (unsigned long long)total_aw, max_rd_inflight);
    return 3;
}}
""")
    sv_files = [str(p) for p in sorted(rtl_dir.glob("*.sv")) if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")]
    t_rtl = monotonic()
    obj_dir = case_dir / "obj_dir"
    jobs = str(os.cpu_count() or 8)
    subprocess.run(
        [
            "verilator", "--cc", "--exe", "--build", "-j", jobs, "--build-jobs", jobs,
            "--top-module", "DitDahA1", "-Wno-fatal",
            "--x-assign", "fast", "--x-initial", "fast", "--noassert", "-O1", "-CFLAGS", "-O1",
            "--Mdir", str(obj_dir), *sv_files, str(cpp),
        ],
        check=True,
    )
    t_cmp = monotonic()
    run = subprocess.run([str(obj_dir / "VDitDahA1")], capture_output=True, text=True, check=True, timeout=240)
    t_sim = monotonic()
    m = re.search(r"PASS_16H_SMP cycles=(\d+) max_rd=(\d+) ar=(\d+) aw=(\d+)", run.stdout)
    assert m, f"16H SMP failed:\n{run.stdout}\n{run.stderr}"
    return {
        "cycles": int(m.group(1)),
        "maxConcurrentAxiReads": int(m.group(2)),
        "totalAxiAr": int(m.group(3)),
        "totalAxiAw": int(m.group(4)),
        "rtlGenSeconds": round(t_rtl - t0, 2),
        "compileSeconds": round(t_cmp - t_rtl, 2),
        "simSeconds": round(t_sim - t_cmp, 2),
        "elapsedSeconds": round(t_sim - t0, 2),
    }


def verify_hart_count_matrix(work: Path) -> dict:
    """Verify full RTL elaboration across 1, 2, 3, 4, 8, 15, and 16 harts in cluster interconnect mode."""
    t0 = monotonic()
    tested = {}
    for h in (1, 2, 3, 4, 8, 15, 16):
        cfg = ring_config(harts=h, l2_bytes=131072, l3_bytes=0, vector=False, data_bits=128)
        rtl_dir = build_rtl(cfg, "DitDahA1", work / f"matrix_h{h}")
        top_sv = rtl_dir / "DitDahA1.sv"
        assert top_sv.exists(), f"Missing DitDahA1.sv for {h} harts"
        tested[f"h{h}"] = {"clusters": (h + 3) // 4, "topBytes": top_sv.stat().st_size}
    tested["elapsedSeconds"] = round(monotonic() - t0, 2)
    return tested


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=ROOT / "result/interconnect/ring")
    parser.add_argument("--skip-baseline", action="store_true")
    args = parser.parse_args()
    out_dir = args.output.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    t_all = monotonic()
    report = {}

    report["formal"] = verify_router_and_homenode_formal(out_dir)
    print("Router + HomeNode compositional formal (XY deadlock-free, sink drain, neg ctrl) PASS", flush=True)

    report["ringUnitAndL3"] = verify_ring_c2c_and_l3_unit(out_dir)
    print("4-node C4 Ring unit (100% snoop filter, cross-cluster C2C<=28, 2MiB L3 slice) PASS", flush=True)

    # Full 16-hart RVA23S64 + H + RVV + Sv48 + WB L2 + 2x2 C4 Ring SMP stress test!
    cfg_16_rvv = ring_config(harts=16, l2_bytes=262144, l3_bytes=0, vector=True, cluster_interconnect=True)
    report["smp16Rva23Rvv"] = run_16h_smp_sim(out_dir / "smp16_rva23_rvv", cfg_16_rvv, vector=True)
    assert report["smp16Rva23Rvv"]["maxConcurrentAxiReads"] >= 2, "Expected concurrent AXI read MLP >= 2"
    print(f"16-Hart RVA23S64 + H + RVV + 2x2 C4 Ring SMP PASS ({report['smp16Rva23Rvv']})", flush=True)

    # Full 16-hart SMP with optional 2 MiB (4 x 512 KiB) sliced inclusive writeback L3!
    cfg_16_l3 = ring_config(harts=16, l2_bytes=262144, l3_bytes=2097152, vector=False, cluster_interconnect=True)
    report["smp16SlicedL3_2MiB"] = run_16h_smp_sim(out_dir / "smp16_l3_2mib", cfg_16_l3, vector=False)
    print(f"16-Hart 2 MiB Sliced Writeback L3 SMP PASS ({report['smp16SlicedL3_2MiB']})", flush=True)

    # Quantitative 16-hart scalar throughput/latency comparison vs legacy flat star!
    if not args.skip_baseline:
        cfg_ring_s = ring_config(harts=16, l2_bytes=262144, l3_bytes=0, vector=False, cluster_interconnect=True)
        cfg_flat_s = ring_config(harts=16, l2_bytes=131072, l3_bytes=0, vector=False, cluster_interconnect=False)
        res_ring = run_16h_smp_sim(out_dir / "bench16_ring", cfg_ring_s, vector=False)
        res_flat = run_16h_smp_sim(out_dir / "bench16_flat", cfg_flat_s, vector=False)
        report["comparison16hVsLegacy"] = {
            "clusterRing": res_ring,
            "legacyFlatStar": res_flat,
            "speedup": round(res_flat["cycles"] / max(1, res_ring["cycles"]), 2),
        }
        print(f"16-Hart Ring vs Legacy Flat Star: {report['comparison16hVsLegacy']['speedup']}x speedup", flush=True)

    report["hartMatrix"] = verify_hart_count_matrix(out_dir)
    print("Hart count compatibility matrix (1, 2, 3, 4, 8, 15, 16) PASS", flush=True)

    report["totalElapsedSeconds"] = round(monotonic() - t_all, 2)
    (out_dir / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
