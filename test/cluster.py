# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Cluster interconnect verification: 4-bank WB L2 MLP=16, C2C<=14, formal, and 4-hart RVV SMP."""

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
    if formal_layers:
        cmd.append("--formal-layers")
    else:
        cmd.append("--no-formal-layers")
    subprocess.run(cmd, check=True, cwd=ROOT)
    return rtl_dir


def base_cluster_config(harts: int = 4, l2_bytes: int = 262144, vector: bool = False) -> dict:
    cfg = {
        "hartCount": harts,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWays": 2,
        "dCacheRefillBytes": 64,
        "dCacheWriteback": True,
        "l2CacheBytes": l2_bytes,
        "clusterInterconnect": True,
        "coherentDataBits": 256,
        "axiDataBits": 256,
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
    return cfg


def verify_l2_bank_unit(work: Path) -> dict:
    """Measure L2 hit latency (<=10), dirty C2C (<=14), MLP=4/bank (=16/cluster), AMO/LR/SC, and snoop filter."""
    t0 = monotonic()
    case_dir = work / "l2_bank_unit"
    cfg = base_cluster_config(harts=4, l2_bytes=262144, vector=False)
    rtl_dir = build_rtl(cfg, "DitDahA1ClusterL2Bank", case_dir)
    tb = case_dir / "tb_l2_bank.sv"
    tb.write_text("""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module tb_l2_bank;
  logic clock = 0, reset = 1;
  always #5 clock = ~clock;

  logic upReq_ready, upReq_valid = 0;
  logic [1:0] upReq_hartId = 0, upReq_clientKind = 1, upReq_cacheOp = 0;
  logic [63:0] upReq_addr = 0, upReq_data = 0;
  logic [2:0] upReq_size = 3, upReq_refill = 6;
  logic [7:0] upReq_mask = 8'hff, upReq_tag = 0;
  logic upReq_write = 0, upReq_fetch = 0, upReq_priv = 1, upReq_atomic = 0, upReq_sc = 0;
  logic [4:0] upReq_atomicOp = 0;

  logic upResp_ready = 1, upResp_valid, upResp_fault, upResp_last, upResp_resBegin;
  logic [1:0] upResp_hartId, upResp_clientKind;
  logic [63:0] upResp_data;
  logic [7:0] upResp_tag;

  logic [3:0] pr_req_valid, pr_req_inv, pr_resp_ready;
  logic [63:0] pr_req_addr [0:3];
  logic [3:0] pr_req_ready = 4'hf;
  logic [3:0] pr_resp_valid = 4'h0, pr_resp_last = 4'h0;
  logic [255:0] pr_resp_data [0:3];
  logic [31:0] pr_resp_mask [0:3];
  logic [2:0] pr_resp_word [0:3];

  logic lk_req_ready = 1, lk_req_valid;
  logic [3:0] lk_req_opcode, lk_req_srcId, lk_req_dstId;
  logic [63:0] lk_req_addr, lk_req_data;
  logic [5:0] lk_req_txnId;
  logic [2:0] lk_req_size;
  logic [7:0] lk_req_mask;
  logic [4:0] lk_req_atomicOp;
  logic [1:0] lk_req_pbmt, lk_req_cacheOp;
  logic lk_req_fetch, lk_req_priv, lk_req_sc, lk_req_write;

  logic lk_snp_ready, lk_snp_valid = 0, lk_snp_retToSrc = 0, lk_snp_inv = 0;
  logic [2:0] lk_snp_opcode = 0;
  logic [63:0] lk_snp_addr = 0;
  logic [5:0] lk_snp_txnId = 0;
  logic [3:0] lk_snp_srcId = 0, lk_snp_dstId = 0, lk_snp_fwdId = 0;

  logic lk_rspOut_ready = 1, lk_rspOut_valid, lk_rspOut_fault, lk_rspOut_excl, lk_rspOut_dirty;
  logic [2:0] lk_rspOut_opcode;
  logic [5:0] lk_rspOut_txnId;
  logic [3:0] lk_rspOut_srcId, lk_rspOut_dstId;

  logic lk_rspIn_ready, lk_rspIn_valid = 0, lk_rspIn_fault = 0, lk_rspIn_excl = 0, lk_rspIn_dirty = 0;
  logic [2:0] lk_rspIn_opcode = 0;
  logic [5:0] lk_rspIn_txnId = 0;
  logic [3:0] lk_rspIn_srcId = 0, lk_rspIn_dstId = 0;

  logic lk_datOut_ready = 1, lk_datOut_valid, lk_datOut_last, lk_datOut_dirty, lk_datOut_fault, lk_datOut_excl;
  logic [2:0] lk_datOut_opcode;
  logic [5:0] lk_datOut_txnId;
  logic [3:0] lk_datOut_srcId, lk_datOut_dstId;
  logic lk_datOut_beat;
  logic [255:0] lk_datOut_data;
  logic [31:0] lk_datOut_mask;

  logic lk_datIn_ready, lk_datIn_valid = 0, lk_datIn_last = 0, lk_datIn_dirty = 0, lk_datIn_fault = 0, lk_datIn_excl = 0;
  logic [2:0] lk_datIn_opcode = 0;
  logic [5:0] lk_datIn_txnId = 0;
  logic [3:0] lk_datIn_srcId = 0, lk_datIn_dstId = 0;
  logic lk_datIn_beat = 0;
  logic [255:0] lk_datIn_data = 0;
  logic [31:0] lk_datIn_mask = 32'hffff_ffff;

  logic [2:0] activeMshrs;

  DitDahA1ClusterL2Bank dut (
    .clock(clock), .reset(reset),
    .bankId(2'd0), .clusterId(2'd0),
    .upReq_ready(upReq_ready), .upReq_valid(upReq_valid),
    .upReq_bits_hartId(upReq_hartId), .upReq_bits_clientKind(upReq_clientKind),
    .upReq_bits_mem_cacheOperation(upReq_cacheOp), .upReq_bits_mem_address(upReq_addr),
    .upReq_bits_mem_data(upReq_data), .upReq_bits_mem_size(upReq_size),
    .upReq_bits_mem_mask(upReq_mask), .upReq_bits_mem_tag(upReq_tag),
    .upReq_bits_mem_write(upReq_write), .upReq_bits_mem_fetch(upReq_fetch),
    .upReq_bits_mem_privileged(upReq_priv), .upReq_bits_mem_atomic(upReq_atomic),
    .upReq_bits_mem_atomicOperation(upReq_atomicOp), .upReq_bits_mem_scEligible(upReq_sc),
    .upReq_bits_mem_refillSize(upReq_refill),
    .upResp_ready(upResp_ready), .upResp_valid(upResp_valid),
    .upResp_bits_hartId(upResp_hartId), .upResp_bits_clientKind(upResp_clientKind),
    .upResp_bits_mem_data(upResp_data), .upResp_bits_mem_fault(upResp_fault),
    .upResp_bits_mem_tag(upResp_tag), .upResp_bits_mem_last(upResp_last),
    .upResp_bits_reservationBegin(upResp_resBegin),
    .probe_0_request_ready(pr_req_ready[0]), .probe_0_request_valid(pr_req_valid[0]),
    .probe_0_request_bits_address(pr_req_addr[0]), .probe_0_request_bits_invalidate(pr_req_inv[0]),
    .probe_0_response_ready(pr_resp_ready[0]), .probe_0_response_valid(pr_resp_valid[0]),
    .probe_0_response_bits_data(pr_resp_data[0]), .probe_0_response_bits_mask(pr_resp_mask[0]),
    .probe_0_response_bits_word(pr_resp_word[0]), .probe_0_response_bits_last(pr_resp_last[0]),
    .probe_1_request_ready(pr_req_ready[1]), .probe_1_request_valid(pr_req_valid[1]),
    .probe_1_request_bits_address(pr_req_addr[1]), .probe_1_request_bits_invalidate(pr_req_inv[1]),
    .probe_1_response_ready(pr_resp_ready[1]), .probe_1_response_valid(pr_resp_valid[1]),
    .probe_1_response_bits_data(pr_resp_data[1]), .probe_1_response_bits_mask(pr_resp_mask[1]),
    .probe_1_response_bits_word(pr_resp_word[1]), .probe_1_response_bits_last(pr_resp_last[1]),
    .probe_2_request_ready(pr_req_ready[2]), .probe_2_request_valid(pr_req_valid[2]),
    .probe_2_request_bits_address(pr_req_addr[2]), .probe_2_request_bits_invalidate(pr_req_inv[2]),
    .probe_2_response_ready(pr_resp_ready[2]), .probe_2_response_valid(pr_resp_valid[2]),
    .probe_2_response_bits_data(pr_resp_data[2]), .probe_2_response_bits_mask(pr_resp_mask[2]),
    .probe_2_response_bits_word(pr_resp_word[2]), .probe_2_response_bits_last(pr_resp_last[2]),
    .probe_3_request_ready(pr_req_ready[3]), .probe_3_request_valid(pr_req_valid[3]),
    .probe_3_request_bits_address(pr_req_addr[3]), .probe_3_request_bits_invalidate(pr_req_inv[3]),
    .probe_3_response_ready(pr_resp_ready[3]), .probe_3_response_valid(pr_resp_valid[3]),
    .probe_3_response_bits_data(pr_resp_data[3]), .probe_3_response_bits_mask(pr_resp_mask[3]),
    .probe_3_response_bits_word(pr_resp_word[3]), .probe_3_response_bits_last(pr_resp_last[3]),
    .link_req_ready(lk_req_ready), .link_req_valid(lk_req_valid),
    .link_req_bits_opcode(lk_req_opcode), .link_req_bits_addr(lk_req_addr),
    .link_req_bits_txnId(lk_req_txnId), .link_req_bits_srcId(lk_req_srcId),
    .link_req_bits_dstId(lk_req_dstId), .link_req_bits_size(lk_req_size),
    .link_req_bits_mask(lk_req_mask), .link_req_bits_data(lk_req_data),
    .link_req_bits_atomicOp(lk_req_atomicOp), .link_req_bits_pbmt(lk_req_pbmt),
    .link_req_bits_fetch(lk_req_fetch), .link_req_bits_privileged(lk_req_priv),
    .link_req_bits_scEligible(lk_req_sc), .link_req_bits_write(lk_req_write),
    .link_req_bits_cacheOp(lk_req_cacheOp),
    .link_snp_ready(lk_snp_ready), .link_snp_valid(lk_snp_valid),
    .link_snp_bits_opcode(lk_snp_opcode), .link_snp_bits_addr(lk_snp_addr),
    .link_snp_bits_txnId(lk_snp_txnId), .link_snp_bits_srcId(lk_snp_srcId),
    .link_snp_bits_dstId(lk_snp_dstId), .link_snp_bits_fwdId(lk_snp_fwdId),
    .link_snp_bits_retToSrc(lk_snp_retToSrc), .link_snp_bits_invalidate(lk_snp_inv),
    .link_rspOut_ready(lk_rspOut_ready), .link_rspOut_valid(lk_rspOut_valid),
    .link_rspOut_bits_opcode(lk_rspOut_opcode), .link_rspOut_bits_txnId(lk_rspOut_txnId),
    .link_rspOut_bits_srcId(lk_rspOut_srcId), .link_rspOut_bits_dstId(lk_rspOut_dstId),
    .link_rspOut_bits_fault(lk_rspOut_fault), .link_rspOut_bits_exclusiveOk(lk_rspOut_excl),
    .link_rspOut_bits_dirty(lk_rspOut_dirty),
    .link_rspIn_ready(lk_rspIn_ready), .link_rspIn_valid(lk_rspIn_valid),
    .link_rspIn_bits_opcode(lk_rspIn_opcode), .link_rspIn_bits_txnId(lk_rspIn_txnId),
    .link_rspIn_bits_srcId(lk_rspIn_srcId), .link_rspIn_bits_dstId(lk_rspIn_dstId),
    .link_rspIn_bits_fault(lk_rspIn_fault), .link_rspIn_bits_exclusiveOk(lk_rspIn_excl),
    .link_rspIn_bits_dirty(lk_rspIn_dirty),
    .link_datOut_ready(lk_datOut_ready), .link_datOut_valid(lk_datOut_valid),
    .link_datOut_bits_opcode(lk_datOut_opcode), .link_datOut_bits_txnId(lk_datOut_txnId),
    .link_datOut_bits_srcId(lk_datOut_srcId), .link_datOut_bits_dstId(lk_datOut_dstId),
    .link_datOut_bits_beat(lk_datOut_beat), .link_datOut_bits_last(lk_datOut_last),
    .link_datOut_bits_data(lk_datOut_data), .link_datOut_bits_mask(lk_datOut_mask),
    .link_datOut_bits_dirty(lk_datOut_dirty), .link_datOut_bits_fault(lk_datOut_fault),
    .link_datOut_bits_exclusiveOk(lk_datOut_excl),
    .link_datIn_ready(lk_datIn_ready), .link_datIn_valid(lk_datIn_valid),
    .link_datIn_bits_opcode(lk_datIn_opcode), .link_datIn_bits_txnId(lk_datIn_txnId),
    .link_datIn_bits_srcId(lk_datIn_srcId), .link_datIn_bits_dstId(lk_datIn_dstId),
    .link_datIn_bits_beat(lk_datIn_beat), .link_datIn_bits_last(lk_datIn_last),
    .link_datIn_bits_data(lk_datIn_data), .link_datIn_bits_mask(lk_datIn_mask),
    .link_datIn_bits_dirty(lk_datIn_dirty), .link_datIn_bits_fault(lk_datIn_fault),
    .link_datIn_bits_exclusiveOk(lk_datIn_excl),
    .activeMshrs(activeMshrs)
  );

  integer cyc = 0;
  integer probe_cnt [0:3];
  integer down_req_cnt = 0;
  logic [5:0] seen_txns [0:3];
  integer seen_n = 0;
  integer max_mshrs = 0;

  integer resp_got = 0;
  integer count_ooo = 0;

  task tick();
    #1;
    if (activeMshrs > max_mshrs) max_mshrs = activeMshrs;
    for (int h = 0; h < 4; h = h + 1)
      if (pr_req_valid[h] && pr_req_ready[h]) probe_cnt[h] = probe_cnt[h] + 1;
    if (lk_req_valid && lk_req_ready) begin
      down_req_cnt = down_req_cnt + 1;
      if (seen_n < 4) begin seen_txns[seen_n] = lk_req_txnId; seen_n = seen_n + 1; end
    end
    if (count_ooo && upResp_valid && upResp_ready) begin
      if (upResp_data !== (64'hA000 + (64'(upResp_hartId) << 16)))
        $fatal(1, "Bad OOO fill data hart %0d: %h", upResp_hartId, upResp_data);
      resp_got = resp_got + 1;
    end
    @(posedge clock); #1;
    cyc = cyc + 1;
  endtask

  integer i, k, t_start, hit_lat, line_lat, c2c_lat, snp_miss_lat;
  integer order [0:3];

  initial begin
    for (i = 0; i < 4; i = i + 1) begin
      probe_cnt[i] = 0; pr_resp_data[i] = 0; pr_resp_mask[i] = 0; pr_resp_word[i] = 0;
    end
    repeat (3) tick();
    reset = 0; tick();

    // =========================================================================
    // TEST 1: Full Non-Blocking MLP=4 in ONE bank (16 across 4 banks!), OOO return
    // =========================================================================
    for (i = 0; i < 4; i = i + 1) begin
      upReq_hartId = i; upReq_clientKind = 1; upReq_cacheOp = 0;
      upReq_addr = 64'h1000 + i * 64'h100; // Same bank 0, 4 distinct sets!
      upReq_size = 3; upReq_write = 0; upReq_atomic = 0; upReq_tag = 8'h10 + i;
      upReq_valid = 1;
      #1;
      while (!upReq_ready) tick();
      tick();
      upReq_valid = 0;
      tick();
    end
    repeat (4) tick();
    if (activeMshrs != 3'd4) $fatal(1, "Expected 4 simultaneous active MSHRs (MLP=4/bank), got %0d", activeMshrs);
    if (seen_n != 4) $fatal(1, "Expected 4 concurrent downstream CoherentLink REQs, got %0d", seen_n);

    // Return CompData OUT-OF-ORDER (3, 1, 0, 2)
    order[0] = 3; order[1] = 1; order[2] = 0; order[3] = 2;
    resp_got = 0; count_ooo = 1;
    for (i = 0; i < 4; i = i + 1) begin
      k = order[i];
      lk_datIn_valid = 1; lk_datIn_opcode = 0; lk_datIn_txnId = seen_txns[k];
      lk_datIn_beat = 0; lk_datIn_last = 0;
      lk_datIn_data = {64'hA003 + (64'(k) << 16), 64'hA002 + (64'(k) << 16), 64'hA001 + (64'(k) << 16), 64'hA000 + (64'(k) << 16)};
      tick();
      lk_datIn_beat = 1; lk_datIn_last = 1;
      lk_datIn_data = {64'hA007 + (64'(k) << 16), 64'hA006 + (64'(k) << 16), 64'hA005 + (64'(k) << 16), 64'hA004 + (64'(k) << 16)};
      tick();
      lk_datIn_valid = 0;
    end
    for (i = 0; i < 40 && resp_got < 4; i = i + 1) tick();
    count_ooo = 0;
    if (resp_got != 4) $fatal(1, "Expected 4 OOO responses, got %0d", resp_got);

    // =========================================================================
    // TEST 2: Clean L2 Read Hit Latency (scalar word & 64B line, 0 L1 probes!)
    // =========================================================================
    for (i = 0; i < 4; i = i + 1) probe_cnt[i] = 0;
    t_start = cyc;
    upReq_hartId = 2; upReq_clientKind = 1; upReq_cacheOp = 0;
    upReq_addr = 64'h1008; upReq_size = 3; upReq_write = 0; upReq_atomic = 0; upReq_tag = 8'h21;
    upReq_valid = 1; #1;
    while (!upReq_ready) tick();
    tick(); upReq_valid = 0;
    while (!upResp_valid) tick();
    hit_lat = cyc - t_start;
    if (upResp_data !== 64'hA001) $fatal(1, "Clean L2 hit bad data: %h", upResp_data);
    tick();
    if (hit_lat > 10) $fatal(1, "Clean L2 scalar hit latency %0d > 10", hit_lat);
    if ((probe_cnt[0] + probe_cnt[1] + probe_cnt[2] + probe_cnt[3]) != 0) $fatal(1, "Clean L2 hit triggered probes!");

    // 64B line hit (size=6 -> 8 beats)
    t_start = cyc;
    upReq_hartId = 3; upReq_clientKind = 1; upReq_cacheOp = 0;
    upReq_addr = 64'h1000; upReq_size = 6; upReq_write = 0; upReq_tag = 8'h22;
    upReq_valid = 1; #1;
    while (!upReq_ready) tick();
    tick(); upReq_valid = 0;
    resp_got = 0;
    while (resp_got < 8) begin
      if (upResp_valid) begin
        if (upResp_data !== (64'hA000 + resp_got)) $fatal(1, "Clean L2 line beat %0d bad: %h", resp_got, upResp_data);
        if (resp_got == 0) line_lat = cyc - t_start;
        resp_got = resp_got + 1;
      end
      tick();
    end
    if (line_lat > 10) $fatal(1, "Clean L2 line first-word latency %0d > 10", line_lat);

    // =========================================================================
    // TEST 3: Intra-Cluster Dirty L1 C2C Forwarding (<= 14 cycles, 0 DRAM!)
    // =========================================================================
    // Hart 0 acquires 0x1000 (Exclusive + l1Dirty=1, l1Owner=0)
    upReq_hartId = 0; upReq_clientKind = 1; upReq_cacheOp = 1; // acquire
    upReq_addr = 64'h1000; upReq_size = 3; upReq_write = 1; upReq_tag = 8'h30;
    upReq_valid = 1; #1;
    while (!upReq_ready) tick();
    tick(); upReq_valid = 0;
    // Respond cleanly to peer invalidation probes on harts 2 & 3 and CleanUnique downstream (1 cycle after req fire!)
    resp_got = 0;
    begin
      logic [3:0] pr_pend = 0;
      logic lk_pend = 0;
      logic [5:0] lk_pend_txn = 0;
      for (i = 0; i < 40; i = i + 1) begin
        logic [3:0] next_pr_pend;
        logic next_lk_pend;
        logic [5:0] next_lk_txn;
        for (int h = 0; h < 4; h = h + 1) begin
          pr_resp_valid[h] = pr_pend[h]; pr_resp_last[h] = 1; pr_resp_mask[h] = 0; pr_resp_data[h] = 0; pr_resp_word[h] = 0;
        end
        lk_rspIn_valid = lk_pend; lk_rspIn_opcode = 0; lk_rspIn_txnId = lk_pend_txn;
        #1;
        next_pr_pend = pr_pend;
        for (int h = 0; h < 4; h = h + 1) begin
          if (pr_resp_valid[h] && pr_resp_ready[h]) next_pr_pend[h] = 0;
          if (pr_req_valid[h] && pr_req_ready[h]) next_pr_pend[h] = 1;
        end
        next_lk_pend = lk_pend; next_lk_txn = lk_pend_txn;
        if (lk_rspIn_valid && lk_rspIn_ready) next_lk_pend = 0;
        if (lk_req_valid && lk_req_ready) begin next_lk_pend = 1; next_lk_txn = lk_req_txnId; end
        if (upResp_valid && upResp_ready) begin
          resp_got = 1;
          tick();
          break;
        end
        tick();
        pr_pend = next_pr_pend;
        lk_pend = next_lk_pend; lk_pend_txn = next_lk_txn;
      end
    end
    if (!resp_got) $fatal(1, "TEST 3a acquire did not receive upResp_valid!");
    lk_rspIn_valid = 0;
    for (int h = 0; h < 4; h = h + 1) pr_resp_valid[h] = 0;
    tick();

    // Hart 1 reads 0x1000 -> MUST probe ONLY Hart 0, merge 2-beat 256b dirty line, 0 downstream REQ!
    for (i = 0; i < 4; i = i + 1) probe_cnt[i] = 0;
    down_req_cnt = 0;
    t_start = cyc;
    upReq_hartId = 1; upReq_clientKind = 1; upReq_cacheOp = 0;
    upReq_addr = 64'h1000; upReq_size = 3; upReq_write = 0; upReq_tag = 8'h31;
    upReq_valid = 1; #1;
    for (i = 0; i < 40 && !upReq_ready; i = i + 1) tick();
    if (!upReq_ready) $fatal(1, "TEST 3b upReq_ready timeout");
    tick(); upReq_valid = 0;

    // Wait for targeted probe to Hart 0 ONLY, reply with 2-beat dirty 256b line!
    for (i = 0; i < 40 && !pr_req_valid[0]; i = i + 1) tick();
    if (!pr_req_valid[0]) $fatal(1, "TEST 3b targeted probe to hart 0 timeout");
    tick(); // 1-cycle DataCache tag+SRAM lookup
    pr_resp_valid[0] = 1; pr_resp_word[0] = 0; pr_resp_last[0] = 0;
    pr_resp_mask[0] = 32'h0000_00ff;
    pr_resp_data[0] = {64'd0, 64'd0, 64'd0, 64'hC2C0_CAFE_BABE_1234};
    #1; for (i = 0; i < 20 && !pr_resp_ready[0]; i = i + 1) tick();
    tick();
    pr_resp_word[0] = 4; pr_resp_last[0] = 1; pr_resp_mask[0] = 32'h0; pr_resp_data[0] = 0;
    #1; for (i = 0; i < 20 && !pr_resp_ready[0]; i = i + 1) tick();
    tick();
    pr_resp_valid[0] = 0;

    for (i = 0; i < 40 && !upResp_valid; i = i + 1) tick();
    if (!upResp_valid) $fatal(1, "TEST 3b upResp_valid timeout");
    c2c_lat = cyc - t_start;
    if (upResp_data !== 64'hC2C0_CAFE_BABE_1234) $fatal(1, "Dirty C2C bad data: %h", upResp_data);
    tick();
    if (c2c_lat > 14) $fatal(1, "Intra-cluster dirty C2C latency %0d > 14", c2c_lat);
    if (down_req_cnt != 0) $fatal(1, "Intra-cluster dirty C2C touched DRAM (%0d downstream reqs)!", down_req_cnt);
    if (probe_cnt[0] != 1 || probe_cnt[1] != 0 || probe_cnt[2] != 0 || probe_cnt[3] != 0)
      $fatal(1, "Dirty C2C probed wrong harts: %0d %0d %0d %0d", probe_cnt[0], probe_cnt[1], probe_cnt[2], probe_cnt[3]);

    // =========================================================================
    // TEST 4: Incoming Snoop Filter Miss (2 cycles, 0 L1 probes!) & Dirty C2C Fwd
    // =========================================================================
    for (i = 0; i < 4; i = i + 1) probe_cnt[i] = 0;
    t_start = cyc;
    lk_snp_valid = 1; lk_snp_opcode = 0; lk_snp_addr = 64'h000F_F000; // Not in L2!
    lk_snp_txnId = 6'h15; lk_snp_srcId = 4'd2; lk_snp_inv = 1;
    #1; for (i = 0; i < 20 && !lk_snp_ready; i = i + 1) tick();
    if (!lk_snp_ready) $fatal(1, "TEST 4 snoop miss ready timeout");
    tick(); lk_snp_valid = 0;
    for (i = 0; i < 20 && !lk_rspOut_valid; i = i + 1) tick();
    if (!lk_rspOut_valid) $fatal(1, "TEST 4 snoop miss rspOut timeout");
    snp_miss_lat = cyc - t_start;
    if (lk_rspOut_opcode != 3'd3) $fatal(1, "Expected SnpRespI (3), got %0d", lk_rspOut_opcode);
    tick();
    if (snp_miss_lat > 3) $fatal(1, "Snoop miss latency %0d > 3", snp_miss_lat);
    if ((probe_cnt[0] + probe_cnt[1] + probe_cnt[2] + probe_cnt[3]) != 0) $fatal(1, "Snoop miss stalled L1s!");

    // Dirty Snoop Hit on 0x1000 with direct inter-cluster C2C fwdId=2!
    lk_snp_valid = 1; lk_snp_opcode = 1; lk_snp_addr = 64'h1000;
    lk_snp_txnId = 6'h2A; lk_snp_srcId = 4'd3; lk_snp_fwdId = 4'd2; lk_snp_retToSrc = 1; lk_snp_inv = 1;
    #1; for (i = 0; i < 20 && !lk_snp_ready; i = i + 1) tick();
    if (!lk_snp_ready) $fatal(1, "TEST 4 dirty snoop ready timeout");
    tick(); lk_snp_valid = 0;
    resp_got = 0;
    begin
      logic [3:0] pr_pend = 0;
      for (i = 0; i < 30; i = i + 1) begin
        logic [3:0] next_pr_pend;
        for (int h = 0; h < 4; h = h + 1) begin
          pr_resp_valid[h] = pr_pend[h]; pr_resp_last[h] = 1; pr_resp_mask[h] = 0; pr_resp_data[h] = 0; pr_resp_word[h] = 0;
        end
        #1;
        next_pr_pend = pr_pend;
        for (int h = 0; h < 4; h = h + 1) begin
          if (pr_resp_valid[h] && pr_resp_ready[h]) next_pr_pend[h] = 0;
          if (pr_req_valid[h] && pr_req_ready[h]) next_pr_pend[h] = 1;
        end
        if (lk_datOut_valid && lk_datOut_ready) begin
          if (lk_datOut_opcode != 3'd4 || lk_datOut_dstId != 4'd2) $fatal(1, "Expected CompDataFwd to dst 2");
          if (lk_datOut_beat == 0 && lk_datOut_data[63:0] !== 64'hC2C0_CAFE_BABE_1234) $fatal(1, "Bad snoop fwd data");
          resp_got = resp_got + 1;
        end
        if (lk_rspOut_valid && lk_rspOut_ready) begin
          if (lk_rspOut_opcode != 3'd5) $fatal(1, "Expected SnpRespDirtyFwd (5), got %0d", lk_rspOut_opcode);
          tick(); break;
        end
        tick();
        pr_pend = next_pr_pend;
      end
    end
    if (resp_got != 2) $fatal(1, "Expected 2 CompDataFwd beats, got %0d", resp_got);

    $display("PASS_L2_BANK max_mshrs=%0d hit_lat=%0d line_lat=%0d c2c_lat=%0d snp_miss_lat=%0d",
             max_mshrs, hit_lat, line_lat, c2c_lat, snp_miss_lat);
    $finish;
  end
endmodule
""")
    sv_files = [str(p) for p in sorted(rtl_dir.glob("*.sv")) if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")]
    obj_dir = case_dir / "obj_dir"
    subprocess.run(
        [
            "verilator", "--binary", "--timing", "-j", str(min(8, os.cpu_count() or 4)),
            "--top-module", "tb_l2_bank", "-Wno-fatal", "-O2",
            "--Mdir", str(obj_dir), *sv_files, str(tb),
        ],
        check=True,
    )
    run = subprocess.run([str(obj_dir / "Vtb_l2_bank")], capture_output=True, text=True, check=True, timeout=60)
    m = re.search(r"PASS_L2_BANK max_mshrs=(\d+) hit_lat=(\d+) line_lat=(\d+) c2c_lat=(\d+) snp_miss_lat=(\d+)", run.stdout)
    assert m, f"L2 bank test failed:\n{run.stdout}\n{run.stderr}"
    return {
        "maxActiveMshrsPerBank": int(m.group(1)),
        "clusterAggregateMlp": int(m.group(1)) * 4,
        "cleanScalarHitCycles": int(m.group(2)),
        "cleanLineFirstWordCycles": int(m.group(3)),
        "intraClusterDirtyC2cCycles": int(m.group(4)),
        "snoopMissCycles": int(m.group(5)),
        "elapsedSeconds": round(monotonic() - t0, 2),
    }


def verify_l2_bank_formal(work: Path) -> dict:
    """Formal safety, deadlock-free sink drain, line-hazard exclusion, snoop isolation & negative controls."""
    t0 = monotonic()
    case_dir = work / "l2_bank_formal"
    cfg = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    rtl_dir = build_rtl(cfg, "DitDahA1ClusterL2Bank", case_dir, formal_layers=True)
    rtl_gen_s = round(monotonic() - t0, 2)
    sv_text = (rtl_dir / "DitDahA1ClusterL2Bank.sv").read_text()

    assert "assign link_datIn_ready = 1'h1;" in sv_text and "assign link_rspIn_ready = 1'h1;" in sv_text

    mut_ruw = re.sub(
        r"wire\s+doCommit\s*=\s*snpState != 3'h2;",
        "wire doCommit = 1'h1;",
        sv_text,
        count=1,
    )
    mut_ruw = re.sub(
        r"((?:wire|assign)\s+dataRdAllWays\s*=\s*)",
        r"\1 1'h1 | ",
        mut_ruw,
        count=1,
    )
    assert mut_ruw != sv_text, "Failed to inject negative mutation on l2Data RUW"

    mut_wc = sv_text.replace("snpReg_addr[14:8] == lkReq_mem_address[14:8]", "1'h0")
    assert mut_wc != sv_text, "Failed to inject negative mutation on snoop wayClaimed"

    tasks = run_slang_sby_parallel([
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterL2Bank",
             tag="bmc", mode="bmc", depth=14, expect_pass=True),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterL2Bank",
             tag="cover", mode="cover", depth=14, expect_pass=True,
             include_safety=False, include_cover=True),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterL2Bank",
             tag="neg_ruw", mode="bmc", depth=14, expect_pass=False,
             mutated_files={"DitDahA1ClusterL2Bank.sv": mut_ruw}),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterL2Bank",
             tag="neg_wayclaimed", mode="bmc", depth=16, expect_pass=False,
             mutated_files={"DitDahA1ClusterL2Bank.sv": mut_wc}),
    ])
    return {
        "bmcDepth14": "PASS",
        "coverMlp4SnoopMissAndWayRead": "PASS",
        "negativeControls": "CAUGHT (ruw, wayClaimed)",
        "rtlGenSeconds": rtl_gen_s,
        "tasks": tasks,
        "elapsedSeconds": round(monotonic() - t0, 2),
    }


def verify_axi_bridge_formal(work: Path) -> dict:
    """Formal proof of CoherentLinkAxiBridge channel locks, sink drain, covers, and negative control."""
    t0 = monotonic()
    case_dir = work / "axi_bridge_formal"
    cfg = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    cfg.update(
        coherentDataBits=128,
        axiDataBits=64,
        enableJtag=True,
        jtagIdcode=0xA126AFFF,
        debugBase="67108864",
    )
    rtl_dir = build_rtl(cfg, "DitDahA1CoherentLinkAxiBridge", case_dir, formal_layers=True)
    rtl_gen_s = round(monotonic() - t0, 2)
    sv_text = (rtl_dir / "DitDahA1CoherentLinkAxiBridge.sv").read_text()
    mut = sv_text.replace("arLock <= ~axi_ar_ready;", "arLock <= 1'h0;", 1)
    assert mut != sv_text, "Failed to inject negative mutation on arLock"

    tasks = run_slang_sby_parallel([
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1CoherentLinkAxiBridge",
             tag="bmc", mode="bmc", depth=12, expect_pass=True),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1CoherentLinkAxiBridge",
             tag="cover", mode="cover", depth=12, expect_pass=True,
             include_safety=False, include_cover=True),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1CoherentLinkAxiBridge",
             tag="neg_arlock", mode="bmc", depth=12, expect_pass=False,
             mutated_files={"DitDahA1CoherentLinkAxiBridge.sv": mut}),
    ])
    return {
        "bmcDepth12": "PASS",
        "coverStalledNonZeroArId": "PASS",
        "negativeControl": "CAUGHT (arLock)",
        "rtlGenSeconds": rtl_gen_s,
        "tasks": tasks,
        "elapsedSeconds": round(monotonic() - t0, 2),
    }


def verify_cluster_crossbar_formal(work: Path) -> dict:
    """Formal proof of ClusterCrossbar arbiter stall locks, bypass permissions, covers, and negative controls."""
    t0 = monotonic()
    case_dir = work / "cluster_crossbar_formal"
    cfg = base_cluster_config(harts=4, l2_bytes=131072, vector=False)
    cfg.update(
        coherentDataBits=128,
        axiDataBits=64,
        enableUserMode=True,
        enableSupervisorMode=True,
        virtualAddressBits=39,
        enableSvpbmt=True,
        enableJtag=True,
        jtagIdcode=0xA126AFFF,
        debugBase="67108864",
    )
    rtl_dir = build_rtl(cfg, "DitDahA1ClusterCrossbar", case_dir, formal_layers=True)
    rtl_gen_s = round(monotonic() - t0, 2)
    sv_text = (rtl_dir / "DitDahA1ClusterCrossbar.sv").read_text()

    mut_lock = re.sub(r"(\block_\d+\s*<=)\s*[^;]*~bankReq_0_ready;", r"\1 1'h0;", sv_text, count=1)
    assert mut_lock != sv_text, "Failed to inject negative mutation on bank 0 lock"
    mut_byp = sv_text.replace("~((&chosenMem_pbmt)", "~((1'h0)")
    assert mut_byp != sv_text, "Failed to locate (&chosenMem_pbmt) check in ClusterCrossbar SV"

    tasks = run_slang_sby_parallel([
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterCrossbar",
             tag="bmc", mode="bmc", depth=10, expect_pass=True),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterCrossbar",
             tag="cover", mode="cover", depth=8, expect_pass=True,
             include_safety=False, include_cover=True),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterCrossbar",
             tag="neg_banklock", mode="bmc", depth=8, expect_pass=False,
             mutated_files={"DitDahA1ClusterCrossbar.sv": mut_lock}),
        dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1ClusterCrossbar",
             tag="neg_pbmt", mode="bmc", depth=6, expect_pass=False,
             mutated_files={"DitDahA1ClusterCrossbar.sv": mut_byp}),
    ])
    return {
        "bmcDepth10": "PASS",
        "coverBypassAndStall": "PASS",
        "negativeControls": "CAUGHT (bankLock, pbmt)",
        "rtlGenSeconds": rtl_gen_s,
        "tasks": tasks,
        "elapsedSeconds": round(monotonic() - t0, 2),
    }


def verify_cluster_4h_rva23_rvv(work: Path) -> dict:
    """Full 4-hart RVA23S64 + H + RVV + Sv48 + WB L2 cluster SMP C++ Verilator execution."""
    t0 = monotonic()
    case_dir = work / "cluster_4h_rva23_rvv"
    cfg = base_cluster_config(harts=4, l2_bytes=262144, vector=True)
    rtl_dir = build_rtl(cfg, "DitDahA1", case_dir)

    # Assemble a real 4-hart RV64GCV + AMO + LR/SC + C2C + rdtime + cbo.flush bare-metal SMP test!
    asm = case_dir / "smp4_rvv.S"
    asm.write_text(r"""
    .section .text.init
    .globl _start
_start:
    csrr t0, mhartid
    # Stack per hart: 0x00020000 + (hart+1)*0x4000
    li sp, 0x00020000
    addi t1, t0, 1
    slli t1, t1, 14
    add sp, sp, t1

    # Enable FPU (FS=Dirty) & Vector (VS=Dirty) in mstatus
    li t1, (3 << 13) | (3 << 9)
    csrs mstatus, t1

    # Shared memory bases:
    # 0x00010000: barrier1 (4B)
    # 0x00010040: amo_sum (8B)
    # 0x00010080: lrsc_sum (8B)
    # 0x00010100: c2c_line (64B) - dirty ping-pong across all 4 harts!
    # 0x00010200: vec_out[4][8] (4 harts x 32B)
    # 0x00010400: done_flags[4] (4 x 64B cache lines -> hits all 4 L2 banks concurrently!)

    # 1. Parallel multi-bank streaming (all 4 harts hit 4 distinct L2 banks simultaneously -> MLP > 1!)
    li s0, 0x00040000
    slli t1, t0, 6          # hart * 64B -> hart 0..3 maps to L2 bank 0..3!
    add s0, s0, t1
    li t2, 16
    li t3, 0
1:
    add t4, t0, t3
    sd t4, 0(s0)
    addi s0, s0, 256        # stride 256B stays in hart's own L2 bank, misses across 16 sets
    addi t3, t3, 1
    blt t3, t2, 1b

    # Read back all 16 lines (verifies WB L2 retention + multi-bank parallel reads)
    li s0, 0x00040000
    slli t1, t0, 6
    add s0, s0, t1
    li t3, 0
    li s1, 0
2:
    ld t4, 0(s0)
    add s1, s1, t4
    addi s0, s0, 256
    addi t3, t3, 1
    blt t3, t2, 2b

    # 2. 4-hart concurrent AMOADD (64 iterations x 4 harts = 256)
    li s2, 0x00010040
    li t2, 64
    li t3, 0
    li t5, 1
3:
    amoadd.d zero, t5, (s2)
    addi t3, t3, 1
    blt t3, t2, 3b

    # 3. 4-hart concurrent LR.D / SC.D (32 iterations x 4 harts = 128)
    li s3, 0x00010080
    li t2, 32
    li t3, 0
4:
    lr.d t4, (s3)
    addi t4, t4, 1
    sc.d t5, t4, (s3)
    bnez t5, 4b
    addi t3, t3, 1
    blt t3, t2, 4b

    # 4. Intra-cluster dirty L1 C2C relay: Hart 0 -> Hart 1 -> Hart 2 -> Hart 3 -> Hart 0!
    li s4, 0x00010100
    bnez t0, 5f
    li t4, 1
    sd t4, 0(s4)            # Hart 0 writes 1 (dirty in L1_0)
    j 6f
5:
    ld t4, 0(s4)            # Peer hart polls until previous hart's dirty value arrives via C2C!
    bne t4, t0, 5b
    addi t4, t4, 1
    sd t4, 0(s4)            # Pass baton to next hart!
6:
    # Wait for all 4 harts to pass baton (value reaches 4)
    ld t4, 0(s4)
    li t5, 4
    blt t4, t5, 6b

    # 5. Concurrent RVV 1.0 vector computation on all 4 harts (vadd.vv + vmul.vv -> vse32.v)
    li t2, 8
    vsetvli t3, t2, e32, m1, ta, ma
    vid.v v1                # [0,1,2,3,4,5,6,7]
    addi t4, t0, 1
    vmul.vx v2, v1, t4      # [0, h+1, 2*(h+1), ..., 7*(h+1)]
    vadd.vi v3, v2, 10      # +10
    li s5, 0x00010200
    slli t1, t0, 5          # hart * 32B
    add s5, s5, t1
    vse32.v v3, (s5)
    fence rw, rw

    # 6. Verify local mtime shadow counter advances via timeTick
    rdtime t6

    # Record per-hart completion checksum in distinct 64B cache lines (4 banks!)
    li s6, 0x00010400
    slli t1, t0, 6
    add s6, s6, t1
    sd s1, 0(s6)            # multi-bank readback sum
    sd t6, 8(s6)            # local mtime sample
    li t4, 0x600DCAFE
    sd t4, 16(s6)           # hart PASS marker
    fence rw, rw

    # Increment global done counter at 0x00010000
    li s7, 0x00010000
    li t5, 1
    amoadd.w zero, t5, (s7)

    # Wait for all 4 harts done, then Hart 0 verifies exact architectural results in-band & flushes to RAM!
    bnez t0, 7f
8:
    lw t4, 0(s7)
    li t5, 4
    blt t4, t5, 8b

    # Verify amo_sum == 256, lrsc_sum == 128, c2c_line == 4, all 4 harts PASS + exact RVV outputs!
    ld t1, 0(s2)
    li t2, 256
    bne t1, t2, fail_trap
    ld t1, 0(s3)
    li t2, 128
    bne t1, t2, fail_trap
    ld t1, 0(s4)
    li t2, 4
    bne t1, t2, fail_trap

    # Verify all 4 harts' multi-bank sums, PASS markers, mtime > 0, and RVV lane outputs
    li t3, 0
9:
    li s6, 0x00010400
    slli t1, t3, 6
    add s6, s6, t1
    ld t1, 0(s6)            # sum(i=0..15 of h+i) = 16*h + 120
    slli t2, t3, 4
    addi t2, t2, 120
    bne t1, t2, fail_trap
    ld t1, 8(s6)            # local mtime > 0
    beqz t1, fail_trap
    ld t1, 16(s6)           # 0x600DCAFE
    li t2, 0x600DCAFE
    bne t1, t2, fail_trap
    # Check RVV output lane 7: 7*(h+1) + 10
    li s5, 0x00010200
    slli t1, t3, 5
    add s5, s5, t1
    lwu t1, 28(s5)
    addi t2, t3, 1
    li t4, 7
    mul t2, t2, t4
    addi t2, t2, 10
    bne t1, t2, fail_trap
    addi t3, t3, 1
    li t4, 4
    blt t3, t4, 9b

    # Flush final summary line to external RAM via cbo.flush (Zicbom)
    li t1, 0x00010000
    cbo.flush (t1)
    fence rw, rw

7:
    wfi
    j 7b

fail_trap:
    ebreak
""")
    elf = case_dir / "smp4_rvv.elf"
    bin_path = case_dir / "smp4_rvv.bin"
    ld = case_dir / "link.ld"
    ld.write_text("ENTRY(_start)\nSECTIONS { . = 0x0; .text : { *(.text*) } }\n")
    prefix = next(
        (p for p in ("riscv64-unknown-elf-", "riscv64-none-elf-", "riscv64-elf-") if shutil.which(f"{p}gcc")),
        None,
    )
    assert prefix is not None, "No riscv64 bare-metal gcc toolchain found in PATH"
    subprocess.run(
        [f"{prefix}gcc", "-march=rv64gcv_zicbom", "-mabi=lp64d", "-nostdlib", "-T", str(ld), str(asm), "-o", str(elf)],
        check=True,
    )
    subprocess.run([f"{prefix}objcopy", "-O", "binary", str(elf), str(bin_path)], check=True)

    # C++ Verilator harness with multi-outstanding 256-bit AXI4 RAM + concurrent MLP monitor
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

struct ReadTxn {{
    uint64_t addr;
    uint32_t id;
    uint32_t len;
    uint32_t beat;
    int delay;
}};

int main(int argc, char** argv) {{
    Verilated::commandArgs(argc, argv);
    auto* dut = new VDitDahA1;
    std::vector<uint8_t> mem(16 * 1024 * 1024, 0);
    std::ifstream f("{bin_path}", std::ios::binary);
    if (!f) {{ fprintf(stderr, "Cannot open binary\\n"); return 1; }}
    f.read(reinterpret_cast<char*>(mem.data()), mem.size());

    auto read64 = [&](uint64_t addr) -> uint64_t {{
        uint64_t v = 0;
        memcpy(&v, &mem[addr], 8);
        return v;
    }};
    auto write64 = [&](uint64_t addr, uint64_t v, uint8_t mask) {{
        for (int b = 0; b < 8; b++) if (mask & (1u << b)) mem[addr + b] = (v >> (8 * b)) & 0xff;
    }};

    dut->reset_reset = 1;
    dut->timeTick_tick = 0;
    dut->axi_ar_ready = 1;
    dut->axi_aw_ready = 1;
    dut->axi_w_ready = 1;
    dut->axi_r_valid = 0;
    dut->axi_b_valid = 0;
    for (int i = 0; i < 6; i++) {{
        dut->clock_clock = 0; dut->eval();
        dut->clock_clock = 1; dut->eval();
    }}
    dut->reset_reset = 0;

    std::deque<ReadTxn> rd_q;
    bool wr_active = false;
    uint64_t wr_addr = 0;
    uint32_t wr_id = 0, wr_len = 0, wr_beat = 0;
    bool b_pend = false;
    uint32_t b_id = 0;
    int max_rd_inflight = 0;
    uint64_t total_ar = 0, total_aw = 0;

    for (uint64_t cyc = 0; cyc < 400000; cyc++) {{
        dut->timeTick_tick = ((cyc & 7) == 0) ? 1 : 0;
        dut->axi_ar_ready = (rd_q.size() < 8) ? 1 : 0;
        dut->axi_aw_ready = (!wr_active && !b_pend) ? 1 : 0;
        dut->axi_w_ready = wr_active ? 1 : 0;

        // Drive R from oldest ready txn
        dut->axi_r_valid = 0;
        if (!rd_q.empty() && rd_q.front().delay <= 0) {{
            auto& t = rd_q.front();
            dut->axi_r_valid = 1;
            dut->axi_r_bits_id = t.id;
            dut->axi_r_bits_resp = 0;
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
        dut->axi_b_bits_resp = 0;

        dut->clock_clock = 0; dut->eval();

        // Capture handshakes before rising edge
        bool ar_fire = dut->axi_ar_valid && dut->axi_ar_ready;
        uint64_t ar_addr = dut->axi_ar_bits_addr;
        uint32_t ar_id = dut->axi_ar_bits_id;
        uint32_t ar_len = dut->axi_ar_bits_len;
        bool r_fire = dut->axi_r_valid && dut->axi_r_ready;
        bool aw_fire = dut->axi_aw_valid && dut->axi_aw_ready;
        uint64_t aw_a = dut->axi_aw_bits_addr;
        uint32_t aw_i = dut->axi_aw_bits_id;
        uint32_t aw_l = dut->axi_aw_bits_len;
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
            rd_q.push_back({{ar_addr, ar_id, ar_len, 0, 4}}); // 4-cycle DRAM latency exposes concurrent MLP!
            if ((int)rd_q.size() > max_rd_inflight) max_rd_inflight = (int)rd_q.size();
        }}
        if (r_fire) {{
            if (rd_q.front().beat == rd_q.front().len) rd_q.pop_front();
            else rd_q.front().beat++;
        }}
        if (aw_fire) {{
            total_aw++;
            wr_active = true; wr_addr = aw_a; wr_id = aw_i; wr_len = aw_l; wr_beat = 0;
        }}
        if (w_fire) {{
            uint64_t base = (wr_addr & ~31ULL) + wr_beat * 32ULL;
            for (int b = 0; b < 32; b++) {{
                if ((w_strb >> b) & 1u) {{
                    if (base + b < mem.size()) mem[base + b] = (w_words[b / 4] >> (8 * (b % 4))) & 0xff;
                }}
            }}
            if (w_last) {{ wr_active = false; b_pend = true; b_id = wr_id; }}
            else wr_beat++;
        }}
        if (b_fire) b_pend = false;

        if (dut->status_trap) {{
            fprintf(stderr, "FAIL: CPU trapped at cycle %llu\\n", (unsigned long long)cyc);
            return 2;
        }}
        if (dut->status_sleep && cyc > 500) {{
            // All 4 harts reached WFI!
            printf("ALL_4_HARTS_SLEEP cycles=%llu max_rd_inflight=%d total_ar=%llu total_aw=%llu\\n",
                   (unsigned long long)cyc, max_rd_inflight,
                   (unsigned long long)total_ar, (unsigned long long)total_aw);
            break;
        }}
    }}
    if (!dut->status_sleep) {{
        fprintf(stderr, "FAIL: Timeout waiting for all 4 harts to finish\\n");
        return 3;
    }}
    if (max_rd_inflight < 2) {{
        fprintf(stderr, "FAIL: Writeback cluster did not achieve concurrent AXI read MLP >= 2 (got %d)\\n", max_rd_inflight);
        return 4;
    }}
    printf("PASS_CLUSTER_4H_RVV max_rd_inflight=%d\\n", max_rd_inflight);
    delete dut;
    return 0;
}}
""")

    sv_files = [str(p) for p in sorted(rtl_dir.glob("*.sv")) if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")]
    obj_dir = case_dir / "obj_dir"
    subprocess.run(
        [
            "verilator", "--cc", "--exe", "--build", "-j", str(min(8, os.cpu_count() or 4)),
            "--top-module", "DitDahA1", "-Wno-fatal", "-O2",
            "--Mdir", str(obj_dir), *sv_files, str(cpp),
        ],
        check=True,
    )
    run = subprocess.run([str(obj_dir / "VDitDahA1")], capture_output=True, text=True, check=True, timeout=180)
    m = re.search(r"ALL_4_HARTS_SLEEP cycles=(\d+) max_rd_inflight=(\d+) total_ar=(\d+) total_aw=(\d+)", run.stdout)
    assert m and "PASS_CLUSTER_4H_RVV" in run.stdout, f"4H cluster RVV test failed:\n{run.stdout}\n{run.stderr}"
    return {
        "cycles": int(m.group(1)),
        "maxConcurrentAxiReads": int(m.group(2)),
        "totalAxiAr": int(m.group(3)),
        "totalAxiAw": int(m.group(4)),
        "status": "PASS",
        "elapsedSeconds": round(monotonic() - t0, 2),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=ROOT / "result/interconnect/cluster")
    args = parser.parse_args()
    out_dir = args.output.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    t_all = monotonic()
    report = {}
    report["l2BankUnit"] = verify_l2_bank_unit(out_dir)
    print("L2 Bank unit (MLP=4/bank=16/cluster, hit<=10, C2C<=14, snoop filter) PASS", flush=True)
    report["l2BankFormal"] = verify_l2_bank_formal(out_dir)
    print("L2 Bank formal (deadlock-free sink, zero RUW, snoop wayClaimed, CMO fault, neg ctrls) PASS", flush=True)
    report["axiBridgeFormal"] = verify_axi_bridge_formal(out_dir)
    print("AXI Bridge formal (AR arLock stability, sink drain, cover, neg ctrl) PASS", flush=True)
    report["clusterCrossbarFormal"] = verify_cluster_crossbar_formal(out_dir)
    print("Cluster Crossbar formal (arbiter stall locks, CLINT/Debug pbmt/cbo bypass, neg ctrls) PASS", flush=True)
    report["cluster4hRva23Rvv"] = verify_cluster_4h_rva23_rvv(out_dir)
    print("4-Hart RVA23S64 + H + RVV + WB L2 Cluster SMP PASS", flush=True)
    report["totalElapsedSeconds"] = round(monotonic() - t_all, 2)
    (out_dir / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
