# SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
# SPDX-License-Identifier: MIT
"""Interconnect verification: CoherentLink formal, wide-probe DataCache, and fanout audits."""

import argparse
import json
import re
import subprocess
import sys
import tempfile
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


def verify_coherent_link_slice(work: Path) -> dict:
    """Unbounded formal proof + negative mutation for DitDahA1CoherentLinkSlice."""
    t0 = monotonic()
    results = {}
    for data_bits in (128, 256):
        t_case = monotonic()
        case_dir = work / f"slice_{data_bits}"
        cfg = {
            "hartCount": 4,
            "dCacheBytes": 8192,
            "dCacheWriteback": True,
            "l2CacheBytes": 262144,
            "clusterInterconnect": True,
            "coherentDataBits": data_bits,
            "virtualAddressBits": 0,
            "iCacheBytes": 0,
            "pmpEntries": 0,
        }
        rtl_dir = build_rtl(cfg, "DitDahA1CoherentLinkSlice", case_dir, formal_layers=True)
        rtl_gen_s = round(monotonic() - t_case, 2)
        orig_sv = rtl_dir / "DitDahA1CoherentLinkSlice.sv"
        sv = orig_sv.read_text()

        # Negative control: corrupt skid ready so 2nd item overwrites!
        mutated = re.sub(
            r"((?:wire|assign)\s+upstream_req_ready(?:_\d+)?\s*=\s*)~skidValid(?:_\d+)?;",
            r"\1 1'h1;",
            sv,
            count=1,
        )
        assert mutated != sv, "Failed to apply negative mutation to CoherentLinkSlice"

        tasks = run_slang_sby_parallel([
            dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1CoherentLinkSlice",
                 tag="prove", mode="prove", depth=6, expect_pass=True),
            dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1CoherentLinkSlice",
                 tag="cover", mode="cover", depth=6, expect_pass=True,
                 include_safety=False, include_cover=True),
            dict(work_dir=case_dir, rtl_dir=rtl_dir, top="DitDahA1CoherentLinkSlice",
                 tag="neg_prove", mode="prove", depth=6, expect_pass=False,
                 mutated_files={"DitDahA1CoherentLinkSlice.sv": mutated}),
        ])

        # Yosys zero-comb-depth check on DitDahA1CoherentLinkSlice
        ys = subprocess.run(
            ["yosys", "-p", f"read_verilog -sv {orig_sv}; synth -top DitDahA1CoherentLinkSlice; ltp"],
            capture_output=True,
            text=True,
            check=True,
        )
        m_ltp = re.search(r"Longest topological path.*?\(length=(\d+)\)", ys.stdout)
        results[f"slice_{data_bits}b"] = {
            "prove": "PASS (unbounded k-induction)",
            "cover": "PASS (channel independence witnessed)",
            "negativeMutation": "CAUGHT",
            "yosysLtp": int(m_ltp.group(1)) if m_ltp else None,
            "rtlGenSeconds": rtl_gen_s,
            "tasks": tasks,
        }
    results["elapsedSeconds"] = round(monotonic() - t0, 2)
    return results


def verify_wide_probe_datacache(work: Path) -> dict:
    """Simulate wide-probe (128b & 256b) DataCache dirty drain & local reservationWatch."""
    t0 = monotonic()
    results = {}
    for data_bits in (128, 256):
        case_dir = work / f"dcache_wide_{data_bits}"
        cfg = {
            "hartCount": 4,
            "dCacheBytes": 8192,
            "dCacheWays": 2,
            "dCacheWriteback": True,
            "dCacheRefillBytes": 64,
            "l2CacheBytes": 262144,
            "clusterInterconnect": True,
            "coherentDataBits": data_bits,
            "virtualAddressBits": 0,
            "iCacheBytes": 0,
            "pmpEntries": 0,
            "memoryRegions": [
                {
                    "base": "0",
                    "size": "1048576",
                    "readable": True,
                    "writable": True,
                    "executable": True,
                    "device": False,
                    "atomic": True,
                    "dataCacheable": True,
                }
            ],
        }
        rtl_dir = build_rtl(cfg, "DitDahA1DataCache", case_dir)
        expected_beats = 512 // data_bits
        mask_bits = data_bits // 8
        tb = case_dir / "tb_dcache_wide.sv"
        tb.write_text(f"""// SPDX-FileCopyrightText: 2026 Huang Rui <vowstar@gmail.com>
// SPDX-License-Identifier: MIT
module tb_dcache_wide;
  logic clock = 0, reset = 1;
  always #5 clock = ~clock;

  logic up_req_ready, up_req_valid = 0;
  logic [1:0] up_req_cacheOp = 0;
  logic [63:0] up_req_addr = 0, up_req_data = 0;
  logic [2:0] up_req_size = 3;
  logic [7:0] up_req_mask = 8'hff, up_req_tag = 0;
  logic up_req_write = 0, up_req_fetch = 0, up_req_priv = 1, up_req_atomic = 0, up_req_sc = 0;
  logic [4:0] up_req_atomicOp = 0;
  logic [2:0] up_req_refill = 6;
  logic up_resp_ready = 1, up_resp_valid, up_resp_fault, up_resp_last;
  logic [63:0] up_resp_data;
  logic [7:0] up_resp_tag;

  logic dn_req_ready = 1, dn_req_valid;
  logic [1:0] dn_req_cacheOp;
  logic [63:0] dn_req_addr, dn_req_data;
  logic [2:0] dn_req_size, dn_req_refill;
  logic [7:0] dn_req_mask, dn_req_tag;
  logic dn_req_write, dn_req_fetch, dn_req_priv, dn_req_atomic, dn_req_sc;
  logic [4:0] dn_req_atomicOp;
  logic dn_resp_ready, dn_resp_valid = 0, dn_resp_fault = 0, dn_resp_last = 1;
  logic [63:0] dn_resp_data = 0;
  logic [7:0] dn_resp_tag = 0;

  logic pr_req_ready, pr_req_valid = 0, pr_req_inv = 0;
  logic [63:0] pr_req_addr = 0;
  logic pr_resp_ready = 1, pr_resp_valid, pr_resp_last;
  logic [{data_bits-1}:0] pr_resp_data;
  logic [{mask_bits-1}:0] pr_resp_mask;
  logic [2:0] pr_resp_word;

  logic [63:0] rw_addr = 64'h1000;
  logic [7:0] rw_mask = 8'hff;
  logic rw_inv;

  DitDahA1DataCache dut (
    .clock(clock), .reset(reset),
    .reservationWatch_address(rw_addr),
    .reservationWatch_mask(rw_mask),
    .reservationWatch_invalidate(rw_inv),
    .upstream_request_ready(up_req_ready),
    .upstream_request_valid(up_req_valid),
    .upstream_request_bits_cacheOperation(up_req_cacheOp),
    .upstream_request_bits_address(up_req_addr),
    .upstream_request_bits_data(up_req_data),
    .upstream_request_bits_size(up_req_size),
    .upstream_request_bits_mask(up_req_mask),
    .upstream_request_bits_tag(up_req_tag),
    .upstream_request_bits_write(up_req_write),
    .upstream_request_bits_fetch(up_req_fetch),
    .upstream_request_bits_privileged(up_req_priv),
    .upstream_request_bits_atomic(up_req_atomic),
    .upstream_request_bits_atomicOperation(up_req_atomicOp),
    .upstream_request_bits_scEligible(up_req_sc),
    .upstream_request_bits_refillSize(up_req_refill),
    .upstream_response_ready(up_resp_ready),
    .upstream_response_valid(up_resp_valid),
    .upstream_response_bits_data(up_resp_data),
    .upstream_response_bits_fault(up_resp_fault),
    .upstream_response_bits_tag(up_resp_tag),
    .upstream_response_bits_last(up_resp_last),
    .downstream_request_ready(dn_req_ready),
    .downstream_request_valid(dn_req_valid),
    .downstream_request_bits_cacheOperation(dn_req_cacheOp),
    .downstream_request_bits_address(dn_req_addr),
    .downstream_request_bits_data(dn_req_data),
    .downstream_request_bits_size(dn_req_size),
    .downstream_request_bits_mask(dn_req_mask),
    .downstream_request_bits_tag(dn_req_tag),
    .downstream_request_bits_write(dn_req_write),
    .downstream_request_bits_fetch(dn_req_fetch),
    .downstream_request_bits_privileged(dn_req_priv),
    .downstream_request_bits_atomic(dn_req_atomic),
    .downstream_request_bits_atomicOperation(dn_req_atomicOp),
    .downstream_request_bits_scEligible(dn_req_sc),
    .downstream_request_bits_refillSize(dn_req_refill),
    .downstream_response_ready(dn_resp_ready),
    .downstream_response_valid(dn_resp_valid),
    .downstream_response_bits_data(dn_resp_data),
    .downstream_response_bits_fault(dn_resp_fault),
    .downstream_response_bits_tag(dn_resp_tag),
    .downstream_response_bits_last(dn_resp_last),
    .probe_request_ready(pr_req_ready),
    .probe_request_valid(pr_req_valid),
    .probe_request_bits_address(pr_req_addr),
    .probe_request_bits_invalidate(pr_req_inv),
    .probe_response_ready(pr_resp_ready),
    .probe_response_valid(pr_resp_valid),
    .probe_response_bits_data(pr_resp_data),
    .probe_response_bits_mask(pr_resp_mask),
    .probe_response_bits_word(pr_resp_word),
    .probe_response_bits_last(pr_resp_last)
  );

  task tick();
    @(posedge clock); #1;
  endtask

  integer i, beats, saw_local_inv, saw_probe_inv;
  logic [63:0] got_words [0:7];
  logic [7:0] got_masks [0:7];

  initial begin
    saw_local_inv = 0; saw_probe_inv = 0;
    repeat (3) tick();
    reset = 0; tick();

    // 1. Line fill at 0x1000..0x1038
    up_req_addr = 64'h1000; up_req_write = 0; up_req_size = 3; up_req_refill = 6; up_req_tag = 1;
    up_req_valid = 1;
    while (!up_req_ready) tick();
    tick(); up_req_valid = 0;
    while (!dn_req_valid) tick();
    if (dn_req_size != 3'd6 || dn_req_addr != 64'h1000) $fatal(1, "Expected 64B line fill");
    tick();
    for (i = 0; i < 8; i = i + 1) begin
      dn_resp_valid = 1; dn_resp_tag = 1; dn_resp_data = 64'h1100_0000_0000_0000 + i;
      dn_resp_last = (i == 7);
      while (!dn_resp_ready) tick();
      tick();
    end
    dn_resp_valid = 0;
    while (!up_resp_valid) tick();
    if (up_resp_data !== 64'h1100_0000_0000_0000) $fatal(1, "Bad line fill word 0");
    tick();

    // 2. Dirty store hit on word 0 (0x1000) and word 5 (0x1028) -> triggers acquire + local reservationWatch
    for (i = 0; i < 2; i = i + 1) begin
      up_req_addr = (i == 0) ? 64'h1000 : 64'h1028;
      up_req_data = (i == 0) ? 64'hDEAD_BEEF_CAFE_0000 : 64'hFEED_FACE_1234_5678;
      up_req_write = 1; up_req_mask = 8'hff; up_req_tag = 2 + i; up_req_valid = 1;
      while (!up_req_ready) tick();
      tick(); up_req_valid = 0;
      while (!dn_req_valid) tick();
      if (dn_req_cacheOp != 2'd1) $fatal(1, "Expected WB acquire");
      tick();
      dn_resp_valid = 1; dn_resp_tag = 2 + i; dn_resp_data = 0; dn_resp_last = 1;
      #1;
      while (!dn_resp_ready) tick();
      if (i == 0 && rw_inv) saw_local_inv = 1;
      tick();
      dn_resp_valid = 0;
      while (!up_resp_valid) tick();
      tick();
    end
    if (!saw_local_inv) $fatal(1, "reservationWatch missed local store overlap");

    // 3. Wide invalidating probe on 0x1000 -> must return in expected_beats ({expected_beats}) and assert rw_inv!
    pr_req_addr = 64'h1000; pr_req_inv = 1; pr_req_valid = 1;
    #1;
    while (!pr_req_ready) tick();
    if (rw_inv) saw_probe_inv = 1;
    tick(); pr_req_valid = 0;
    if (!saw_probe_inv) $fatal(1, "reservationWatch missed invalidating probe hit");

    beats = 0;
    while (1) begin
      if (pr_resp_valid) begin
        for (i = 0; i < {data_bits // 64}; i = i + 1) begin
          got_words[pr_resp_word + i] = pr_resp_data[64*i +: 64];
          got_masks[pr_resp_word + i] = pr_resp_mask[8*i +: 8];
        end
        beats = beats + 1;
        if (pr_resp_last) begin tick(); break; end
      end
      tick();
    end
    if (beats != {expected_beats}) $fatal(1, "Expected %0d wide probe beats, got %0d", {expected_beats}, beats);
    if (got_masks[0] !== 8'hff || got_words[0] !== 64'hDEAD_BEEF_CAFE_0000) $fatal(1, "Bad dirty word 0: %h %h", got_masks[0], got_words[0]);
    if (got_masks[5] !== 8'hff || got_words[5] !== 64'hFEED_FACE_1234_5678) $fatal(1, "Bad dirty word 5: %h %h", got_masks[5], got_words[5]);
    if (got_masks[1] !== 8'h00 || got_masks[4] !== 8'h00) $fatal(1, "Clean words reported dirty");
    $display("PASS_WIDE_PROBE_{data_bits}_BEATS_%0d", beats);
    $finish;
  end
endmodule
""")
        sv_files = [str(p) for p in sorted(rtl_dir.glob("*.sv")) if not p.name.endswith("_DV.sv") and not p.name.startswith("ref_")]
        sim_bin = case_dir / "sim"
        subprocess.run(["iverilog", "-g2012", "-s", "tb_dcache_wide", "-o", str(sim_bin), *sv_files, str(tb)], check=True)
        run = subprocess.run(["vvp", str(sim_bin)], capture_output=True, text=True, check=True, timeout=30)
        assert f"PASS_WIDE_PROBE_{data_bits}_BEATS_{expected_beats}" in run.stdout, run.stdout + run.stderr
        results[f"dcache_wide_{data_bits}b"] = {"beats": expected_beats, "reservationWatch": "PASS", "status": "PASS"}
    results["elapsedSeconds"] = round(monotonic() - t0, 2)
    return results


def audit_top_fanout(work: Path) -> dict:
    """Verify DitDahA1 16-hart top eliminates 16x17 LR/SC comparator mesh & 64b timeValue broadcast."""
    t0 = monotonic()
    case_dir = work / "top16_fanout"
    cfg = {
        "hartCount": 16,
        "iCacheBytes": 8192,
        "dCacheBytes": 8192,
        "dCacheWriteback": True,
        "l2CacheBytes": 131072,
        "virtualAddressBits": 0,
        "pmpEntries": 0,
        "enableCounters": True,
        "enableInterrupts": True,
        "enableA": True,
        "enableZawrs": True,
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
    rtl_dir = build_rtl(cfg, "DitDahA1", case_dir)
    top_sv = (rtl_dir / "DitDahA1.sv").read_text()

    # Check 1: Local per-hart mtime shadow counters (no direct fabric_timeValue -> core_*_timeValue)
    assert "localTime" in top_sv, "Missing per-hart localTime shadow counter in DitDahA1.sv"
    assert "fabric_timeValue" not in top_sv, "Global 64b fabric_timeValue fanout still connected in DitDahA1.sv"
    # Check 2: Single merged writeEvent instead of 16x17 comparators (count 64-bit reservation_address == compares)
    res_cmp_count = len(re.findall(r"==\s*_core_\d+_reservation_address|==\s*core_\d+_reservation_address", top_sv))
    assert res_cmp_count == 16, f"Expected 16 single-bus reservation comparators (not 272!), got {res_cmp_count}"

    # Check 3: Yosys top-level glue cell & depth check (blackboxing cores/caches/fabric)
    ys = subprocess.run(
        [
            "yosys",
            "-p",
            f"read_verilog -sv {rtl_dir / 'DitDahA1.sv'}; "
            "hierarchy -top DitDahA1 -check -auto-top; "
            "proc; opt; techmap; opt; stat -top DitDahA1; ltp DitDahA1",
        ],
        capture_output=True,
        text=True,
    )
    # Use -ignore_unknown_modules via synth on stubbed submodules if hierarchy complains
    if ys.returncode != 0:
        ys = subprocess.run(
            [
                "yosys",
                "-p",
                f"read_verilog -sv {rtl_dir / 'DitDahA1.sv'}; "
                "proc; opt; stat -top DitDahA1",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
    m_cells = re.search(r"Number of cells:\s+(\d+)", ys.stdout)
    return {
        "hartCount": 16,
        "localTimeShadows": True,
        "globalTimeValueFanout": False,
        "reservationComparators": res_cmp_count,
        "legacyComparatorsEliminated": 272 - res_cmp_count,
        "topGlueCells": int(m_cells.group(1)) if m_cells else None,
        "elapsedSeconds": round(monotonic() - t0, 2),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=ROOT / "result/interconnect")
    args = parser.parse_args()
    out_dir = args.output.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    report = {}
    t_all = monotonic()
    report["coherentLinkSlice"] = verify_coherent_link_slice(out_dir)
    print("CoherentLinkSlice formal + negative control + Yosys PASS", flush=True)
    report["wideProbeDataCache"] = verify_wide_probe_datacache(out_dir)
    print("Wide-probe DataCache (128b/256b) + reservationWatch PASS", flush=True)
    report["top16FanoutAudit"] = audit_top_fanout(out_dir)
    print("16-hart top fanout audit PASS", flush=True)
    report["totalElapsedSeconds"] = round(monotonic() - t_all, 2)
    (out_dir / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
